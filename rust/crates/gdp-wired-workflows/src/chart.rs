//! Hierarchical statechart builder (`ChartBuilder`) compiling flat and nested statecharts
//! (compound states, history states, guards, extended context variables, and prioritized
//! transitions) into a standard `gdp_wired_ir::Machine` and well-formedness `Vec<Law>`,
//! matching `core/chart.ts`.

use gdp_wired_ir::{C, Cond, E, Law, Machine, Request, RuleBuilder, Term, all, any, not, when};
use indexmap::{IndexMap, IndexSet};
use std::collections::BTreeSet;

#[derive(Clone, Debug)]
struct TransitionSpec {
    from: String,
    event: String,
    guard: Option<Cond>,
    to: Option<String>,
    fresh: bool,
    updates: Vec<(String, Term)>,
    order: usize,
}

#[derive(Clone, Debug, Default)]
struct CompoundMeta {
    children: IndexSet<String>,
    initial: Option<String>,
    history: bool,
}

/// Metadata describing the compiled natural encoding of a statechart.
#[derive(Clone, Debug)]
pub struct ChartInfo {
    pub state_field: String,
    pub leaves: Vec<String>,
    pub events: Vec<String>,
    pub finals: BTreeSet<String>,
    pub history_fields: IndexMap<String, String>,
    pub stuck: Vec<String>,
}

impl ChartInfo {
    pub fn leaf_index(&self, path: &str) -> Option<u64> {
        self.leaves.iter().position(|l| l == path).map(|i| i as u64)
    }

    pub fn leaf_name(&self, idx: u64) -> Option<&str> {
        self.leaves.get(idx as usize).map(|s| s.as_str())
    }

    pub fn event_index(&self, event: &str) -> Option<u64> {
        self.events.iter().position(|e| e == event).map(|i| i as u64)
    }

    pub fn event_name(&self, idx: u64) -> Option<&str> {
        self.events.get(idx as usize).map(|s| s.as_str())
    }

    /// Returns a compact `Cond` asserting the chart is currently in leaf or compound `path`.
    pub fn in_state(&self, path: &str) -> Cond {
        let idxs = matching_leaf_indices(&self.leaves, path);
        assert!(!idxs.is_empty(), "chart: unknown state path `{path}`");
        among_indices(&Term::var(&self.state_field), &idxs, self.leaves.len())
    }

    /// Build a concrete `Request` for a named `event` and optional payload scalars.
    pub fn request<'a>(
        &self,
        event: &str,
        payload: impl IntoIterator<Item = (&'a str, u64)>,
    ) -> Request {
        let ev = self
            .event_index(event)
            .unwrap_or_else(|| panic!("chart: unknown event `{event}`"));
        let mut req = Request::default();
        req.scalars.insert("event".to_string(), ev);
        for (k, v) in payload {
            req.scalars.insert(k.to_string(), v);
        }
        req
    }
}

/// Fluent builder for flat and hierarchical statecharts compiling to `(Machine, Vec<Law>)`.
#[derive(Clone, Debug)]
pub struct ChartBuilder {
    name: String,
    state_field: String,
    root_states: IndexSet<String>,
    compounds: IndexMap<String, CompoundMeta>,
    finals: BTreeSet<String>,
    initial_root: Option<String>,
    params: Vec<String>,
    inputs: Vec<String>,
    vars: IndexMap<String, E>,
    pre: Option<C>,
    assume: Option<C>,
    declared_events: Option<Vec<String>>,
    transitions: Vec<TransitionSpec>,
    user_laws: Vec<Law>,
}

impl ChartBuilder {
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            state_field: "state".to_string(),
            root_states: IndexSet::new(),
            compounds: IndexMap::new(),
            finals: BTreeSet::new(),
            initial_root: None,
            params: Vec::new(),
            inputs: Vec::new(),
            vars: IndexMap::new(),
            pre: None,
            assume: None,
            declared_events: None,
            transitions: Vec::new(),
            user_laws: Vec::new(),
        }
    }

    /// Override the scalar state variable name (default: `"state"`).
    pub fn state_field(&mut self, field: impl Into<String>) -> &mut Self {
        self.state_field = field.into();
        self
    }

    /// Declare a top-level state (leaf or compound parent).
    pub fn state(&mut self, name: impl Into<String>) -> &mut Self {
        let n = name.into();
        assert!(!n.is_empty() && !n.contains('.'), "top-level state name `{n}` must be non-empty and contain no `.`");
        self.root_states.insert(n);
        self
    }

    /// Declare a top-level final state.
    pub fn final_state(&mut self, name: impl Into<String>) -> &mut Self {
        let n = name.into();
        self.state(n.clone());
        self.finals.insert(n);
        self
    }

    /// Declare a substate `child` nested under `parent` (which may itself be a nested path like `"a.b"`).
    pub fn substate(&mut self, parent: impl Into<String>, child: impl Into<String>) -> &mut Self {
        let p = parent.into();
        let c = child.into();
        assert!(!p.is_empty(), "substate parent must be non-empty");
        assert!(!c.is_empty() && !c.contains('.'), "substate child `{c}` must be a single segment");
        self.ensure_path(&p);
        self.compounds.entry(p).or_default().children.insert(c);
        self
    }

    /// Declare a final substate `child` nested under `parent`.
    pub fn final_substate(&mut self, parent: impl Into<String>, child: impl Into<String>) -> &mut Self {
        let p = parent.into();
        let c = child.into();
        let full = format!("{p}.{c}");
        self.substate(p, c);
        self.finals.insert(full);
        self
    }

    fn ensure_path(&mut self, path: &str) {
        let parts: Vec<&str> = path.split('.').collect();
        self.root_states.insert(parts[0].to_string());
        let mut cur = parts[0].to_string();
        for seg in &parts[1..] {
            self.compounds
                .entry(cur.clone())
                .or_default()
                .children
                .insert((*seg).to_string());
            cur = format!("{cur}.{seg}");
        }
    }

    /// Mark a compound state as keeping shallow/deep history (remembers last active leaf inside it).
    pub fn history(&mut self, compound: impl Into<String>) -> &mut Self {
        let p = compound.into();
        self.ensure_path(&p);
        self.compounds.entry(p).or_default().history = true;
        self
    }

    /// Set the chart's initial state (top-level state, or a nested path like `"active.paid"`).
    pub fn initial(&mut self, path: impl Into<String>) -> &mut Self {
        let p = path.into();
        if let Some((parent, child)) = p.rsplit_once('.') {
            self.ensure_path(&p);
            self.compounds.entry(parent.to_string()).or_default().initial = Some(child.to_string());
            if self.initial_root.is_none() {
                let root = p.split('.').next().unwrap().to_string();
                self.initial_root = Some(root);
            }
        } else {
            self.root_states.insert(p.clone());
            self.initial_root = Some(p);
        }
        self
    }

    /// Explicitly set the initial child of a compound state.
    pub fn initial_substate(
        &mut self,
        parent: impl Into<String>,
        child: impl Into<String>,
    ) -> &mut Self {
        let p = parent.into();
        let c = child.into();
        self.substate(p.clone(), c.clone());
        self.compounds.entry(p).or_default().initial = Some(c);
        self
    }

    /// Explicitly set the encoded event ordering.
    pub fn events(&mut self, events: impl IntoIterator<Item = impl Into<String>>) -> &mut Self {
        self.declared_events = Some(events.into_iter().map(Into::into).collect());
        self
    }

    /// Declare a chart parameter.
    pub fn param(&mut self, name: impl Into<String>) -> Term {
        let n = name.into();
        if !self.params.contains(&n) {
            self.params.push(n.clone());
        }
        Term::var(n)
    }

    /// Declare a payload input carried with events.
    pub fn input(&mut self, name: impl Into<String>) -> Term {
        let n = name.into();
        assert_ne!(n, "event", "`event` is reserved for the chart event input");
        if !self.inputs.contains(&n) {
            self.inputs.push(n.clone());
        }
        Term::var(n)
    }

    /// Declare an extended context scalar variable with an initial expression/constant.
    pub fn var(&mut self, name: impl Into<String>, init: impl Into<Term>) -> Term {
        let n = name.into();
        self.vars.insert(n.clone(), init.into().0);
        Term::var(n)
    }

    /// Add a parameter precondition.
    pub fn pre(&mut self, cond: Cond) -> &mut Self {
        self.pre = Some(match self.pre.take() {
            Some(prev) => C::and(vec![prev, cond.0]),
            None => cond.0,
        });
        self
    }

    /// Add an input assumption.
    pub fn assume(&mut self, cond: Cond) -> &mut Self {
        self.assume = Some(match self.assume.take() {
            Some(prev) => C::and(vec![prev, cond.0]),
            None => cond.0,
        });
        self
    }

    /// Add a guarded state transition from `from` (leaf or compound) on `event` to `to` (leaf or compound),
    /// applying extended context `updates` when taken.
    pub fn transition(
        &mut self,
        from: impl Into<String>,
        event: impl Into<String>,
        guard: Option<Cond>,
        to: impl Into<String>,
        updates: Vec<(String, Term)>,
    ) -> &mut Self {
        let order = self.transitions.len();
        self.transitions.push(TransitionSpec {
            from: from.into(),
            event: event.into(),
            guard,
            to: Some(to.into()),
            fresh: false,
            updates,
            order,
        });
        self
    }

    /// Add a transition entering `to` fresh (bypassing any compound history).
    pub fn transition_fresh(
        &mut self,
        from: impl Into<String>,
        event: impl Into<String>,
        guard: Option<Cond>,
        to: impl Into<String>,
        updates: Vec<(String, Term)>,
    ) -> &mut Self {
        let order = self.transitions.len();
        self.transitions.push(TransitionSpec {
            from: from.into(),
            event: event.into(),
            guard,
            to: Some(to.into()),
            fresh: true,
            updates,
            order,
        });
        self
    }

    /// Add an internal transition (executes `updates` without exiting/re-entering the current state).
    pub fn internal_transition(
        &mut self,
        from: impl Into<String>,
        event: impl Into<String>,
        guard: Option<Cond>,
        updates: Vec<(String, Term)>,
    ) -> &mut Self {
        let order = self.transitions.len();
        self.transitions.push(TransitionSpec {
            from: from.into(),
            event: event.into(),
            guard,
            to: None,
            fresh: false,
            updates,
            order,
        });
        self
    }

    /// Attach an additional user invariant `Law` to be returned by `build()`.
    pub fn law(&mut self, name: impl Into<String>, cond: Cond) -> &mut Self {
        self.user_laws.push(Law::new(name, cond.0));
        self
    }

    /// Compute the flattened leaf states in deterministic DFS declaration order.
    pub fn leaves(&self) -> Vec<String> {
        let mut out = Vec::new();
        for root in &self.root_states {
            self.collect_leaves(root, &mut out);
        }
        out
    }

    fn collect_leaves(&self, path: &str, out: &mut Vec<String>) {
        if let Some(meta) = self.compounds.get(path) {
            if !meta.children.is_empty() {
                for ch in &meta.children {
                    self.collect_leaves(&format!("{path}.{ch}"), out);
                }
                return;
            }
        }
        out.push(path.to_string());
    }

    /// Return a `Cond` asserting the chart is currently in leaf or compound `path`.
    pub fn in_state(&self, path: &str) -> Cond {
        let leaves = self.leaves();
        let idxs = matching_leaf_indices(&leaves, path);
        assert!(!idxs.is_empty(), "chart `{}`: unknown state `{path}`", self.name);
        among_indices(&Term::var(&self.state_field), &idxs, leaves.len())
    }

    fn resolve_initial_leaf(&self, path: &str) -> String {
        if let Some(meta) = self.compounds.get(path) {
            if !meta.children.is_empty() {
                let first = meta
                    .initial
                    .as_deref()
                    .unwrap_or_else(|| meta.children.first().unwrap().as_str());
                assert!(
                    meta.children.contains(first),
                    "chart `{}`: initial child `{first}` is not a child of `{path}`",
                    self.name
                );
                return self.resolve_initial_leaf(&format!("{path}.{first}"));
            }
        }
        path.to_string()
    }

    /// Compile the statechart into a `(Machine, Vec<Law>)` plus full `ChartInfo`.
    pub fn build_with_info(self) -> (Machine, Vec<Law>, ChartInfo) {
        assert!(!self.root_states.is_empty(), "chart `{}`: needs at least one state", self.name);
        let leaves = self.leaves();
        assert!(!leaves.is_empty(), "chart `{}`: has no leaf states", self.name);

        let root_init = self
            .initial_root
            .clone()
            .unwrap_or_else(|| self.root_states.first().unwrap().clone());
        let init_leaf = self.resolve_initial_leaf(&root_init);
        let init_idx = leaves
            .iter()
            .position(|l| l == &init_leaf)
            .expect("initial leaf must exist") as u64;

        // Collect event alphabet.
        let mut events: Vec<String> = match &self.declared_events {
            Some(evs) => evs.clone(),
            None => {
                let mut seen = IndexSet::new();
                for t in &self.transitions {
                    seen.insert(t.event.clone());
                }
                seen.into_iter().collect()
            }
        };
        if events.is_empty() {
            events.push("noop".to_string());
        }
        for t in &self.transitions {
            assert!(
                events.contains(&t.event),
                "chart `{}`: event `{}` not in declared events",
                self.name,
                t.event
            );
        }

        // Allocate history scalar field names for compounds with `history == true`.
        let mut history_fields: IndexMap<String, String> = IndexMap::new();
        for (compound, meta) in &self.compounds {
            if meta.history && !meta.children.is_empty() {
                let clean = compound.replace('.', "_");
                let hfield = format!("{}_last_{clean}", self.state_field);
                history_fields.insert(compound.clone(), hfield);
            }
        }

        // Sort transitions: most specific `from` path first, then declaration order (matching `core/chart.ts`).
        let mut placed: Vec<(TransitionSpec, Vec<usize>, usize)> = self
            .transitions
            .iter()
            .map(|t| {
                let idxs = matching_leaf_indices(&leaves, &t.from);
                assert!(
                    !idxs.is_empty(),
                    "chart `{}`: transition source `{}` matches no state",
                    self.name,
                    t.from
                );
                let depth = t.from.split('.').count();
                (t.clone(), idxs, depth)
            })
            .collect();
        placed.sort_by(|a, b| b.2.cmp(&a.2).then_with(|| a.0.order.cmp(&b.0.order)));

        // Build underlying Machine via RuleBuilder.
        let mut rb = RuleBuilder::new(&self.name);
        for p in &self.params {
            rb.param(p);
        }
        let event_term = rb.input("event");
        for inp in &self.inputs {
            rb.input(inp);
        }

        let state_term = rb.state(&self.state_field, init_idx);
        let mut hist_terms: IndexMap<String, Term> = IndexMap::new();
        for (compound, hfield) in &history_fields {
            let h_leaf = self.resolve_initial_leaf(compound);
            let h_idx = leaves
                .iter()
                .position(|l| l == &h_leaf)
                .expect("history initial leaf must exist") as u64;
            let ht = rb.state(hfield, h_idx);
            hist_terms.insert(compound.clone(), ht);
        }

        let mut var_terms: IndexMap<String, Term> = IndexMap::new();
        for (vname, init_e) in &self.vars {
            let vt = rb.state(vname, Term(init_e.clone()));
            var_terms.insert(vname.clone(), vt);
        }

        if let Some(pre) = self.pre.clone() {
            rb.pre(Cond(pre));
        }

        // Constrain `event` to valid event indices `0..events.len()`.
        rb.assume(event_term.lt(events.len() as u64));
        if let Some(assume) = self.assume.clone() {
            rb.assume(Cond(assume));
        }

        // Emit `on{i}` enabled flags.
        let mut on_flags: Vec<Cond> = Vec::with_capacity(placed.len());
        for (i, (t, src_idxs, _)) in placed.iter().enumerate() {
            let ev_idx = events.iter().position(|e| e == &t.event).unwrap() as u64;
            let mut parts = vec![
                event_term.eq_to(ev_idx),
                among_indices(&state_term, src_idxs, leaves.len()),
            ];
            if let Some(g) = &t.guard {
                parts.push(g.clone());
            }
            let f = rb.flag(format!("on{i}"), all(parts));
            on_flags.push(f);
        }

        // Emit `take{i}` priority-resolved flags (no overlapping higher-priority transition on same event).
        let mut take_flags: Vec<Cond> = Vec::with_capacity(placed.len());
        for (i, (t, src_idxs, _)) in placed.iter().enumerate() {
            let mut parts = vec![on_flags[i].clone()];
            for (j, (u, u_srcs, _)) in placed.iter().enumerate().take(i) {
                if u.event == t.event && u_srcs.iter().any(|x| src_idxs.contains(x)) {
                    parts.push(not(on_flags[j].clone()));
                }
            }
            let f = rb.flag(format!("take{i}"), all(parts));
            take_flags.push(f);
        }

        // Compute target term when entering `target_path` (honoring history unless `fresh`).
        let enter_target = |target_path: &str, fresh: bool| -> Term {
            let target_leaves = matching_leaf_indices(&leaves, target_path);
            assert!(
                !target_leaves.is_empty(),
                "chart `{}`: transition target `{target_path}` matches no state",
                self.name
            );
            if !fresh {
                if let Some(ht) = hist_terms.get(target_path) {
                    return ht.clone();
                }
            }
            let leaf = self.resolve_initial_leaf(target_path);
            let idx = leaves.iter().position(|l| l == &leaf).unwrap() as u64;
            Term::konst(idx)
        };

        // Next value of `state_field`: grouped priority cascade.
        let mut state_writes: Vec<(Cond, Term)> = Vec::new();
        for (i, (t, _, _)) in placed.iter().enumerate() {
            if let Some(to) = &t.to {
                let target_term = enter_target(to, t.fresh);
                state_writes.push((take_flags[i].clone(), target_term));
            }
        }
        let next_state = fold_grouped_writes(state_writes, state_term.clone());
        rb.set_state(&state_term, next_state.clone());

        // Update history fields whenever next state lies inside the compound.
        for (compound, ht) in &hist_terms {
            let comp_idxs = matching_leaf_indices(&leaves, compound);
            let in_comp = among_indices(&next_state, &comp_idxs, leaves.len());
            rb.set_state(ht, when(in_comp, next_state.clone(), ht.clone()));
        }

        // Update extended context variables.
        for (vname, vt) in &var_terms {
            let mut writes: Vec<(Cond, Term)> = Vec::new();
            for (i, (t, _, _)) in placed.iter().enumerate() {
                if let Some((_, expr)) = t.updates.iter().find(|(k, _)| k == vname) {
                    writes.push((take_flags[i].clone(), expr.clone()));
                }
            }
            if !writes.is_empty() {
                let next_v = fold_grouped_writes(writes, vt.clone());
                rb.set_state(vt, next_v);
            }
        }

        // Well-formedness invariants + user laws.
        let mut laws: Vec<Law> = Vec::new();
        laws.push(rb.law(
            format!("{}_in_bounds", self.state_field),
            state_term.at_most((leaves.len() - 1) as u64),
        ));
        for (compound, ht) in &hist_terms {
            let comp_idxs = matching_leaf_indices(&leaves, compound);
            laws.push(rb.law(
                format!("{}_history_valid", compound.replace('.', "_")),
                among_indices(ht, &comp_idxs, leaves.len()),
            ));
        }
        laws.extend(self.user_laws);

        // Compute stuck states (non-final leaves with no outgoing non-internal transition).
        let stuck: Vec<String> = leaves
            .iter()
            .enumerate()
            .filter(|(idx, name)| {
                !self.finals.contains(*name)
                    && !placed
                        .iter()
                        .any(|(t, srcs, _)| t.to.is_some() && srcs.contains(idx))
            })
            .map(|(_, name)| name.clone())
            .collect();

        let info = ChartInfo {
            state_field: self.state_field,
            leaves,
            events,
            finals: self.finals,
            history_fields,
            stuck,
        };
        (rb.build(), laws, info)
    }

    /// Compile the statechart into `(Machine, Vec<Law>)`.
    pub fn build(self) -> (Machine, Vec<Law>) {
        let (m, laws, _) = self.build_with_info();
        (m, laws)
    }
}

fn matching_leaf_indices(leaves: &[String], path: &str) -> Vec<usize> {
    let prefix = format!("{path}.");
    leaves
        .iter()
        .enumerate()
        .filter(|(_, l)| l.as_str() == path || l.starts_with(&prefix))
        .map(|(i, _)| i)
        .collect()
}

fn among_indices(state_term: &Term, idxs: &[usize], total: usize) -> Cond {
    let mut sorted: Vec<usize> = idxs.to_vec();
    sorted.sort_unstable();
    sorted.dedup();
    if sorted.is_empty() {
        return Cond::no();
    }
    let top = total - 1;
    let mut ranges: Vec<(usize, usize)> = Vec::new();
    for i in sorted {
        if let Some(last) = ranges.last_mut() {
            if i == last.1 + 1 {
                last.1 = i;
                continue;
            }
        }
        ranges.push((i, i));
    }
    let conds: Vec<Cond> = ranges
        .into_iter()
        .map(|(a, b)| {
            if a == 0 && b == top {
                Cond::yes()
            } else if a == b {
                state_term.eq_to(a as u64)
            } else if a == 0 {
                state_term.at_most(b as u64)
            } else if b == top {
                state_term.at_least(a as u64)
            } else {
                state_term.at_least(a as u64).and(state_term.at_most(b as u64))
            }
        })
        .collect();
    if conds.len() == 1 {
        conds.into_iter().next().unwrap()
    } else {
        any(conds)
    }
}

fn fold_grouped_writes(writes: Vec<(Cond, Term)>, base: Term) -> Term {
    let mut groups: Vec<(Vec<Cond>, Term)> = Vec::new();
    for (cond, val) in writes {
        if let Some(last) = groups.last_mut() {
            if last.1 == val {
                last.0.push(cond);
                continue;
            }
        }
        groups.push((vec![cond], val));
    }
    groups.into_iter().rev().fold(base, |acc, (conds, val)| {
        let trigger = if conds.len() == 1 {
            conds.into_iter().next().unwrap()
        } else {
            any(conds)
        };
        when(trigger, val, acc)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use gdp_wired_ir::{Env, eval_law, init_state, step_state};

    #[test]
    fn order_workflow_hierarchical_chart_transitions_and_history() {
        let mut c = ChartBuilder::new("order");
        let max_retries = c.param("max_retries");
        let amount = c.input("amount");
        let retries = c.var("retries", 0);

        c.state("new")
            .state("active")
            .substate("active", "paid")
            .substate("active", "shipped")
            .history("active")
            .state("paused")
            .final_state("refunded")
            .final_state("delivered")
            .initial("new");

        // Pay transitions from `new` into compound `active` -> enters `active.paid`
        c.transition("new", "pay", Some(amount.gt(0)), "active", vec![]);
        c.transition("active.paid", "ship", None, "active.shipped", vec![]);
        c.transition("active.paid", "refund", None, "refunded", vec![]);
        c.transition("active.shipped", "deliver", None, "delivered", vec![]);
        // Compound-level transition from ANY substate of `active` -> `paused`, and resume via history!
        c.transition("active", "pause", None, "paused", vec![]);
        c.transition(
            "paused",
            "resume",
            Some(retries.lt(&max_retries)),
            "active",
            vec![("retries".to_string(), retries.clone() + 1)],
        );

        let (m, laws, info) = c.build_with_info();
        assert_eq!(
            info.leaves,
            vec!["new", "active.paid", "active.shipped", "paused", "refunded", "delivered"]
        );
        assert!(info.stuck.is_empty(), "unexpected stuck states: {:?}", info.stuck);

        let params: Env = [("max_retries".to_string(), 2)].into_iter().collect();
        let mut st = init_state(&m, &params).expect("init order chart");
        assert_eq!(info.leaf_name(st.scalars["state"]), Some("new"));
        for l in &laws {
            assert!(eval_law(l, &params, &st, &m).unwrap(), "law {} failed at init", l.name);
        }

        // Guard blocks `pay` with amount == 0
        let (next, _) = step_state(&m, &params, &st, &info.request("pay", [("amount", 0)])).unwrap();
        assert_eq!(info.leaf_name(next.scalars["state"]), Some("new"));
        st = next;

        // `pay` with amount == 50 enters `active.paid`
        let (next, _) = step_state(&m, &params, &st, &info.request("pay", [("amount", 50)])).unwrap();
        assert_eq!(info.leaf_name(next.scalars["state"]), Some("active.paid"));
        st = next;

        // `ship` moves `active.paid` -> `active.shipped`
        let (next, _) = step_state(&m, &params, &st, &info.request("ship", [])).unwrap();
        assert_eq!(info.leaf_name(next.scalars["state"]), Some("active.shipped"));
        st = next;

        // `pause` from compound `active` -> `paused`
        let (next, _) = step_state(&m, &params, &st, &info.request("pause", [])).unwrap();
        assert_eq!(info.leaf_name(next.scalars["state"]), Some("paused"));
        st = next;

        // `resume` re-enters `active` via history -> returns directly to `active.shipped` and bumps retries!
        let (next, _) = step_state(&m, &params, &st, &info.request("resume", [])).unwrap();
        assert_eq!(info.leaf_name(next.scalars["state"]), Some("active.shipped"));
        assert_eq!(next.scalars["retries"], 1);
        st = next;

        // `deliver` moves `active.shipped` -> `delivered`
        let (next, _) = step_state(&m, &params, &st, &info.request("deliver", [])).unwrap();
        assert_eq!(info.leaf_name(next.scalars["state"]), Some("delivered"));
        st = next;

        for l in &laws {
            assert!(eval_law(l, &params, &st, &m).unwrap(), "law {} failed at final", l.name);
        }
    }

    #[test]
    fn specific_substate_transition_overrides_parent_transition() {
        let mut c = ChartBuilder::new("priority");
        c.state("active")
            .substate("active", "a")
            .substate("active", "b")
            .final_state("outer_done")
            .final_state("inner_done")
            .initial("active");
        // Declare general parent transition FIRST, specific child transition SECOND
        c.transition("active", "go", None, "outer_done", vec![]);
        c.transition("active.a", "go", None, "inner_done", vec![]);

        let (m, laws, info) = c.build_with_info();
        let params = Env::new();
        let st0 = init_state(&m, &params).unwrap();
        assert_eq!(info.leaf_name(st0.scalars["state"]), Some("active.a"));

        let (st1, _) = step_state(&m, &params, &st0, &info.request("go", [])).unwrap();
        assert_eq!(info.leaf_name(st1.scalars["state"]), Some("inner_done"));
        for l in &laws {
            assert!(eval_law(l, &params, &st1, &m).unwrap());
        }
    }
}
