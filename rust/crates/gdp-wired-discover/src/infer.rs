//! Untrusted invariant inference (template generation + concrete filtering + Houdini fixpoint).
//!
//! Nothing here is trusted: every inferred invariant set returned with `proven == true && checked == true`
//! is verified by `gdp_wired_kernel::check_laws` (or `check_laws_big` for BigInt machines).

use crate::proof_reflex::{active_proof_reflex_table, score_law_candidate};
use crate::util::{
    declared_names, fresh_name, inline_flag_map, is_plain_c, machine_constants, mentions_any_c,
    pretty_c, sample_machine_states,
};
use gdp_wired_ir::{
    C, E, Env, Law, Machine, Request, State, Verdict, allowed, eval_c, eval_law, step_state,
};
use gdp_wired_kernel::{check_laws, obligations};
use gdp_wired_solver::{ProveOptions, prove_laws};
use indexmap::IndexMap;
use std::collections::{BTreeSet, HashSet};

/// Options controlling template generation, concrete filtering, and Houdini fixpoint search.
#[derive(Clone, Debug)]
pub struct InferOptions {
    pub max_runs: usize,
    pub max_steps_per_run: usize,
    pub max_candidates: usize,
    pub seed: u32,
    pub minimize: bool,
    pub prove_opts: ProveOptions,
}

impl Default for InferOptions {
    fn default() -> Self {
        Self {
            max_runs: 60,
            max_steps_per_run: 24,
            max_candidates: 256,
            seed: 42,
            minimize: true,
            prove_opts: ProveOptions::default(),
        }
    }
}

/// A single candidate or inferred invariant paired with a human-readable description.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InferredLaw {
    pub law: Law,
    pub text: String,
}

/// Result of `infer_laws`: discovered helper invariants and kernel-verified verdict.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Inferred {
    pub laws: Vec<Law>,
    pub proven: bool,
    pub checked: bool,
    pub verdict: Verdict,
}

impl Inferred {
    /// Returns human-readable descriptions for each inferred law.
    pub fn detailed(&self) -> Vec<InferredLaw> {
        self.laws
            .iter()
            .map(|l| InferredLaw {
                text: match &l.forall {
                    Some(k) => format!("forall {k}. {}", pretty_c(&l.holds)),
                    None => pretty_c(&l.holds),
                },
                law: l.clone(),
            })
            .collect()
    }
}

fn push_unique(
    out: &mut Vec<InferredLaw>,
    seen_conds: &mut HashSet<String>,
    used_names: &mut BTreeSet<String>,
    base_name: &str,
    law: Law,
) {
    let key = format!(
        "{:?}|{:?}|{}",
        law.forall,
        law.keys,
        serde_json::to_string(&law.holds).unwrap_or_default()
    );
    if !seen_conds.insert(key) {
        return;
    }
    let name = fresh_name(base_name, used_names);
    used_names.insert(name.clone());
    let text = match &law.forall {
        Some(k) => format!("forall {k}. {}", pretty_c(&law.holds)),
        None => pretty_c(&law.holds),
    };
    let mut final_law = law;
    final_law.name = name;
    out.push(InferredLaw {
        law: final_law,
        text,
    });
}

/// Generates candidate invariant templates from machine state, params, maps, flags, and fns,
/// pre-filtered against `samples`.
pub fn generate_candidates(
    m: &Machine,
    target: &[Law],
    samples: &[(Env, State)],
    opts: &InferOptions,
) -> Vec<InferredLaw> {
    let mut used_names: BTreeSet<String> = target.iter().map(|l| l.name.clone()).collect();
    if let Some(facts) = &m.facts {
        for f in facts {
            used_names.insert(f.name.clone());
        }
    }
    let mut seen_conds: HashSet<String> = target
        .iter()
        .map(|l| {
            format!(
                "{:?}|{:?}|{}",
                l.forall,
                l.keys,
                serde_json::to_string(&l.holds).unwrap_or_default()
            )
        })
        .collect();

    let state_vars: Vec<String> = m.state.keys().cloned().collect();
    let params: Vec<String> = m.params.clone();
    let map_names: Vec<String> = m
        .maps
        .as_ref()
        .map(|ms| ms.keys().cloned().collect())
        .unwrap_or_default();
    let consts = machine_constants(m, target);

    let mut raw: Vec<InferredLaw> = Vec::new();

    // Precompute min/max observed values per state variable on concrete samples
    let mut obs_min: IndexMap<String, u64> = IndexMap::new();
    let mut obs_max: IndexMap<String, u64> = IndexMap::new();
    let mut obs_vals: IndexMap<String, BTreeSet<u64>> = IndexMap::new();
    for s in &state_vars {
        let mut lo = u64::MAX;
        let mut hi = 0u64;
        let mut vals = BTreeSet::new();
        for (_, st) in samples {
            if let Some(&v) = st.scalars.get(s) {
                lo = lo.min(v);
                hi = hi.max(v);
                vals.insert(v);
            }
        }
        if lo <= hi {
            obs_min.insert(s.clone(), lo);
            obs_max.insert(s.clone(), hi);
            obs_vals.insert(s.clone(), vals);
        }
    }

    // 1. Single-variable upper & lower bounds: x <= p, p <= x, x == p, x <= p + q, x <= k, x >= k
    for x in &state_vars {
        let vx = E::var(x.clone());
        for p in &params {
            let vp = E::var(p.clone());
            push_unique(
                &mut raw,
                &mut seen_conds,
                &mut used_names,
                &format!("inf_{x}_le_{p}"),
                Law::new("", C::le(vx.clone(), vp.clone())),
            );
            push_unique(
                &mut raw,
                &mut seen_conds,
                &mut used_names,
                &format!("inf_{p}_le_{x}"),
                Law::new("", C::le(vp.clone(), vx.clone())),
            );
            push_unique(
                &mut raw,
                &mut seen_conds,
                &mut used_names,
                &format!("inf_{x}_eq_{p}"),
                Law::new("", C::eq(vx.clone(), vp.clone())),
            );
            for &c in &consts {
                if c > 0 && c <= 16 {
                    push_unique(
                        &mut raw,
                        &mut seen_conds,
                        &mut used_names,
                        &format!("inf_{x}_le_{p}_plus_{c}"),
                        Law::new("", C::le(vx.clone(), E::add(vp.clone(), E::konst(c)))),
                    );
                }
            }
        }
        for i in 0..params.len() {
            for j in i..params.len() {
                let pq = E::add(E::var(params[i].clone()), E::var(params[j].clone()));
                push_unique(
                    &mut raw,
                    &mut seen_conds,
                    &mut used_names,
                    &format!("inf_{x}_le_{}_{}", params[i], params[j]),
                    Law::new("", C::le(vx.clone(), pq)),
                );
            }
        }
        let mut bound_consts: BTreeSet<u64> = consts.iter().copied().filter(|&c| c <= 1000).collect();
        if let Some(&hi) = obs_max.get(x) {
            bound_consts.insert(hi);
        }
        if let Some(&lo) = obs_min.get(x) {
            bound_consts.insert(lo);
        }
        for c in bound_consts {
            push_unique(
                &mut raw,
                &mut seen_conds,
                &mut used_names,
                &format!("inf_{x}_le_{c}"),
                Law::new("", C::le(vx.clone(), E::konst(c))),
            );
            if c > 0 {
                push_unique(
                    &mut raw,
                    &mut seen_conds,
                    &mut used_names,
                    &format!("inf_{x}_ge_{c}"),
                    Law::new("", C::le(E::konst(c), vx.clone())),
                );
            }
            if obs_min.get(x) == Some(&c) && obs_max.get(x) == Some(&c) {
                push_unique(
                    &mut raw,
                    &mut seen_conds,
                    &mut used_names,
                    &format!("inf_{x}_eq_{c}"),
                    Law::new("", C::eq(vx.clone(), E::konst(c))),
                );
            }
        }
    }

    // 2. Pairwise relations: x <= y, x == y, x + y <= p, x + y == p, x + y <= k, x + y == k, x + y <= z
    for i in 0..state_vars.len() {
        for j in (i + 1)..state_vars.len() {
            let x = &state_vars[i];
            let y = &state_vars[j];
            let vx = E::var(x.clone());
            let vy = E::var(y.clone());
            push_unique(
                &mut raw,
                &mut seen_conds,
                &mut used_names,
                &format!("inf_{x}_le_{y}"),
                Law::new("", C::le(vx.clone(), vy.clone())),
            );
            push_unique(
                &mut raw,
                &mut seen_conds,
                &mut used_names,
                &format!("inf_{y}_le_{x}"),
                Law::new("", C::le(vy.clone(), vx.clone())),
            );
            push_unique(
                &mut raw,
                &mut seen_conds,
                &mut used_names,
                &format!("inf_{x}_eq_{y}"),
                Law::new("", C::eq(vx.clone(), vy.clone())),
            );
            let sum = E::add(vx.clone(), vy.clone());
            for p in &params {
                let vp = E::var(p.clone());
                push_unique(
                    &mut raw,
                    &mut seen_conds,
                    &mut used_names,
                    &format!("inf_{x}_{y}_le_{p}"),
                    Law::new("", C::le(sum.clone(), vp.clone())),
                );
                push_unique(
                    &mut raw,
                    &mut seen_conds,
                    &mut used_names,
                    &format!("inf_{x}_{y}_eq_{p}"),
                    Law::new("", C::eq(sum.clone(), vp.clone())),
                );
                push_unique(
                    &mut raw,
                    &mut seen_conds,
                    &mut used_names,
                    &format!("inf_{x}_le_{y}_plus_{p}"),
                    Law::new("", C::le(vx.clone(), E::add(vy.clone(), vp.clone()))),
                );
                push_unique(
                    &mut raw,
                    &mut seen_conds,
                    &mut used_names,
                    &format!("inf_{y}_le_{x}_plus_{p}"),
                    Law::new("", C::le(vy.clone(), E::add(vx.clone(), vp))),
                );
            }
            for (k_idx, z) in state_vars.iter().enumerate() {
                if k_idx == i || k_idx == j {
                    continue;
                }
                let vz = E::var(z.clone());
                push_unique(
                    &mut raw,
                    &mut seen_conds,
                    &mut used_names,
                    &format!("inf_{x}_{y}_le_{z}"),
                    Law::new("", C::le(sum.clone(), vz.clone())),
                );
                push_unique(
                    &mut raw,
                    &mut seen_conds,
                    &mut used_names,
                    &format!("inf_{x}_{y}_eq_{z}"),
                    Law::new("", C::eq(sum.clone(), vz)),
                );
            }
            // Tight observed sum bounds
            let mut sum_hi = 0u64;
            let mut sum_lo = u64::MAX;
            for (_, st) in samples {
                if let (Some(&a), Some(&b)) = (st.scalars.get(x), st.scalars.get(y)) {
                    let s = a.saturating_add(b);
                    sum_hi = sum_hi.max(s);
                    sum_lo = sum_lo.min(s);
                }
            }
            let mut sum_consts: BTreeSet<u64> = consts.iter().copied().filter(|&c| c <= 1000).collect();
            if sum_lo <= sum_hi {
                sum_consts.insert(sum_hi);
                sum_consts.insert(sum_lo);
            }
            for c in sum_consts {
                push_unique(
                    &mut raw,
                    &mut seen_conds,
                    &mut used_names,
                    &format!("inf_{x}_{y}_le_{c}"),
                    Law::new("", C::le(sum.clone(), E::konst(c))),
                );
                if sum_lo == sum_hi && sum_lo == c {
                    push_unique(
                        &mut raw,
                        &mut seen_conds,
                        &mut used_names,
                        &format!("inf_{x}_{y}_eq_{c}"),
                        Law::new("", C::eq(sum.clone(), E::konst(c))),
                    );
                }
            }
        }
    }

    // 3. Map forall bounds: forall k: M[k] <= p, M[k] <= c, M[k] <= x, M1[k] <= M2[k], M1[k] + M2[k] <= p
    if !map_names.is_empty() {
        let decls = declared_names(m);
        let fk = fresh_name("k$inf", &decls);
        let vk = E::var(fk.clone());
        for mp in &map_names {
            let cell = E::get(mp.clone(), vk.clone());
            for p in &params {
                push_unique(
                    &mut raw,
                    &mut seen_conds,
                    &mut used_names,
                    &format!("inf_{mp}_le_{p}"),
                    Law::forall("", fk.clone(), C::le(cell.clone(), E::var(p.clone()))),
                );
            }
            for x in &state_vars {
                push_unique(
                    &mut raw,
                    &mut seen_conds,
                    &mut used_names,
                    &format!("inf_{mp}_le_{x}"),
                    Law::forall("", fk.clone(), C::le(cell.clone(), E::var(x.clone()))),
                );
            }
            let mut m_hi = m.maps.as_ref().and_then(|ms| ms.get(mp)).copied().unwrap_or(0);
            for (_, st) in samples {
                if let Some(&def) = st.defaults.get(mp) {
                    m_hi = m_hi.max(def);
                }
                if let Some(cells) = st.maps.get(mp) {
                    for &v in cells.values() {
                        m_hi = m_hi.max(v);
                    }
                }
            }
            let mut m_consts: BTreeSet<u64> = consts.iter().copied().filter(|&c| c <= 1000).collect();
            m_consts.insert(m_hi);
            for c in m_consts {
                push_unique(
                    &mut raw,
                    &mut seen_conds,
                    &mut used_names,
                    &format!("inf_{mp}_le_{c}"),
                    Law::forall("", fk.clone(), C::le(cell.clone(), E::konst(c))),
                );
            }
        }
        for i in 0..map_names.len() {
            for j in (i + 1)..map_names.len() {
                let m1 = &map_names[i];
                let m2 = &map_names[j];
                let c1 = E::get(m1.clone(), vk.clone());
                let c2 = E::get(m2.clone(), vk.clone());
                push_unique(
                    &mut raw,
                    &mut seen_conds,
                    &mut used_names,
                    &format!("inf_{m1}_le_{m2}"),
                    Law::forall("", fk.clone(), C::le(c1.clone(), c2.clone())),
                );
                push_unique(
                    &mut raw,
                    &mut seen_conds,
                    &mut used_names,
                    &format!("inf_{m2}_le_{m1}"),
                    Law::forall("", fk.clone(), C::le(c2.clone(), c1.clone())),
                );
                push_unique(
                    &mut raw,
                    &mut seen_conds,
                    &mut used_names,
                    &format!("inf_{m1}_eq_{m2}"),
                    Law::forall("", fk.clone(), C::eq(c1.clone(), c2.clone())),
                );
                let csum = E::add(c1, c2);
                for p in &params {
                    push_unique(
                        &mut raw,
                        &mut seen_conds,
                        &mut used_names,
                        &format!("inf_{m1}_{m2}_le_{p}"),
                        Law::forall("", fk.clone(), C::le(csum.clone(), E::var(p.clone()))),
                    );
                }
            }
        }
    }

    // 4. Remainder invariants: x mod d == r for any `mod$d` declared in `m.fns`
    if let Some(fns) = &m.fns {
        for fn_name in fns.keys() {
            if let Some(rest) = fn_name.strip_prefix("mod$") {
                if let Ok(d) = rest.parse::<u64>() {
                    if d >= 2 {
                        for x in &state_vars {
                            let mut rem_vals: BTreeSet<u64> = BTreeSet::new();
                            for (_, st) in samples {
                                if let Some(&v) = st.scalars.get(x) {
                                    rem_vals.insert(v % d);
                                }
                            }
                            if rem_vals.len() == 1 {
                                let r = *rem_vals.iter().next().unwrap();
                                push_unique(
                                    &mut raw,
                                    &mut seen_conds,
                                    &mut used_names,
                                    &format!("inf_{x}_mod_{d}_eq_{r}"),
                                    Law::new(
                                        "",
                                        C::eq(E::get(fn_name.clone(), E::var(x.clone())), E::konst(r)),
                                    ),
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    // 5. Guarded bounds: flag => ..., x == 0 => ..., x == v => ...
    let mut guards: Vec<(String, C)> = Vec::new();
    for x in &state_vars {
        let vx = E::var(x.clone());
        if let Some(vals) = obs_vals.get(x) {
            if vals.len() >= 2 && vals.len() <= 4 && vals.iter().all(|&v| v <= 4) {
                for &v in vals {
                    guards.push((format!("{x}_eq_{v}"), C::eq(vx.clone(), E::konst(v))));
                }
            } else if vals.contains(&0) && vals.len() >= 2 {
                guards.push((format!("{x}_eq_0"), C::eq(vx.clone(), E::konst(0))));
                guards.push((format!("{x}_ge_1"), C::le(E::konst(1), vx)));
            }
        }
    }
    let inlined_flags = inline_flag_map(m);
    for (fname, fcond) in &inlined_flags {
        if is_plain_c(fcond) && !mentions_any_c(fcond, &m.inputs) {
            guards.push((format!("flag_{fname}"), fcond.clone()));
            guards.push((format!("not_flag_{fname}"), C::not(fcond.clone())));
        }
    }
    for (gname, gcond) in guards.into_iter().take(12) {
        // Filter samples where `gcond` holds
        let matching: Vec<&(Env, State)> = samples
            .iter()
            .filter(|(ps, st)| matches!(eval_c(&gcond, ps, st, m), Ok(true)))
            .collect();
        if matching.is_empty() || matching.len() == samples.len() {
            continue;
        }
        for x in &state_vars {
            let vx = E::var(x.clone());
            let mut lo = u64::MAX;
            let mut hi = 0u64;
            for (_, st) in &matching {
                if let Some(&v) = st.scalars.get(x) {
                    lo = lo.min(v);
                    hi = hi.max(v);
                }
            }
            if lo <= hi {
                if lo == hi {
                    push_unique(
                        &mut raw,
                        &mut seen_conds,
                        &mut used_names,
                        &format!("inf_{gname}_imp_{x}_eq_{lo}"),
                        Law::new("", C::implies(gcond.clone(), C::eq(vx.clone(), E::konst(lo)))),
                    );
                } else {
                    push_unique(
                        &mut raw,
                        &mut seen_conds,
                        &mut used_names,
                        &format!("inf_{gname}_imp_{x}_le_{hi}"),
                        Law::new("", C::implies(gcond.clone(), C::le(vx.clone(), E::konst(hi)))),
                    );
                }
            }
            for p in &params {
                if matching
                    .iter()
                    .all(|(ps, st)| st.scalars.get(x).copied().unwrap_or(0) <= ps.get(p).copied().unwrap_or(0))
                {
                    push_unique(
                        &mut raw,
                        &mut seen_conds,
                        &mut used_names,
                        &format!("inf_{gname}_imp_{x}_le_{p}"),
                        Law::new("", C::implies(gcond.clone(), C::le(vx.clone(), E::var(p.clone())))),
                    );
                }
            }
            for y in &state_vars {
                if y == x {
                    continue;
                }
                if matching.iter().all(|(_, st)| {
                    st.scalars.get(x).copied().unwrap_or(0) <= st.scalars.get(y).copied().unwrap_or(0)
                }) {
                    push_unique(
                        &mut raw,
                        &mut seen_conds,
                        &mut used_names,
                        &format!("inf_{gname}_imp_{x}_le_{y}"),
                        Law::new("", C::implies(gcond.clone(), C::le(vx.clone(), E::var(y.clone())))),
                    );
                }
            }
        }
    }

    // Order candidates by static Proof-Reflex priority (untrusted, deterministic) before applying
    // `max_candidates` truncation and Houdini fixpoint.
    let reflex_table = active_proof_reflex_table();
    if reflex_table.enabled && reflex_table.candidate_scale > 0.0 && reflex_table.candidate_cap > 0.0
    {
        let mut scored: Vec<(i64, InferredLaw)> = raw
            .into_iter()
            .map(|c| (score_law_candidate(&c.law, Some(m), &reflex_table), c))
            .collect();
        // Stable sort descending by reflex score so higher-survival templates enter Houdini first.
        scored.sort_by(|a, b| b.0.cmp(&a.0));
        raw = scored.into_iter().map(|(_, c)| c).collect();
    }

    // Fast concrete filtering against all sampled reachable states + kernel scope check
    let mut kept = Vec::new();
    for cand in raw {
        if kept.len() >= opts.max_candidates {
            break;
        }
        let holds_all = samples
            .iter()
            .all(|(ps, st)| matches!(eval_law(&cand.law, ps, st, m), Ok(true)));
        if !holds_all {
            continue;
        }
        if obligations(m, std::slice::from_ref(&cand.law), &IndexMap::new(), None).is_err() {
            continue;
        }
        kept.push(cand);
    }
    kept
}

/// Runs Houdini fixpoint over `candidates` (optionally together with `target`) to find the
/// maximal kernel-checked inductive subset.
fn houdini_fixpoint(
    m: &Machine,
    target: &[Law],
    candidates: Vec<Law>,
    prove_opts: &mut ProveOptions,
) -> (Vec<Law>, bool, Verdict) {
    let target_names: HashSet<String> = target.iter().map(|l| l.name.clone()).collect();
    let mut alive: Vec<Law> = target.to_vec();
    alive.extend(candidates);

    loop {
        if alive.is_empty() {
            let v = prove_laws(m, &[], prove_opts);
            return (Vec::new(), target.is_empty() && v.proven && v.checked, v);
        }
        let v = prove_laws(m, &alive, prove_opts);
        if v.proven && v.checked {
            // Double-check explicitly against the trusted kernel when a safe-int proof is present
            let kernel_ok = match &v.proof {
                Some(proof) => check_laws(m, &alive, proof),
                None => v.checked,
            };
            if kernel_ok {
                let all_targets_survived = target
                    .iter()
                    .all(|t| alive.iter().any(|a| a.name == t.name));
                let helpers: Vec<Law> = alive
                    .into_iter()
                    .filter(|l| !target_names.contains(&l.name))
                    .collect();
                return (helpers, all_targets_survived, v);
            }
        }

        // Identify the failing law from `v.goal` (`"<name> @start"` or `"<name> @step"`).
        let failing_name = v.goal.as_deref().and_then(|g| {
            g.strip_suffix(" @start")
                .or_else(|| g.strip_suffix(" @step"))
        });

        // Sound batch Houdini drop: if the solver returned a concrete step CTI witness `w` on a
        // scalar machine, check whether stepping `(params, st)` with `req` satisfies every alive
        // law before the step; any candidate broken after the step cannot belong to any inductive
        // subset of `alive` and can be dropped in the same round!
        let mut batch_dropped: HashSet<String> = HashSet::new();
        if m.maps.as_ref().is_none_or(|ms| ms.is_empty())
            && v.goal.as_deref().is_some_and(|g| g.ends_with(" @step"))
        {
            if let Some(ref w) = v.witness {
                let mut params = Env::new();
                for p in &m.params {
                    params.insert(p.clone(), w.get(p).copied().unwrap_or(0).max(0) as u64);
                }
                let mut st = State::default();
                for s in m.state.keys() {
                    st.scalars
                        .insert(s.clone(), w.get(s).copied().unwrap_or(0).max(0) as u64);
                }
                let mut req = Request::default();
                for inp in &m.inputs {
                    req.scalars
                        .insert(inp.clone(), w.get(inp).copied().unwrap_or(0).max(0) as u64);
                }
                let pre_ok = m
                    .pre
                    .as_ref()
                    .is_none_or(|pc| matches!(eval_c(pc, &params, &st, m), Ok(true)));
                let all_hold_before = pre_ok
                    && matches!(allowed(m, &params, &st, &req), Ok(true))
                    && alive
                        .iter()
                        .all(|l| matches!(eval_law(l, &params, &st, m), Ok(true)));
                if all_hold_before {
                    if let Ok((st_next, _)) = step_state(m, &params, &st, &req) {
                        for l in &alive {
                            if matches!(eval_law(l, &params, &st_next, m), Ok(false)) {
                                batch_dropped.insert(l.name.clone());
                            }
                        }
                    }
                }
            }
        }

        let mut removed = false;
        if let Some(fname) = failing_name {
            batch_dropped.insert(fname.to_string());
        }
        if !batch_dropped.is_empty() {
            let before = alive.len();
            alive.retain(|l| !batch_dropped.contains(&l.name));
            removed = alive.len() < before;
        }
        if !removed {
            if let Some(pos) = alive.iter().rposition(|l| !target_names.contains(&l.name)) {
                alive.remove(pos);
            } else {
                // Only targets left and they failed
                return (Vec::new(), false, v);
            }
        }
    }
}

/// Discovers helper invariants for `(m, target)` via template generation, concrete filtering,
/// and Houdini fixpoint, returning a kernel-checked `Inferred` result.
pub fn infer_laws(m: &Machine, target: &[Law], opts: &InferOptions) -> Inferred {
    let mut prove_opts = opts.prove_opts.clone();
    // Fit templates on shorter runs, then filter against longer runs so unbounded sample-max
    // artifacts (like `x <= 24` on an unbounded counter) are eliminated before Houdini!
    let fit_samples = sample_machine_states(
        m,
        target,
        opts.max_runs.min(30),
        (opts.max_steps_per_run / 2).max(6),
        opts.seed,
    );
    let check_samples = sample_machine_states(
        m,
        target,
        opts.max_runs,
        opts.max_steps_per_run.saturating_mul(2).max(20),
        opts.seed.wrapping_add(101),
    );

    // Quick falsification check on concrete samples if target laws were supplied
    if !target.is_empty() {
        for (ps, st) in fit_samples.iter().chain(check_samples.iter()) {
            for t in target {
                if matches!(eval_law(t, ps, st, m), Ok(false)) {
                    let v = prove_laws(m, target, &mut prove_opts);
                    return Inferred {
                        laws: Vec::new(),
                        proven: false,
                        checked: false,
                        verdict: v,
                    };
                }
            }
        }
    }

    let cands: Vec<Law> = generate_candidates(m, target, &fit_samples, opts)
        .into_iter()
        .map(|il| il.law)
        .filter(|law| {
            check_samples
                .iter()
                .all(|(ps, st)| matches!(eval_law(law, ps, st, m), Ok(true)))
        })
        .collect();

    let (mut helpers, targets_ok, mut verdict) = houdini_fixpoint(m, target, cands, &mut prove_opts);

    if target.is_empty() {
        let verified = verdict.proven
            && verdict.checked
            && verdict
                .proof
                .as_ref()
                .is_none_or(|p| check_laws(m, &helpers, p));
        return Inferred {
            laws: helpers,
            proven: verified,
            checked: verified,
            verdict,
        };
    }

    if !targets_ok {
        let mut combined = target.to_vec();
        combined.extend(helpers.iter().cloned());
        let fail_v = prove_laws(m, &combined, &mut prove_opts);
        return Inferred {
            laws: helpers,
            proven: false,
            checked: false,
            verdict: fail_v,
        };
    }

    // Greedily minimize helper invariants when `opts.minimize` is enabled
    if opts.minimize && !helpers.is_empty() {
        let mut i = helpers.len();
        while i > 0 {
            i -= 1;
            let removed = helpers.remove(i);
            let mut trial = target.to_vec();
            trial.extend(helpers.iter().cloned());
            let tv = prove_laws(m, &trial, &mut prove_opts);
            let ok = tv.proven
                && tv.checked
                && tv
                    .proof
                    .as_ref()
                    .is_none_or(|p| check_laws(m, &trial, p));
            if ok {
                verdict = tv;
            } else {
                helpers.insert(i, removed);
            }
        }
    }

    // Final mandatory kernel verification on `target + helpers`
    let mut final_set = target.to_vec();
    final_set.extend(helpers.iter().cloned());
    let verified = verdict.proven
        && verdict.checked
        && verdict
            .proof
            .as_ref()
            .is_none_or(|p| check_laws(m, &final_set, p));

    Inferred {
        laws: helpers,
        proven: verified,
        checked: verified,
        verdict,
    }
}

/// Proves `target` on `m`: tries direct `prove_laws` first, and on failure infers helper
/// invariants and proves `target + helpers` together verified in `gdp_wired_kernel::check_laws`.
pub fn prove_with_inference(m: &Machine, target: &[Law], opts: &InferOptions) -> Verdict {
    let mut prove_opts = opts.prove_opts.clone();
    let direct = prove_laws(m, target, &mut prove_opts);
    if direct.proven && direct.checked {
        let ok = direct
            .proof
            .as_ref()
            .is_none_or(|p| check_laws(m, target, p));
        if ok {
            return direct;
        }
    }

    let inferred = infer_laws(m, target, opts);
    if inferred.proven && inferred.checked {
        let mut combined = target.to_vec();
        combined.extend(inferred.laws.iter().cloned());
        let ok = inferred
            .verdict
            .proof
            .as_ref()
            .is_none_or(|p| check_laws(m, &combined, p));
        if ok {
            return inferred.verdict;
        }
    }
    inferred.verdict
}
