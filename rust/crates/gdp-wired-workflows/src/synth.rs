//! Guard synthesis & rule repair (`gdp-wired/synth`).
//!
//! Derives the weakest sufficient linear guard over an allowed set of readable variables/maps
//! for a named flag of a [`Machine`] so every stated invariant (and optional 1-step law) holds,
//! then verifies the repaired machine through the trusted `gdp-wired-kernel` (`prove_laws` /
//! `prove_step_laws`).
//!
//! Nothing in this module is trusted: Fourier–Motzkin projection (`gdp_wired_solver::project_out`)
//! proposes a candidate guard, and `proven: true, checked: true` is returned ONLY after the
//! repaired machine is accepted by `gdp_wired_kernel::check_laws` / `check_step_laws`.

use gdp_wired_ir::{
    C, Constraint, E, Law, Lin, Machine, MapUpdate, SAFE_MAX, StepLaw, StepWhen, WorkBudget,
    search,
};
use gdp_wired_solver::{
    ProveOptions, SolverVerdict, negate, project_out, prove_laws, prove_step_laws, solve,
};
use indexmap::{IndexMap, IndexSet};
use std::collections::BTreeMap;

fn true_c() -> C {
    C::le(E::konst(0), E::konst(0))
}

fn false_c() -> C {
    C::lt(E::konst(0), E::konst(0))
}

fn is_true_c(c: &C) -> bool {
    match c {
        C::And { xs } if xs.is_empty() => true,
        C::Le { a, b } => matches!((a.as_ref(), b.as_ref()), (E::Const { value: av }, E::Const { value: bv }) if av <= bv),
        _ => false,
    }
}

fn is_false_c(c: &C) -> bool {
    match c {
        C::Or { xs } if xs.is_empty() => true,
        C::Lt { a, b } => matches!((a.as_ref(), b.as_ref()), (E::Const { value: av }, E::Const { value: bv }) if av >= bv),
        _ => false,
    }
}

/// Options controlling linear guard synthesis and tightness verification.
#[derive(Clone, Debug)]
pub struct SynthesizeGuardOptions {
    /// Variables or map names the synthesized guard is permitted to read
    /// (e.g. `["s", "b", "m"]` or `["ok", "Acct", "Day", "d"]`).
    /// When empty, defaults to all params, inputs, scalar state fields, and tracked map cells.
    pub reads: Vec<String>,
    /// Whether to verify tightness (weakestness) by relaxing each guard conjunct by 1 and
    /// confirming the relaxed machine fails verification.
    pub check_weakest: bool,
    /// Prover options passed to `prove_laws` / `prove_step_laws`.
    pub prove_opts: ProveOptions,
}

impl Default for SynthesizeGuardOptions {
    fn default() -> Self {
        Self {
            reads: Vec::new(),
            check_weakest: true,
            prove_opts: ProveOptions::default(),
        }
    }
}

/// Result of synthesizing and kernel-checking a guard for a machine flag.
#[derive(Clone, Debug)]
pub struct SynthesizeGuardResult {
    pub proven: bool,
    pub checked: bool,
    pub guard: Option<C>,
    pub guard_source: Option<String>,
    pub repaired: Option<Machine>,
    pub weakest: bool,
    pub tight_witness: Option<BTreeMap<String, i64>>,
    pub why: Option<String>,
}

impl SynthesizeGuardResult {
    fn failed(why: impl Into<String>) -> Self {
        Self {
            proven: false,
            checked: false,
            guard: None,
            guard_source: None,
            repaired: None,
            weakest: false,
            tight_witness: None,
            why: Some(why.into()),
        }
    }
}

/// Replace a single named flag on `m` with `new_cond` while preserving all other machine fields.
pub fn replace_flag(m: &Machine, flag: &str, new_cond: C) -> Machine {
    let mut out = m.clone();
    let flags = out.step.flags.get_or_insert_with(IndexMap::new);
    if let Some(slot) = flags.get_mut(flag) {
        *slot = new_cond;
    } else {
        flags.insert(flag.to_string(), new_cond);
    }
    out
}

/// Render an expression `E` to concise infix syntax.
pub(crate) fn render_e(e: &E) -> String {
    match e {
        E::Const { value } => value.to_string(),
        E::Var { name } => name.clone(),
        E::Add { a, b } => format!("{} + {}", render_e(a), render_e(b)),
        E::Sub { a, b } => format!("{} - {}", render_e(a), render_e(b)),
        E::Mul { k, a } => format!("{k} * {}", render_e(a)),
        E::Min { a, b } => format!("min({}, {})", render_e(a), render_e(b)),
        E::Max { a, b } => format!("max({}, {})", render_e(a), render_e(b)),
        E::Get { map, key } => format!("{map}[{}]", render_e(key)),
        E::If { c, then, els } => {
            format!("if {} {{ {} }} else {{ {} }}", render_c(c), render_e(then), render_e(els))
        }
        E::Prod { a, b } => format!("{} * {}", render_e(a), render_e(b)),
        E::Tup { a, b } => format!("({}, {})", render_e(a), render_e(b)),
        E::Proj { k, a } => format!("{}.{k}", render_e(a)),
    }
}

/// Render a condition `C` to concise infix syntax.
pub(crate) fn render_c(c: &C) -> String {
    if is_true_c(c) {
        return "true".to_string();
    }
    if is_false_c(c) {
        return "false".to_string();
    }
    match c {
        C::Flag { name } => name.clone(),
        C::Not { x } => format!("!({})", render_c(x)),
        C::And { xs } => {
            if xs.is_empty() {
                "true".to_string()
            } else {
                xs.iter().map(render_c).collect::<Vec<_>>().join(" && ")
            }
        }
        C::Or { xs } => {
            if xs.is_empty() {
                "false".to_string()
            } else {
                xs.iter().map(render_c).collect::<Vec<_>>().join(" || ")
            }
        }
        C::Lt { a, b } => format!("{} < {}", render_e(a), render_e(b)),
        C::Le { a, b } => format!("{} <= {}", render_e(a), render_e(b)),
        C::Eq { a, b } => format!("{} == {}", render_e(a), render_e(b)),
        C::All { key, c, .. } => format!("forall {key}. {}", render_c(c)),
    }
}

// --- Variable / flag substitution helpers (preserving unexpanded C::Flag cleanly) -----------------

fn subst_e_vars_flags(e: &E, vars: &IndexMap<String, E>, flags: &IndexMap<String, C>) -> E {
    match e {
        E::Const { .. } => e.clone(),
        E::Var { name } => vars.get(name).cloned().unwrap_or_else(|| e.clone()),
        E::Add { a, b } => E::add(
            subst_e_vars_flags(a, vars, flags),
            subst_e_vars_flags(b, vars, flags),
        ),
        E::Sub { a, b } => E::sub(
            subst_e_vars_flags(a, vars, flags),
            subst_e_vars_flags(b, vars, flags),
        ),
        E::Min { a, b } => E::min(
            subst_e_vars_flags(a, vars, flags),
            subst_e_vars_flags(b, vars, flags),
        ),
        E::Max { a, b } => E::max(
            subst_e_vars_flags(a, vars, flags),
            subst_e_vars_flags(b, vars, flags),
        ),
        E::Prod { a, b } => E::prod(
            subst_e_vars_flags(a, vars, flags),
            subst_e_vars_flags(b, vars, flags),
        ),
        E::Mul { k, a } => E::mul(*k, subst_e_vars_flags(a, vars, flags)),
        E::If { c, then, els } => E::ite(
            subst_c_vars_flags(c, vars, flags),
            subst_e_vars_flags(then, vars, flags),
            subst_e_vars_flags(els, vars, flags),
        ),
        E::Get { map, key } => E::get(map.clone(), subst_e_vars_flags(key, vars, flags)),
        E::Tup { a, b } => E::tup(
            subst_e_vars_flags(a, vars, flags),
            subst_e_vars_flags(b, vars, flags),
        ),
        E::Proj { k, a } => E::proj(*k, subst_e_vars_flags(a, vars, flags)),
    }
}

fn subst_c_vars_flags(c: &C, vars: &IndexMap<String, E>, flags: &IndexMap<String, C>) -> C {
    match c {
        C::Flag { name } => flags.get(name).cloned().unwrap_or_else(|| c.clone()),
        C::Not { x } => C::not(subst_c_vars_flags(x, vars, flags)),
        C::And { xs } => C::and(xs.iter().map(|y| subst_c_vars_flags(y, vars, flags)).collect()),
        C::Or { xs } => C::or(xs.iter().map(|y| subst_c_vars_flags(y, vars, flags)).collect()),
        C::Lt { a, b } => C::lt(
            subst_e_vars_flags(a, vars, flags),
            subst_e_vars_flags(b, vars, flags),
        ),
        C::Le { a, b } => C::le(
            subst_e_vars_flags(a, vars, flags),
            subst_e_vars_flags(b, vars, flags),
        ),
        C::Eq { a, b } => C::eq(
            subst_e_vars_flags(a, vars, flags),
            subst_e_vars_flags(b, vars, flags),
        ),
        C::All {
            key,
            keys,
            c: body,
            witness,
            finite,
        } => {
            let bound = c.bound_keys();
            let mut inner_vars = IndexMap::new();
            for (k, v) in vars {
                if !bound.iter().any(|b| b == k) {
                    inner_vars.insert(k.clone(), v.clone());
                }
            }
            C::All {
                key: key.clone(),
                keys: keys.clone(),
                c: Box::new(subst_c_vars_flags(body, &inner_vars, flags)),
                witness: witness
                    .as_ref()
                    .map(|w| Box::new(subst_e_vars_flags(w, &inner_vars, flags))),
                finite: finite.clone(),
            }
        }
    }
}

// --- Map cell tracking ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct CellInfo {
    id: String,
    map: String,
    key: E,
    label: String,
}

fn expr_sig(e: &E) -> String {
    serde_json::to_string(e).unwrap_or_else(|_| format!("{e:?}"))
}

fn cond_sig(c: &C) -> String {
    serde_json::to_string(c).unwrap_or_else(|_| format!("{c:?}"))
}

fn expr_uses_any(e: &E, bound: &IndexSet<String>) -> bool {
    match e {
        E::Var { name } => bound.contains(name),
        E::Const { .. } => false,
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => expr_uses_any(a, bound) || expr_uses_any(b, bound),
        E::Mul { a, .. } | E::Proj { a, .. } | E::Get { key: a, .. } => expr_uses_any(a, bound),
        E::If { c, then, els } => {
            cond_uses_any(c, bound) || expr_uses_any(then, bound) || expr_uses_any(els, bound)
        }
    }
}

fn cond_uses_any(c: &C, bound: &IndexSet<String>) -> bool {
    match c {
        C::Flag { .. } => false,
        C::Not { x } => cond_uses_any(x, bound),
        C::And { xs } | C::Or { xs } => xs.iter().any(|y| cond_uses_any(y, bound)),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            expr_uses_any(a, bound) || expr_uses_any(b, bound)
        }
        C::All { c: inner, .. } => {
            let mut next = bound.clone();
            for bk in c.bound_keys() {
                next.shift_remove(&bk);
            }
            cond_uses_any(inner, &next)
        }
    }
}

struct MapCells {
    cells: IndexMap<String, CellInfo>,
    by_key: IndexMap<String, CellInfo>,
    keys_by_map: IndexMap<String, Vec<E>>,
}

impl MapCells {
    fn new() -> Self {
        Self {
            cells: IndexMap::new(),
            by_key: IndexMap::new(),
            keys_by_map: IndexMap::new(),
        }
    }

    fn register(&mut self, map: &str, key: &E) {
        let sig = format!("{map}::{}", expr_sig(key));
        if self.by_key.contains_key(&sig) {
            return;
        }
        let id = format!("{map}@{}", self.cells.len());
        let info = CellInfo {
            id: id.clone(),
            map: map.to_string(),
            key: key.clone(),
            label: format!("{map}[{}]", render_e(key)),
        };
        self.cells.insert(id, info.clone());
        self.by_key.insert(sig, info);
        self.keys_by_map
            .entry(map.to_string())
            .or_default()
            .push(key.clone());
    }

    fn scan_e(&mut self, e: &E, bound: &IndexSet<String>) {
        match e {
            E::Const { .. } | E::Var { .. } => {}
            E::Get { map, key } => {
                if !expr_uses_any(key, bound) {
                    self.register(map, key);
                }
                self.scan_e(key, bound);
            }
            E::Add { a, b }
            | E::Sub { a, b }
            | E::Min { a, b }
            | E::Max { a, b }
            | E::Prod { a, b }
            | E::Tup { a, b } => {
                self.scan_e(a, bound);
                self.scan_e(b, bound);
            }
            E::Mul { a, .. } | E::Proj { a, .. } => self.scan_e(a, bound),
            E::If { c, then, els } => {
                self.scan_c(c, bound);
                self.scan_e(then, bound);
                self.scan_e(els, bound);
            }
        }
    }

    fn scan_c(&mut self, c: &C, bound: &IndexSet<String>) {
        match c {
            C::Flag { .. } => {}
            C::Not { x } => self.scan_c(x, bound),
            C::And { xs } | C::Or { xs } => {
                for y in xs {
                    self.scan_c(y, bound);
                }
            }
            C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
                self.scan_e(a, bound);
                self.scan_e(b, bound);
            }
            C::All { c: inner, .. } => {
                let mut next = bound.clone();
                for bk in c.bound_keys() {
                    next.insert(bk);
                }
                self.scan_c(inner, &next);
            }
        }
    }
}

fn collect_map_reads(m: &Machine, laws: &[Law], step_laws: &[StepLaw]) -> MapCells {
    let mut mc = MapCells::new();
    let empty = IndexSet::new();
    if let Some(flags) = &m.step.flags {
        for c in flags.values() {
            mc.scan_c(c, &empty);
        }
    }
    if let Some(st) = &m.step.state {
        for e in st.values() {
            mc.scan_e(e, &empty);
        }
    }
    if let Some(ms) = &m.step.maps {
        for (mp, upd) in ms {
            match upd {
                MapUpdate::Point { key, value } => {
                    mc.register(mp, key);
                    mc.scan_e(key, &empty);
                    mc.scan_e(value, &empty);
                }
                MapUpdate::Each { each, value } => {
                    let mut b = IndexSet::new();
                    b.insert(each.clone());
                    mc.scan_e(value, &b);
                }
            }
        }
    }
    if let Some(assume) = &m.assume {
        mc.scan_c(assume, &empty);
    }
    for law in laws {
        if law.forall.is_none() && law.keys.as_ref().is_none_or(|ks| ks.is_empty()) {
            mc.scan_c(&law.holds, &empty);
        }
    }
    for sl in step_laws {
        if sl.forall.is_none() && sl.keys.as_ref().is_none_or(|ks| ks.is_empty()) {
            if let Some(w) = &sl.when {
                match w {
                    StepWhen::One(c) => mc.scan_c(c, &empty),
                    StepWhen::Many(cs) => {
                        for c in cs {
                            mc.scan_c(c, &empty);
                        }
                    }
                }
            }
            mc.scan_c(&sl.then, &empty);
        }
    }
    mc
}

fn touched_maps_c(c: &C, out: &mut IndexSet<String>) {
    match c {
        C::Flag { .. } => {}
        C::Not { x } => touched_maps_c(x, out),
        C::And { xs } | C::Or { xs } => {
            for y in xs {
                touched_maps_c(y, out);
            }
        }
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            touched_maps_e(a, out);
            touched_maps_e(b, out);
        }
        C::All { c: inner, .. } => touched_maps_c(inner, out),
    }
}

fn touched_maps_e(e: &E, out: &mut IndexSet<String>) {
    match e {
        E::Const { .. } | E::Var { .. } => {}
        E::Get { map, key } => {
            out.insert(map.clone());
            touched_maps_e(key, out);
        }
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            touched_maps_e(a, out);
            touched_maps_e(b, out);
        }
        E::Mul { a, .. } | E::Proj { a, .. } => touched_maps_e(a, out),
        E::If { c, then, els } => {
            touched_maps_c(c, out);
            touched_maps_e(then, out);
            touched_maps_e(els, out);
        }
    }
}

// --- AST -> linear branch lowering ---------------------------------------------------------------

#[derive(Clone, Debug)]
struct Branch {
    cs: Vec<Constraint>,
}

#[derive(Clone, Debug)]
struct EvalResult {
    lin: Lin,
    branch: Branch,
}

struct Lowerer<'a> {
    by_key: &'a IndexMap<String, CellInfo>,
    max_branches: usize,
    base_cs: &'a [Constraint],
    budget: WorkBudget,
    unsupported: Option<String>,
}

impl<'a> Lowerer<'a> {
    fn new(
        by_key: &'a IndexMap<String, CellInfo>,
        max_branches: usize,
        base_cs: &'a [Constraint],
    ) -> Self {
        Self {
            by_key,
            max_branches,
            base_cs,
            budget: WorkBudget::new(10_000_000),
            unsupported: None,
        }
    }

    fn feasible(&mut self, cs: &[Constraint]) -> bool {
        let mut all_cs = Vec::with_capacity(self.base_cs.len() + cs.len());
        all_cs.extend_from_slice(self.base_cs);
        all_cs.extend_from_slice(cs);
        !matches!(
            solve(&all_cs, true, &mut self.budget),
            SolverVerdict::Refuted { .. }
        )
    }

    fn eval_lin(&mut self, e: &E, branch: &Branch) -> Vec<EvalResult> {
        if self.unsupported.is_some() {
            return Vec::new();
        }
        match e {
            E::Const { value } => {
                if *value > SAFE_MAX as u64 {
                    self.unsupported = Some("constant exceeds safe integer range".into());
                    return Vec::new();
                }
                vec![EvalResult {
                    lin: Lin::k(*value as i64),
                    branch: branch.clone(),
                }]
            }
            E::Var { name } => vec![EvalResult {
                lin: Lin::v(name),
                branch: branch.clone(),
            }],
            E::Get { map, key } => {
                let sig = format!("{map}::{}", expr_sig(key));
                let Some(info) = self.by_key.get(&sig) else {
                    self.unsupported = Some(format!("untracked map read {map}[{}]", render_e(key)));
                    return Vec::new();
                };
                vec![EvalResult {
                    lin: Lin::v(&info.id),
                    branch: branch.clone(),
                }]
            }
            E::Mul { k, a } => {
                if *k > SAFE_MAX as u64 {
                    self.unsupported = Some("multiplier exceeds safe integer range".into());
                    return Vec::new();
                }
                let factor = *k as i64;
                let mut out = Vec::new();
                for r in self.eval_lin(a, branch) {
                    let Some(scaled) = r.lin.checked_scale(factor) else {
                        self.unsupported = Some("linear coefficient overflow during mul".into());
                        return Vec::new();
                    };
                    out.push(EvalResult {
                        lin: scaled,
                        branch: r.branch,
                    });
                }
                out
            }
            E::Add { a, b } => {
                let mut out = Vec::new();
                for la in self.eval_lin(a, branch) {
                    for lb in self.eval_lin(b, &la.branch) {
                        out.push(EvalResult {
                            lin: la.lin.add(&lb.lin),
                            branch: lb.branch,
                        });
                        if out.len() > self.max_branches {
                            self.unsupported = Some("branch limit exceeded during add".into());
                            return Vec::new();
                        }
                    }
                }
                out
            }
            E::Sub { a, b } => {
                let mut out = Vec::new();
                for la in self.eval_lin(a, branch) {
                    for lb in self.eval_lin(b, &la.branch) {
                        let mut ge_cs = lb.branch.cs.clone();
                        ge_cs.push(Constraint::new(lb.lin.sub(&la.lin), "sub>=0"));
                        if self.feasible(&ge_cs) {
                            out.push(EvalResult {
                                lin: la.lin.sub(&lb.lin),
                                branch: Branch { cs: ge_cs },
                            });
                        }
                        let mut lt_cs = lb.branch.cs.clone();
                        lt_cs.push(Constraint::new(la.lin.sub(&lb.lin).add(&Lin::k(1)), "sub=0"));
                        if self.feasible(&lt_cs) {
                            out.push(EvalResult {
                                lin: Lin::k(0),
                                branch: Branch { cs: lt_cs },
                            });
                        }
                        if out.len() > self.max_branches {
                            self.unsupported = Some("branch limit exceeded during sub".into());
                            return Vec::new();
                        }
                    }
                }
                out
            }
            E::Min { a, b } => {
                let mut out = Vec::new();
                for la in self.eval_lin(a, branch) {
                    for lb in self.eval_lin(b, &la.branch) {
                        let mut a_le_b = lb.branch.cs.clone();
                        a_le_b.push(Constraint::new(la.lin.sub(&lb.lin), "min:a<=b"));
                        if self.feasible(&a_le_b) {
                            out.push(EvalResult {
                                lin: la.lin.clone(),
                                branch: Branch { cs: a_le_b },
                            });
                        }
                        let mut b_lt_a = lb.branch.cs.clone();
                        b_lt_a.push(Constraint::new(
                            lb.lin.sub(&la.lin).add(&Lin::k(1)),
                            "min:b<a",
                        ));
                        if self.feasible(&b_lt_a) {
                            out.push(EvalResult {
                                lin: lb.lin.clone(),
                                branch: Branch { cs: b_lt_a },
                            });
                        }
                        if out.len() > self.max_branches {
                            self.unsupported = Some("branch limit exceeded during min".into());
                            return Vec::new();
                        }
                    }
                }
                out
            }
            E::Max { a, b } => {
                let mut out = Vec::new();
                for la in self.eval_lin(a, branch) {
                    for lb in self.eval_lin(b, &la.branch) {
                        let mut a_le_b = lb.branch.cs.clone();
                        a_le_b.push(Constraint::new(la.lin.sub(&lb.lin), "max:a<=b"));
                        if self.feasible(&a_le_b) {
                            out.push(EvalResult {
                                lin: lb.lin.clone(),
                                branch: Branch { cs: a_le_b },
                            });
                        }
                        let mut b_lt_a = lb.branch.cs.clone();
                        b_lt_a.push(Constraint::new(
                            lb.lin.sub(&la.lin).add(&Lin::k(1)),
                            "max:b<a",
                        ));
                        if self.feasible(&b_lt_a) {
                            out.push(EvalResult {
                                lin: la.lin.clone(),
                                branch: Branch { cs: b_lt_a },
                            });
                        }
                        if out.len() > self.max_branches {
                            self.unsupported = Some("branch limit exceeded during max".into());
                            return Vec::new();
                        }
                    }
                }
                out
            }
            E::If { c, then, els } => {
                let mut out = Vec::new();
                for bt in self.split_cond(c, true, branch) {
                    for r in self.eval_lin(then, &bt) {
                        out.push(r);
                        if out.len() > self.max_branches {
                            self.unsupported = Some("branch limit exceeded during if".into());
                            return Vec::new();
                        }
                    }
                }
                for bf in self.split_cond(c, false, branch) {
                    for r in self.eval_lin(els, &bf) {
                        out.push(r);
                        if out.len() > self.max_branches {
                            self.unsupported = Some("branch limit exceeded during if".into());
                            return Vec::new();
                        }
                    }
                }
                out
            }
            E::Prod { a, b } => {
                if let E::Const { value } = a.as_ref() {
                    return self.eval_lin(&E::mul(*value, (**b).clone()), branch);
                }
                if let E::Const { value } = b.as_ref() {
                    return self.eval_lin(&E::mul(*value, (**a).clone()), branch);
                }
                self.unsupported = Some("nonlinear product in step expression".into());
                Vec::new()
            }
            E::Tup { .. } | E::Proj { .. } => {
                self.unsupported = Some("tuple operation is outside linear guard synthesis".into());
                Vec::new()
            }
        }
    }

    fn split_cond(&mut self, c: &C, truth: bool, branch: &Branch) -> Vec<Branch> {
        if self.unsupported.is_some() {
            return Vec::new();
        }
        match c {
            C::Not { x } => self.split_cond(x, !truth, branch),
            C::And { xs } => {
                if truth {
                    let mut cur = vec![branch.clone()];
                    for item in xs {
                        let mut next = Vec::new();
                        for b in &cur {
                            for b2 in self.split_cond(item, true, b) {
                                next.push(b2);
                                if next.len() > self.max_branches {
                                    self.unsupported =
                                        Some("branch limit exceeded during and".into());
                                    return Vec::new();
                                }
                            }
                        }
                        cur = next;
                        if cur.is_empty() {
                            break;
                        }
                    }
                    cur
                } else {
                    let mut out = Vec::new();
                    for item in xs {
                        for b2 in self.split_cond(item, false, branch) {
                            out.push(b2);
                            if out.len() > self.max_branches {
                                self.unsupported =
                                    Some("branch limit exceeded during negated and".into());
                                return Vec::new();
                            }
                        }
                    }
                    out
                }
            }
            C::Or { xs } => {
                if !truth {
                    let neg_all = C::and(xs.iter().map(|x| C::not(x.clone())).collect());
                    return self.split_cond(&neg_all, true, branch);
                }
                let mut out = Vec::new();
                for item in xs {
                    for b2 in self.split_cond(item, true, branch) {
                        out.push(b2);
                        if out.len() > self.max_branches {
                            self.unsupported = Some("branch limit exceeded during or".into());
                            return Vec::new();
                        }
                    }
                }
                out
            }
            C::Le { a, b } => {
                let mut out = Vec::new();
                for la in self.eval_lin(a, branch) {
                    for lb in self.eval_lin(b, &la.branch) {
                        let lin = if truth {
                            la.lin.sub(&lb.lin)
                        } else {
                            lb.lin.sub(&la.lin).add(&Lin::k(1))
                        };
                        let mut cs = lb.branch.cs.clone();
                        cs.push(Constraint::new(lin, if truth { "<=" } else { ">" }));
                        if self.feasible(&cs) {
                            out.push(Branch { cs });
                        }
                    }
                }
                out
            }
            C::Lt { a, b } => {
                let mut out = Vec::new();
                for la in self.eval_lin(a, branch) {
                    for lb in self.eval_lin(b, &la.branch) {
                        let lin = if truth {
                            la.lin.sub(&lb.lin).add(&Lin::k(1))
                        } else {
                            lb.lin.sub(&la.lin)
                        };
                        let mut cs = lb.branch.cs.clone();
                        cs.push(Constraint::new(lin, if truth { "<" } else { ">=" }));
                        if self.feasible(&cs) {
                            out.push(Branch { cs });
                        }
                    }
                }
                out
            }
            C::Eq { a, b } => {
                let mut out = Vec::new();
                for la in self.eval_lin(a, branch) {
                    for lb in self.eval_lin(b, &la.branch) {
                        if truth {
                            let mut cs = lb.branch.cs.clone();
                            cs.push(Constraint::new(la.lin.sub(&lb.lin), "=<="));
                            cs.push(Constraint::new(lb.lin.sub(&la.lin), "=>="));
                            if self.feasible(&cs) {
                                out.push(Branch { cs });
                            }
                        } else {
                            let mut lt_cs = lb.branch.cs.clone();
                            lt_cs.push(Constraint::new(
                                la.lin.sub(&lb.lin).add(&Lin::k(1)),
                                "!=<",
                            ));
                            if self.feasible(&lt_cs) {
                                out.push(Branch { cs: lt_cs });
                            }
                            let mut gt_cs = lb.branch.cs.clone();
                            gt_cs.push(Constraint::new(
                                lb.lin.sub(&la.lin).add(&Lin::k(1)),
                                "!=>",
                            ));
                            if self.feasible(&gt_cs) {
                                out.push(Branch { cs: gt_cs });
                            }
                        }
                    }
                }
                out
            }
            C::Flag { name } => {
                self.unsupported = Some(format!("unexpanded flag {name}"));
                Vec::new()
            }
            C::All { key, .. } => {
                self.unsupported = Some(format!(
                    "nested quantifier forall {key} is outside linear guard synthesis"
                ));
                Vec::new()
            }
        }
    }
}

// --- Row minimization and conversion back to AST C -----------------------------------------------

fn minimize_rows(rows: &[Lin], given: &[Constraint], budget: &mut WorkBudget) -> Vec<Lin> {
    let mut seen = IndexSet::new();
    let mut kept = Vec::new();
    for r in rows {
        if r.vars().next().is_none() && r.constant() <= 0 {
            continue;
        }
        let sig = r.canon();
        if seen.insert(sig) {
            kept.push(r.clone());
        }
    }
    let mut i = 0;
    while i < kept.len() {
        let mut check_cs = Vec::with_capacity(given.len() + kept.len());
        check_cs.extend_from_slice(given);
        for (j, o) in kept.iter().enumerate() {
            if j != i {
                check_cs.push(Constraint::new(o.clone(), ""));
            }
        }
        check_cs.push(negate(&Constraint::new(kept[i].clone(), "")));
        if matches!(solve(&check_cs, true, budget), SolverVerdict::Refuted { .. }) {
            kept.remove(i);
        } else {
            i += 1;
        }
    }
    kept
}

fn lin_to_c(lin: &Lin, cell_expr: &IndexMap<String, E>) -> C {
    // lin <= 0  <=>  sum(pos) + c <= sum(neg) (if c >= 0), or sum(pos) <= sum(neg) + (-c) (if c < 0)
    let mut vars: Vec<&str> = lin.vars().collect();
    vars.sort();
    let mut pos: Vec<E> = Vec::new();
    let mut neg: Vec<E> = Vec::new();
    let c0 = lin.constant();
    let term_of = |name: &str, coeff: i64| -> E {
        let base = cell_expr
            .get(name)
            .cloned()
            .unwrap_or_else(|| E::var(name));
        if coeff == 1 {
            base
        } else {
            E::mul(coeff as u64, base)
        }
    };
    for name in vars {
        let coeff = lin.get(name);
        if coeff > 0 {
            pos.push(term_of(name, coeff));
        } else if coeff < 0 {
            neg.push(term_of(name, -coeff));
        }
    }
    let sum_es = |es: &[E], extra: i64| -> E {
        let mut all_terms: Vec<E> = es.to_vec();
        if extra > 0 {
            all_terms.push(E::konst(extra as u64));
        }
        if all_terms.is_empty() {
            return E::konst(0);
        }
        all_terms
            .into_iter()
            .reduce(E::add)
            .unwrap_or_else(|| E::konst(0))
    };

    if c0 == 1 && !pos.is_empty() && !neg.is_empty() {
        return C::lt(sum_es(&pos, 0), sum_es(&neg, 0));
    }
    if c0 > 0 {
        C::le(sum_es(&pos, c0), sum_es(&neg, 0))
    } else if c0 < 0 {
        C::le(sum_es(&pos, 0), sum_es(&neg, -c0))
    } else {
        C::le(sum_es(&pos, 0), sum_es(&neg, 0))
    }
}

fn split_conjuncts(c: &C, out: &mut Vec<C>) {
    match c {
        C::And { xs } => {
            for x in xs {
                split_conjuncts(x, out);
            }
        }
        other => out.push(other.clone()),
    }
}

fn relax_atom(c: &C) -> Option<C> {
    match c {
        C::Lt { a, b } => Some(C::le((**a).clone(), (**b).clone())),
        C::Le { a, b } => Some(C::le((**a).clone(), E::add((**b).clone(), E::konst(1)))),
        C::Eq { .. } => Some(true_c()),
        _ => None,
    }
}

fn prime_condition(
    c: &C,
    prime_vars: &IndexMap<String, E>,
    by_key: &IndexMap<String, CellInfo>,
    primed_cell_map: &IndexMap<String, String>,
) -> C {
    fn rw_e(
        e: &E,
        prime_vars: &IndexMap<String, E>,
        by_key: &IndexMap<String, CellInfo>,
        primed_cell_map: &IndexMap<String, String>,
    ) -> E {
        match e {
            E::Const { .. } => e.clone(),
            E::Var { name } => prime_vars.get(name).cloned().unwrap_or_else(|| e.clone()),
            E::Get { map, key } => {
                let sig = format!("{map}::{}", expr_sig(key));
                if let Some(info) = by_key.get(&sig) {
                    if let Some(pid) = primed_cell_map.get(&info.id) {
                        return E::var(pid);
                    }
                }
                E::get(
                    map.clone(),
                    rw_e(key, prime_vars, by_key, primed_cell_map),
                )
            }
            E::Mul { k, a } => E::mul(*k, rw_e(a, prime_vars, by_key, primed_cell_map)),
            E::Proj { k, a } => E::proj(*k, rw_e(a, prime_vars, by_key, primed_cell_map)),
            E::Add { a, b } => E::add(
                rw_e(a, prime_vars, by_key, primed_cell_map),
                rw_e(b, prime_vars, by_key, primed_cell_map),
            ),
            E::Sub { a, b } => E::sub(
                rw_e(a, prime_vars, by_key, primed_cell_map),
                rw_e(b, prime_vars, by_key, primed_cell_map),
            ),
            E::Min { a, b } => E::min(
                rw_e(a, prime_vars, by_key, primed_cell_map),
                rw_e(b, prime_vars, by_key, primed_cell_map),
            ),
            E::Max { a, b } => E::max(
                rw_e(a, prime_vars, by_key, primed_cell_map),
                rw_e(b, prime_vars, by_key, primed_cell_map),
            ),
            E::Prod { a, b } => E::prod(
                rw_e(a, prime_vars, by_key, primed_cell_map),
                rw_e(b, prime_vars, by_key, primed_cell_map),
            ),
            E::Tup { a, b } => E::tup(
                rw_e(a, prime_vars, by_key, primed_cell_map),
                rw_e(b, prime_vars, by_key, primed_cell_map),
            ),
            E::If { c, then, els } => E::ite(
                rw_c(c, prime_vars, by_key, primed_cell_map),
                rw_e(then, prime_vars, by_key, primed_cell_map),
                rw_e(els, prime_vars, by_key, primed_cell_map),
            ),
        }
    }
    fn rw_c(
        cc: &C,
        prime_vars: &IndexMap<String, E>,
        by_key: &IndexMap<String, CellInfo>,
        primed_cell_map: &IndexMap<String, String>,
    ) -> C {
        match cc {
            C::Flag { .. } => cc.clone(),
            C::Not { x } => C::not(rw_c(x, prime_vars, by_key, primed_cell_map)),
            C::And { xs } => C::and(
                xs.iter()
                    .map(|y| rw_c(y, prime_vars, by_key, primed_cell_map))
                    .collect(),
            ),
            C::Or { xs } => C::or(
                xs.iter()
                    .map(|y| rw_c(y, prime_vars, by_key, primed_cell_map))
                    .collect(),
            ),
            C::Lt { a, b } => C::lt(
                rw_e(a, prime_vars, by_key, primed_cell_map),
                rw_e(b, prime_vars, by_key, primed_cell_map),
            ),
            C::Le { a, b } => C::le(
                rw_e(a, prime_vars, by_key, primed_cell_map),
                rw_e(b, prime_vars, by_key, primed_cell_map),
            ),
            C::Eq { a, b } => C::eq(
                rw_e(a, prime_vars, by_key, primed_cell_map),
                rw_e(b, prime_vars, by_key, primed_cell_map),
            ),
            C::All {
                key,
                keys,
                c: inner,
                witness,
                finite,
            } => C::All {
                key: key.clone(),
                keys: keys.clone(),
                c: Box::new(rw_c(inner, prime_vars, by_key, primed_cell_map)),
                witness: witness.clone(),
                finite: finite.clone(),
            },
        }
    }
    rw_c(c, prime_vars, by_key, primed_cell_map)
}

fn verify_machine(
    m: &Machine,
    laws: &[Law],
    step_laws: &[StepLaw],
    opts: &mut ProveOptions,
) -> gdp_wired_ir::Verdict {
    if step_laws.is_empty() {
        prove_laws(m, laws, opts)
    } else {
        prove_step_laws(m, laws, step_laws, opts)
    }
}

fn witness_from_search(m: &Machine, laws: &[Law]) -> Option<BTreeMap<String, i64>> {
    for law in laws {
        if let Some(cex) = search(m, law, 6, 300) {
            let mut w = BTreeMap::new();
            for (k, v) in &cex.params {
                w.insert(k.clone(), *v as i64);
            }
            for (k, v) in &cex.final_state.scalars {
                w.insert(k.clone(), *v as i64);
            }
            if let Some(last_req) = cex.trace.last() {
                for (k, v) in &last_req.scalars {
                    w.insert(k.clone(), *v as i64);
                }
            }
            return Some(w);
        }
    }
    None
}

/// Synthesize the weakest sufficient linear guard for `flag` on `m` so every invariant in `laws`
/// holds, and verify the repaired machine through the trusted kernel (`prove_laws`).
pub fn synthesize_guard(
    m: &Machine,
    flag: &str,
    laws: &[Law],
    opts: &SynthesizeGuardOptions,
) -> SynthesizeGuardResult {
    synthesize_guard_with_steps(m, flag, laws, &[], opts)
}

/// Synthesize the weakest sufficient linear guard for `flag` on `m` so every invariant in `laws`
/// and every 1-step law in `step_laws` holds, verified through the trusted kernel.
pub fn synthesize_guard_with_steps(
    m: &Machine,
    flag: &str,
    laws: &[Law],
    step_laws: &[StepLaw],
    opts: &SynthesizeGuardOptions,
) -> SynthesizeGuardResult {
    let has_flag = m
        .step
        .flags
        .as_ref()
        .is_some_and(|fs| fs.contains_key(flag));
    if !has_flag {
        return SynthesizeGuardResult::failed(format!("{}: no flag \"{flag}\"", m.name));
    }
    if laws.is_empty() && step_laws.is_empty() {
        return SynthesizeGuardResult::failed(format!(
            "{}: synthesize_guard needs at least one law or step_law",
            m.name
        ));
    }
    if m.history.is_some() || m.bigint == Some(true) {
        return SynthesizeGuardResult::failed(format!(
            "{}: history and bigint rules are outside linear guard synthesis",
            m.name
        ));
    }

    let max_rows = 512usize;
    let max_branches = 256usize;

    // Collect tracked map reads across the machine, laws, and step laws.
    let map_cells = collect_map_reads(m, laws, step_laws);
    let mut cell_expr: IndexMap<String, E> = IndexMap::new();
    for info in map_cells.cells.values() {
        cell_expr.insert(info.id.clone(), E::get(info.map.clone(), info.key.clone()));
    }

    // Resolve allowed `reads` to linear variable names (scalars, params, inputs, or cell IDs).
    let mut all_readable: IndexSet<String> = IndexSet::new();
    for p in &m.params {
        all_readable.insert(p.clone());
    }
    for i in &m.inputs {
        all_readable.insert(i.clone());
    }
    for s in m.state.keys() {
        all_readable.insert(s.clone());
    }
    for cid in map_cells.cells.keys() {
        all_readable.insert(cid.clone());
    }

    let mut keep_vars: IndexSet<String> = IndexSet::new();
    if opts.reads.is_empty() {
        keep_vars.extend(all_readable.iter().cloned());
    } else {
        for item in &opts.reads {
            if all_readable.contains(item) {
                keep_vars.insert(item.clone());
                continue;
            }
            let mut matched = false;
            for info in map_cells.cells.values() {
                if info.map == *item || info.label == *item {
                    keep_vars.insert(info.id.clone());
                    matched = true;
                }
            }
            if !matched {
                return SynthesizeGuardResult::failed(format!(
                    "unknown read \"{item}\" in {}",
                    m.name
                ));
            }
        }
    }

    // Fast path: if admitting unconditionally (`true`) already proves all laws, weakest guard is `true`.
    let always_on = replace_flag(m, flag, true_c());
    let mut prove_opts = opts.prove_opts.clone();
    let trivial = verify_machine(&always_on, laws, step_laws, &mut prove_opts);
    if trivial.proven && trivial.checked {
        return SynthesizeGuardResult {
            proven: true,
            checked: true,
            guard: Some(true_c()),
            guard_source: Some("true".into()),
            repaired: Some(always_on),
            weakest: true,
            tight_witness: None,
            why: None,
        };
    }

    // Expand flags assuming `flag = true`.
    let empty_vars = IndexMap::new();
    let mut expanded_flags: IndexMap<String, C> = IndexMap::new();
    if let Some(fs) = &m.step.flags {
        for (name, cond) in fs {
            if name == flag {
                expanded_flags.insert(name.clone(), true_c());
            } else {
                let c = subst_c_vars_flags(cond, &empty_vars, &expanded_flags);
                expanded_flags.insert(name.clone(), c);
            }
        }
    }

    let mut state_updates: IndexMap<String, E> = IndexMap::new();
    if let Some(st) = &m.step.state {
        for (k, e) in st {
            state_updates.insert(
                k.clone(),
                subst_e_vars_flags(e, &empty_vars, &expanded_flags),
            );
        }
    }
    let mut map_updates: IndexMap<String, MapUpdate> = IndexMap::new();
    if let Some(ms) = &m.step.maps {
        for (k, upd) in ms {
            let new_upd = match upd {
                MapUpdate::Point { key, value } => MapUpdate::Point {
                    key: subst_e_vars_flags(key, &empty_vars, &expanded_flags),
                    value: subst_e_vars_flags(value, &empty_vars, &expanded_flags),
                },
                MapUpdate::Each { each, value } => MapUpdate::Each {
                    each: each.clone(),
                    value: subst_e_vars_flags(value, &empty_vars, &expanded_flags),
                },
            };
            map_updates.insert(k.clone(), new_upd);
        }
    }
    let expanded_assume = m
        .assume
        .as_ref()
        .map(|a| subst_c_vars_flags(a, &empty_vars, &expanded_flags));

    // Instantiate laws before and after the step on all tracked map keys.
    let mut prime_vars: IndexMap<String, E> = IndexMap::new();
    for s in m.state.keys() {
        prime_vars.insert(s.clone(), E::var(format!("{s}'")));
    }
    let mut primed_cell_map: IndexMap<String, String> = IndexMap::new();
    for info in map_cells.cells.values() {
        primed_cell_map.insert(info.id.clone(), format!("{}'", info.id));
    }

    struct InstLaw {
        before: C,
        after: C,
    }
    let mut inst_laws: Vec<InstLaw> = Vec::new();
    let empty_flags = IndexMap::new();

    for law in laws {
        if law.forall.is_none() && law.keys.as_ref().is_none_or(|ks| ks.is_empty()) {
            let after = prime_condition(
                &law.holds,
                &prime_vars,
                &map_cells.by_key,
                &primed_cell_map,
            );
            inst_laws.push(InstLaw {
                before: law.holds.clone(),
                after,
            });
            continue;
        }
        if law.keys.as_ref().is_some_and(|ks| !ks.is_empty()) {
            continue;
        }
        let Some(binder) = law.forall.as_ref() else {
            continue;
        };
        let mut touched = IndexSet::new();
        touched_maps_c(&law.holds, &mut touched);
        let mut keys: Vec<E> = Vec::new();
        let mut seen_k = IndexSet::new();
        for mp in &touched {
            if let Some(ks) = map_cells.keys_by_map.get(mp) {
                for k0 in ks {
                    if seen_k.insert(expr_sig(k0)) {
                        keys.push(k0.clone());
                    }
                }
            }
        }
        for k0 in keys {
            let mut sub_v = IndexMap::new();
            sub_v.insert(binder.clone(), k0);
            let before = subst_c_vars_flags(&law.holds, &sub_v, &empty_flags);
            let after =
                prime_condition(&before, &prime_vars, &map_cells.by_key, &primed_cell_map);
            inst_laws.push(InstLaw { before, after });
        }
    }

    // Base non-negativity constraints for every linear variable (pre and post).
    let mut all_linear_vars: IndexSet<String> = IndexSet::new();
    for p in &m.params {
        all_linear_vars.insert(p.clone());
    }
    for i in &m.inputs {
        all_linear_vars.insert(i.clone());
    }
    for s in m.state.keys() {
        all_linear_vars.insert(s.clone());
        all_linear_vars.insert(format!("{s}'"));
    }
    for cid in map_cells.cells.keys() {
        all_linear_vars.insert(cid.clone());
        all_linear_vars.insert(format!("{cid}'"));
    }
    let domain_cs: Vec<Constraint> = all_linear_vars
        .iter()
        .map(|nm| Constraint::new(Lin::v(nm).scale(-1), format!("{nm} >= 0")))
        .collect();

    let mut lower = Lowerer::new(&map_cells.by_key, max_branches, &domain_cs);

    // Pre-state feasible branches: pre ∧ assume ∧ before_laws.
    let mut pre_parts: Vec<C> = Vec::new();
    if let Some(pre) = &m.pre {
        pre_parts.push(pre.clone());
    }
    if let Some(a) = &expanded_assume {
        pre_parts.push(a.clone());
    }
    for il in &inst_laws {
        pre_parts.push(il.before.clone());
    }
    let pre_conj = C::and(pre_parts);
    let pre_branches = lower.split_cond(&pre_conj, true, &Branch { cs: Vec::new() });
    if let Some(msg) = lower.unsupported {
        return SynthesizeGuardResult::failed(msg);
    }

    // Extend each pre-branch with step equations for every scalar and tracked map cell.
    let mut step_branches = pre_branches.clone();
    let add_eq = |lhs_var: &str, rhs_e: &E, lower: &mut Lowerer<'_>, branches: &mut Vec<Branch>| -> bool {
        let mut next = Vec::new();
        for br in branches.iter() {
            for res in lower.eval_lin(rhs_e, br) {
                let mut eq_cs = res.branch.cs;
                eq_cs.push(Constraint::new(
                    Lin::v(lhs_var).sub(&res.lin),
                    format!("{lhs_var}<=rhs"),
                ));
                eq_cs.push(Constraint::new(
                    res.lin.sub(&Lin::v(lhs_var)),
                    format!("{lhs_var}>=rhs"),
                ));
                if lower.feasible(&eq_cs) {
                    next.push(Branch { cs: eq_cs });
                }
                if next.len() > max_branches {
                    return false;
                }
            }
        }
        *branches = next;
        true
    };

    for s in m.state.keys() {
        let rhs = state_updates
            .get(s)
            .cloned()
            .unwrap_or_else(|| E::var(s));
        let ok = add_eq(&format!("{s}'"), &rhs, &mut lower, &mut step_branches);
        if !ok || lower.unsupported.is_some() {
            return SynthesizeGuardResult::failed(
                lower
                    .unsupported
                    .unwrap_or_else(|| "step branch limit exceeded".into()),
            );
        }
    }

    for info in map_cells.cells.values() {
        let pid = format!("{}'", info.id);
        match map_updates.get(&info.map) {
            None => {
                let rhs = E::get(info.map.clone(), info.key.clone());
                if !add_eq(&pid, &rhs, &mut lower, &mut step_branches)
                    || lower.unsupported.is_some()
                {
                    return SynthesizeGuardResult::failed(
                        lower
                            .unsupported
                            .unwrap_or_else(|| "map branch limit exceeded".into()),
                    );
                }
            }
            Some(MapUpdate::Each { each, value }) => {
                let mut sub_v = IndexMap::new();
                sub_v.insert(each.clone(), info.key.clone());
                let body = subst_e_vars_flags(value, &sub_v, &empty_flags);
                if !add_eq(&pid, &body, &mut lower, &mut step_branches)
                    || lower.unsupported.is_some()
                {
                    return SynthesizeGuardResult::failed(
                        lower
                            .unsupported
                            .unwrap_or_else(|| "map branch limit exceeded".into()),
                    );
                }
            }
            Some(MapUpdate::Point { key, value }) => {
                if expr_sig(key) == expr_sig(&info.key) {
                    if !add_eq(&pid, value, &mut lower, &mut step_branches)
                        || lower.unsupported.is_some()
                    {
                        return SynthesizeGuardResult::failed(
                            lower
                                .unsupported
                                .unwrap_or_else(|| "map branch limit exceeded".into()),
                        );
                    }
                } else {
                    let mut next = Vec::new();
                    let eq_cond = C::eq(key.clone(), info.key.clone());
                    for br in &step_branches {
                        for eq_br in lower.split_cond(&eq_cond, true, br) {
                            for res in lower.eval_lin(value, &eq_br) {
                                let mut cs = res.branch.cs;
                                cs.push(Constraint::new(
                                    Lin::v(&pid).sub(&res.lin),
                                    "mapEq1",
                                ));
                                cs.push(Constraint::new(
                                    res.lin.sub(&Lin::v(&pid)),
                                    "mapEq2",
                                ));
                                if lower.feasible(&cs) {
                                    next.push(Branch { cs });
                                }
                            }
                        }
                        for ne_br in lower.split_cond(&eq_cond, false, br) {
                            let mut cs = ne_br.cs;
                            cs.push(Constraint::new(
                                Lin::v(&pid).sub(&Lin::v(&info.id)),
                                "mapKeep1",
                            ));
                            cs.push(Constraint::new(
                                Lin::v(&info.id).sub(&Lin::v(&pid)),
                                "mapKeep2",
                            ));
                            if lower.feasible(&cs) {
                                next.push(Branch { cs });
                            }
                        }
                        if next.len() > max_branches {
                            return SynthesizeGuardResult::failed("map branch limit exceeded");
                        }
                    }
                    step_branches = next;
                    if let Some(msg) = lower.unsupported {
                        return SynthesizeGuardResult::failed(msg);
                    }
                }
            }
        }
    }

    // Context constraints living purely on `keep_vars` (for simplifying projected regions).
    let mut given_on_reads: Vec<Constraint> = domain_cs
        .iter()
        .filter(|c| c.lin.vars().all(|nm| keep_vars.contains(nm)))
        .cloned()
        .collect();
    if pre_branches.len() == 1 {
        for c in &pre_branches[0].cs {
            if c.lin.vars().all(|nm| keep_vars.contains(nm)) {
                given_on_reads.push(c.clone());
            }
        }
    }

    // Collect post-condition failure goals (invariants + 1-step laws).
    struct PostGoal {
        when: Option<C>,
        must_hold: C,
    }
    let mut post_goals: Vec<PostGoal> = inst_laws
        .iter()
        .map(|il| PostGoal {
            when: None,
            must_hold: il.after.clone(),
        })
        .collect();
    for sl in step_laws {
        if sl.steps.unwrap_or(1) > 1 {
            return SynthesizeGuardResult::failed(format!(
                "multi-step law \"{}\" is outside single-step guard synthesis",
                sl.name
            ));
        }
        let raw_when = sl.when.as_ref().map(|w| match w {
            StepWhen::One(c) => c.clone(),
            StepWhen::Many(cs) => C::and(cs.clone()),
        });
        let when_c = raw_when.map(|w| subst_c_vars_flags(&w, &empty_vars, &expanded_flags));
        let then_c = subst_c_vars_flags(&sl.then, &empty_vars, &expanded_flags);
        post_goals.push(PostGoal {
            when: when_c,
            must_hold: then_c,
        });
    }

    // Project every feasible unsafe (step_branch ∧ when ∧ ¬must_hold) onto `keep_vars`
    // via `gdp_wired_solver::project_out`.
    let mut unsafe_regions: Vec<Vec<Lin>> = Vec::new();
    let mut seen_regions: IndexSet<String> = IndexSet::new();
    let mut solver_budget = WorkBudget::new(10_000_000);

    for br in &step_branches {
        for goal in &post_goals {
            let guarded_brs = match &goal.when {
                Some(w) => lower.split_cond(w, true, br),
                None => vec![br.clone()],
            };
            for g_br in &guarded_brs {
                let bad_brs = lower.split_cond(&goal.must_hold, false, g_br);
                for bad in &bad_brs {
                    let mut full = Vec::with_capacity(domain_cs.len() + bad.cs.len());
                    full.extend_from_slice(&domain_cs);
                    full.extend_from_slice(&bad.cs);
                    if matches!(
                        solve(&full, true, &mut solver_budget),
                        SolverVerdict::Refuted { .. }
                    ) {
                        continue;
                    }
                    let mut to_elim: IndexSet<String> = IndexSet::new();
                    for c in &full {
                        for v in c.lin.vars() {
                            if c.lin.get(v) != 0 && !keep_vars.contains(v) {
                                to_elim.insert(v.to_string());
                            }
                        }
                    }
                    let elim_refs: Vec<&str> = to_elim.iter().map(|s| s.as_str()).collect();
                    let Some(projected_cs) = project_out(&full, &elim_refs, true, max_rows) else {
                        return SynthesizeGuardResult::failed(format!(
                            "Fourier-Motzkin projection exceeded {max_rows} rows"
                        ));
                    };
                    // Skip empty (contradictory) projected unsafe regions.
                    if projected_cs
                        .iter()
                        .any(|c| c.lin.vars().next().is_none() && c.lin.constant() > 0)
                        || matches!(
                            solve(&projected_cs, true, &mut solver_budget),
                            SolverVerdict::Refuted { .. }
                        )
                    {
                        continue;
                    }
                    let projected_lins: Vec<Lin> =
                        projected_cs.into_iter().map(|c| c.lin).collect();
                    let minimal =
                        minimize_rows(&projected_lins, &given_on_reads, &mut solver_budget);
                    let mut sig_parts: Vec<String> = minimal.iter().map(|l| l.canon()).collect();
                    sig_parts.sort();
                    let sig = sig_parts.join(" && ");
                    if seen_regions.insert(sig) {
                        unsafe_regions.push(minimal);
                    }
                }
            }
        }
    }
    if let Some(msg) = lower.unsupported {
        return SynthesizeGuardResult::failed(msg);
    }

    // Complement the unsafe regions: safe <=> ∀ region R, ∃ row ∈ R with ¬row.
    let guard_c = if unsafe_regions.is_empty() {
        true_c()
    } else if unsafe_regions.iter().any(|r| r.is_empty()) {
        false_c()
    } else {
        let mut single_lins: Vec<Lin> = Vec::new();
        let mut disj_clauses: Vec<C> = Vec::new();
        for reg in &unsafe_regions {
            if reg.len() == 1 {
                single_lins.push(negate(&Constraint::new(reg[0].clone(), "")).lin);
            } else {
                let lits: Vec<C> = reg
                    .iter()
                    .map(|row| {
                        lin_to_c(
                            &negate(&Constraint::new(row.clone(), "")).lin,
                            &cell_expr,
                        )
                    })
                    .collect();
                disj_clauses.push(if lits.len() == 1 {
                    lits[0].clone()
                } else {
                    C::or(lits)
                });
            }
        }
        let min_singles = minimize_rows(&single_lins, &given_on_reads, &mut solver_budget);
        let mut conjuncts: Vec<C> = min_singles
            .iter()
            .map(|lin| lin_to_c(lin, &cell_expr))
            .collect();
        conjuncts.extend(disj_clauses);

        let mut deduped: Vec<C> = Vec::new();
        let mut seen_c: IndexSet<String> = IndexSet::new();
        for cj in conjuncts {
            if seen_c.insert(cond_sig(&cj)) {
                deduped.push(cj);
            }
        }
        if deduped.is_empty() {
            true_c()
        } else if deduped.len() == 1 {
            deduped.into_iter().next().unwrap()
        } else {
            C::and(deduped)
        }
    };

    // Verify the synthesized guard with the trusted kernel (`check_laws` / `check_step_laws`).
    let repaired = replace_flag(m, flag, guard_c.clone());
    let guard_source = render_c(&guard_c);
    let mut verify_opts = opts.prove_opts.clone();
    let verdict = verify_machine(&repaired, laws, step_laws, &mut verify_opts);
    if !verdict.proven || !verdict.checked {
        return SynthesizeGuardResult {
            proven: false,
            checked: false,
            guard: Some(guard_c),
            guard_source: Some(guard_source),
            repaired: Some(repaired),
            weakest: false,
            tight_witness: None,
            why: Some(verdict.why.unwrap_or_else(|| {
                format!(
                    "kernel did not accept synthesized guard ({})",
                    verdict.goal.as_deref().unwrap_or("unknown")
                )
            })),
        };
    }

    // Tightness (weakestness) check: relax each conjunct by 1 and verify the relaxed rule fails.
    let mut weakest = false;
    let mut tight_witness: Option<BTreeMap<String, i64>> = None;
    if opts.check_weakest {
        if is_true_c(&guard_c) {
            weakest = true;
        } else if is_false_c(&guard_c) {
            let relaxed_m = replace_flag(m, flag, true_c());
            let mut ropts = opts.prove_opts.clone();
            let rv = verify_machine(&relaxed_m, laws, step_laws, &mut ropts);
            weakest = !(rv.proven && rv.checked);
            if weakest {
                tight_witness = rv.witness.or_else(|| witness_from_search(&relaxed_m, laws));
            }
        } else {
            let mut parts = Vec::new();
            split_conjuncts(&guard_c, &mut parts);
            let mut all_tight = true;
            for i in 0..parts.len() {
                let piece = &parts[i];
                let relaxed_piece = relax_atom(piece);
                let next_parts: Vec<C> = match &relaxed_piece {
                    Some(rp) => parts
                        .iter()
                        .enumerate()
                        .map(|(idx, p)| if idx == i { rp.clone() } else { p.clone() })
                        .collect(),
                    None => parts
                        .iter()
                        .enumerate()
                        .filter(|&(idx, _)| idx != i)
                        .map(|(_, p)| p.clone())
                        .collect(),
                };
                let relaxed_guard = if next_parts.is_empty() {
                    true_c()
                } else if next_parts.len() == 1 {
                    next_parts[0].clone()
                } else {
                    C::and(next_parts)
                };
                let relaxed_m = replace_flag(m, flag, relaxed_guard);
                let mut ropts = opts.prove_opts.clone();
                let rv = verify_machine(&relaxed_m, laws, step_laws, &mut ropts);
                if rv.proven && rv.checked {
                    all_tight = false;
                } else if tight_witness.is_none() {
                    tight_witness =
                        rv.witness.or_else(|| witness_from_search(&relaxed_m, laws));
                }
            }
            weakest = all_tight;
        }
    }

    SynthesizeGuardResult {
        proven: true,
        checked: true,
        guard: Some(guard_c),
        guard_source: Some(guard_source),
        repaired: Some(repaired),
        weakest,
        tight_witness,
        why: None,
    }
}

/// Convenience helper: synthesize a guard and return the kernel-checked repaired `Machine`,
/// or `Err(why)` if synthesis or kernel verification failed.
pub fn repair_rule(
    m: &Machine,
    flag: &str,
    laws: &[Law],
    opts: &SynthesizeGuardOptions,
) -> Result<Machine, String> {
    let res = synthesize_guard(m, flag, laws, opts);
    if res.proven && res.checked {
        if let Some(repaired) = res.repaired {
            return Ok(repaired);
        }
    }
    Err(res.why.unwrap_or_else(|| {
        format!(
            "repair_rule({}.{flag}): could not synthesize a kernel-checked guard",
            m.name
        )
    }))
}
