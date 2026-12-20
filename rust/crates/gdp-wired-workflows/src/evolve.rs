//! Semantic rule diffing & live-state migration safety (`gdp-wired/evolve`).
//!
//! Nothing here is trusted: every equivalence, tightening/loosening classification, and
//! migration obligation compiles to plain [`Machine`], [`Law`], and [`StepLaw`] obligations
//! verified by the trusted `gdp-wired-kernel` (`prove_laws` / `prove_step_laws`), and every
//! reported behavioral difference is backed by a concrete witness.

use gdp_wired_ir::{
    C, E, Env, Law, Machine, MapUpdate, StepDef, StepLaw, StepWhen, eval_c, eval_law, init_state,
    search, step_state,
};
use gdp_wired_solver::{ProveOptions, prove_laws, prove_step_laws};
use indexmap::{IndexMap, IndexSet};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Semantic relationship between two decision flags across rule revisions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum DiffKind {
    /// Both flags always make the exact same decision (`old <=> new`).
    Equivalent,
    /// `new` never allows anything `old` denied (`new => old`), and denies at least one case `old` allowed.
    StrictlyTighter,
    /// `new` never denies anything `old` allowed (`old => new`), and allows at least one case `old` denied.
    StrictlyLooser,
    /// `new` both allows something `old` denied AND denies something `old` allowed.
    Incomparable,
    /// Could neither prove implication nor exhibit a concrete witness in at least one direction.
    Unknown,
}

/// Verdict for one direction of a semantic rule diff (`newly_allowed` or `newly_denied`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeltaCheck {
    /// True if a concrete witness demonstrating this behavioral delta was found.
    pub possible: bool,
    /// True if this delta was proven impossible by the prover.
    pub proven: bool,
    /// True if the impossibility proof passed `gdp_wired_kernel::check_step_laws`.
    pub checked: bool,
    /// Concrete state/param/input witness when `possible == true`.
    pub witness: Option<BTreeMap<String, i64>>,
}

/// Options for [`diff_rules`].
#[derive(Clone, Debug)]
pub struct DiffOptions {
    pub compare_flag_old: String,
    pub compare_flag_new: String,
    pub old_laws: Vec<Law>,
    /// Optional explicit mapping from `new_m`'s state variables to expressions over `old_m`'s
    /// state + combined params (for schema refactors like `remaining -> cap - used`).
    /// When empty, `diff_rules` constructs a synchronized two-run product machine with
    /// Houdini-pruned state-equality invariants.
    pub state_map: IndexMap<String, E>,
    pub prove_opts: ProveOptions,
}

impl DiffOptions {
    pub fn same_flag(flag: impl Into<String>) -> Self {
        let f = flag.into();
        Self {
            compare_flag_old: f.clone(),
            compare_flag_new: f,
            old_laws: Vec::new(),
            state_map: IndexMap::new(),
            prove_opts: ProveOptions::default(),
        }
    }
}

/// Classification and per-direction results of [`diff_rules`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DiffRulesResult {
    pub classification: DiffKind,
    pub newly_allowed: DeltaCheck,
    pub newly_denied: DeltaCheck,
}

/// Options for [`prove_migration`].
#[derive(Clone, Debug)]
pub struct MigrationOptions {
    pub v1_laws: Vec<Law>,
    pub v2_laws: Vec<Law>,
    /// Mapping from every `v2` scalar state field name to an expression over `v1`'s state and
    /// combined params.
    pub migrate: IndexMap<String, E>,
    /// Optional preservation relation linking pre-migration `v1` state and post-migration `v2`
    /// state (v2 fields may be written primed `s'` or unprimed `s` when disjoint from v1).
    pub preserves: Option<C>,
    pub prove_opts: ProveOptions,
}

/// Result of [`prove_migration`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MigrationResult {
    pub proven: bool,
    pub checked: bool,
    pub v1_ok: bool,
    pub transfer_ok: bool,
    pub v2_from_any_ok: bool,
    pub why: Option<String>,
    pub witness: Option<BTreeMap<String, i64>>,
}

// --- AST substitution & flag expansion helpers ---------------------------------------------------

fn subst_e_vf(e: &E, vars: &IndexMap<String, E>, flags: &IndexMap<String, C>) -> E {
    match e {
        E::Const { .. } => e.clone(),
        E::Var { name } => vars.get(name).cloned().unwrap_or_else(|| e.clone()),
        E::Add { a, b } => E::add(subst_e_vf(a, vars, flags), subst_e_vf(b, vars, flags)),
        E::Sub { a, b } => E::sub(subst_e_vf(a, vars, flags), subst_e_vf(b, vars, flags)),
        E::Min { a, b } => E::min(subst_e_vf(a, vars, flags), subst_e_vf(b, vars, flags)),
        E::Max { a, b } => E::max(subst_e_vf(a, vars, flags), subst_e_vf(b, vars, flags)),
        E::Prod { a, b } => E::prod(subst_e_vf(a, vars, flags), subst_e_vf(b, vars, flags)),
        E::Mul { k, a } => E::mul(*k, subst_e_vf(a, vars, flags)),
        E::If { c, then, els } => E::ite(
            subst_c_vf(c, vars, flags),
            subst_e_vf(then, vars, flags),
            subst_e_vf(els, vars, flags),
        ),
        E::Get { map, key } => E::get(map.clone(), subst_e_vf(key, vars, flags)),
        E::Tup { a, b } => E::tup(subst_e_vf(a, vars, flags), subst_e_vf(b, vars, flags)),
        E::Proj { k, a } => E::proj(*k, subst_e_vf(a, vars, flags)),
    }
}

fn subst_c_vf(c: &C, vars: &IndexMap<String, E>, flags: &IndexMap<String, C>) -> C {
    match c {
        C::Flag { name } => flags.get(name).cloned().unwrap_or_else(|| c.clone()),
        C::Not { x } => C::not(subst_c_vf(x, vars, flags)),
        C::And { xs } => C::and(xs.iter().map(|y| subst_c_vf(y, vars, flags)).collect()),
        C::Or { xs } => C::or(xs.iter().map(|y| subst_c_vf(y, vars, flags)).collect()),
        C::Lt { a, b } => C::lt(subst_e_vf(a, vars, flags), subst_e_vf(b, vars, flags)),
        C::Le { a, b } => C::le(subst_e_vf(a, vars, flags), subst_e_vf(b, vars, flags)),
        C::Eq { a, b } => C::eq(subst_e_vf(a, vars, flags), subst_e_vf(b, vars, flags)),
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
                c: Box::new(subst_c_vf(body, &inner_vars, flags)),
                witness: witness
                    .as_ref()
                    .map(|w| Box::new(subst_e_vf(w, &inner_vars, flags))),
                finite: finite.clone(),
            }
        }
    }
}

fn expand_flag(m: &Machine, flag_name: &str) -> Option<C> {
    let fs = m.step.flags.as_ref()?;
    if !fs.contains_key(flag_name) {
        return None;
    }
    let empty_vars = IndexMap::new();
    let mut expanded: IndexMap<String, C> = IndexMap::new();
    for (name, cond) in fs {
        let c = subst_c_vf(cond, &empty_vars, &expanded);
        expanded.insert(name.clone(), c);
    }
    expanded.get(flag_name).cloned()
}

fn rename_all_e(
    e: &E,
    var_map: &IndexMap<String, String>,
    map_map: &IndexMap<String, String>,
    flag_map: &IndexMap<String, String>,
) -> E {
    match e {
        E::Const { .. } => e.clone(),
        E::Var { name } => E::var(var_map.get(name).cloned().unwrap_or_else(|| name.clone())),
        E::Add { a, b } => E::add(
            rename_all_e(a, var_map, map_map, flag_map),
            rename_all_e(b, var_map, map_map, flag_map),
        ),
        E::Sub { a, b } => E::sub(
            rename_all_e(a, var_map, map_map, flag_map),
            rename_all_e(b, var_map, map_map, flag_map),
        ),
        E::Min { a, b } => E::min(
            rename_all_e(a, var_map, map_map, flag_map),
            rename_all_e(b, var_map, map_map, flag_map),
        ),
        E::Max { a, b } => E::max(
            rename_all_e(a, var_map, map_map, flag_map),
            rename_all_e(b, var_map, map_map, flag_map),
        ),
        E::Prod { a, b } => E::prod(
            rename_all_e(a, var_map, map_map, flag_map),
            rename_all_e(b, var_map, map_map, flag_map),
        ),
        E::Mul { k, a } => E::mul(*k, rename_all_e(a, var_map, map_map, flag_map)),
        E::If { c, then, els } => E::ite(
            rename_all_c(c, var_map, map_map, flag_map),
            rename_all_e(then, var_map, map_map, flag_map),
            rename_all_e(els, var_map, map_map, flag_map),
        ),
        E::Get { map, key } => E::get(
            map_map.get(map).cloned().unwrap_or_else(|| map.clone()),
            rename_all_e(key, var_map, map_map, flag_map),
        ),
        E::Tup { a, b } => E::tup(
            rename_all_e(a, var_map, map_map, flag_map),
            rename_all_e(b, var_map, map_map, flag_map),
        ),
        E::Proj { k, a } => E::proj(*k, rename_all_e(a, var_map, map_map, flag_map)),
    }
}

fn rename_all_c(
    c: &C,
    var_map: &IndexMap<String, String>,
    map_map: &IndexMap<String, String>,
    flag_map: &IndexMap<String, String>,
) -> C {
    match c {
        C::Flag { name } => C::flag(flag_map.get(name).cloned().unwrap_or_else(|| name.clone())),
        C::Not { x } => C::not(rename_all_c(x, var_map, map_map, flag_map)),
        C::And { xs } => C::and(
            xs.iter()
                .map(|y| rename_all_c(y, var_map, map_map, flag_map))
                .collect(),
        ),
        C::Or { xs } => C::or(
            xs.iter()
                .map(|y| rename_all_c(y, var_map, map_map, flag_map))
                .collect(),
        ),
        C::Lt { a, b } => C::lt(
            rename_all_e(a, var_map, map_map, flag_map),
            rename_all_e(b, var_map, map_map, flag_map),
        ),
        C::Le { a, b } => C::le(
            rename_all_e(a, var_map, map_map, flag_map),
            rename_all_e(b, var_map, map_map, flag_map),
        ),
        C::Eq { a, b } => C::eq(
            rename_all_e(a, var_map, map_map, flag_map),
            rename_all_e(b, var_map, map_map, flag_map),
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
            for (k, v) in var_map {
                if !bound.iter().any(|b| b == k) {
                    inner_vars.insert(k.clone(), v.clone());
                }
            }
            C::All {
                key: key.clone(),
                keys: keys.clone(),
                c: Box::new(rename_all_c(body, &inner_vars, map_map, flag_map)),
                witness: witness
                    .as_ref()
                    .map(|w| Box::new(rename_all_e(w, &inner_vars, map_map, flag_map))),
                finite: finite.clone(),
            }
        }
    }
}

/// Find a concrete reachable witness where `target_cond` holds on a valid step of `m`.
fn find_reachable_flag_witness(
    m: &Machine,
    target_cond: &C,
    extra_params: &[String],
    extra_inputs: &[String],
    combined_pre: Option<&C>,
    combined_assume: Option<&C>,
) -> Option<BTreeMap<String, i64>> {
    let hit_var = "diff$hit";
    let hit_flag = "diff$trigger";

    let mut params: IndexSet<String> = m.params.iter().cloned().collect();
    for p in extra_params {
        params.insert(p.clone());
    }
    let mut inputs: IndexSet<String> = m.inputs.iter().cloned().collect();
    for i in extra_inputs {
        inputs.insert(i.clone());
    }

    let mut state = m.state.clone();
    state.insert(hit_var.to_string(), E::konst(0));

    let mut flags = m.step.flags.clone().unwrap_or_default();
    flags.insert(hit_flag.to_string(), target_cond.clone());

    let mut step_state_map = m.step.state.clone().unwrap_or_default();
    step_state_map.insert(
        hit_var.to_string(),
        E::ite(C::flag(hit_flag), E::konst(1), E::var(hit_var)),
    );

    let probe = Machine {
        name: format!("{}:diff-probe", m.name),
        params: params.into_iter().collect(),
        inputs: inputs.into_iter().collect(),
        state,
        maps: m.maps.clone(),
        input_maps: m.input_maps.clone(),
        step: StepDef {
            flags: Some(flags),
            state: Some(step_state_map),
            maps: m.step.maps.clone(),
        },
        pre: combined_pre.cloned().or_else(|| m.pre.clone()),
        assume: combined_assume.cloned().or_else(|| m.assume.clone()),
        ..Machine::default()
    };

    let never_hit = Law::new("diff$never-hit", C::eq(E::var(hit_var), E::konst(0)));
    let cex = search(&probe, &never_hit, 6, 400)?;
    if cex.trace.is_empty() {
        return None;
    }

    // Reconstruct pre-step state right before the triggering request.
    let mut old_params = Env::new();
    for p in &m.params {
        old_params.insert(p.clone(), cex.params.get(p).copied().unwrap_or(0));
    }
    let mut st = init_state(m, &old_params).ok()?;
    for req in &cex.trace[..cex.trace.len() - 1] {
        let (next, _) = step_state(m, &old_params, &st, req).ok()?;
        st = next;
    }

    let mut witness = BTreeMap::new();
    for (k, v) in &cex.params {
        witness.insert(k.clone(), *v as i64);
    }
    for (k, v) in &st.scalars {
        witness.insert(k.clone(), *v as i64);
    }
    if let Some(last_req) = cex.trace.last() {
        for (k, v) in &last_req.scalars {
            witness.insert(k.clone(), *v as i64);
        }
    }
    Some(witness)
}

/// Verify a solver-produced candidate witness directly against `combined_pre`, `old_laws`,
/// `combined_assume`, and `target_cond` when bounded trace search did not reach it.
fn verify_solver_witness(
    m: &Machine,
    old_laws: &[Law],
    combined_pre: Option<&C>,
    combined_assume: Option<&C>,
    target_cond: &C,
    raw: &BTreeMap<String, i64>,
) -> Option<BTreeMap<String, i64>> {
    if raw.values().any(|&v| v < 0) {
        return None;
    }
    let mut env = Env::new();
    for (k, &v) in raw {
        env.insert(k.clone(), v as u64);
    }
    for p in &m.params {
        env.entry(p.clone()).or_insert(0);
    }
    for i in &m.inputs {
        env.entry(i.clone()).or_insert(0);
    }
    let mut st = gdp_wired_ir::State::default();
    for s in m.state.keys() {
        let val = raw.get(s).copied().unwrap_or(0) as u64;
        st.scalars.insert(s.clone(), val);
        env.entry(s.clone()).or_insert(val);
    }
    if let Some(pre) = combined_pre {
        if !matches!(eval_c(pre, &env, &st, m), Ok(true)) {
            return None;
        }
    }
    if let Some(assume) = combined_assume {
        if !matches!(eval_c(assume, &env, &st, m), Ok(true)) {
            return None;
        }
    }
    for law in old_laws {
        if !matches!(eval_law(law, &env, &st, m), Ok(true)) {
            return None;
        }
    }
    if !matches!(eval_c(target_cond, &env, &st, m), Ok(true)) {
        return None;
    }
    let mut cleaned = BTreeMap::new();
    for (k, v) in env {
        if !k.starts_with('?') && !k.contains('\'') && !k.contains('@') {
            cleaned.insert(k, v as i64);
        }
    }
    Some(cleaned)
}

fn classify(newly_allowed: &DeltaCheck, newly_denied: &DeltaCheck) -> DiffKind {
    if newly_allowed.proven && newly_denied.proven {
        DiffKind::Equivalent
    } else if newly_allowed.proven && newly_denied.possible {
        DiffKind::StrictlyTighter
    } else if newly_allowed.possible && newly_denied.proven {
        DiffKind::StrictlyLooser
    } else if newly_allowed.possible && newly_denied.possible {
        DiffKind::Incomparable
    } else {
        DiffKind::Unknown
    }
}

/// Build a synchronized two-run product machine `old_m | new_m` for trace-wise flag comparison
/// when no explicit `state_map` is provided.
fn build_two_runs(
    old_m: &Machine,
    new_m: &Machine,
) -> (Machine, IndexMap<String, String>, IndexMap<String, String>) {
    let old_params: IndexSet<&str> = old_m.params.iter().map(|s| s.as_str()).collect();
    let new_params: IndexSet<&str> = new_m.params.iter().map(|s| s.as_str()).collect();
    let old_inputs: IndexSet<&str> = old_m.inputs.iter().map(|s| s.as_str()).collect();
    let new_inputs: IndexSet<&str> = new_m.inputs.iter().map(|s| s.as_str()).collect();

    let shared_params: IndexSet<String> = old_params
        .intersection(&new_params)
        .map(|s| (*s).to_string())
        .collect();
    let shared_inputs: IndexSet<String> = old_inputs
        .intersection(&new_inputs)
        .map(|s| (*s).to_string())
        .collect();

    let mut a_vars = IndexMap::new();
    let mut a_maps = IndexMap::new();
    let mut a_flags = IndexMap::new();
    for p in &old_m.params {
        if !shared_params.contains(p) {
            a_vars.insert(p.clone(), format!("a_{p}"));
        }
    }
    for i in &old_m.inputs {
        if !shared_inputs.contains(i) {
            a_vars.insert(i.clone(), format!("a_{i}"));
        }
    }
    for s in old_m.state.keys() {
        a_vars.insert(s.clone(), format!("a_{s}"));
    }
    if let Some(ms) = &old_m.maps {
        for mp in ms.keys() {
            a_maps.insert(mp.clone(), format!("a_{mp}"));
        }
    }
    if let Some(fs) = &old_m.step.flags {
        for f in fs.keys() {
            a_flags.insert(f.clone(), format!("a_{f}"));
        }
    }

    let mut b_vars = IndexMap::new();
    let mut b_maps = IndexMap::new();
    let mut b_flags = IndexMap::new();
    for p in &new_m.params {
        if !shared_params.contains(p) {
            b_vars.insert(p.clone(), format!("b_{p}"));
        }
    }
    for i in &new_m.inputs {
        if !shared_inputs.contains(i) {
            b_vars.insert(i.clone(), format!("b_{i}"));
        }
    }
    for s in new_m.state.keys() {
        b_vars.insert(s.clone(), format!("b_{s}"));
    }
    if let Some(ms) = &new_m.maps {
        for mp in ms.keys() {
            b_maps.insert(mp.clone(), format!("b_{mp}"));
        }
    }
    if let Some(fs) = &new_m.step.flags {
        for f in fs.keys() {
            b_flags.insert(f.clone(), format!("b_{f}"));
        }
    }

    let mut params: IndexSet<String> = IndexSet::new();
    for p in &old_m.params {
        params.insert(a_vars.get(p).cloned().unwrap_or_else(|| p.clone()));
    }
    for p in &new_m.params {
        params.insert(b_vars.get(p).cloned().unwrap_or_else(|| p.clone()));
    }

    let mut inputs: IndexSet<String> = IndexSet::new();
    for i in &old_m.inputs {
        inputs.insert(a_vars.get(i).cloned().unwrap_or_else(|| i.clone()));
    }
    for i in &new_m.inputs {
        inputs.insert(b_vars.get(i).cloned().unwrap_or_else(|| i.clone()));
    }

    let mut state: IndexMap<String, E> = IndexMap::new();
    for (s, init) in &old_m.state {
        state.insert(
            format!("a_{s}"),
            rename_all_e(init, &a_vars, &a_maps, &a_flags),
        );
    }
    for (s, init) in &new_m.state {
        state.insert(
            format!("b_{s}"),
            rename_all_e(init, &b_vars, &b_maps, &b_flags),
        );
    }

    let mut maps: IndexMap<String, u64> = IndexMap::new();
    if let Some(ms) = &old_m.maps {
        for (mp, &v) in ms {
            maps.insert(format!("a_{mp}"), v);
        }
    }
    if let Some(ms) = &new_m.maps {
        for (mp, &v) in ms {
            maps.insert(format!("b_{mp}"), v);
        }
    }

    let mut flags: IndexMap<String, C> = IndexMap::new();
    if let Some(fs) = &old_m.step.flags {
        for (f, c) in fs {
            flags.insert(
                format!("a_{f}"),
                rename_all_c(c, &a_vars, &a_maps, &a_flags),
            );
        }
    }
    if let Some(fs) = &new_m.step.flags {
        for (f, c) in fs {
            flags.insert(
                format!("b_{f}"),
                rename_all_c(c, &b_vars, &b_maps, &b_flags),
            );
        }
    }

    let mut step_state_map: IndexMap<String, E> = IndexMap::new();
    if let Some(st) = &old_m.step.state {
        for (s, e) in st {
            step_state_map.insert(
                format!("a_{s}"),
                rename_all_e(e, &a_vars, &a_maps, &a_flags),
            );
        }
    }
    if let Some(st) = &new_m.step.state {
        for (s, e) in st {
            step_state_map.insert(
                format!("b_{s}"),
                rename_all_e(e, &b_vars, &b_maps, &b_flags),
            );
        }
    }

    let mut step_maps: IndexMap<String, MapUpdate> = IndexMap::new();
    if let Some(ms) = &old_m.step.maps {
        for (mp, u) in ms {
            let nu = match u {
                MapUpdate::Point { key, value } => MapUpdate::Point {
                    key: rename_all_e(key, &a_vars, &a_maps, &a_flags),
                    value: rename_all_e(value, &a_vars, &a_maps, &a_flags),
                },
                MapUpdate::Each { each, value } => MapUpdate::Each {
                    each: each.clone(),
                    value: rename_all_e(value, &a_vars, &a_maps, &a_flags),
                },
            };
            step_maps.insert(format!("a_{mp}"), nu);
        }
    }
    if let Some(ms) = &new_m.step.maps {
        for (mp, u) in ms {
            let nu = match u {
                MapUpdate::Point { key, value } => MapUpdate::Point {
                    key: rename_all_e(key, &b_vars, &b_maps, &b_flags),
                    value: rename_all_e(value, &b_vars, &b_maps, &b_flags),
                },
                MapUpdate::Each { each, value } => MapUpdate::Each {
                    each: each.clone(),
                    value: rename_all_e(value, &b_vars, &b_maps, &b_flags),
                },
            };
            step_maps.insert(format!("b_{mp}"), nu);
        }
    }

    let mut pre_parts = Vec::new();
    if let Some(p) = &old_m.pre {
        pre_parts.push(rename_all_c(p, &a_vars, &a_maps, &a_flags));
    }
    if let Some(p) = &new_m.pre {
        pre_parts.push(rename_all_c(p, &b_vars, &b_maps, &b_flags));
    }
    let pre = if pre_parts.is_empty() {
        None
    } else if pre_parts.len() == 1 {
        Some(pre_parts.remove(0))
    } else {
        Some(C::and(pre_parts))
    };

    let mut assume_parts = Vec::new();
    if let Some(a) = &old_m.assume {
        assume_parts.push(rename_all_c(a, &a_vars, &a_maps, &a_flags));
    }
    if let Some(a) = &new_m.assume {
        assume_parts.push(rename_all_c(a, &b_vars, &b_maps, &b_flags));
    }
    let assume = if assume_parts.is_empty() {
        None
    } else if assume_parts.len() == 1 {
        Some(assume_parts.remove(0))
    } else {
        Some(C::and(assume_parts))
    };

    let pair = Machine {
        name: format!("{} diff {}", old_m.name, new_m.name),
        params: params.into_iter().collect(),
        inputs: inputs.into_iter().collect(),
        state,
        maps: (!maps.is_empty()).then_some(maps),
        step: StepDef {
            flags: (!flags.is_empty()).then_some(flags),
            state: (!step_state_map.is_empty()).then_some(step_state_map),
            maps: (!step_maps.is_empty()).then_some(step_maps),
        },
        pre,
        assume,
        ..Machine::default()
    };

    (pair, a_vars, a_maps)
}

/// Semantically compare a decision flag across two revisions of a [`Machine`] (`old_m` vs `new_m`).
///
/// Proves via `prove_step_laws` (checked by `gdp_wired_kernel::check_step_laws`) whether:
/// - `old_laws ∧ state_map ∧ !old_flag ∧ new_flag` is unsatisfiable (`newly_allowed.proven == true`)
/// - `old_laws ∧ state_map ∧ old_flag ∧ !new_flag` is unsatisfiable (`newly_denied.proven == true`)
///
/// Or yields concrete witnesses demonstrating behavioral divergence.
pub fn diff_rules(old_m: &Machine, new_m: &Machine, opts: &DiffOptions) -> DiffRulesResult {
    let unknown_delta = DeltaCheck {
        possible: false,
        proven: false,
        checked: false,
        witness: None,
    };

    let Some(old_flag_c) = expand_flag(old_m, &opts.compare_flag_old) else {
        return DiffRulesResult {
            classification: DiffKind::Unknown,
            newly_allowed: unknown_delta.clone(),
            newly_denied: unknown_delta,
        };
    };
    let Some(raw_new_flag_c) = expand_flag(new_m, &opts.compare_flag_new) else {
        return DiffRulesResult {
            classification: DiffKind::Unknown,
            newly_allowed: unknown_delta.clone(),
            newly_denied: unknown_delta,
        };
    };

    let mut prove_opts = opts.prove_opts.clone();

    // Path A: explicit state_map (supports schema refactors and direct same-state comparisons).
    if !opts.state_map.is_empty() {
        let empty_flags = IndexMap::new();
        let new_flag_on_old = subst_c_vf(&raw_new_flag_c, &opts.state_map, &empty_flags);

        let mut all_params: IndexSet<String> = old_m.params.iter().cloned().collect();
        let mut extra_params = Vec::new();
        for p in &new_m.params {
            if all_params.insert(p.clone()) {
                extra_params.push(p.clone());
            }
        }
        let mut all_inputs: IndexSet<String> = old_m.inputs.iter().cloned().collect();
        let mut extra_inputs = Vec::new();
        for i in &new_m.inputs {
            if all_inputs.insert(i.clone()) {
                extra_inputs.push(i.clone());
            }
        }

        let mut pre_parts = Vec::new();
        if let Some(p) = &old_m.pre {
            pre_parts.push(p.clone());
        }
        if let Some(p) = &new_m.pre {
            pre_parts.push(p.clone());
        }
        let combined_pre = if pre_parts.is_empty() {
            None
        } else if pre_parts.len() == 1 {
            Some(pre_parts.remove(0))
        } else {
            Some(C::and(pre_parts))
        };

        let mut assume_parts = Vec::new();
        if let Some(a) = &old_m.assume {
            assume_parts.push(a.clone());
        }
        if let Some(a) = &new_m.assume {
            assume_parts.push(subst_c_vf(a, &opts.state_map, &empty_flags));
        }
        let combined_assume = if assume_parts.is_empty() {
            None
        } else if assume_parts.len() == 1 {
            Some(assume_parts.remove(0))
        } else {
            Some(C::and(assume_parts))
        };

        let mut combined_flags = old_m.step.flags.clone().unwrap_or_default();
        combined_flags.insert("diff$old".to_string(), old_flag_c.clone());
        combined_flags.insert("diff$new".to_string(), new_flag_on_old.clone());

        let combined_machine = Machine {
            name: format!("{} vs {}", old_m.name, new_m.name),
            params: all_params.into_iter().collect(),
            inputs: all_inputs.into_iter().collect(),
            state: old_m.state.clone(),
            maps: old_m.maps.clone(),
            input_maps: old_m.input_maps.clone(),
            step: StepDef {
                flags: Some(combined_flags),
                state: old_m.step.state.clone(),
                maps: old_m.step.maps.clone(),
            },
            pre: combined_pre.clone(),
            assume: combined_assume.clone(),
            ..old_m.clone()
        };

        let mut check_dir = |name: &str, when_flag: &str, then_flag: &str, target: C| -> DeltaCheck {
            let sl = StepLaw {
                name: name.to_string(),
                when: Some(StepWhen::One(C::flag(when_flag))),
                then: C::flag(then_flag),
                forall: None,
                keys: None,
                steps: None,
            };
            let v = prove_step_laws(&combined_machine, &opts.old_laws, &[sl], &mut prove_opts);
            if v.proven && v.checked {
                return DeltaCheck {
                    possible: false,
                    proven: true,
                    checked: true,
                    witness: None,
                };
            }
            if let Some(w) = find_reachable_flag_witness(
                old_m,
                &target,
                &extra_params,
                &extra_inputs,
                combined_pre.as_ref(),
                combined_assume.as_ref(),
            ) {
                return DeltaCheck {
                    possible: true,
                    proven: false,
                    checked: false,
                    witness: Some(w),
                };
            }
            if v.stuck.as_deref() == Some("sat")
                && v.goal.as_deref().is_some_and(|g| g.contains(name))
            {
                if let Some(raw_w) = &v.witness {
                    if let Some(verified_w) = verify_solver_witness(
                        &combined_machine,
                        &opts.old_laws,
                        combined_pre.as_ref(),
                        combined_assume.as_ref(),
                        &target,
                        raw_w,
                    ) {
                        return DeltaCheck {
                            possible: true,
                            proven: false,
                            checked: false,
                            witness: Some(verified_w),
                        };
                    }
                }
            }
            DeltaCheck {
                possible: false,
                proven: false,
                checked: false,
                witness: None,
            }
        };

        let newly_allowed = check_dir(
            "no_newly_allowed",
            "diff$new",
            "diff$old",
            C::and(vec![new_flag_on_old.clone(), C::not(old_flag_c.clone())]),
        );
        let newly_denied = check_dir(
            "no_newly_denied",
            "diff$old",
            "diff$new",
            C::and(vec![old_flag_c, C::not(new_flag_on_old)]),
        );
        let classification = classify(&newly_allowed, &newly_denied);
        return DiffRulesResult {
            classification,
            newly_allowed,
            newly_denied,
        };
    }

    // Path B: synchronized two-run product machine when no explicit state_map is given.
    let (pair, a_vars, a_maps) = build_two_runs(old_m, new_m);
    let empty_flag_map = IndexMap::new();
    let lifted_old: Vec<Law> = opts
        .old_laws
        .iter()
        .map(|l| Law {
            name: format!("a_{}", l.name),
            holds: rename_all_c(&l.holds, &a_vars, &a_maps, &empty_flag_map),
            ..l.clone()
        })
        .collect();

    // Candidate state-equality helpers `a_s == b_s` pruned via Houdini.
    let common_state: Vec<String> = old_m
        .state
        .keys()
        .filter(|s| new_m.state.contains_key(*s))
        .cloned()
        .collect();
    let mut helpers: Vec<Law> = common_state
        .iter()
        .map(|s| {
            Law::new(
                format!("same_{s}"),
                C::eq(E::var(format!("a_{s}")), E::var(format!("b_{s}"))),
            )
        })
        .collect();

    let max_rounds = helpers.len() + 1;
    for _ in 0..max_rounds {
        if helpers.is_empty() {
            break;
        }
        let mut combined = lifted_old.clone();
        combined.extend(helpers.iter().cloned());
        let v = prove_laws(&pair, &combined, &mut prove_opts);
        if v.proven && v.checked {
            break;
        }
        let failed_goal = v.goal.unwrap_or_default();
        if let Some(pos) = helpers.iter().position(|h| failed_goal.starts_with(&h.name)) {
            helpers.remove(pos);
        } else {
            helpers.clear();
            break;
        }
    }

    let mut base_laws = lifted_old;
    base_laws.extend(helpers);

    let a_flag_name = format!("a_{}", opts.compare_flag_old);
    let b_flag_name = format!("b_{}", opts.compare_flag_new);
    let a_flag_exp = expand_flag(&pair, &a_flag_name).unwrap_or_else(|| C::flag(&a_flag_name));
    let b_flag_exp = expand_flag(&pair, &b_flag_name).unwrap_or_else(|| C::flag(&b_flag_name));

    let mut check_pair_dir = |name: &str, when_f: &str, then_f: &str, target: C| -> DeltaCheck {
        let sl = StepLaw {
            name: name.to_string(),
            when: Some(StepWhen::One(C::flag(when_f))),
            then: C::flag(then_f),
            forall: None,
            keys: None,
            steps: None,
        };
        let v = prove_step_laws(&pair, &base_laws, &[sl], &mut prove_opts);
        if v.proven && v.checked {
            return DeltaCheck {
                possible: false,
                proven: true,
                checked: true,
                witness: None,
            };
        }
        if let Some(w) =
            find_reachable_flag_witness(&pair, &target, &[], &[], pair.pre.as_ref(), pair.assume.as_ref())
        {
            return DeltaCheck {
                possible: true,
                proven: false,
                checked: false,
                witness: Some(w),
            };
        }
        if v.stuck.as_deref() == Some("sat")
            && v.goal.as_deref().is_some_and(|g| g.contains(name))
        {
            if let Some(raw_w) = &v.witness {
                if let Some(verified_w) = verify_solver_witness(
                    &pair,
                    &base_laws,
                    pair.pre.as_ref(),
                    pair.assume.as_ref(),
                    &target,
                    raw_w,
                ) {
                    return DeltaCheck {
                        possible: true,
                        proven: false,
                        checked: false,
                        witness: Some(verified_w),
                    };
                }
            }
        }
        DeltaCheck {
            possible: false,
            proven: false,
            checked: false,
            witness: None,
        }
    };

    let newly_allowed = check_pair_dir(
        "no_newly_allowed",
        &b_flag_name,
        &a_flag_name,
        C::and(vec![b_flag_exp.clone(), C::not(a_flag_exp.clone())]),
    );
    let newly_denied = check_pair_dir(
        "no_newly_denied",
        &a_flag_name,
        &b_flag_name,
        C::and(vec![a_flag_exp, C::not(b_flag_exp)]),
    );
    let classification = classify(&newly_allowed, &newly_denied);

    DiffRulesResult {
        classification,
        newly_allowed,
        newly_denied,
    }
}

// --- Live-state migration verification -----------------------------------------------------------

/// Rewrite a `preserves` condition into the `migration_machine` namespace (`v1_<s>`, `v2_<s>'`).
fn rewrite_preserves_c(
    c: &C,
    v1_states: &IndexSet<String>,
    v2_states: &IndexSet<String>,
) -> C {
    fn rw_e(e: &E, v1s: &IndexSet<String>, v2s: &IndexSet<String>) -> E {
        match e {
            E::Const { .. } => e.clone(),
            E::Var { name } => {
                if let Some(base) = name.strip_suffix('\'') {
                    if v2s.contains(base) {
                        return E::var(format!("v2_{base}'"));
                    }
                    return e.clone();
                }
                if v2s.contains(name) && !v1s.contains(name) {
                    return E::var(format!("v2_{name}'"));
                }
                if v1s.contains(name) {
                    return E::var(format!("v1_{name}"));
                }
                e.clone()
            }
            E::Add { a, b } => E::add(rw_e(a, v1s, v2s), rw_e(b, v1s, v2s)),
            E::Sub { a, b } => E::sub(rw_e(a, v1s, v2s), rw_e(b, v1s, v2s)),
            E::Min { a, b } => E::min(rw_e(a, v1s, v2s), rw_e(b, v1s, v2s)),
            E::Max { a, b } => E::max(rw_e(a, v1s, v2s), rw_e(b, v1s, v2s)),
            E::Prod { a, b } => E::prod(rw_e(a, v1s, v2s), rw_e(b, v1s, v2s)),
            E::Mul { k, a } => E::mul(*k, rw_e(a, v1s, v2s)),
            E::If { c, then, els } => E::ite(
                rw_c(c, v1s, v2s),
                rw_e(then, v1s, v2s),
                rw_e(els, v1s, v2s),
            ),
            E::Get { map, key } => E::get(map.clone(), rw_e(key, v1s, v2s)),
            E::Tup { a, b } => E::tup(rw_e(a, v1s, v2s), rw_e(b, v1s, v2s)),
            E::Proj { k, a } => E::proj(*k, rw_e(a, v1s, v2s)),
        }
    }
    fn rw_c(cc: &C, v1s: &IndexSet<String>, v2s: &IndexSet<String>) -> C {
        match cc {
            C::Flag { .. } => cc.clone(),
            C::Not { x } => C::not(rw_c(x, v1s, v2s)),
            C::And { xs } => C::and(xs.iter().map(|y| rw_c(y, v1s, v2s)).collect()),
            C::Or { xs } => C::or(xs.iter().map(|y| rw_c(y, v1s, v2s)).collect()),
            C::Lt { a, b } => C::lt(rw_e(a, v1s, v2s), rw_e(b, v1s, v2s)),
            C::Le { a, b } => C::le(rw_e(a, v1s, v2s), rw_e(b, v1s, v2s)),
            C::Eq { a, b } => C::eq(rw_e(a, v1s, v2s), rw_e(b, v1s, v2s)),
            C::All {
                key,
                keys,
                c: body,
                witness,
                finite,
            } => C::All {
                key: key.clone(),
                keys: keys.clone(),
                c: Box::new(rw_c(body, v1s, v2s)),
                witness: witness.as_ref().map(|w| Box::new(rw_e(w, v1s, v2s))),
                finite: finite.clone(),
            },
        }
    }
    rw_c(c, v1_states, v2_states)
}

/// Prove live-state migration safety from `v1` to `v2`:
/// 1. `v1_laws` hold inductively on `v1` (`v1_ok`),
/// 2. `v1_laws ∧ pre => v2_laws[migrate(s)] ∧ preserves` (`transfer_ok`),
/// 3. `v2_laws` are inductive from ANY state satisfying `v2_laws` (`v2_from_any_ok`).
///
/// Every obligation is verified by `gdp_wired_kernel::check_laws` / `check_step_laws`.
pub fn prove_migration(
    v1: &Machine,
    v2: &Machine,
    opts: &MigrationOptions,
) -> MigrationResult {
    let mut prove_opts = opts.prove_opts.clone();

    // (1) Prove v1 invariants hold on all reachable states of v1.
    let v1_verdict = prove_laws(v1, &opts.v1_laws, &mut prove_opts);
    let v1_ok = v1_verdict.proven && v1_verdict.checked;

    // (3) Prove v2 invariants are inductive from ANY state satisfying v2_laws
    //     (direct 1-step induction via `prove_laws` with no reachable-only strengthening).
    let v2_verdict = prove_laws(v2, &opts.v2_laws, &mut prove_opts);
    let v2_from_any_ok = v2_verdict.proven && v2_verdict.checked;

    // Check that every v2 scalar state field has a migration expression.
    let missing_v2: Vec<String> = v2
        .state
        .keys()
        .filter(|s| !opts.migrate.contains_key(*s))
        .cloned()
        .collect();
    if !missing_v2.is_empty() {
        return MigrationResult {
            proven: false,
            checked: false,
            v1_ok,
            transfer_ok: false,
            v2_from_any_ok,
            why: Some(format!(
                "migrate did not provide v2 state field(s): {}",
                missing_v2.join(", ")
            )),
            witness: v1_verdict.witness.or(v2_verdict.witness),
        };
    }

    // (2) Build 1-step migration machine proving v1_laws => v2_laws[migrate(s)] ∧ preserves.
    let mut all_params: IndexSet<String> = v1.params.iter().cloned().collect();
    for p in &v2.params {
        all_params.insert(p.clone());
    }

    let v1_state_set: IndexSet<String> = v1.state.keys().cloned().collect();
    let v2_state_set: IndexSet<String> = v2.state.keys().cloned().collect();

    let mut v1_rename: IndexMap<String, E> = IndexMap::new();
    for s in &v1_state_set {
        v1_rename.insert(s.clone(), E::var(format!("v1_{s}")));
    }
    let mut v2_prime_rename: IndexMap<String, E> = IndexMap::new();
    for s in &v2_state_set {
        v2_prime_rename.insert(s.clone(), E::var(format!("v2_{s}'")));
    }
    let empty_flags = IndexMap::new();

    let mut mig_state: IndexMap<String, E> = IndexMap::new();
    let mut mig_step_state: IndexMap<String, E> = IndexMap::new();
    for (s, init_e) in &v1.state {
        let key = format!("v1_{s}");
        mig_state.insert(key.clone(), init_e.clone());
        mig_step_state.insert(key.clone(), E::var(key));
    }
    for (s, init_e) in &v2.state {
        let key = format!("v2_{s}");
        mig_state.insert(key.clone(), init_e.clone());
        let raw_mig = &opts.migrate[s];
        let renamed_mig = subst_e_vf(raw_mig, &v1_rename, &empty_flags);
        mig_step_state.insert(key, renamed_mig);
    }

    let mut mig_maps: IndexMap<String, u64> = IndexMap::new();
    if let Some(ms) = &v1.maps {
        for (mp, &val) in ms {
            mig_maps.insert(mp.clone(), val);
        }
    }
    if let Some(ms) = &v2.maps {
        for (mp, &val) in ms {
            mig_maps.entry(mp.clone()).or_insert(val);
        }
    }

    let mut pre_parts = Vec::new();
    if let Some(p) = &v1.pre {
        pre_parts.push(p.clone());
    }
    if let Some(p) = &v2.pre {
        pre_parts.push(p.clone());
    }
    let combined_pre = if pre_parts.is_empty() {
        None
    } else if pre_parts.len() == 1 {
        Some(pre_parts.remove(0))
    } else {
        Some(C::and(pre_parts))
    };

    let migration_machine = Machine {
        name: format!("{} -> {} migration", v1.name, v2.name),
        params: all_params.into_iter().collect(),
        inputs: Vec::new(),
        state: mig_state,
        maps: (!mig_maps.is_empty()).then_some(mig_maps),
        step: StepDef {
            flags: None,
            state: Some(mig_step_state),
            maps: None,
        },
        pre: combined_pre,
        ..Machine::default()
    };

    let v1_pre_laws: Vec<Law> = opts
        .v1_laws
        .iter()
        .map(|l| Law {
            name: format!("v1:{}", l.name),
            holds: subst_c_vf(&l.holds, &v1_rename, &empty_flags),
            ..l.clone()
        })
        .collect();

    let mut landing_step_laws: Vec<StepLaw> = opts
        .v2_laws
        .iter()
        .map(|l| StepLaw {
            name: format!("lands:{}", l.name),
            when: None,
            then: subst_c_vf(&l.holds, &v2_prime_rename, &empty_flags),
            forall: l.forall.clone(),
            keys: l.keys.clone(),
            steps: None,
        })
        .collect();

    if let Some(preserves) = &opts.preserves {
        landing_step_laws.push(StepLaw {
            name: "migration_preserves".to_string(),
            when: None,
            then: rewrite_preserves_c(preserves, &v1_state_set, &v2_state_set),
            forall: None,
            keys: None,
            steps: None,
        });
    }

    let lands_verdict = prove_step_laws(
        &migration_machine,
        &v1_pre_laws,
        &landing_step_laws,
        &mut prove_opts,
    );
    let transfer_ok = lands_verdict.proven && lands_verdict.checked;

    let proven = v1_ok && transfer_ok && v2_from_any_ok;
    let checked = proven;

    let why = if !v1_ok {
        Some(format!(
            "v1 invariants not proven ({})",
            v1_verdict
                .goal
                .as_deref()
                .or(v1_verdict.why.as_deref())
                .unwrap_or("failed")
        ))
    } else if !transfer_ok {
        Some(format!(
            "migration does not land in v2 invariants ({})",
            lands_verdict
                .goal
                .as_deref()
                .or(lands_verdict.why.as_deref())
                .unwrap_or("failed")
        ))
    } else if !v2_from_any_ok {
        Some(format!(
            "v2 invariants not inductive from arbitrary migrated state ({})",
            v2_verdict
                .goal
                .as_deref()
                .or(v2_verdict.why.as_deref())
                .unwrap_or("failed")
        ))
    } else {
        None
    };

    let raw_witness = if !v1_ok {
        v1_verdict.witness
    } else if !transfer_ok {
        lands_verdict.witness
    } else if !v2_from_any_ok {
        v2_verdict.witness
    } else {
        None
    };

    MigrationResult {
        proven,
        checked,
        v1_ok,
        transfer_ok,
        v2_from_any_ok,
        why,
        witness: raw_witness,
    }
}
