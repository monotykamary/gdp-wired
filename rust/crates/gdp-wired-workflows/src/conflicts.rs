//! Codebase-wide multi-rule conflict detection (`gdp-wired/conflicts`).
//!
//! Detects five classes of conflicts across a set of [`MachineEntry`] rules sharing state,
//! maps, or decision flags—without flattening all N rules into one monolithic machine and
//! with zero new trusted code:
//! 1. Schema / initial-state / scalar-vs-map collisions on shared symbols.
//! 2. Unsatisfiable combined preconditions (`pre_1 ∧ ... ∧ pre_N => false`) or contradictory
//!    combined invariants (`L_1 ∧ ... ∧ L_N => false`).
//! 3. **Owicki–Gries pairwise cross-rule step interference**: for every writer rule `W` and
//!    target rule `T` sharing written state/maps, checks that every step of `W` (assuming
//!    `W`'s + `T`'s laws) preserves every law of `T` (kernel-checked!).
//! 4. Cross-rule decision disagreements on `compare_flags` via [`crate::evolve::diff_rules`].
//! 5. Cross-rule dead transitions (another rule's invariants permanently kill a live flag).

use crate::contracts::add_law_assumption;
use crate::evolve::{DiffKind, DiffOptions, DiffRulesResult, diff_rules};
use gdp_wired_ir::{C, E, Law, Machine, MapUpdate, StepDef, StepLaw, StepWhen};
use gdp_wired_solver::{ProveOptions, prove_laws, prove_step_laws};
use indexmap::{IndexMap, IndexSet};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

fn false_c() -> C {
    C::lt(E::konst(0), E::konst(0))
}

/// A single machine/rule participating in codebase-wide conflict detection.
#[derive(Clone, Debug)]
pub struct MachineEntry {
    pub name: String,
    pub machine: Machine,
    pub laws: Vec<Law>,
    pub step_laws: Vec<StepLaw>,
    /// Explicit alias map `{ local_name -> canonical_shared_name }` for linking rules that
    /// name the same store differently.
    pub bindings: IndexMap<String, String>,
}

/// Options controlling which conflict passes run in [`check_conflicts`].
#[derive(Clone, Debug)]
pub struct CheckConflictsOptions {
    /// Flag names to compare across rules in Pass 4. When empty, compares all shared flags.
    pub compare_flags: Vec<String>,
    pub check_schema: bool,
    pub check_satisfiability: bool,
    pub check_interference: bool,
    pub check_decisions: bool,
    pub check_cross_dead_flags: bool,
}

impl Default for CheckConflictsOptions {
    fn default() -> Self {
        Self {
            compare_flags: Vec::new(),
            check_schema: true,
            check_satisfiability: true,
            check_interference: true,
            check_decisions: true,
            check_cross_dead_flags: true,
        }
    }
}

/// Kind of Pass 1 schema incompatibility between two rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SchemaConflictKind {
    InitMismatch,
    ScalarMapCollision,
}

/// Pass 1 finding: incompatible schema or initial state on a shared symbol.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SchemaConflict {
    pub kind: SchemaConflictKind,
    pub symbol: String,
    pub rules: (String, String),
    pub detail: String,
}

/// Kind of Pass 2 satisfiability contradiction across rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SatisfiabilityConflictKind {
    UnsatisfiablePre,
    ContradictoryLaws,
}

/// Pass 2 finding: kernel-proven unsatisfiable joint preconditions or contradictory laws.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SatisfiabilityConflict {
    pub kind: SatisfiabilityConflictKind,
    pub rules: Vec<String>,
    pub proven: bool,
    pub checked: bool,
    pub detail: String,
}

/// Pass 3 finding: Owicki–Gries cross-rule step interference.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct InterferenceConflict {
    pub writer: String,
    pub target: String,
    pub law: String,
    pub shared_symbols: Vec<String>,
    pub witness: Option<BTreeMap<String, i64>>,
    pub detail: String,
}

/// Pass 4 finding: cross-rule decision disagreement on a shared flag name.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DecisionConflict {
    pub flag: String,
    pub rules: (String, String),
    pub diff: DiffRulesResult,
}

/// Pass 5 finding: another rule's invariant permanently disables a live flag.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CrossDeadFlagConflict {
    pub flag: String,
    pub disabled_rule: String,
    pub disabled_by: String,
    pub proven_unreachable: bool,
}

/// Aggregated report returned by [`check_conflicts`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConflictReport {
    pub conflict_free: bool,
    pub proven_conflict_free: bool,
    pub checked: bool,
    pub schema_conflicts: Vec<SchemaConflict>,
    pub satisfiability_conflicts: Vec<SatisfiabilityConflict>,
    pub interference_conflicts: Vec<InterferenceConflict>,
    pub decision_conflicts: Vec<DecisionConflict>,
    pub dead_transition_conflicts: Vec<CrossDeadFlagConflict>,
}

// --- Bindings renaming helpers -------------------------------------------------------------------

fn rename_sym(nm: &str, map: &IndexMap<String, String>) -> String {
    if let Some(base) = nm.strip_suffix('\'') {
        if let Some(mapped) = map.get(base) {
            return format!("{mapped}'");
        }
        return nm.to_string();
    }
    map.get(nm).cloned().unwrap_or_else(|| nm.to_string())
}

fn rename_e(e: &E, map: &IndexMap<String, String>, bound: &IndexSet<String>) -> E {
    match e {
        E::Const { .. } => e.clone(),
        E::Var { name } => {
            let base = name.strip_suffix('\'').unwrap_or(name);
            if bound.contains(base) {
                e.clone()
            } else {
                E::var(rename_sym(name, map))
            }
        }
        E::Get { map: mp, key } => {
            E::get(rename_sym(mp, map), rename_e(key, map, bound))
        }
        E::Mul { k, a } => E::mul(*k, rename_e(a, map, bound)),
        E::Proj { k, a } => E::proj(*k, rename_e(a, map, bound)),
        E::Add { a, b } => E::add(rename_e(a, map, bound), rename_e(b, map, bound)),
        E::Sub { a, b } => E::sub(rename_e(a, map, bound), rename_e(b, map, bound)),
        E::Min { a, b } => E::min(rename_e(a, map, bound), rename_e(b, map, bound)),
        E::Max { a, b } => E::max(rename_e(a, map, bound), rename_e(b, map, bound)),
        E::Prod { a, b } => E::prod(rename_e(a, map, bound), rename_e(b, map, bound)),
        E::Tup { a, b } => E::tup(rename_e(a, map, bound), rename_e(b, map, bound)),
        E::If { c, then, els } => E::ite(
            rename_c(c, map, bound),
            rename_e(then, map, bound),
            rename_e(els, map, bound),
        ),
    }
}

fn rename_c(c: &C, map: &IndexMap<String, String>, bound: &IndexSet<String>) -> C {
    match c {
        C::Flag { .. } => c.clone(),
        C::Not { x } => C::not(rename_c(x, map, bound)),
        C::And { xs } => C::and(xs.iter().map(|y| rename_c(y, map, bound)).collect()),
        C::Or { xs } => C::or(xs.iter().map(|y| rename_c(y, map, bound)).collect()),
        C::Lt { a, b } => C::lt(rename_e(a, map, bound), rename_e(b, map, bound)),
        C::Le { a, b } => C::le(rename_e(a, map, bound), rename_e(b, map, bound)),
        C::Eq { a, b } => C::eq(rename_e(a, map, bound), rename_e(b, map, bound)),
        C::All {
            key,
            keys,
            c: body,
            witness,
            finite,
        } => {
            let mut next_bound = bound.clone();
            for bk in c.bound_keys() {
                next_bound.insert(bk);
            }
            C::All {
                key: key.clone(),
                keys: keys.clone(),
                c: Box::new(rename_c(body, map, &next_bound)),
                witness: witness
                    .as_ref()
                    .map(|w| Box::new(rename_e(w, map, &next_bound))),
                finite: finite.clone(),
            }
        }
    }
}

fn rename_law(law: &Law, map: &IndexMap<String, String>) -> Law {
    if map.is_empty() {
        return law.clone();
    }
    let mut bound = IndexSet::new();
    if let Some(f) = &law.forall {
        bound.insert(f.clone());
    }
    if let Some(ks) = &law.keys {
        for k in ks {
            bound.insert(k.clone());
        }
    }
    Law {
        holds: rename_c(&law.holds, map, &bound),
        ..law.clone()
    }
}

fn rename_step_law(sl: &StepLaw, map: &IndexMap<String, String>) -> StepLaw {
    if map.is_empty() {
        return sl.clone();
    }
    let mut bound = IndexSet::new();
    if let Some(f) = &sl.forall {
        bound.insert(f.clone());
    }
    if let Some(ks) = &sl.keys {
        for k in ks {
            bound.insert(k.clone());
        }
    }
    let when = sl.when.as_ref().map(|w| match w {
        StepWhen::One(c) => StepWhen::One(rename_c(c, map, &bound)),
        StepWhen::Many(cs) => {
            StepWhen::Many(cs.iter().map(|c| rename_c(c, map, &bound)).collect())
        }
    });
    StepLaw {
        when,
        then: rename_c(&sl.then, map, &bound),
        ..sl.clone()
    }
}

fn rename_machine(m: &Machine, map: &IndexMap<String, String>) -> Machine {
    if map.is_empty() {
        return m.clone();
    }
    let empty = IndexSet::new();
    let rn = |nm: &str| map.get(nm).cloned().unwrap_or_else(|| nm.to_string());

    let mut state = IndexMap::new();
    for (k, e) in &m.state {
        state.insert(rn(k), rename_e(e, map, &empty));
    }
    let maps = m.maps.as_ref().map(|ms| {
        ms.iter()
            .map(|(k, &v)| (rn(k), v))
            .collect::<IndexMap<_, _>>()
    });
    let input_maps = m
        .input_maps
        .as_ref()
        .map(|im| im.iter().map(|k| rn(k)).collect::<Vec<_>>());
    let step_flags = m.step.flags.as_ref().map(|fs| {
        fs.iter()
            .map(|(k, c)| (k.clone(), rename_c(c, map, &empty)))
            .collect::<IndexMap<_, _>>()
    });
    let step_state = m.step.state.as_ref().map(|st| {
        st.iter()
            .map(|(k, e)| (rn(k), rename_e(e, map, &empty)))
            .collect::<IndexMap<_, _>>()
    });
    let step_maps = m.step.maps.as_ref().map(|ms| {
        ms.iter()
            .map(|(k, u)| {
                let nu = match u {
                    MapUpdate::Point { key, value } => MapUpdate::Point {
                        key: rename_e(key, map, &empty),
                        value: rename_e(value, map, &empty),
                    },
                    MapUpdate::Each { each, value } => {
                        let mut b = IndexSet::new();
                        b.insert(each.clone());
                        MapUpdate::Each {
                            each: each.clone(),
                            value: rename_e(value, map, &b),
                        }
                    }
                };
                (rn(k), nu)
            })
            .collect::<IndexMap<_, _>>()
    });

    Machine {
        params: m.params.iter().map(|p| rn(p)).collect(),
        inputs: m.inputs.iter().map(|i| rn(i)).collect(),
        state,
        maps,
        input_maps,
        step: StepDef {
            flags: step_flags,
            state: step_state,
            maps: step_maps,
        },
        pre: m.pre.as_ref().map(|p| rename_c(p, map, &empty)),
        assume: m.assume.as_ref().map(|a| rename_c(a, map, &empty)),
        ..m.clone()
    }
}

// --- Symbol analysis & priming helpers -----------------------------------------------------------

fn collect_syms_e(
    e: &E,
    bound: &IndexSet<String>,
    scalars: &mut IndexSet<String>,
    maps: &mut IndexSet<String>,
) {
    match e {
        E::Const { .. } => {}
        E::Var { name } => {
            if !bound.contains(name) {
                scalars.insert(name.clone());
            }
        }
        E::Get { map, key } => {
            maps.insert(map.clone());
            collect_syms_e(key, bound, scalars, maps);
        }
        E::Mul { a, .. } | E::Proj { a, .. } => collect_syms_e(a, bound, scalars, maps),
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            collect_syms_e(a, bound, scalars, maps);
            collect_syms_e(b, bound, scalars, maps);
        }
        E::If { c, then, els } => {
            collect_syms_c(c, bound, scalars, maps);
            collect_syms_e(then, bound, scalars, maps);
            collect_syms_e(els, bound, scalars, maps);
        }
    }
}

fn collect_syms_c(
    c: &C,
    bound: &IndexSet<String>,
    scalars: &mut IndexSet<String>,
    maps: &mut IndexSet<String>,
) {
    match c {
        C::Flag { .. } => {}
        C::Not { x } => collect_syms_c(x, bound, scalars, maps),
        C::And { xs } | C::Or { xs } => {
            for y in xs {
                collect_syms_c(y, bound, scalars, maps);
            }
        }
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            collect_syms_e(a, bound, scalars, maps);
            collect_syms_e(b, bound, scalars, maps);
        }
        C::All { c: body, .. } => {
            let mut next = bound.clone();
            for bk in c.bound_keys() {
                next.insert(bk);
            }
            collect_syms_c(body, &next, scalars, maps);
        }
    }
}

fn symbols_in_law(law: &Law) -> (IndexSet<String>, IndexSet<String>) {
    let mut bound = IndexSet::new();
    if let Some(f) = &law.forall {
        bound.insert(f.clone());
    }
    if let Some(ks) = &law.keys {
        for k in ks {
            bound.insert(k.clone());
        }
    }
    let mut scalars = IndexSet::new();
    let mut maps = IndexSet::new();
    collect_syms_c(&law.holds, &bound, &mut scalars, &mut maps);
    (scalars, maps)
}

fn mutated_symbols(m: &Machine) -> (IndexSet<String>, IndexSet<String>) {
    let mut scalars = IndexSet::new();
    let mut maps = IndexSet::new();
    if let Some(st) = &m.step.state {
        for (s, e) in st {
            if *e != E::var(s) {
                scalars.insert(s.clone());
            }
        }
    }
    if let Some(ms) = &m.step.maps {
        for mp in ms.keys() {
            maps.insert(mp.clone());
        }
    }
    (scalars, maps)
}

fn machine_names(m: &Machine) -> IndexSet<String> {
    let mut used = IndexSet::new();
    for p in &m.params {
        used.insert(p.clone());
    }
    for i in &m.inputs {
        used.insert(i.clone());
    }
    for s in m.state.keys() {
        used.insert(s.clone());
    }
    if let Some(ms) = &m.maps {
        for mp in ms.keys() {
            used.insert(mp.clone());
        }
    }
    if let Some(im) = &m.input_maps {
        for mp in im {
            used.insert(mp.clone());
        }
    }
    if let Some(fs) = &m.step.flags {
        for f in fs.keys() {
            used.insert(f.clone());
        }
    }
    if let Some(fns) = &m.fns {
        for f in fns.keys() {
            used.insert(f.clone());
        }
    }
    used
}

fn fresh_binder(base: &str, used: &IndexSet<String>) -> String {
    if !used.contains(base) {
        return base.to_string();
    }
    let mut i = 0usize;
    loop {
        let cand = format!("{base}$b{i}");
        if !used.contains(&cand) {
            return cand;
        }
        i += 1;
    }
}

fn avoid_binder_collisions(law: &Law, used: &IndexSet<String>) -> Law {
    if law.forall.is_none() && law.keys.as_ref().is_none_or(|ks| ks.is_empty()) {
        return law.clone();
    }
    let mut u = used.clone();
    let mut ren = IndexMap::new();
    let new_forall = law.forall.as_ref().map(|f| {
        if u.contains(f) {
            let nf = fresh_binder(f, &u);
            u.insert(nf.clone());
            ren.insert(f.clone(), nf.clone());
            nf
        } else {
            u.insert(f.clone());
            f.clone()
        }
    });
    let new_keys = law.keys.as_ref().map(|ks| {
        ks.iter()
            .map(|k| {
                if u.contains(k) {
                    let nk = fresh_binder(k, &u);
                    u.insert(nk.clone());
                    ren.insert(k.clone(), nk.clone());
                    nk
                } else {
                    u.insert(k.clone());
                    k.clone()
                }
            })
            .collect::<Vec<_>>()
    });
    if ren.is_empty() {
        return law.clone();
    }
    let empty = IndexSet::new();
    Law {
        forall: new_forall,
        keys: new_keys,
        holds: rename_c(&law.holds, &ren, &empty),
        ..law.clone()
    }
}

fn prime_law_for_step(
    law: &Law,
    state_names: &IndexSet<String>,
    map_names: &IndexSet<String>,
    used: &IndexSet<String>,
) -> StepLaw {
    let clean_law = avoid_binder_collisions(law, used);
    fn rw_e(e: &E, states: &IndexSet<String>, maps: &IndexSet<String>) -> E {
        match e {
            E::Const { .. } => e.clone(),
            E::Var { name } => {
                if states.contains(name) {
                    E::var(format!("{name}'"))
                } else {
                    e.clone()
                }
            }
            E::Get { map, key } => {
                let mp = if maps.contains(map) {
                    format!("{map}'")
                } else {
                    map.clone()
                };
                E::get(mp, rw_e(key, states, maps))
            }
            E::Mul { k, a } => E::mul(*k, rw_e(a, states, maps)),
            E::Proj { k, a } => E::proj(*k, rw_e(a, states, maps)),
            E::Add { a, b } => E::add(rw_e(a, states, maps), rw_e(b, states, maps)),
            E::Sub { a, b } => E::sub(rw_e(a, states, maps), rw_e(b, states, maps)),
            E::Min { a, b } => E::min(rw_e(a, states, maps), rw_e(b, states, maps)),
            E::Max { a, b } => E::max(rw_e(a, states, maps), rw_e(b, states, maps)),
            E::Prod { a, b } => E::prod(rw_e(a, states, maps), rw_e(b, states, maps)),
            E::Tup { a, b } => E::tup(rw_e(a, states, maps), rw_e(b, states, maps)),
            E::If { c, then, els } => E::ite(
                rw_c(c, states, maps),
                rw_e(then, states, maps),
                rw_e(els, states, maps),
            ),
        }
    }
    fn rw_c(c: &C, states: &IndexSet<String>, maps: &IndexSet<String>) -> C {
        match c {
            C::Flag { .. } => c.clone(),
            C::Not { x } => C::not(rw_c(x, states, maps)),
            C::And { xs } => C::and(xs.iter().map(|y| rw_c(y, states, maps)).collect()),
            C::Or { xs } => C::or(xs.iter().map(|y| rw_c(y, states, maps)).collect()),
            C::Lt { a, b } => C::lt(rw_e(a, states, maps), rw_e(b, states, maps)),
            C::Le { a, b } => C::le(rw_e(a, states, maps), rw_e(b, states, maps)),
            C::Eq { a, b } => C::eq(rw_e(a, states, maps), rw_e(b, states, maps)),
            C::All {
                key,
                keys,
                c: body,
                witness,
                finite,
            } => C::All {
                key: key.clone(),
                keys: keys.clone(),
                c: Box::new(rw_c(body, states, maps)),
                witness: witness.as_ref().map(|w| Box::new(rw_e(w, states, maps))),
                finite: finite.clone(),
            },
        }
    }

    StepLaw {
        name: format!("preserve:{}", clean_law.name),
        when: None,
        then: rw_c(&clean_law.holds, state_names, map_names),
        forall: clean_law.forall,
        keys: clean_law.keys,
        steps: None,
    }
}

fn instantiate_law_at_zero(law: &Law) -> Option<Law> {
    let f = law.forall.as_ref()?;
    let mut sub = IndexMap::new();
    sub.insert(f.clone(), E::konst(0));
    if let Some(ks) = &law.keys {
        for k in ks {
            sub.insert(k.clone(), E::konst(0));
        }
    }
    fn sub_e(e: &E, m: &IndexMap<String, E>) -> E {
        match e {
            E::Const { .. } => e.clone(),
            E::Var { name } => m.get(name).cloned().unwrap_or_else(|| e.clone()),
            E::Get { map, key } => E::get(map.clone(), sub_e(key, m)),
            E::Mul { k, a } => E::mul(*k, sub_e(a, m)),
            E::Proj { k, a } => E::proj(*k, sub_e(a, m)),
            E::Add { a, b } => E::add(sub_e(a, m), sub_e(b, m)),
            E::Sub { a, b } => E::sub(sub_e(a, m), sub_e(b, m)),
            E::Min { a, b } => E::min(sub_e(a, m), sub_e(b, m)),
            E::Max { a, b } => E::max(sub_e(a, m), sub_e(b, m)),
            E::Prod { a, b } => E::prod(sub_e(a, m), sub_e(b, m)),
            E::Tup { a, b } => E::tup(sub_e(a, m), sub_e(b, m)),
            E::If { c, then, els } => E::ite(sub_c(c, m), sub_e(then, m), sub_e(els, m)),
        }
    }
    fn sub_c(c: &C, m: &IndexMap<String, E>) -> C {
        match c {
            C::Flag { .. } => c.clone(),
            C::Not { x } => C::not(sub_c(x, m)),
            C::And { xs } => C::and(xs.iter().map(|y| sub_c(y, m)).collect()),
            C::Or { xs } => C::or(xs.iter().map(|y| sub_c(y, m)).collect()),
            C::Lt { a, b } => C::lt(sub_e(a, m), sub_e(b, m)),
            C::Le { a, b } => C::le(sub_e(a, m), sub_e(b, m)),
            C::Eq { a, b } => C::eq(sub_e(a, m), sub_e(b, m)),
            C::All {
                key,
                keys,
                c: body,
                witness,
                finite,
            } => {
                let bound = c.bound_keys();
                let mut inner = IndexMap::new();
                for (k, v) in m {
                    if !bound.iter().any(|b| b == k) {
                        inner.insert(k.clone(), v.clone());
                    }
                }
                C::All {
                    key: key.clone(),
                    keys: keys.clone(),
                    c: Box::new(sub_c(body, &inner)),
                    witness: witness.as_ref().map(|w| Box::new(sub_e(w, &inner))),
                    finite: finite.clone(),
                }
            }
        }
    }
    Some(Law::new(format!("{}_at0", law.name), sub_c(&law.holds, &sub)))
}

struct NormEntry {
    name: String,
    machine: Machine,
    laws: Vec<Law>,
    #[allow(dead_code)]
    step_laws: Vec<StepLaw>,
}

/// Check a set of [`MachineEntry`] rules across a codebase for all 5 conflict classes:
/// 1. Schema/init/scalar-vs-map mismatches,
/// 2. Unsatisfiable joint `pre` or contradictory joint `laws`,
/// 3. Owicki–Gries pairwise cross-rule step interference,
/// 4. Cross-rule decision disagreements on shared flags,
/// 5. Cross-rule dead transitions (another rule's invariant permanently kills a live flag).
pub fn check_conflicts(
    entries: &[MachineEntry],
    opts: &CheckConflictsOptions,
) -> ConflictReport {
    let mut name_counts: IndexMap<String, usize> = IndexMap::new();
    let normalized: Vec<NormEntry> = entries
        .iter()
        .map(|e| {
            let count = name_counts.entry(e.name.clone()).or_insert(0);
            *count += 1;
            let name = if *count == 1 {
                e.name.clone()
            } else {
                format!("{}#{}", e.name, *count)
            };
            NormEntry {
                name,
                machine: rename_machine(&e.machine, &e.bindings),
                laws: e
                    .laws
                    .iter()
                    .map(|l| rename_law(l, &e.bindings))
                    .collect(),
                step_laws: e
                    .step_laws
                    .iter()
                    .map(|sl| rename_step_law(sl, &e.bindings))
                    .collect(),
            }
        })
        .collect();

    let mut schema_conflicts: Vec<SchemaConflict> = Vec::new();
    let mut satisfiability_conflicts: Vec<SatisfiabilityConflict> = Vec::new();
    let mut interference_conflicts: Vec<InterferenceConflict> = Vec::new();
    let mut decision_conflicts: Vec<DecisionConflict> = Vec::new();
    let mut dead_transition_conflicts: Vec<CrossDeadFlagConflict> = Vec::new();
    let mut all_interference_proved = true;
    let mut prove_opts = ProveOptions::default();

    // --- Pass 1: Schema, initial-state, and scalar/map compatibility ---
    if opts.check_schema {
        let mut scalar_owner: IndexMap<String, (String, E)> = IndexMap::new();
        let mut map_owner: IndexMap<String, (String, u64)> = IndexMap::new();

        for e in &normalized {
            for (s, init_e) in &e.machine.state {
                if let Some((map_rule, _)) = map_owner.get(s) {
                    schema_conflicts.push(SchemaConflict {
                        kind: SchemaConflictKind::ScalarMapCollision,
                        symbol: s.clone(),
                        rules: (map_rule.clone(), e.name.clone()),
                        detail: format!(
                            "\"{s}\" is a map in {map_rule} and a scalar state field in {}",
                            e.name
                        ),
                    });
                }
                if let Some((prev_rule, prev_init)) = scalar_owner.get(s) {
                    if prev_init != init_e {
                        schema_conflicts.push(SchemaConflict {
                            kind: SchemaConflictKind::InitMismatch,
                            symbol: s.clone(),
                            rules: (prev_rule.clone(), e.name.clone()),
                            detail: format!(
                                "shared scalar \"{s}\" starts at {prev_init:?} in {prev_rule} vs {init_e:?} in {}",
                                e.name
                            ),
                        });
                    }
                } else {
                    scalar_owner.insert(s.clone(), (e.name.clone(), init_e.clone()));
                }
            }

            if let Some(ms) = &e.machine.maps {
                for (mp, &init_v) in ms {
                    if let Some((sc_rule, _)) = scalar_owner.get(mp) {
                        schema_conflicts.push(SchemaConflict {
                            kind: SchemaConflictKind::ScalarMapCollision,
                            symbol: mp.clone(),
                            rules: (sc_rule.clone(), e.name.clone()),
                            detail: format!(
                                "\"{mp}\" is a scalar in {sc_rule} and a map in {}",
                                e.name
                            ),
                        });
                    }
                    if let Some((prev_rule, prev_init)) = map_owner.get(mp) {
                        if *prev_init != init_v {
                            schema_conflicts.push(SchemaConflict {
                                kind: SchemaConflictKind::InitMismatch,
                                symbol: mp.clone(),
                                rules: (prev_rule.clone(), e.name.clone()),
                                detail: format!(
                                    "shared map \"{mp}\" starts at default {prev_init} in {prev_rule} vs {init_v} in {}",
                                    e.name
                                ),
                            });
                        }
                    } else {
                        map_owner.insert(mp.clone(), (e.name.clone(), init_v));
                    }
                }
            }
        }
    }

    // --- Pass 2: Joint precondition & invariant satisfiability ---
    if opts.check_satisfiability && schema_conflicts.is_empty() {
        let mut all_params: IndexSet<String> = IndexSet::new();
        let mut pres: Vec<(String, C)> = Vec::new();
        for e in &normalized {
            for p in &e.machine.params {
                all_params.insert(p.clone());
            }
            if let Some(p) = &e.machine.pre {
                pres.push((e.name.clone(), p.clone()));
            }
        }

        if pres.len() >= 2 {
            let dummy = fresh_binder("z$sat", &all_params);
            let mut st = IndexMap::new();
            st.insert(dummy.clone(), E::konst(0));
            let mut step_st = IndexMap::new();
            step_st.insert(dummy, E::konst(0));
            let pre_machine = Machine {
                name: "joint-pre-check".into(),
                params: all_params.iter().cloned().collect(),
                inputs: Vec::new(),
                state: st,
                step: StepDef {
                    flags: None,
                    state: Some(step_st),
                    maps: None,
                },
                pre: Some(C::and(pres.iter().map(|(_, c)| c.clone()).collect())),
                ..Machine::default()
            };
            let v = prove_laws(
                &pre_machine,
                &[Law::new("joint-pre-unsat", false_c())],
                &mut prove_opts,
            );
            if v.proven && v.checked {
                satisfiability_conflicts.push(SatisfiabilityConflict {
                    kind: SatisfiabilityConflictKind::UnsatisfiablePre,
                    rules: pres.into_iter().map(|(r, _)| r).collect(),
                    proven: true,
                    checked: true,
                    detail: "combined parameter preconditions across rules are unsatisfiable"
                        .into(),
                });
            }
        }

        let all_rule_laws: Vec<(&str, &Law)> = normalized
            .iter()
            .flat_map(|e| e.laws.iter().map(move |l| (e.name.as_str(), l)))
            .collect();
        if all_rule_laws.len() >= 2 && satisfiability_conflicts.is_empty() {
            let mut all_state: IndexMap<String, E> = IndexMap::new();
            let mut all_step_state: IndexMap<String, E> = IndexMap::new();
            let mut all_maps: IndexMap<String, u64> = IndexMap::new();
            for e in &normalized {
                for s in e.machine.state.keys() {
                    if !all_params.contains(s) {
                        all_state.entry(s.clone()).or_insert_with(|| E::konst(0));
                        all_step_state
                            .entry(s.clone())
                            .or_insert_with(|| E::var(s));
                    }
                }
                if let Some(ms) = &e.machine.maps {
                    for (mp, &v) in ms {
                        all_maps.entry(mp.clone()).or_insert(v);
                    }
                }
            }
            if all_state.is_empty() {
                let mut used = all_params.clone();
                for mp in all_maps.keys() {
                    used.insert(mp.clone());
                }
                let dummy = fresh_binder("z$sat", &used);
                all_state.insert(dummy.clone(), E::konst(0));
                all_step_state.insert(dummy, E::konst(0));
            }
            let joint_pre = normalized
                .iter()
                .filter_map(|e| e.machine.pre.clone())
                .collect::<Vec<_>>();
            let mut sat_machine = Machine {
                name: "joint-laws-sat-check".into(),
                params: all_params.iter().cloned().collect(),
                inputs: Vec::new(),
                state: all_state,
                maps: (!all_maps.is_empty()).then_some(all_maps),
                step: StepDef {
                    flags: None,
                    state: Some(all_step_state),
                    maps: None,
                },
                pre: (!joint_pre.is_empty()).then(|| C::and(joint_pre)),
                ..Machine::default()
            };
            for (idx, &(_, law)) in all_rule_laws.iter().enumerate() {
                add_law_assumption(&mut sat_machine, law, "satlaw", idx);
                if let Some(inst0) = instantiate_law_at_zero(law) {
                    add_law_assumption(&mut sat_machine, &inst0, "satlaw0", idx);
                }
            }
            let unsat_sl = StepLaw {
                name: "joint-laws-unsat".into(),
                when: None,
                then: false_c(),
                forall: None,
                keys: None,
                steps: None,
            };
            let v = prove_step_laws(&sat_machine, &[], &[unsat_sl], &mut prove_opts);
            if v.proven && v.checked {
                let mut rule_set: IndexSet<String> = IndexSet::new();
                for &(r, _) in &all_rule_laws {
                    rule_set.insert(r.to_string());
                }
                satisfiability_conflicts.push(SatisfiabilityConflict {
                    kind: SatisfiabilityConflictKind::ContradictoryLaws,
                    rules: rule_set.into_iter().collect(),
                    proven: true,
                    checked: true,
                    detail: "combined invariants across rules are mutually contradictory (no state can satisfy all laws)".into(),
                });
            }
        }
    }

    // --- Pass 3: Owicki–Gries pairwise cross-rule step interference ---
    if opts.check_interference
        && schema_conflicts.is_empty()
        && satisfiability_conflicts.is_empty()
    {
        for (i, writer) in normalized.iter().enumerate() {
            let (mut_scalars, mut_maps) = mutated_symbols(&writer.machine);
            if mut_scalars.is_empty() && mut_maps.is_empty() {
                continue;
            }
            for (j, target) in normalized.iter().enumerate() {
                if i == j {
                    continue;
                }
                if target.laws.is_empty() {
                    continue;
                }

                let mut overlapping: Vec<(&Law, Vec<String>)> = Vec::new();
                for law in &target.laws {
                    let (law_scalars, law_maps) = symbols_in_law(law);
                    let mut shared: Vec<String> = law_scalars
                        .iter()
                        .filter(|s| mut_scalars.contains(*s))
                        .cloned()
                        .collect();
                    shared.extend(
                        law_maps
                            .iter()
                            .filter(|mp| mut_maps.contains(*mp))
                            .cloned(),
                    );
                    if !shared.is_empty() {
                        overlapping.push((law, shared));
                    }
                }
                if overlapping.is_empty() {
                    continue;
                }

                // Extend `writer.machine` with any extra read-only params, state, or maps from
                // `target.machine` (held constant by `writer`'s step).
                let mut ext_params: IndexSet<String> =
                    writer.machine.params.iter().cloned().collect();
                for p in &target.machine.params {
                    ext_params.insert(p.clone());
                }

                let mut ext_state = target.machine.state.clone();
                for (s, init_e) in &writer.machine.state {
                    ext_state.insert(s.clone(), init_e.clone());
                }
                let mut ext_maps = target.machine.maps.clone().unwrap_or_default();
                if let Some(wms) = &writer.machine.maps {
                    for (mp, &v) in wms {
                        ext_maps.insert(mp.clone(), v);
                    }
                }
                let mut ext_step_state = writer.machine.step.state.clone().unwrap_or_default();
                for s in ext_state.keys() {
                    ext_step_state
                        .entry(s.clone())
                        .or_insert_with(|| E::var(s));
                }

                let mut pre_parts = Vec::new();
                if let Some(p) = &writer.machine.pre {
                    pre_parts.push(p.clone());
                }
                if let Some(p) = &target.machine.pre {
                    pre_parts.push(p.clone());
                }
                let ext_pre = if pre_parts.is_empty() {
                    None
                } else if pre_parts.len() == 1 {
                    Some(pre_parts.remove(0))
                } else {
                    Some(C::and(pre_parts))
                };

                let og_machine = Machine {
                    name: format!("{} -> {}", writer.name, target.name),
                    params: ext_params.into_iter().collect(),
                    inputs: writer.machine.inputs.clone(),
                    state: ext_state.clone(),
                    maps: (!ext_maps.is_empty()).then_some(ext_maps.clone()),
                    input_maps: writer.machine.input_maps.clone(),
                    step: StepDef {
                        flags: writer.machine.step.flags.clone(),
                        state: Some(ext_step_state),
                        maps: writer.machine.step.maps.clone(),
                    },
                    pre: ext_pre,
                    assume: writer.machine.assume.clone(),
                    fns: writer.machine.fns.clone(),
                    facts: writer.machine.facts.clone(),
                    ..Machine::default()
                };

                let og_names = machine_names(&og_machine);
                let mut combined_laws: Vec<Law> = Vec::new();
                for l in &writer.laws {
                    let mut cl = avoid_binder_collisions(l, &og_names);
                    cl.name = format!("w:{}", cl.name);
                    combined_laws.push(cl);
                }
                for l in &target.laws {
                    let mut cl = avoid_binder_collisions(l, &og_names);
                    cl.name = format!("t:{}", cl.name);
                    combined_laws.push(cl);
                }

                // Fast path: prove all combined laws inductively in one kernel call.
                let joint_check = prove_laws(&og_machine, &combined_laws, &mut prove_opts);
                if joint_check.proven && joint_check.checked {
                    continue;
                }

                // Pinpoint each individual overlapping target law using an exact 1-step
                // Owicki-Gries check machine: assume writer.laws ∧ target.laws in pre-state,
                // verify writer's step preserves `law` in post-state.
                let mut og_step_machine = og_machine.clone();
                for (idx, l) in writer.laws.iter().chain(target.laws.iter()).enumerate() {
                    add_law_assumption(&mut og_step_machine, l, "og", idx);
                }
                let og_step_names = machine_names(&og_step_machine);
                let ext_state_set: IndexSet<String> = ext_state.keys().cloned().collect();
                let ext_map_set: IndexSet<String> = ext_maps.keys().cloned().collect();

                for (law, shared) in overlapping {
                    let single_step =
                        prime_law_for_step(law, &ext_state_set, &ext_map_set, &og_step_names);
                    let per_law = prove_step_laws(
                        &og_step_machine,
                        &[],
                        &[single_step],
                        &mut prove_opts,
                    );
                    if per_law.proven && per_law.checked {
                        continue;
                    }
                    all_interference_proved = false;
                    let witness = per_law.witness.or_else(|| joint_check.witness.clone());
                    interference_conflicts.push(InterferenceConflict {
                        writer: writer.name.clone(),
                        target: target.name.clone(),
                        law: law.name.clone(),
                        shared_symbols: shared.clone(),
                        witness,
                        detail: format!(
                            "{}'s step can break {}'s law \"{}\" via shared {}",
                            writer.name,
                            target.name,
                            law.name,
                            shared.join(", ")
                        ),
                    });
                }
            }
        }
    }

    // --- Pass 4: Cross-rule decision consistency on shared flags ---
    if opts.check_decisions && schema_conflicts.is_empty() {
        let mut rules_with_flag: IndexMap<String, Vec<usize>> = IndexMap::new();
        for (idx, e) in normalized.iter().enumerate() {
            if let Some(fs) = &e.machine.step.flags {
                for flag in fs.keys() {
                    if !opts.compare_flags.is_empty()
                        && !opts.compare_flags.iter().any(|cf| cf == flag)
                    {
                        continue;
                    }
                    rules_with_flag.entry(flag.clone()).or_default().push(idx);
                }
            }
        }

        for (flag, list) in rules_with_flag {
            if list.len() < 2 {
                continue;
            }
            for ai in 0..list.len() {
                for bi in (ai + 1)..list.len() {
                    let a = &normalized[list[ai]];
                    let b = &normalized[list[bi]];

                    let mut a_states: Vec<&String> = a.machine.state.keys().collect();
                    let mut b_states: Vec<&String> = b.machine.state.keys().collect();
                    a_states.sort();
                    b_states.sort();
                    let same_scalars = a_states == b_states;
                    let no_maps = a.machine.maps.as_ref().is_none_or(|m| m.is_empty())
                        && b.machine.maps.as_ref().is_none_or(|m| m.is_empty());

                    let mut state_map = IndexMap::new();
                    if same_scalars && no_maps {
                        for s in a.machine.state.keys() {
                            state_map.insert(s.clone(), E::var(s));
                        }
                    }

                    let diff_opts = DiffOptions {
                        compare_flag_old: flag.clone(),
                        compare_flag_new: flag.clone(),
                        old_laws: a.laws.clone(),
                        state_map,
                        prove_opts: prove_opts.clone(),
                    };
                    let diff = diff_rules(&a.machine, &b.machine, &diff_opts);
                    if diff.classification != DiffKind::Equivalent {
                        decision_conflicts.push(DecisionConflict {
                            flag: flag.clone(),
                            rules: (a.name.clone(), b.name.clone()),
                            diff,
                        });
                    }
                }
            }
        }
    }

    // --- Pass 5: Cross-rule dead-flag / disabled-transition audit ---
    if opts.check_cross_dead_flags
        && schema_conflicts.is_empty()
        && satisfiability_conflicts.is_empty()
    {
        for (i, other) in normalized.iter().enumerate() {
            if other.laws.is_empty() {
                continue;
            }
            for (j, target) in normalized.iter().enumerate() {
                if i == j {
                    continue;
                }
                let Some(flags) = &target.machine.step.flags else {
                    continue;
                };
                if flags.is_empty() {
                    continue;
                }

                let t_params: IndexSet<&str> =
                    target.machine.params.iter().map(|s| s.as_str()).collect();
                let t_scalars: IndexSet<&str> =
                    target.machine.state.keys().map(|s| s.as_str()).collect();
                let t_maps: IndexSet<&str> = target
                    .machine
                    .maps
                    .as_ref()
                    .map(|ms| ms.keys().map(|s| s.as_str()).collect())
                    .unwrap_or_default();

                let applicable: Vec<&Law> = other
                    .laws
                    .iter()
                    .filter(|law| {
                        let (l_scalars, l_maps) = symbols_in_law(law);
                        l_scalars
                            .iter()
                            .all(|s| t_params.contains(s.as_str()) || t_scalars.contains(s.as_str()))
                            && l_maps.iter().all(|mp| t_maps.contains(mp.as_str()))
                    })
                    .collect();
                if applicable.is_empty() {
                    continue;
                }

                for flag in flags.keys() {
                    let own_sl = StepLaw {
                        name: format!("own-dead:{flag}"),
                        when: Some(StepWhen::One(C::flag(flag))),
                        then: false_c(),
                        forall: None,
                        keys: None,
                        steps: None,
                    };
                    let own_dead = prove_step_laws(
                        &target.machine,
                        &target.laws,
                        &[own_sl],
                        &mut prove_opts,
                    );
                    if own_dead.proven && own_dead.checked {
                        continue;
                    }

                    let mut constrained = target.machine.clone();
                    for (idx, law) in applicable.iter().enumerate() {
                        add_law_assumption(&mut constrained, law, "xdead", idx);
                    }
                    let cross_sl = StepLaw {
                        name: format!("cross-dead:{flag}"),
                        when: Some(StepWhen::One(C::flag(flag))),
                        then: false_c(),
                        forall: None,
                        keys: None,
                        steps: None,
                    };
                    let cross_dead = prove_step_laws(
                        &constrained,
                        &target.laws,
                        &[cross_sl],
                        &mut prove_opts,
                    );
                    if cross_dead.proven && cross_dead.checked {
                        dead_transition_conflicts.push(CrossDeadFlagConflict {
                            flag: flag.clone(),
                            disabled_rule: target.name.clone(),
                            disabled_by: other.name.clone(),
                            proven_unreachable: true,
                        });
                    }
                }
            }
        }
    }

    let conflict_free = schema_conflicts.is_empty()
        && satisfiability_conflicts.is_empty()
        && interference_conflicts.is_empty()
        && decision_conflicts.is_empty()
        && dead_transition_conflicts.is_empty();
    let proven_conflict_free = conflict_free && all_interference_proved;

    ConflictReport {
        conflict_free,
        proven_conflict_free,
        checked: proven_conflict_free,
        schema_conflicts,
        satisfiability_conflicts,
        interference_conflicts,
        decision_conflicts,
        dead_transition_conflicts,
    }
}
