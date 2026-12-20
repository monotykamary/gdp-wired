//! Concurrent & distributed environment lifting (`IsolationLevel`, `EnvSpec`, `in_env`)
//! matching `core/system.ts`.

use gdp_wired_ir::{C, E, Machine, MapUpdate, StepDef};
use gdp_wired_kernel::{Subst, kernel_true_c, subst_c, subst_e};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

/// Transaction isolation level modeled by `in_env`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum IsolationLevel {
    Atomic,
    Serializable,
    ReadCommitted,
    Snapshot,
    RepeatableRead,
}

/// Environment specification for lifting a single-call handler into a concurrent multi-call model.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnvSpec {
    pub isolation: IsolationLevel,
    pub keys_expire: bool,
    pub retries: bool,
    pub object_per_call: bool,
}

impl Default for EnvSpec {
    fn default() -> Self {
        Self {
            isolation: IsolationLevel::Atomic,
            keys_expire: false,
            retries: false,
            object_per_call: false,
        }
    }
}

#[derive(Clone, Debug)]
struct ReadSite {
    map: String,
    key: E,
    expr: E,
}

fn collect_read_sites_e(
    e: &E,
    stores: &HashSet<String>,
    sites: &mut Vec<ReadSite>,
    seen: &mut HashMap<String, usize>,
) {
    match e {
        E::Get { map, key } => {
            collect_read_sites_e(key, stores, sites, seen);
            if stores.contains(map) {
                let id = serde_json::to_string(e).unwrap_or_default();
                if let std::collections::hash_map::Entry::Vacant(ent) = seen.entry(id) {
                    let idx = sites.len();
                    ent.insert(idx);
                    sites.push(ReadSite {
                        map: map.clone(),
                        key: (**key).clone(),
                        expr: e.clone(),
                    });
                }
            }
        }
        E::Var { .. } | E::Const { .. } => {}
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            collect_read_sites_e(a, stores, sites, seen);
            collect_read_sites_e(b, stores, sites, seen);
        }
        E::Mul { a, .. } | E::Proj { a, .. } => collect_read_sites_e(a, stores, sites, seen),
        E::If { c, then, els } => {
            collect_read_sites_c(c, stores, sites, seen);
            collect_read_sites_e(then, stores, sites, seen);
            collect_read_sites_e(els, stores, sites, seen);
        }
    }
}

fn collect_read_sites_c(
    c: &C,
    stores: &HashSet<String>,
    sites: &mut Vec<ReadSite>,
    seen: &mut HashMap<String, usize>,
) {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            collect_read_sites_e(a, stores, sites, seen);
            collect_read_sites_e(b, stores, sites, seen);
        }
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                collect_read_sites_c(x, stores, sites, seen);
            }
        }
        C::Not { x } => collect_read_sites_c(x, stores, sites, seen),
        C::Flag { .. } | C::All { .. } => {}
    }
}

fn sigma_e(e: &E, inputs: &HashSet<String>, seen: &HashMap<String, usize>) -> E {
    match e {
        E::Var { name } => {
            if inputs.contains(name) {
                E::var(format!("in${name}"))
            } else {
                e.clone()
            }
        }
        E::Const { .. } => e.clone(),
        E::Get { map, key } => {
            let id = serde_json::to_string(e).unwrap_or_default();
            if let Some(&idx) = seen.get(&id) {
                E::var(format!("rd${idx}"))
            } else {
                E::get(map.clone(), sigma_e(key, inputs, seen))
            }
        }
        E::If { c, then, els } => E::ite(
            sigma_c(c, inputs, seen),
            sigma_e(then, inputs, seen),
            sigma_e(els, inputs, seen),
        ),
        E::Mul { k, a } => E::mul(*k, sigma_e(a, inputs, seen)),
        E::Proj { k, a } => E::proj(*k, sigma_e(a, inputs, seen)),
        E::Add { a, b } => E::add(sigma_e(a, inputs, seen), sigma_e(b, inputs, seen)),
        E::Sub { a, b } => E::sub(sigma_e(a, inputs, seen), sigma_e(b, inputs, seen)),
        E::Min { a, b } => E::min(sigma_e(a, inputs, seen), sigma_e(b, inputs, seen)),
        E::Max { a, b } => E::max(sigma_e(a, inputs, seen), sigma_e(b, inputs, seen)),
        E::Prod { a, b } => E::prod(sigma_e(a, inputs, seen), sigma_e(b, inputs, seen)),
        E::Tup { a, b } => E::tup(sigma_e(a, inputs, seen), sigma_e(b, inputs, seen)),
    }
}

fn sigma_c(c: &C, inputs: &HashSet<String>, seen: &HashMap<String, usize>) -> C {
    match c {
        C::Lt { a, b } => C::lt(sigma_e(a, inputs, seen), sigma_e(b, inputs, seen)),
        C::Le { a, b } => C::le(sigma_e(a, inputs, seen), sigma_e(b, inputs, seen)),
        C::Eq { a, b } => C::eq(sigma_e(a, inputs, seen), sigma_e(b, inputs, seen)),
        C::And { xs } => C::and(xs.iter().map(|x| sigma_c(x, inputs, seen)).collect()),
        C::Or { xs } => C::or(xs.iter().map(|x| sigma_c(x, inputs, seen)).collect()),
        C::Not { x } => C::not(sigma_c(x, inputs, seen)),
        C::Flag { .. } | C::All { .. } => c.clone(),
    }
}

enum WriteCond {
    Never,
    Always,
    When(C),
}

fn writes_when(v: &E, cell: &E) -> WriteCond {
    if v == cell {
        return WriteCond::Never;
    }
    if let E::If { c, then, els } = v {
        let a = writes_when(then, cell);
        let b = writes_when(els, cell);
        match (a, b) {
            (WriteCond::Always, WriteCond::Always) => WriteCond::Always,
            (WriteCond::Never, WriteCond::Never) => WriteCond::Never,
            (wa, wb) => {
                let mut parts = Vec::new();
                match wa {
                    WriteCond::Never => {}
                    WriteCond::Always => parts.push((**c).clone()),
                    WriteCond::When(ca) => parts.push(C::and(vec![(**c).clone(), ca])),
                }
                match wb {
                    WriteCond::Never => {}
                    WriteCond::Always => parts.push(C::not((**c).clone())),
                    WriteCond::When(cb) => parts.push(C::and(vec![C::not((**c).clone()), cb])),
                }
                if parts.is_empty() {
                    WriteCond::Never
                } else if parts.len() == 1 {
                    WriteCond::When(parts.pop().unwrap())
                } else {
                    WriteCond::When(C::or(parts))
                }
            }
        }
    } else {
        WriteCond::Always
    }
}

/// Splits an atomic handler machine `m` into a multi-step transaction machine at `level`
/// (`ReadCommitted` or `Snapshot`/`RepeatableRead`).
fn split_isolation(m: &Machine, level: IsolationLevel) -> Machine {
    let is_snap = matches!(
        level,
        IsolationLevel::Snapshot | IsolationLevel::RepeatableRead
    );
    let is_rc = matches!(level, IsolationLevel::ReadCommitted);
    if !is_snap && !is_rc {
        return m.clone();
    }

    let stores: HashSet<String> = m
        .maps
        .as_ref()
        .map(|ms| ms.keys().cloned().collect())
        .unwrap_or_default();
    let inputs_set: HashSet<String> = m.inputs.iter().cloned().collect();

    let mut sites: Vec<ReadSite> = Vec::new();
    let mut seen: HashMap<String, usize> = HashMap::new();

    if let Some(fs) = &m.step.flags {
        for c in fs.values() {
            collect_read_sites_c(c, &stores, &mut sites, &mut seen);
        }
    }
    if let Some(st) = &m.step.state {
        for e in st.values() {
            collect_read_sites_e(e, &stores, &mut sites, &mut seen);
        }
    }
    let mut point_writes: Vec<(String, E, E)> = Vec::new();
    if let Some(ms) = &m.step.maps {
        for (mp, w) in ms {
            if let MapUpdate::Point { key, value } = w {
                collect_read_sites_e(key, &stores, &mut sites, &mut seen);
                collect_read_sites_e(value, &stores, &mut sites, &mut seen);
                if is_snap {
                    let cell = E::get(mp.clone(), key.clone());
                    collect_read_sites_e(&cell, &stores, &mut sites, &mut seen);
                }
                point_writes.push((mp.clone(), key.clone(), value.clone()));
            }
        }
    }
    if let Some(a) = &m.assume {
        collect_read_sites_c(a, &stores, &mut sites, &mut seen);
    }

    let r = sites.len();
    let commit_pc: u64 = if is_snap { 1 } else { (r as u64) + 1 };
    let done_pc: u64 = commit_pc + 1;
    let at_pc = |k: u64| C::eq(E::var("pc$"), E::konst(k));

    let valid_opt: Option<C> = if is_snap {
        let mut checks = Vec::new();
        for (mp, wk, wv) in &point_writes {
            let orig_cell = E::get(mp.clone(), wk.clone());
            let wc = writes_when(wv, &orig_cell);
            let cur_cell = E::get(mp.clone(), sigma_e(wk, &inputs_set, &seen));
            let was_cell = sigma_e(&orig_cell, &inputs_set, &seen);
            match wc {
                WriteCond::Never => {}
                WriteCond::Always => checks.push(C::eq(cur_cell, was_cell)),
                WriteCond::When(on) => checks.push(C::or(vec![
                    C::not(sigma_c(&on, &inputs_set, &seen)),
                    C::eq(cur_cell, was_cell),
                ])),
            }
        }
        Some(if checks.is_empty() {
            kernel_true_c()
        } else {
            C::and(checks)
        })
    } else {
        None
    };

    let commits = match &valid_opt {
        Some(v) => C::and(vec![at_pc(commit_pc), v.clone()]),
        None => at_pc(commit_pc),
    };

    // Initial state
    let mut state = m.state.clone();
    state.insert("pc$".to_string(), E::konst(0));
    for inp in &m.inputs {
        state.insert(format!("in${inp}"), E::konst(0));
    }
    for j in 0..r {
        state.insert(format!("rd${j}"), E::konst(0));
    }
    if is_snap {
        state.insert("aborted$".to_string(), E::konst(0));
    }

    // pc$ transition
    let mut pc_reads = E::var("pc$");
    if !is_snap {
        for j in (1..=r as u64).rev() {
            pc_reads = E::ite(at_pc(j), E::konst(j + 1), pc_reads);
        }
    }
    let pc_after_0 = if is_snap || r == 0 {
        commit_pc
    } else {
        1
    };
    let pc_next = E::ite(
        at_pc(0),
        E::konst(pc_after_0),
        E::ite(at_pc(commit_pc), E::konst(done_pc), pc_reads),
    );

    let mut step_state = IndexMap::new();
    step_state.insert("pc$".to_string(), pc_next);
    for inp in &m.inputs {
        let in_var = format!("in${inp}");
        step_state.insert(
            in_var.clone(),
            E::ite(at_pc(0), E::var(inp.clone()), E::var(in_var)),
        );
    }
    for (j, site) in sites.iter().enumerate() {
        let rd_var = format!("rd${j}");
        let read_pc = if is_snap { 0 } else { (j as u64) + 1 };
        let read_expr = if is_snap {
            site.expr.clone()
        } else {
            E::get(site.map.clone(), sigma_e(&site.key, &inputs_set, &seen))
        };
        step_state.insert(
            rd_var.clone(),
            E::ite(at_pc(read_pc), read_expr, E::var(rd_var)),
        );
    }
    if let Some(orig_st) = &m.step.state {
        for (s, expr) in orig_st {
            step_state.insert(
                s.clone(),
                E::ite(
                    commits.clone(),
                    sigma_e(expr, &inputs_set, &seen),
                    E::var(s.clone()),
                ),
            );
        }
    }
    if let Some(valid) = &valid_opt {
        step_state.insert(
            "aborted$".to_string(),
            E::ite(
                at_pc(commit_pc),
                E::ite(valid.clone(), E::konst(0), E::konst(1)),
                E::var("aborted$"),
            ),
        );
    }

    // Step maps
    let mut step_maps = IndexMap::new();
    for (mp, wk, wv) in &point_writes {
        let orig_cell = E::get(mp.clone(), wk.clone());
        let wc = writes_when(wv, &orig_cell);
        let sk = sigma_e(wk, &inputs_set, &seen);
        let sv = sigma_e(wv, &inputs_set, &seen);
        let write_val = match wc {
            WriteCond::Never => E::get(mp.clone(), sk.clone()),
            WriteCond::Always => E::ite(commits.clone(), sv, E::get(mp.clone(), sk.clone())),
            WriteCond::When(on) => E::ite(
                C::and(vec![commits.clone(), sigma_c(&on, &inputs_set, &seen)]),
                sv,
                E::get(mp.clone(), sk.clone()),
            ),
        };
        step_maps.insert(
            mp.clone(),
            MapUpdate::Point {
                key: sk,
                value: write_val,
            },
        );
    }

    let step_flags = m.step.flags.as_ref().map(|fs| {
        fs.iter()
            .map(|(f, c)| (f.clone(), sigma_c(c, &inputs_set, &seen)))
            .collect()
    });

    let assume = m
        .assume
        .as_ref()
        .map(|a| C::or(vec![C::not(at_pc(0)), a.clone()]));

    let label = match level {
        IsolationLevel::ReadCommitted => "read committed",
        IsolationLevel::Snapshot => "snapshot",
        IsolationLevel::RepeatableRead => "repeatable read",
        _ => "atomic",
    };

    Machine {
        name: format!("{} ({label})", m.name),
        params: m.params.clone(),
        inputs: m.inputs.clone(),
        state,
        maps: m.maps.clone(),
        step: StepDef {
            flags: step_flags,
            state: Some(step_state),
            maps: (!step_maps.is_empty()).then_some(step_maps),
        },
        pre: m.pre.clone(),
        assume,
        fns: m.fns.clone(),
        facts: m.facts.clone(),
        ..Machine::default()
    }
}

/// Lifts every constant-initialized local scalar in `locals` into a map keyed by process id `pid`
/// (matching `core/system.ts::lift`), keeping shared scalars and shared store maps untouched.
fn lift_to_processes(m: &Machine, pid: &str, locals: &HashSet<String>) -> Machine {
    let mut sub_vars = IndexMap::new();
    let mut lifted_maps: IndexMap<String, u64> = m.maps.clone().unwrap_or_default();
    let mut kept_state = IndexMap::new();

    for (s, init_e) in &m.state {
        if locals.contains(s) {
            if let E::Const { value } = init_e {
                sub_vars.insert(s.clone(), E::get(s.clone(), E::var(pid)));
                lifted_maps.insert(s.clone(), *value);
                continue;
            }
        }
        kept_state.insert(s.clone(), init_e.clone());
    }

    let sub = Subst::vars_only(sub_vars);
    let mut inputs = m.inputs.clone();
    if !inputs.iter().any(|i| i == pid) {
        inputs.push(pid.to_string());
    }

    let step_flags = m.step.flags.as_ref().map(|fs| {
        fs.iter()
            .map(|(f, c)| (f.clone(), subst_c(c, &sub)))
            .collect()
    });
    let mut step_state = IndexMap::new();
    let mut step_maps: IndexMap<String, MapUpdate> = m
        .step
        .maps
        .as_ref()
        .map(|ms| {
            ms.iter()
                .map(|(mp, w)| {
                    let nw = match w {
                        MapUpdate::Point { key, value } => MapUpdate::Point {
                            key: subst_e(key, &sub),
                            value: subst_e(value, &sub),
                        },
                        MapUpdate::Each { each, value } => MapUpdate::Each {
                            each: each.clone(),
                            value: subst_e(value, &sub),
                        },
                    };
                    (mp.clone(), nw)
                })
                .collect()
        })
        .unwrap_or_default();

    if let Some(orig_st) = &m.step.state {
        for (s, expr) in orig_st {
            let se = subst_e(expr, &sub);
            if sub.vars.contains_key(s) {
                step_maps.insert(
                    s.clone(),
                    MapUpdate::Point {
                        key: E::var(pid),
                        value: se,
                    },
                );
            } else {
                step_state.insert(s.clone(), se);
            }
        }
    }

    Machine {
        name: m.name.clone(),
        params: m.params.clone(),
        inputs,
        state: kept_state,
        maps: (!lifted_maps.is_empty()).then_some(lifted_maps),
        step: StepDef {
            flags: step_flags,
            state: (!step_state.is_empty()).then_some(step_state),
            maps: (!step_maps.is_empty()).then_some(step_maps),
        },
        pre: m.pre.clone(),
        assume: m.assume.as_ref().map(|c| subst_c(c, &sub)),
        fns: m.fns.clone(),
        facts: m.facts.clone(),
        ..Machine::default()
    }
}

/// Adds a key-expiry environment action (`act$ = 1` resets `key$` in every store map back to its
/// initial default value; `act$ = 0` runs the handler).
fn add_key_expiry(m: &Machine, store_maps: &IndexMap<String, u64>) -> Machine {
    if store_maps.is_empty() {
        return m.clone();
    }
    let act = "act$";
    let key = "key$";
    let is_handler = C::eq(E::var(act), E::konst(0));
    let is_expire = C::eq(E::var(act), E::konst(1));

    let mut inputs = vec![act.to_string(), key.to_string()];
    for i in &m.inputs {
        if !inputs.contains(i) {
            inputs.push(i.clone());
        }
    }

    let step_state = m.step.state.as_ref().map(|st| {
        st.iter()
            .map(|(s, expr)| (s.clone(), E::ite(is_handler.clone(), expr.clone(), E::var(s.clone()))))
            .collect()
    });

    let mut step_maps: IndexMap<String, MapUpdate> = IndexMap::new();
    let all_maps: IndexMap<String, u64> = m.maps.clone().unwrap_or_default();
    for (mp, &init_v) in &all_maps {
        let orig_w = m.step.maps.as_ref().and_then(|sm| sm.get(mp));
        let expires_here = store_maps.contains_key(mp);
        match (orig_w, expires_here) {
            (None, false) => {}
            (None, true) => {
                step_maps.insert(
                    mp.clone(),
                    MapUpdate::Point {
                        key: E::var(key),
                        value: E::ite(
                            is_expire.clone(),
                            E::konst(init_v),
                            E::get(mp.clone(), E::var(key)),
                        ),
                    },
                );
            }
            (Some(MapUpdate::Point { key: wk, value: wv }), false) => {
                step_maps.insert(
                    mp.clone(),
                    MapUpdate::Point {
                        key: wk.clone(),
                        value: E::ite(is_handler.clone(), wv.clone(), E::get(mp.clone(), wk.clone())),
                    },
                );
            }
            (Some(MapUpdate::Point { key: wk, value: wv }), true) => {
                let k_out = E::ite(is_handler.clone(), wk.clone(), E::var(key));
                let v_out = E::ite(
                    is_handler.clone(),
                    wv.clone(),
                    E::ite(
                        is_expire.clone(),
                        E::konst(init_v),
                        E::get(mp.clone(), k_out.clone()),
                    ),
                );
                step_maps.insert(
                    mp.clone(),
                    MapUpdate::Point {
                        key: k_out,
                        value: v_out,
                    },
                );
            }
            (Some(MapUpdate::Each { each, value }), false) => {
                step_maps.insert(
                    mp.clone(),
                    MapUpdate::Each {
                        each: each.clone(),
                        value: E::ite(
                            is_handler.clone(),
                            value.clone(),
                            E::get(mp.clone(), E::var(each.clone())),
                        ),
                    },
                );
            }
            (Some(MapUpdate::Each { each, value }), true) => {
                let old_cell = E::get(mp.clone(), E::var(each.clone()));
                let exp_cell = E::ite(
                    C::eq(E::var(each.clone()), E::var(key)),
                    E::konst(init_v),
                    old_cell,
                );
                step_maps.insert(
                    mp.clone(),
                    MapUpdate::Each {
                        each: each.clone(),
                        value: E::ite(is_handler.clone(), value.clone(), exp_cell),
                    },
                );
            }
        }
    }

    let mut assume_parts = vec![C::le(E::var(act), E::konst(1))];
    if let Some(a) = &m.assume {
        assume_parts.push(C::or(vec![C::not(is_handler), a.clone()]));
    }

    Machine {
        name: format!("{} (+expiry)", m.name),
        params: m.params.clone(),
        inputs,
        state: m.state.clone(),
        maps: m.maps.clone(),
        step: StepDef {
            flags: m.step.flags.clone(),
            state: step_state,
            maps: (!step_maps.is_empty()).then_some(step_maps),
        },
        pre: m.pre.clone(),
        assume: Some(C::and(assume_parts)),
        fns: m.fns.clone(),
        facts: m.facts.clone(),
        ..Machine::default()
    }
}

/// Lifts a single-call handler `Machine` into a concurrent multi-call environment model
/// according to `env` (isolation level, key expiry, retries, and per-call object isolation),
/// matching `core/system.ts::inEnv`.
pub fn in_env(m: &Machine, env: &EnvSpec) -> Machine {
    let orig_stores: IndexMap<String, u64> = m.maps.clone().unwrap_or_default();
    let split = !matches!(
        env.isolation,
        IsolationLevel::Atomic | IsolationLevel::Serializable
    );

    // 1. Split atomic step into multi-step transaction if ReadCommitted or Snapshot/RepeatableRead
    let mut cur = split_isolation(m, env.isolation);

    // 2. Lift per-call local scalars into maps keyed by process id `p$`
    let mut locals: HashSet<String> = HashSet::new();
    if split {
        locals.insert("pc$".to_string());
        locals.insert("aborted$".to_string());
        for s in cur.state.keys() {
            if s.starts_with("in$") || s.starts_with("rd$") {
                locals.insert(s.clone());
            }
        }
    }
    if env.object_per_call {
        for s in m.state.keys() {
            locals.insert(s.clone());
        }
    }
    if split || env.object_per_call || env.retries {
        cur = lift_to_processes(&cur, "p$", &locals);
    }

    // 3. Add key expiry environment transitions if enabled
    if env.keys_expire {
        cur = add_key_expiry(&cur, &orig_stores);
    }

    cur
}
