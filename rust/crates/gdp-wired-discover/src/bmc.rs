//! Bounded Model Checking (symbolic unrolling + concrete replay confirmation).
//!
//! Nothing here is trusted: every returned `BoundedRun` is replayed from `init_state` through
//! `allowed` and `step_state` and confirmed to satisfy `eval_law == Ok(false)`.

use crate::util::inline_flag_map;
use gdp_wired_ir::{
    C, E, Env, Goal, Instances, Law, Machine, MapUpdate, Request, State, StepLaw, StepWhen,
    WorkBudget, allowed, eval_law, init_state, step_state,
};
use gdp_wired_kernel::{
    MapSubst, Path, Subst, kernel_true_c, obligations, plain_of, state_name, step_law_obligations,
    subst_c, subst_e,
};
use gdp_wired_solver::{
    CdclOptions, CdclOutcome, ProveOptions, ProveOutcome, grow, grow_cdcl_with_dag,
};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// A concrete counterexample trace discovered by bounded model checking and confirmed by replay.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BoundedRun {
    pub depth: usize,
    pub params: Env,
    pub trace: Vec<Request>,
    pub final_state: State,
}

/// Configuration for `find_bounded_run`.
#[derive(Clone, Debug)]
pub struct BmcOptions {
    pub max_depth: usize,
    pub budget: WorkBudget,
}

impl Default for BmcOptions {
    fn default() -> Self {
        Self {
            max_depth: 16,
            budget: WorkBudget::new(20_000_000),
        }
    }
}

/// Extracts `(params, trace)` from a solver witness for a `k`-step BMC goal.
fn witness_to_run(m: &Machine, witness: &BTreeMap<String, i64>, k: usize) -> (Env, Vec<Request>) {
    let val = |name: &str| -> u64 { witness.get(name).copied().unwrap_or(0).max(0) as u64 };
    let mut params = Env::new();
    for p in &m.params {
        params.insert(p.clone(), val(p));
    }
    let mut trace = Vec::with_capacity(k);
    for step_idx in 0..k {
        let mut req = Request::default();
        for inp in &m.inputs {
            let key = if step_idx == 0 {
                inp.clone()
            } else {
                format!("{inp}@{}", step_idx + 1)
            };
            req.scalars.insert(inp.clone(), val(&key));
        }
        trace.push(req);
    }
    (params, trace)
}

/// Replays `(params, trace)` concretely on `m` and returns a confirmed `BoundedRun` if `target`
/// evaluates to `false` at any reached state.
pub fn confirm_bounded_run(
    m: &Machine,
    target: &Law,
    params: Env,
    trace: Vec<Request>,
) -> Option<BoundedRun> {
    let mut st = init_state(m, &params).ok()?;
    if matches!(eval_law(target, &params, &st, m), Ok(false)) {
        return Some(BoundedRun {
            depth: 0,
            params,
            trace: Vec::new(),
            final_state: st,
        });
    }
    for (idx, req) in trace.iter().enumerate() {
        if !matches!(allowed(m, &params, &st, req), Ok(true)) {
            return None;
        }
        let (next, _) = step_state(m, &params, &st, req).ok()?;
        st = next;
        if matches!(eval_law(target, &params, &st, m), Ok(false)) {
            return Some(BoundedRun {
                depth: idx + 1,
                params,
                trace: trace[..=idx].to_vec(),
                final_state: st,
            });
        }
    }
    None
}

/// Builds a direct `k`-step symbolic unrolling goal from `init` (also handling maps initialized
/// to their constant defaults).
fn build_direct_unroll_goal(m: &Machine, target: &Law, k: usize) -> Goal {
    let mut hyps = Vec::new();
    if let Some(pre) = &m.pre {
        hyps.push(pre.clone());
    }
    let flags = inline_flag_map(m);
    let mut cur_vars: IndexMap<String, E> = m.state.clone();
    let mut cur_maps: IndexMap<String, MapSubst> = IndexMap::new();
    if let Some(ms) = &m.maps {
        for (mp, &init_v) in ms {
            cur_maps.insert(mp.clone(), MapSubst::const_val(init_v));
        }
    }

    for j in 1..=k {
        let mut step_vars = cur_vars.clone();
        for inp in &m.inputs {
            let in_name = if j == 1 {
                inp.clone()
            } else {
                format!("{inp}@{j}")
            };
            step_vars.insert(inp.clone(), E::var(in_name));
        }
        let sub_no_flags = Subst {
            vars: step_vars.clone(),
            maps: cur_maps.clone(),
            flags: IndexMap::new(),
        };
        let inlined_step_flags: IndexMap<String, C> = flags
            .iter()
            .map(|(fnm, fc)| (fnm.clone(), subst_c(fc, &sub_no_flags)))
            .collect();
        let sub = Subst {
            vars: step_vars,
            maps: cur_maps.clone(),
            flags: inlined_step_flags,
        };
        if let Some(assume) = &m.assume {
            hyps.push(subst_c(assume, &sub));
        }
        let mut next_vars = cur_vars.clone();
        if let Some(st_upd) = &m.step.state {
            for (s, expr) in st_upd {
                let rhs = subst_e(expr, &sub);
                if j < k {
                    let sn = state_name(s, j);
                    hyps.push(C::eq(E::var(sn.clone()), rhs));
                    next_vars.insert(s.clone(), E::var(sn));
                } else {
                    next_vars.insert(s.clone(), rhs);
                }
            }
        }
        let mut next_maps = cur_maps.clone();
        if let Some(mp_upd) = &m.step.maps {
            for (mp, w) in mp_upd {
                let ms = match w {
                    MapUpdate::Point { key, value } => {
                        let wk = subst_e(key, &sub);
                        let wv = subst_e(value, &sub);
                        let prev = cur_maps.get(mp).cloned();
                        let mp_name = mp.clone();
                        MapSubst::new(move |query_k: E| {
                            let old = match &prev {
                                Some(f) => f.apply(query_k.clone()),
                                None => E::get(mp_name.clone(), query_k.clone()),
                            };
                            E::ite(C::eq(query_k, wk.clone()), wv.clone(), old)
                        })
                    }
                    MapUpdate::Each { each, value } => {
                        let sub_c = sub.clone();
                        let each_c = each.clone();
                        let val_c = value.clone();
                        MapSubst::new(move |query_k: E| {
                            let mut s2 = sub_c.clone();
                            s2.vars.insert(each_c.clone(), query_k);
                            subst_e(&val_c, &s2)
                        })
                    }
                };
                next_maps.insert(mp.clone(), ms);
            }
        }
        cur_vars = next_vars;
        cur_maps = next_maps;
    }

    let end_sub = Subst {
        vars: cur_vars,
        maps: cur_maps,
        flags: IndexMap::new(),
    };
    let end_holds = subst_c(&target.holds, &end_sub);
    hyps.push(C::not(end_holds));
    Goal::new(format!("bmc_unroll_{k}"), hyps)
}

fn find_model(g: &Goal, budget: &mut WorkBudget) -> Option<BTreeMap<String, i64>> {
    let cdcl_opts = CdclOptions {
        model_only: true,
        record_dag: false,
        point_phase: true,
        ..CdclOptions::default()
    };
    match grow_cdcl_with_dag(g, &Path::new(), budget, &cdcl_opts) {
        CdclOutcome::Sat { witness, .. } => return Some(witness),
        CdclOutcome::Refuted { .. } | CdclOutcome::Proved { .. } => return None,
        CdclOutcome::Unknown { .. } => {}
    }
    let mut prove_opts = ProveOptions {
        budget: WorkBudget::new(budget.remaining()),
        use_cdcl: false,
        ..ProveOptions::default()
    };
    let res = grow(g, &mut prove_opts);
    budget.charge(prove_opts.budget.used);
    match res {
        ProveOutcome::Sat { witness } => Some(witness),
        _ => None,
    }
}

/// Symbolically unrolls `m` for `k = 0..=opts.max_depth` steps using `step_law_obligations` and
/// `grow`/`grow_cdcl_with_dag`, extracts SAT witness models, and strictly confirms them by
/// replaying `init_state` + `allowed` + `step_state` + `eval_law == Ok(false)`.
pub fn find_bounded_run(m: &Machine, target: &Law, opts: &BmcOptions) -> Option<BoundedRun> {
    let plain = plain_of(m).unwrap_or_else(|_| m.clone());
    let mut budget = opts.budget.clone();

    // Depth 0: check initial state via start obligation
    if let Ok(mut start_goals) = obligations(&plain, std::slice::from_ref(target), &IndexMap::new(), None) {
        if !start_goals.is_empty() {
            let g0 = start_goals.remove(0);
            if let Some(w) = find_model(&g0, &mut budget) {
                let (params, trace) = witness_to_run(&plain, &w, 0);
                if let Some(run) = confirm_bounded_run(m, target, params, trace) {
                    return Some(run);
                }
            }
        }
    }

    let has_maps = plain.maps.as_ref().is_some_and(|ms| !ms.is_empty());
    let start_c = if plain.state.is_empty() {
        kernel_true_c()
    } else {
        C::and(
            plain
                .state
                .iter()
                .map(|(n, e)| C::eq(E::var(n.clone()), e.clone()))
                .collect(),
        )
    };
    let mut after_vars = IndexMap::new();
    for n in plain.state.keys() {
        after_vars.insert(n.clone(), E::var(format!("{n}'")));
    }
    let mut after_maps = IndexMap::new();
    if let Some(ms) = &plain.maps {
        for mp in ms.keys() {
            after_maps.insert(mp.clone(), MapSubst::rename(format!("{mp}'")));
        }
    }
    let then_c = subst_c(
        &target.holds,
        &Subst {
            vars: after_vars,
            maps: after_maps,
            flags: IndexMap::new(),
        },
    );

    for k in 1..=opts.max_depth {
        if budget.exhausted() {
            break;
        }
        // Use kernel `step_law_obligations` for scalar machines up to k <= 64
        if !has_maps && k <= 64 {
            let sl = StepLaw {
                name: format!("bmc_{k}"),
                when: Some(StepWhen::One(start_c.clone())),
                then: then_c.clone(),
                forall: target.forall.clone(),
                keys: target.keys.clone(),
                steps: Some(k),
            };
            if let Ok(mut gs) = step_law_obligations(&plain, &[], &Instances::new(), &sl) {
                if !gs.is_empty() {
                    let g = gs.remove(0);
                    if let Some(w) = find_model(&g, &mut budget) {
                        let (params, trace) = witness_to_run(&plain, &w, k);
                        if let Some(run) = confirm_bounded_run(m, target, params, trace) {
                            return Some(run);
                        }
                    }
                    continue;
                }
            }
        }

        // Direct symbolic unrolling fallback (handles maps with constant defaults and k > 64)
        let g = build_direct_unroll_goal(&plain, target, k);
        if let Some(w) = find_model(&g, &mut budget) {
            let (params, trace) = witness_to_run(&plain, &w, k);
            if let Some(run) = confirm_bounded_run(m, target, params, trace) {
                return Some(run);
            }
        }
    }

    None
}
