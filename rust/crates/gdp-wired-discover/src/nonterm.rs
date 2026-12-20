//! Nontermination proving via recurrent set synthesis (`find_never_ends`).
//!
//! Nothing here is trusted: every `Recur` certificate returned by `find_never_ends` is
//! strictly verified by `gdp_wired_kernel::check_recur(lp, &recur)`.

use crate::util::{
    eval_loop_c, init_loop_env, loop_constants, simp_c_const, step_loop_env,
};
use gdp_wired_ir::{C, E, Env, Loop, Recur, SeededRng};
use gdp_wired_kernel::{check_recur, kernel_true_c, recur_goal};
use gdp_wired_solver::{ProveOptions, ProveOutcome, grow};
use indexmap::IndexMap;
use std::collections::{BTreeSet, HashMap};

fn state_eq_cond(lp: &Loop, env: &Env) -> C {
    let mut xs = Vec::new();
    for p in &lp.params {
        xs.push(C::eq(E::var(p.clone()), E::konst(env[p])));
    }
    for s in lp.state.keys() {
        xs.push(C::eq(E::var(s.clone()), E::konst(env[s])));
    }
    if xs.is_empty() {
        kernel_true_c()
    } else {
        C::and(xs)
    }
}

fn state_key(lp: &Loop, env: &Env) -> Vec<u64> {
    let mut out = Vec::with_capacity(lp.params.len() + lp.state.len());
    for p in &lp.params {
        out.push(env.get(p).copied().unwrap_or(0));
    }
    for s in lp.state.keys() {
        out.push(env.get(s).copied().unwrap_or(0));
    }
    out
}

fn certify_recur(
    lp: &Loop,
    start: IndexMap<String, u64>,
    stem: Vec<IndexMap<String, u64>>,
    set: C,
    wit: IndexMap<String, E>,
    opts: &mut ProveOptions,
) -> Option<Recur> {
    let set = simp_c_const(&set);
    let g = recur_goal(lp, &set, &wit);
    let ProveOutcome::Proved { tree } = grow(&g, opts) else {
        return None;
    };
    let recur = Recur {
        start,
        stem,
        set,
        wit,
        tree,
    };
    if check_recur(lp, &recur) {
        Some(recur)
    } else {
        None
    }
}

/// Builds a lasso `Recur` from a repeating concrete cycle `cycle_states` / `cycle_inputs`.
fn try_lasso_recur(
    lp: &Loop,
    start_env: &Env,
    stem_envs: &[Env],
    cycle_states: &[Env],
    cycle_inputs: &[Env],
    opts: &mut ProveOptions,
) -> Option<Recur> {
    let start: IndexMap<String, u64> = lp
        .params
        .iter()
        .map(|p| (p.clone(), start_env.get(p).copied().unwrap_or(0)))
        .collect();
    let stem: Vec<IndexMap<String, u64>> = stem_envs
        .iter()
        .map(|inp| {
            lp.inputs
                .iter()
                .map(|n| (n.clone(), inp.get(n).copied().unwrap_or(0)))
                .collect()
        })
        .collect();

    let set = C::or(
        cycle_states
            .iter()
            .map(|st| state_eq_cond(lp, st))
            .collect(),
    );

    let mut wit: IndexMap<String, E> = IndexMap::new();
    for inp_name in &lp.inputs {
        let mut expr = E::konst(
            cycle_inputs
                .last()
                .and_then(|m| m.get(inp_name))
                .copied()
                .unwrap_or(0),
        );
        for (st, inp) in cycle_states[..cycle_states.len() - 1]
            .iter()
            .zip(cycle_inputs[..cycle_inputs.len() - 1].iter())
            .rev()
        {
            let v = inp.get(inp_name).copied().unwrap_or(0);
            expr = E::ite(state_eq_cond(lp, st), E::konst(v), expr);
        }
        wit.insert(inp_name.clone(), expr);
    }

    certify_recur(lp, start, stem, set, wit, opts)
}

/// Candidate linear atoms over `(params, state)` holding on EVERY state in `trace`.
fn trace_invariant_atoms(lp: &Loop, trace: &[Env]) -> Vec<C> {
    let mut atoms: Vec<C> = Vec::new();
    let mut push = |c: C| {
        let c = simp_c_const(&c);
        if !atoms.contains(&c) {
            atoms.push(c);
        }
    };

    let all_vars: Vec<String> = lp
        .params
        .iter()
        .chain(lp.state.keys())
        .cloned()
        .collect();

    // Equalities for constant variables first (params and constant state vars)
    for v in &all_vars {
        let first = trace[0].get(v).copied().unwrap_or(0);
        if trace.iter().all(|st| st.get(v).copied().unwrap_or(0) == first) {
            push(C::eq(E::var(v.clone()), E::konst(first)));
        }
    }

    // Loop condition itself if it holds across the trace
    if trace
        .iter()
        .all(|st| matches!(eval_loop_c(&lp.cond, st), Ok(true)))
    {
        push(lp.cond.clone());
    }

    // Monotonic lower / upper bounds on each variable
    for v in &all_vars {
        let vals: Vec<u64> = trace.iter().map(|st| st.get(v).copied().unwrap_or(0)).collect();
        let lo = *vals.iter().min().unwrap();
        let hi = *vals.iter().max().unwrap();
        if lo < hi {
            if lo > 0 {
                push(C::le(E::konst(lo), E::var(v.clone())));
            }
            // Also include `1 <= v` when strictly positive
            if lo >= 1 {
                push(C::le(E::konst(1), E::var(v.clone())));
            }
            let non_inc = vals.windows(2).all(|w| w[1] <= w[0]);
            if non_inc {
                push(C::le(E::var(v.clone()), E::konst(hi)));
            }
        }
    }

    // Pairwise relations: x <= y, x == y, x + y >= lo, x + y <= hi
    for i in 0..all_vars.len() {
        for j in (i + 1)..all_vars.len() {
            let a = &all_vars[i];
            let b = &all_vars[j];
            let va = E::var(a.clone());
            let vb = E::var(b.clone());
            if trace.iter().all(|st| st[a] == st[b]) {
                push(C::eq(va.clone(), vb.clone()));
            } else {
                if trace.iter().all(|st| st[a] <= st[b]) {
                    push(C::le(va.clone(), vb.clone()));
                }
                if trace.iter().all(|st| st[b] <= st[a]) {
                    push(C::le(vb.clone(), va.clone()));
                }
                let diffs_ab: Vec<Option<u64>> =
                    trace.iter().map(|st| st[a].checked_sub(st[b])).collect();
                if diffs_ab.iter().all(Option::is_some) {
                    let min_d = diffs_ab.iter().map(|d| d.unwrap()).min().unwrap();
                    if min_d > 0 {
                        push(C::le(E::add(vb.clone(), E::konst(min_d)), va.clone()));
                    }
                }
                let diffs_ba: Vec<Option<u64>> =
                    trace.iter().map(|st| st[b].checked_sub(st[a])).collect();
                if diffs_ba.iter().all(Option::is_some) {
                    let min_d = diffs_ba.iter().map(|d| d.unwrap()).min().unwrap();
                    if min_d > 0 {
                        push(C::le(E::add(va.clone(), E::konst(min_d)), vb.clone()));
                    }
                }
            }
            let sum_lo = trace
                .iter()
                .map(|st| st[a].saturating_add(st[b]))
                .min()
                .unwrap();
            if sum_lo > 0 {
                push(C::le(E::konst(sum_lo), E::add(va, vb)));
            }
        }
    }

    atoms
}

/// CEGIS recurrent-set synthesis for a diverging (non-repeating) policy run.
fn try_diverging_recur(
    lp: &Loop,
    start_env: &Env,
    stem_envs: &[Env],
    entry_state: &Env,
    wit: IndexMap<String, E>,
    opts: &mut ProveOptions,
) -> Option<Recur> {
    // Simulate the witness policy for 16 steps from `entry_state`
    let mut trace = vec![entry_state.clone()];
    let mut cur = entry_state.clone();
    for _ in 0..16 {
        let mut inps = Env::new();
        for (k_in, term) in &wit {
            let v = crate::util::eval_loop_e(term, &cur).ok()?;
            inps.insert(k_in.clone(), v);
        }
        let next = step_loop_env(lp, &cur, &inps)?;
        trace.push(next.clone());
        cur = next;
    }

    let pool = trace_invariant_atoms(lp, &trace);
    if pool.is_empty() {
        return None;
    }

    // Seed with param equalities + constant state equalities + lp.cond
    let mut selected: Vec<C> = Vec::new();
    for p in &lp.params {
        selected.push(C::eq(E::var(p.clone()), E::konst(start_env[p])));
    }
    selected.push(lp.cond.clone());

    let start: IndexMap<String, u64> = lp
        .params
        .iter()
        .map(|p| (p.clone(), start_env.get(p).copied().unwrap_or(0)))
        .collect();
    let stem: Vec<IndexMap<String, u64>> = stem_envs
        .iter()
        .map(|inp| {
            lp.inputs
                .iter()
                .map(|n| (n.clone(), inp.get(n).copied().unwrap_or(0)))
                .collect()
        })
        .collect();

    for _round in 0..12 {
        let set = simp_c_const(&C::and(selected.clone()));
        let g = recur_goal(lp, &set, &wit);
        match grow(&g, opts) {
            ProveOutcome::Proved { tree } => {
                let recur = Recur {
                    start,
                    stem,
                    set,
                    wit,
                    tree,
                };
                if check_recur(lp, &recur) {
                    return Some(recur);
                }
                return None;
            }
            ProveOutcome::Sat { witness } => {
                // Find an atom from `pool` that holds on the trace and excludes `witness`
                let mut w_env = Env::new();
                for p in &lp.params {
                    w_env.insert(p.clone(), witness.get(p).copied().unwrap_or(0).max(0) as u64);
                }
                for s in lp.state.keys() {
                    w_env.insert(s.clone(), witness.get(s).copied().unwrap_or(0).max(0) as u64);
                }
                let atom = pool.iter().find(|atom| {
                    !selected.contains(atom) && matches!(eval_loop_c(atom, &w_env), Ok(false))
                })?;
                selected.push(atom.clone());
            }
            ProveOutcome::Unknown { .. } => return None,
        }
    }
    None
}

/// Searches for a closed recurrent set + stem + witness turn proving nontermination of `lp`,
/// strictly verified by `gdp_wired_kernel::check_recur`.
pub fn find_never_ends(lp: &Loop, opts: &mut ProveOptions) -> Option<Recur> {
    let mut pool_set: BTreeSet<u64> = [0, 1, 2, 3, 5].into_iter().collect();
    for c in loop_constants(lp, &[]) {
        if c <= 200 {
            pool_set.insert(c);
            if c > 0 {
                pool_set.insert(c - 1);
            }
            pool_set.insert(c + 1);
        }
    }
    let pool: Vec<u64> = pool_set.into_iter().collect();
    let mut rng = SeededRng::new(7);

    // Collect long non-repeating runs for Strategy B if no lasso succeeds first
    let mut diverging_candidates: Vec<(Env, Vec<Env>, Env, Env)> = Vec::new();

    for trial in 0..80 {
        if opts.budget.exhausted() {
            break;
        }
        let mut params = Env::new();
        for p in &lp.params {
            let v = if trial < pool.len() {
                pool[trial]
            } else {
                pool[rng.next_below(pool.len() as u64) as usize]
            };
            params.insert(p.clone(), v);
        }
        let Some(mut env) = init_loop_env(lp, &params) else {
            continue;
        };

        let mut seen: HashMap<Vec<u64>, usize> = HashMap::new();
        let mut states: Vec<Env> = vec![env.clone()];
        let mut inputs: Vec<Env> = Vec::new();
        seen.insert(state_key(lp, &env), 0);

        let mut constant_inp = Env::new();
        for inp in &lp.inputs {
            constant_inp.insert(
                inp.clone(),
                if trial < 3 {
                    trial as u64
                } else {
                    pool[rng.next_below(pool.len() as u64) as usize]
                },
            );
        }

        let mut survived = 0usize;
        for step_idx in 0..40 {
            let inps = if trial % 2 == 0 {
                constant_inp.clone()
            } else {
                let mut m = Env::new();
                for inp in &lp.inputs {
                    m.insert(inp.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
                }
                m
            };
            let Some(next) = step_loop_env(lp, &env, &inps) else {
                break;
            };
            inputs.push(inps);
            survived += 1;

            let key = state_key(lp, &next);
            if let Some(&prev_idx) = seen.get(&key) {
                // Strategy A: Lasso detected!
                let cycle_states = &states[prev_idx..];
                let cycle_inputs = &inputs[prev_idx..];
                let stem_envs = &inputs[..prev_idx];
                if let Some(recur) =
                    try_lasso_recur(lp, &params, stem_envs, cycle_states, cycle_inputs, opts)
                {
                    return Some(recur);
                }
                break;
            }
            seen.insert(key, step_idx + 1);
            states.push(next.clone());
            env = next;
        }

        if survived >= 12 && diverging_candidates.len() < 12 {
            let last_inp = inputs.last().cloned().unwrap_or_default();
            diverging_candidates.push((params, Vec::new(), states[0].clone(), last_inp.clone()));
            if states.len() > 3 {
                diverging_candidates.push((
                    states[0].clone(),
                    inputs[..2].to_vec(),
                    states[2].clone(),
                    last_inp,
                ));
            }
        }
    }

    // Strategy B: Diverging recurrent sets with constant / state-variable witness policies
    for (params, stem_envs, entry_state, last_inp) in diverging_candidates {
        if opts.budget.exhausted() {
            break;
        }
        let mut witness_policies: Vec<IndexMap<String, E>> = Vec::new();
        // Policy 1: constant last input
        witness_policies.push(
            lp.inputs
                .iter()
                .map(|n| (n.clone(), E::konst(last_inp.get(n).copied().unwrap_or(0))))
                .collect(),
        );
        // Policy 2: all zeros, all ones
        if !lp.inputs.is_empty() {
            witness_policies.push(
                lp.inputs
                    .iter()
                    .map(|n| (n.clone(), E::konst(0)))
                    .collect(),
            );
            witness_policies.push(
                lp.inputs
                    .iter()
                    .map(|n| (n.clone(), E::konst(1)))
                    .collect(),
            );
            // Policy 3: copy first state variable into each input
            if let Some(s0) = lp.state.keys().next() {
                witness_policies.push(
                    lp.inputs
                        .iter()
                        .map(|n| (n.clone(), E::var(s0.clone())))
                        .collect(),
                );
            }
        }

        for wit in witness_policies {
            if let Some(recur) =
                try_diverging_recur(lp, &params, &stem_envs, &entry_state, wit, opts)
            {
                return Some(recur);
            }
        }
    }

    None
}
