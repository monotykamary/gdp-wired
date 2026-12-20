//! Repeating-segment counterexample acceleration (`find_accelerated_refutation`).
//!
//! Nothing here is trusted: every returned `AcceleratedRun` is replayed concretely through
//! `init_state`, `allowed`, `step_state`, and confirmed to satisfy `eval_law == Ok(false)`.

use crate::util::{comparisons_in_c, machine_constants};
use gdp_wired_ir::{
    Env, Law, Machine, Request, SeededRng, State, allowed, eval_e, eval_law, init_state, step_state,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

/// One repeated request segment in an accelerated counterexample run.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AcceleratedSegment {
    pub repeat_count: u64,
    pub req: Request,
}

/// A counterexample run expressed as compressed repeating request segments.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AcceleratedRun {
    pub params: Env,
    pub segments: Vec<AcceleratedSegment>,
}

/// Strictly replays an `AcceleratedRun` on `m` and returns the final state if every step is
/// allowed and `law` evaluates to `false` at the end.
pub fn replay_accelerated(m: &Machine, law: &Law, run: &AcceleratedRun) -> Option<State> {
    let mut st = init_state(m, &run.params).ok()?;
    if run.segments.is_empty() {
        return matches!(eval_law(law, &run.params, &st, m), Ok(false)).then_some(st);
    }
    for seg in &run.segments {
        for _ in 0..seg.repeat_count {
            if !matches!(allowed(m, &run.params, &st, &seg.req), Ok(true)) {
                return None;
            }
            let (next, _) = step_state(m, &run.params, &st, &seg.req).ok()?;
            st = next;
        }
    }
    matches!(eval_law(law, &run.params, &st, m), Ok(false)).then_some(st)
}

/// Computes target threshold values appearing in comparisons of `law.holds` evaluated at `(params, st)`.
fn law_thresholds(m: &Machine, law: &Law, params: &Env, st: &State) -> Vec<u64> {
    let mut comps = Vec::new();
    comparisons_in_c(&law.holds, &mut comps);
    let mut out = BTreeSet::new();
    for (a, b) in comps {
        if let Ok(va) = eval_e(&a, params, st, m) {
            out.insert(va);
        }
        if let Ok(vb) = eval_e(&b, params, st, m) {
            out.insert(vb);
        }
    }
    for &p in params.values() {
        out.insert(p);
    }
    out.into_iter().collect()
}

/// Probes a repeating request `req` from `start_st` (reached via `prefix`), detecting linear /
/// monotonic state progression and finding the smallest `repeat_count <= max_repeat` that
/// breaks `law` upon exact concrete execution.
fn probe_segment(
    m: &Machine,
    law: &Law,
    params: &Env,
    prefix: &[AcceleratedSegment],
    start_st: &State,
    req: &Request,
    max_repeat: u64,
) -> Option<AcceleratedRun> {
    if max_repeat == 0 {
        return None;
    }

    // Step 1..=3 concretely to measure linear/monotonic deltas
    let mut cur = start_st.clone();
    let mut states: Vec<State> = vec![cur.clone()];
    for step_n in 1..=3u64.min(max_repeat) {
        if !matches!(allowed(m, params, &cur, req), Ok(true)) {
            return None;
        }
        let Ok((next, _)) = step_state(m, params, &cur, req) else {
            return None;
        };
        if matches!(eval_law(law, params, &next, m), Ok(false)) {
            let mut segs = prefix.to_vec();
            segs.push(AcceleratedSegment {
                repeat_count: step_n,
                req: req.clone(),
            });
            let run = AcceleratedRun {
                params: params.clone(),
                segments: segs,
            };
            if replay_accelerated(m, law, &run).is_some() {
                return Some(run);
            }
            return None;
        }
        cur = next;
        states.push(cur.clone());
    }

    if max_repeat <= 3 || states.len() < 4 {
        return None;
    }

    // Detect consistent monotonic/linear scalar deltas from states[1] -> states[2] -> states[3]
    let mut any_moving = false;
    let mut positive_deltas: Vec<(String, u64, u64)> = Vec::new(); // (var, val_at_1, delta)
    for s in m.state.keys() {
        let v1 = states[1].scalars.get(s).copied().unwrap_or(0);
        let v2 = states[2].scalars.get(s).copied().unwrap_or(0);
        let v3 = states[3].scalars.get(s).copied().unwrap_or(0);
        if v2 != v1 || v3 != v2 {
            any_moving = true;
        }
        if v2 > v1 && v3 > v2 && (v2 - v1) == (v3 - v2) {
            positive_deltas.push((s.clone(), v1, v2 - v1));
        }
    }
    if !any_moving {
        // Check if any map cells are changing
        if states[3].maps == states[2].maps {
            return None;
        }
    }

    // Estimate candidate jump targets from thresholds & linear deltas
    let thresholds = law_thresholds(m, law, params, start_st);
    let mut jump_limit = max_repeat;
    let mut target_steps: BTreeSet<u64> = BTreeSet::new();
    for &(_, v1, d) in &positive_deltas {
        for &th in &thresholds {
            if th >= v1 {
                let needed = 1 + (th - v1) / d + 1;
                if needed <= max_repeat {
                    target_steps.insert(needed);
                }
            }
        }
    }
    // Cap exact step execution to a sensible limit while honoring `max_repeat`
    let step_cap = if let Some(&max_t) = target_steps.iter().max() {
        max_t.min(max_repeat)
    } else {
        jump_limit = jump_limit.min(50_000);
        jump_limit
    };
    let exec_limit = step_cap.min(200_000);

    // Continue executing from step 3 up to `exec_limit`, stopping at the exact first violation
    for step_n in 4..=exec_limit {
        if !matches!(allowed(m, params, &cur, req), Ok(true)) {
            break;
        }
        let Ok((next, _)) = step_state(m, params, &cur, req) else {
            break;
        };
        if matches!(eval_law(law, params, &next, m), Ok(false)) {
            let mut segs = prefix.to_vec();
            segs.push(AcceleratedSegment {
                repeat_count: step_n,
                req: req.clone(),
            });
            let run = AcceleratedRun {
                params: params.clone(),
                segments: segs,
            };
            if replay_accelerated(m, law, &run).is_some() {
                return Some(run);
            }
            return None;
        }
        cur = next;
    }

    None
}

/// Detects repeating-input monotonic/linear counterexample segments and confirms violation
/// via exact concrete evaluation.
pub fn find_accelerated_refutation(
    m: &Machine,
    law: &Law,
    max_repeat: u64,
) -> Option<AcceleratedRun> {
    let mut const_set: BTreeSet<u64> = [0, 1, 2, 3, 5, 10].into_iter().collect();
    for c in machine_constants(m, std::slice::from_ref(law)) {
        if c <= 100_000 {
            const_set.insert(c);
            if c > 0 {
                const_set.insert(c - 1);
            }
            const_set.insert(c + 1);
        }
    }
    let pool: Vec<u64> = const_set.into_iter().collect();
    let small_vals: Vec<u64> = pool.iter().copied().filter(|&v| v <= 20).collect();
    let mut rng = SeededRng::new(2026);

    // Build candidate parameter environments (small values first so refutations are compact)
    let mut param_cands: Vec<Env> = Vec::new();
    if m.params.is_empty() {
        param_cands.push(Env::new());
    } else {
        for &v in &[0u64, 1, 2, 5, 10] {
            let mut ps = Env::new();
            for p in &m.params {
                ps.insert(p.clone(), v);
            }
            param_cands.push(ps);
        }
        for _ in 0..24 {
            let mut ps = Env::new();
            for p in &m.params {
                let v = pool[rng.next_below(pool.len() as u64) as usize];
                ps.insert(p.clone(), v);
            }
            if !param_cands.contains(&ps) {
                param_cands.push(ps);
            }
        }
    }

    // Build candidate single requests
    let mut req_cands: Vec<Request> = Vec::new();
    if m.inputs.is_empty() {
        req_cands.push(Request::default());
    } else {
        for &v in &[1u64, 0, 2, 3, 5] {
            let mut r = Request::default();
            for inp in &m.inputs {
                r.scalars.insert(inp.clone(), v);
            }
            req_cands.push(r);
        }
        // Individual hot-one inputs (e.g. selector op = 0, 1, 2 with other inputs = 1)
        for (idx, target_inp) in m.inputs.iter().enumerate() {
            for &val in &[0u64, 1, 2, 3] {
                let mut r = Request::default();
                for (j, inp) in m.inputs.iter().enumerate() {
                    r.scalars.insert(inp.clone(), if j == idx { val } else { 1 });
                }
                if !req_cands.contains(&r) {
                    req_cands.push(r);
                }
            }
            let _ = target_inp;
        }
        let src = if small_vals.is_empty() {
            &pool
        } else {
            &small_vals
        };
        for _ in 0..24 {
            let mut r = Request::default();
            for inp in &m.inputs {
                r.scalars
                    .insert(inp.clone(), src[rng.next_below(src.len() as u64) as usize]);
            }
            if !req_cands.contains(&r) {
                req_cands.push(r);
            }
        }
    }

    // Phase 1: Single repeating segment from start
    for params in &param_cands {
        let Ok(st0) = init_state(m, params) else {
            continue;
        };
        if matches!(eval_law(law, params, &st0, m), Ok(false)) {
            return Some(AcceleratedRun {
                params: params.clone(),
                segments: Vec::new(),
            });
        }
        for req in &req_cands {
            if let Some(run) = probe_segment(m, law, params, &[], &st0, req, max_repeat) {
                return Some(run);
            }
        }
    }

    // Phase 2: 1-step setup prefix followed by a repeating segment
    for params in param_cands.iter().take(10) {
        let Ok(st0) = init_state(m, params) else {
            continue;
        };
        for setup in req_cands.iter().take(12) {
            if !matches!(allowed(m, params, &st0, setup), Ok(true)) {
                continue;
            }
            let Ok((st1, _)) = step_state(m, params, &st0, setup) else {
                continue;
            };
            let prefix = [AcceleratedSegment {
                repeat_count: 1,
                req: setup.clone(),
            }];
            for req in req_cands.iter().take(12) {
                if let Some(run) = probe_segment(m, law, params, &prefix, &st1, req, max_repeat) {
                    return Some(run);
                }
            }
        }
    }

    None
}
