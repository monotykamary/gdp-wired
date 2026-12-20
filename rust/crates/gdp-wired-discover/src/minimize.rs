//! Counterexample trace & scalar minimization (`minimize_run`).
//!
//! Nothing here is trusted: every candidate shrink is replayed from `init_state` through
//! `allowed` and `step_state` and accepted only when `eval_law == Ok(false)` holds strictly.

use gdp_wired_ir::{
    Counterexample, Env, Law, Machine, Request, State, allowed, eval_law, init_state, step_state,
};

/// Replays `(params, trace)` strictly (every step must be allowed) and returns `(break_len, final_state)`
/// at the first state violating `law`.
fn replay_strict(
    m: &Machine,
    law: &Law,
    params: &Env,
    trace: &[Request],
) -> Option<(usize, State)> {
    let mut st = init_state(m, params).ok()?;
    if matches!(eval_law(law, params, &st, m), Ok(false)) {
        return Some((0, st));
    }
    for (idx, req) in trace.iter().enumerate() {
        if !matches!(allowed(m, params, &st, req), Ok(true)) {
            return None;
        }
        let (next, _) = step_state(m, params, &st, req).ok()?;
        st = next;
        if matches!(eval_law(law, params, &st, m), Ok(false)) {
            return Some((idx + 1, st));
        }
    }
    None
}

/// Normalizes an input trace by dropping refused requests and cutting at the first violation.
fn normalize_trace(
    m: &Machine,
    law: &Law,
    params: &Env,
    trace: &[Request],
) -> Option<(Vec<Request>, State)> {
    let mut st = init_state(m, params).ok()?;
    if matches!(eval_law(law, params, &st, m), Ok(false)) {
        return Some((Vec::new(), st));
    }
    let mut kept = Vec::new();
    for req in trace {
        if !matches!(allowed(m, params, &st, req), Ok(true)) {
            continue;
        }
        let (next, _) = step_state(m, params, &st, req).ok()?;
        kept.push(req.clone());
        st = next;
        if matches!(eval_law(law, params, &st, m), Ok(false)) {
            return Some((kept, st));
        }
    }
    None
}

fn shrink_steps(m: &Machine, law: &Law, params: &Env, trace: &mut Vec<Request>) {
    // 1. Delta debugging: chunk removal (halving chunk sizes)
    let mut chunk = trace.len().div_ceil(2);
    while chunk > 1 {
        let mut i = 0usize;
        while i < trace.len() {
            let end = (i + chunk).min(trace.len());
            let mut trial = Vec::with_capacity(trace.len() - (end - i));
            trial.extend_from_slice(&trace[..i]);
            trial.extend_from_slice(&trace[end..]);
            if let Some((break_len, _)) = replay_strict(m, law, params, &trial) {
                trial.truncate(break_len);
                *trace = trial;
            } else {
                i += chunk;
            }
        }
        chunk /= 2;
    }

    // 2. Greedy 1-minimal single-step removal until fixpoint
    let mut changed = true;
    while changed {
        changed = false;
        let mut i = trace.len();
        while i > 0 {
            i -= 1;
            let mut trial = trace.clone();
            trial.remove(i);
            if let Some((break_len, _)) = replay_strict(m, law, params, &trial) {
                trial.truncate(break_len);
                *trace = trial;
                changed = true;
                i = i.min(trace.len());
            }
        }
    }

    // 3. Pair removal for small traces (catches action + undo pairs)
    if trace.len() <= 32 {
        let mut again = true;
        while again && trace.len() >= 2 {
            again = false;
            'pairs: for i in 0..trace.len() {
                for j in (i + 1)..trace.len() {
                    let mut trial = Vec::with_capacity(trace.len() - 2);
                    for (idx, r) in trace.iter().enumerate() {
                        if idx != i && idx != j {
                            trial.push(r.clone());
                        }
                    }
                    if let Some((break_len, _)) = replay_strict(m, law, params, &trial) {
                        trial.truncate(break_len);
                        *trace = trial;
                        again = true;
                        break 'pairs;
                    }
                }
            }
        }
    }
}

/// Binary searches a single non-negative scalar value down toward 0 while `test(v)` holds.
fn shrink_scalar<F>(current: u64, mut test: F) -> u64
where
    F: FnMut(u64) -> bool,
{
    if current == 0 {
        return 0;
    }
    if test(0) {
        return 0;
    }
    if current == 1 {
        return 1;
    }
    if test(1) {
        return 1;
    }
    let mut lo = 1u64;
    let mut hi = current;
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if test(mid) {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    hi
}

/// Minimizes a concrete counterexample by delta-debugging redundant trace steps and
/// binary-searching every parameter and input scalar down toward 0 while strictly maintaining
/// `eval_law == Ok(false)` on replay.
pub fn minimize_run(m: &Machine, law: &Law, cex: &Counterexample) -> Counterexample {
    let mut params = cex.params.clone();
    let Some((mut trace, _)) = normalize_trace(m, law, &params, &cex.trace) else {
        return cex.clone();
    };

    // Phase 1: minimize trace length first
    shrink_steps(m, law, &params, &mut trace);

    // Phase 2: minimize parameters and input scalars (fixpoint across 3 rounds)
    for _round in 0..3 {
        let mut any_shrunk = false;

        // Shrink parameters toward 0
        let param_keys: Vec<String> = params.keys().cloned().collect();
        for p in param_keys {
            let cur = params[&p];
            if cur == 0 {
                continue;
            }
            let best = shrink_scalar(cur, |cand| {
                let mut trial_p = params.clone();
                trial_p.insert(p.clone(), cand);
                replay_strict(m, law, &trial_p, &trace).is_some()
            });
            if best < cur {
                params.insert(p, best);
                any_shrunk = true;
            }
        }

        // Shrink every input scalar in every step toward 0
        let mut step_idx = 0usize;
        while step_idx < trace.len() {
            let scalar_keys: Vec<String> = trace[step_idx].scalars.keys().cloned().collect();
            for k in scalar_keys {
                let cur = trace[step_idx].scalars[&k];
                if cur == 0 {
                    continue;
                }
                let best = shrink_scalar(cur, |cand| {
                    let mut trial_t = trace.clone();
                    trial_t[step_idx].scalars.insert(k.clone(), cand);
                    replay_strict(m, law, &params, &trial_t).is_some()
                });
                if best < cur {
                    trace[step_idx].scalars.insert(k, best);
                    any_shrunk = true;
                    if let Some((blen, _)) = replay_strict(m, law, &params, &trace) {
                        trace.truncate(blen);
                        if step_idx >= trace.len() {
                            break;
                        }
                    }
                }
            }
            step_idx += 1;
        }

        // Re-check if any trace steps became redundant after shrinking scalars
        let prev_len = trace.len();
        shrink_steps(m, law, &params, &mut trace);
        if trace.len() < prev_len {
            any_shrunk = true;
        }
        if !any_shrunk {
            break;
        }
    }

    let final_state = replay_strict(m, law, &params, &trace)
        .map(|(blen, st)| {
            trace.truncate(blen);
            st
        })
        .unwrap_or_else(|| cex.final_state.clone());

    Counterexample {
        params,
        trace,
        final_state,
    }
}
