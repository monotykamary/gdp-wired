//! Linear & lexicographic ranking function synthesis for loop termination (`find_rank`).
//!
//! Nothing here is trusted: every returned rank `Vec<E>` is proven and kernel-verified
//! by `gdp_wired_solver::prove_loop` (`loop_obligations` + `gdp_wired_kernel::check`).

use crate::util::{
    comparisons_in_c, comparisons_in_e, eval_loop_c, eval_loop_e, init_loop_env, is_plain_e,
    loop_constants, mentions_any_e, simp_e_const, step_loop_env,
};
use gdp_wired_ir::{E, Env, Law, Loop, SeededRng};
use gdp_wired_solver::{ProveOptions, prove_loop};
use std::collections::{BTreeMap, BTreeSet, HashSet};

fn push_cand(out: &mut Vec<E>, seen: &mut HashSet<String>, e: E, inputs: &[String]) {
    let e = simp_e_const(&e);
    if matches!(e, E::Const { .. }) || !is_plain_e(&e) || mentions_any_e(&e, inputs) {
        return;
    }
    let key = serde_json::to_string(&e).unwrap_or_default();
    if seen.insert(key) {
        out.push(e);
    }
}

fn candidate_rank_terms(lp: &Loop, laws: &[Law]) -> Vec<E> {
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    let state_vars: Vec<String> = lp.state.keys().cloned().collect();
    let consts = loop_constants(lp, laws);

    // 1. Single state variables
    for s in &state_vars {
        push_cand(&mut out, &mut seen, E::var(s.clone()), &lp.inputs);
    }

    // 2. Differences from comparisons in while/assume/body/laws: b - a, a - b, (b + 1) - a, (a + 1) - b
    let mut comps = Vec::new();
    comparisons_in_c(&lp.cond, &mut comps);
    if let Some(assume) = &lp.assume {
        comparisons_in_c(assume, &mut comps);
    }
    for e in lp.body.values() {
        comparisons_in_e(e, &mut comps);
    }
    for l in laws {
        comparisons_in_c(&l.holds, &mut comps);
    }
    for (a, b) in comps {
        if mentions_any_e(&a, &lp.inputs) || mentions_any_e(&b, &lp.inputs) {
            continue;
        }
        push_cand(&mut out, &mut seen, E::sub(b.clone(), a.clone()), &lp.inputs);
        push_cand(&mut out, &mut seen, E::sub(a.clone(), b.clone()), &lp.inputs);
        push_cand(
            &mut out,
            &mut seen,
            E::sub(E::add(b.clone(), E::konst(1)), a.clone()),
            &lp.inputs,
        );
        push_cand(
            &mut out,
            &mut seen,
            E::sub(E::add(a, E::konst(1)), b),
            &lp.inputs,
        );
    }

    // 3. Param/constant minus state variable: p - s, (p + c) - s, c - s
    for s in &state_vars {
        let vs = E::var(s.clone());
        for p in &lp.params {
            let vp = E::var(p.clone());
            push_cand(&mut out, &mut seen, E::sub(vp.clone(), vs.clone()), &lp.inputs);
            push_cand(
                &mut out,
                &mut seen,
                E::sub(E::add(vp, E::konst(1)), vs.clone()),
                &lp.inputs,
            );
        }
        for &c in &consts {
            if c > 0 && c <= 1000 {
                push_cand(&mut out, &mut seen, E::sub(E::konst(c), vs.clone()), &lp.inputs);
            }
        }
    }

    // 4. Pairwise sums & differences of state variables
    for i in 0..state_vars.len() {
        for j in (i + 1)..state_vars.len() {
            let vi = E::var(state_vars[i].clone());
            let vj = E::var(state_vars[j].clone());
            push_cand(&mut out, &mut seen, E::add(vi.clone(), vj.clone()), &lp.inputs);
            push_cand(&mut out, &mut seen, E::sub(vi.clone(), vj.clone()), &lp.inputs);
            push_cand(&mut out, &mut seen, E::sub(vj.clone(), vi.clone()), &lp.inputs);
            push_cand(
                &mut out,
                &mut seen,
                E::add(E::mul(2, vi.clone()), vj.clone()),
                &lp.inputs,
            );
            push_cand(
                &mut out,
                &mut seen,
                E::add(vi.clone(), E::mul(2, vj.clone())),
                &lp.inputs,
            );
            let sum = E::add(vi, vj);
            for p in &lp.params {
                push_cand(&mut out, &mut seen, E::sub(E::var(p.clone()), sum.clone()), &lp.inputs);
            }
        }
    }

    out
}

fn sample_loop_edges(lp: &Loop, laws: &[Law]) -> Vec<(Env, Env)> {
    let mut pool_set: BTreeSet<u64> = [0, 1, 2, 3, 5, 8].into_iter().collect();
    for c in loop_constants(lp, laws) {
        if c <= 200 {
            pool_set.insert(c);
            if c > 0 {
                pool_set.insert(c - 1);
            }
            pool_set.insert(c + 1);
        }
    }
    let pool: Vec<u64> = pool_set.into_iter().collect();
    let mut rng = SeededRng::new(97);
    let mut edges: Vec<(Env, Env)> = Vec::new();

    // Runs from initial state
    for _ in 0..40 {
        let mut params = Env::new();
        for p in &lp.params {
            params.insert(p.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
        }
        let Some(mut env) = init_loop_env(lp, &params) else {
            continue;
        };
        for _ in 0..20 {
            if edges.len() >= 200 {
                break;
            }
            let mut inps = Env::new();
            for inp in &lp.inputs {
                inps.insert(inp.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
            }
            let Some(next) = step_loop_env(lp, &env, &inps) else {
                break;
            };
            edges.push((env.clone(), next.clone()));
            env = next;
        }
    }

    // Random states satisfying pre + laws + cond (inductive domain)
    for _ in 0..200 {
        if edges.len() >= 300 {
            break;
        }
        let mut env = Env::new();
        for p in &lp.params {
            env.insert(p.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
        }
        if let Some(pre) = &lp.pre {
            if !matches!(eval_loop_c(pre, &env), Ok(true)) {
                continue;
            }
        }
        for s in lp.state.keys() {
            env.insert(s.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
        }
        let laws_ok = laws
            .iter()
            .all(|l| matches!(eval_loop_c(&l.holds, &env), Ok(true)));
        if !laws_ok {
            continue;
        }
        let mut inps = Env::new();
        for inp in &lp.inputs {
            inps.insert(inp.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
        }
        if let Some(next) = step_loop_env(lp, &env, &inps) {
            edges.push((env, next));
        }
    }

    edges
}

fn edge_from_witness(lp: &Loop, w: &BTreeMap<String, i64>) -> Option<(Env, Env)> {
    let mut st = Env::new();
    for p in &lp.params {
        st.insert(p.clone(), w.get(p).copied().unwrap_or(0).max(0) as u64);
    }
    for s in lp.state.keys() {
        st.insert(s.clone(), w.get(s).copied().unwrap_or(0).max(0) as u64);
    }
    let mut inps = Env::new();
    for inp in &lp.inputs {
        inps.insert(inp.clone(), w.get(inp).copied().unwrap_or(0).max(0) as u64);
    }
    let next = step_loop_env(lp, &st, &inps)?;
    Some((st, next))
}

fn synthesize_lex_ranks(cands: &[E], edges: &[(Env, Env)], max_dim: usize) -> Vec<Vec<E>> {
    if edges.is_empty() {
        let mut out: Vec<Vec<E>> = cands.iter().take(6).map(|e| vec![e.clone()]).collect();
        out.push(vec![E::konst(0)]);
        return out;
    }

    // Evaluate all candidates on all edges
    let vals: Vec<Option<Vec<(u64, u64)>>> = cands
        .iter()
        .map(|e| {
            let mut row = Vec::with_capacity(edges.len());
            for (s, t) in edges {
                let vs = eval_loop_e(e, s).ok()?;
                let vt = eval_loop_e(e, t).ok()?;
                row.push((vs, vt));
            }
            Some(row)
        })
        .collect();

    let mut ranks: Vec<Vec<E>> = Vec::new();
    let mut seen_ranks: HashSet<String> = HashSet::new();

    // 1. Single-component strictly decreasing ranks first
    for (ci, row_opt) in vals.iter().enumerate() {
        let Some(row) = row_opt else { continue };
        if row.iter().all(|&(vs, vt)| vt < vs) {
            let r = vec![cands[ci].clone()];
            let key = serde_json::to_string(&r).unwrap_or_default();
            if seen_ranks.insert(key) {
                ranks.push(r);
            }
        }
    }

    // 2. Bradley-Manna-Sipma greedy lexicographic synthesis (with alternative first components)
    let build_from = |banned: &HashSet<usize>| -> Option<Vec<E>> {
        let mut remaining: Vec<usize> = (0..edges.len()).collect();
        let mut chosen: Vec<usize> = Vec::new();
        for _ in 0..max_dim {
            if remaining.is_empty() {
                break;
            }
            let mut best_ci: Option<usize> = None;
            let mut best_drop = 0usize;
            for (ci, row_opt) in vals.iter().enumerate() {
                if banned.contains(&ci) || chosen.contains(&ci) {
                    continue;
                }
                let Some(row) = row_opt else { continue };
                if !remaining.iter().all(|&ei| row[ei].1 <= row[ei].0) {
                    continue;
                }
                let drops = remaining.iter().filter(|&&ei| row[ei].1 < row[ei].0).count();
                if drops > best_drop {
                    best_drop = drops;
                    best_ci = Some(ci);
                }
            }
            let pick = best_ci?;
            chosen.push(pick);
            let row = vals[pick].as_ref().unwrap();
            remaining.retain(|&ei| !(row[ei].1 < row[ei].0));
        }
        if remaining.is_empty() && !chosen.is_empty() {
            Some(chosen.into_iter().map(|ci| cands[ci].clone()).collect())
        } else {
            None
        }
    };

    let empty_ban = HashSet::new();
    if let Some(r0) = build_from(&empty_ban) {
        let key = serde_json::to_string(&r0).unwrap_or_default();
        if seen_ranks.insert(key) {
            ranks.push(r0.clone());
        }
        // Try excluding the first component to explore alternative lex rankings
        if let Some(first_idx) = cands.iter().position(|c| c == &r0[0]) {
            let mut ban = HashSet::new();
            ban.insert(first_idx);
            if let Some(r1) = build_from(&ban) {
                let key = serde_json::to_string(&r1).unwrap_or_default();
                if seen_ranks.insert(key) {
                    ranks.push(r1);
                }
            }
        }
    }

    ranks
}

/// Synthesizes a linear or lexicographic ranking function `Vec<E>` for `lp` under invariants
/// `laws`, strictly proving termination via `gdp_wired_solver::prove_loop`.
pub fn find_rank(lp: &Loop, laws: &[Law], opts: &mut ProveOptions) -> Option<Vec<E>> {
    let cands = candidate_rank_terms(lp, laws);
    let mut edges = sample_loop_edges(lp, laws);
    let mut tried: HashSet<String> = HashSet::new();

    for _round in 0..6 {
        if opts.budget.exhausted() {
            break;
        }
        let ranks = synthesize_lex_ranks(&cands, &edges, 3);
        let mut added_edge = false;

        for rank in ranks {
            let key = serde_json::to_string(&rank).unwrap_or_default();
            if !tried.insert(key) {
                continue;
            }
            let v = prove_loop(lp, laws, &rank, opts);
            if v.proven && v.checked {
                return Some(rank);
            }
            if let Some(ref w) = v.witness {
                if let Some(edge) = edge_from_witness(lp, w) {
                    if !edges.contains(&edge) {
                        edges.push(edge);
                        added_edge = true;
                    }
                }
            }
        }
        if !added_edge {
            break;
        }
    }

    // Final fallback: constant rank 0 (when `lp.cond` is unreachable / vacuously terminating)
    let zero_rank = vec![E::konst(0)];
    let v = prove_loop(lp, laws, &zero_rank, opts);
    if v.proven && v.checked {
        return Some(zero_rank);
    }

    None
}
