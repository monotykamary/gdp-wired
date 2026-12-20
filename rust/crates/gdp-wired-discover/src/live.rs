//! Liveness rank synthesis (`find_leads_to`), verified via `gdp_wired_solver::prove_liveness`.
//!
//! Nothing here is trusted: every `proven: true, checked: true` verdict returned by `find_leads_to`
//! is verified by `prove_liveness` (which checks every `liveness_parts` step law and helpful-request
//! enabledness obligation through `gdp_wired_kernel`).

use crate::infer::{InferOptions, infer_laws};
use crate::util::{
    comparisons_in_c, comparisons_in_e, is_plain_e, machine_constants, mentions_any_e, simp_e_const,
};
use gdp_wired_ir::{
    C, E, Env, Fairness, Helpful, Law, Liveness, Machine, Request, SeededRng, State, Verdict,
    allowed, eval_c, eval_e, eval_law, init_state, step_state,
};
use gdp_wired_kernel::{Subst, kernel_true_c, liveness_helpful, plain_of, subst_e};
use gdp_wired_solver::{ProveOptions, prove_liveness};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

#[derive(Clone, Debug)]
struct SampledStep {
    params: Env,
    before: State,
    after: State,
    must_lower: bool,
}

fn push_term(out: &mut Vec<E>, seen: &mut HashSet<String>, e: E, inputs: &[String]) {
    let e = simp_e_const(&e);
    if matches!(e, E::Const { .. }) || !is_plain_e(&e) || mentions_any_e(&e, inputs) {
        return;
    }
    let key = serde_json::to_string(&e).unwrap_or_default();
    if seen.insert(key) {
        out.push(e);
    }
}

/// Computes a Tarjan SCC topological level expression for a small-domain state variable `x`
/// based on observed pending-to-pending transitions.
fn control_rank_term(x: &E, steps: &[SampledStep], m: &Machine) -> Option<E> {
    let mut graph: BTreeMap<u64, BTreeSet<u64>> = BTreeMap::new();
    for st in steps {
        let a = eval_e(x, &st.params, &st.before, m).ok()?;
        let b = eval_e(x, &st.params, &st.after, m).ok()?;
        graph.entry(b).or_default();
        if a != b {
            graph.entry(a).or_default().insert(b);
        } else {
            graph.entry(a).or_default();
        }
    }
    if graph.len() < 2 || graph.len() > 16 {
        return None;
    }

    // Tarjan SCC
    let mut index_map: HashMap<u64, usize> = HashMap::new();
    let mut lowlink: HashMap<u64, usize> = HashMap::new();
    let mut comp_of: HashMap<u64, usize> = HashMap::new();
    let mut stack: Vec<u64> = Vec::new();
    let mut next_idx = 0usize;
    let mut next_comp = 0usize;

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        v: u64,
        graph: &BTreeMap<u64, BTreeSet<u64>>,
        index_map: &mut HashMap<u64, usize>,
        lowlink: &mut HashMap<u64, usize>,
        comp_of: &mut HashMap<u64, usize>,
        stack: &mut Vec<u64>,
        next_idx: &mut usize,
        next_comp: &mut usize,
    ) {
        let idx = *next_idx;
        *next_idx += 1;
        index_map.insert(v, idx);
        lowlink.insert(v, idx);
        stack.push(v);

        if let Some(nbrs) = graph.get(&v) {
            for &w in nbrs {
                if !index_map.contains_key(&w) {
                    dfs(
                        w, graph, index_map, lowlink, comp_of, stack, next_idx, next_comp,
                    );
                    let lw = lowlink[&w];
                    let lv = lowlink[&v];
                    lowlink.insert(v, lv.min(lw));
                } else if !comp_of.contains_key(&w) {
                    let iw = index_map[&w];
                    let lv = lowlink[&v];
                    lowlink.insert(v, lv.min(iw));
                }
            }
        }

        if lowlink[&v] == index_map[&v] {
            let cid = *next_comp;
            *next_comp += 1;
            loop {
                let w = stack.pop().unwrap();
                comp_of.insert(w, cid);
                if w == v {
                    break;
                }
            }
        }
    }

    let nodes: Vec<u64> = graph.keys().copied().collect();
    for &v in &nodes {
        if !index_map.contains_key(&v) {
            dfs(
                v,
                &graph,
                &mut index_map,
                &mut lowlink,
                &mut comp_of,
                &mut stack,
                &mut next_idx,
                &mut next_comp,
            );
        }
    }

    // Tarjan assigns SCC IDs in reverse topological order (sinks first), so computing levels in 0..next_comp works bottom-up.
    let mut level: Vec<u64> = vec![0; next_comp];
    for cid in 0..next_comp {
        let mut lv = 0u64;
        for (&a, nbrs) in &graph {
            if comp_of[&a] != cid {
                continue;
            }
            for &b in nbrs {
                let bc = comp_of[&b];
                if bc != cid {
                    lv = lv.max(level[bc] + 1);
                }
            }
        }
        level[cid] = lv;
    }

    if level.iter().all(|&lv| lv == 0) {
        return None;
    }
    let pairs: Vec<(u64, u64)> = nodes.into_iter().map(|v| (v, level[comp_of[&v]])).collect();
    let mut acc = E::konst(pairs.last()?.1);
    for &(val, lv) in pairs[..pairs.len() - 1].iter().rev() {
        acc = E::ite(C::eq(x.clone(), E::konst(val)), E::konst(lv), acc);
    }
    Some(acc)
}

fn candidate_liveness_terms(
    m: &Machine,
    laws: &[Law],
    from: &C,
    to: &C,
    helpful: &[(C, indexmap::IndexMap<String, E>)],
    steps: &[SampledStep],
) -> Vec<E> {
    let mut out = Vec::new();
    let mut seen = HashSet::new();

    // 1. Control ranks for small-domain state vars
    for s in m.state.keys() {
        let vs = E::var(s.clone());
        if let Some(cr) = control_rank_term(&vs, steps, m) {
            push_term(&mut out, &mut seen, cr, &m.inputs);
        }
    }

    // 2. Single state variables
    for s in m.state.keys() {
        push_term(&mut out, &mut seen, E::var(s.clone()), &m.inputs);
    }

    // 3. Distances from comparisons in step, assume, from, to, helpful regions
    let mut comps = Vec::new();
    comparisons_in_c(from, &mut comps);
    comparisons_in_c(to, &mut comps);
    if let Some(assume) = &m.assume {
        comparisons_in_c(assume, &mut comps);
    }
    if let Some(st) = &m.step.state {
        for e in st.values() {
            comparisons_in_e(e, &mut comps);
        }
    }
    if let Some(fl) = &m.step.flags {
        for c in fl.values() {
            comparisons_in_c(c, &mut comps);
        }
    }
    for (w, req) in helpful {
        comparisons_in_c(w, &mut comps);
        let sub = Subst::vars_only(req.clone());
        let mut step_comps = Vec::new();
        if let Some(st) = &m.step.state {
            for e in st.values() {
                comparisons_in_e(e, &mut step_comps);
            }
        }
        if let Some(assume) = &m.assume {
            comparisons_in_c(assume, &mut step_comps);
        }
        for (a, b) in step_comps {
            comps.push((subst_e(&a, &sub), subst_e(&b, &sub)));
        }
    }
    for (a, b) in comps {
        if mentions_any_e(&a, &m.inputs) || mentions_any_e(&b, &m.inputs) {
            continue;
        }
        push_term(&mut out, &mut seen, E::sub(b.clone(), a.clone()), &m.inputs);
        push_term(&mut out, &mut seen, E::sub(a.clone(), b.clone()), &m.inputs);
        push_term(
            &mut out,
            &mut seen,
            E::sub(E::add(b.clone(), E::konst(1)), a.clone()),
            &m.inputs,
        );
        push_term(
            &mut out,
            &mut seen,
            E::sub(E::add(a, E::konst(1)), b),
            &m.inputs,
        );
    }

    // 4. Param/const minus state var and pairwise sums
    let state_vars: Vec<String> = m.state.keys().cloned().collect();
    let consts = machine_constants(m, laws);
    for s in &state_vars {
        let vs = E::var(s.clone());
        for p in &m.params {
            push_term(
                &mut out,
                &mut seen,
                E::sub(E::var(p.clone()), vs.clone()),
                &m.inputs,
            );
        }
        for &c in &consts {
            if c > 0 && c <= 1000 {
                push_term(&mut out, &mut seen, E::sub(E::konst(c), vs.clone()), &m.inputs);
            }
        }
    }
    for i in 0..state_vars.len() {
        for j in (i + 1)..state_vars.len() {
            push_term(
                &mut out,
                &mut seen,
                E::add(E::var(state_vars[i].clone()), E::var(state_vars[j].clone())),
                &m.inputs,
            );
        }
    }

    // 5. Region indicator terms: `if region then 0 else 1` / `if region then 1 else 0`
    for (w, _) in helpful {
        if !mentions_any_e(&E::ite(w.clone(), E::konst(1), E::konst(0)), &m.inputs) {
            push_term(
                &mut out,
                &mut seen,
                E::ite(w.clone(), E::konst(1), E::konst(0)),
                &m.inputs,
            );
            push_term(
                &mut out,
                &mut seen,
                E::ite(w.clone(), E::konst(0), E::konst(1)),
                &m.inputs,
            );
        }
    }

    out
}

fn is_pending(from: &C, to: &C, params: &Env, st: &State, m: &Machine) -> bool {
    matches!(eval_c(from, params, st, m), Ok(true))
        && matches!(eval_c(to, params, st, m), Ok(false))
}

fn sample_liveness_steps(
    m: &Machine,
    laws: &[Law],
    from: &C,
    to: &C,
    helpful: &[(C, indexmap::IndexMap<String, E>)],
    fairness: Fairness,
) -> Vec<SampledStep> {
    let mut pool_set: BTreeSet<u64> = [0, 1, 2, 3, 5].into_iter().collect();
    for c in machine_constants(m, laws) {
        if c <= 200 {
            pool_set.insert(c);
            if c > 0 {
                pool_set.insert(c - 1);
            }
            pool_set.insert(c + 1);
        }
    }
    let pool: Vec<u64> = pool_set.into_iter().collect();
    let mut rng = SeededRng::new(31);
    let mut steps = Vec::new();

    let try_step = |params: &Env,
                    st: &State,
                    pick_h: Option<usize>,
                    rng: &mut SeededRng,
                    steps: &mut Vec<SampledStep>|
     -> Option<State> {
        let mut req = Request::default();
        for inp in &m.inputs {
            req.scalars
                .insert(inp.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
        }
        if let Some(hi) = pick_h {
            for (k_in, term) in &helpful[hi].1 {
                if let Ok(v) = eval_e(term, params, st, m) {
                    req.scalars.insert(k_in.clone(), v);
                }
            }
        }
        if !matches!(allowed(m, params, st, &req), Ok(true)) {
            return None;
        }
        let (next, _) = step_state(m, params, st, &req).ok()?;
        if is_pending(from, to, params, st, m) && is_pending(from, to, params, &next, m) {
            let was: Vec<bool> = helpful
                .iter()
                .map(|(w, _)| matches!(eval_c(w, params, st, m), Ok(true)))
                .collect();
            let now: Vec<bool> = helpful
                .iter()
                .map(|(w, _)| matches!(eval_c(w, params, &next, m), Ok(true)))
                .collect();
            let matches_h = helpful.iter().enumerate().any(|(i, (_, hreq))| {
                was[i]
                    && hreq.iter().all(|(k_in, term)| {
                        eval_e(term, params, st, m).ok() == req.scalars.get(k_in).copied()
                    })
            });
            let left_region = was.iter().zip(now.iter()).any(|(&a, &b)| a && !b);
            let must_lower = match fairness {
                Fairness::Weak => matches_h || left_region,
                Fairness::Strong => matches_h && helpful.len() == 1,
            };
            steps.push(SampledStep {
                params: params.clone(),
                before: st.clone(),
                after: next.clone(),
                must_lower,
            });
        }
        Some(next)
    };

    // Runs from start
    for _ in 0..40 {
        if steps.len() >= 200 {
            break;
        }
        let mut params = Env::new();
        for p in &m.params {
            params.insert(p.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
        }
        let Ok(mut st) = init_state(m, &params) else {
            continue;
        };
        for _ in 0..25 {
            if steps.len() >= 200 {
                break;
            }
            let active: Vec<usize> = helpful
                .iter()
                .enumerate()
                .filter(|(_, (w, _))| matches!(eval_c(w, &params, &st, m), Ok(true)))
                .map(|(i, _)| i)
                .collect();
            let pick = if !active.is_empty() && rng.next_below(2) == 1 {
                Some(active[rng.next_below(active.len() as u64) as usize])
            } else {
                None
            };
            if let Some(next) = try_step(&params, &st, pick, &mut rng, &mut steps) {
                st = next;
            } else if let Some(next) = try_step(&params, &st, None, &mut rng, &mut steps) {
                st = next;
            } else {
                break;
            }
        }
    }

    // Random pending states satisfying `laws`
    for _ in 0..300 {
        if steps.len() >= 300 {
            break;
        }
        let mut params = Env::new();
        for p in &m.params {
            params.insert(p.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
        }
        if let Some(pre) = &m.pre {
            if !matches!(eval_c(pre, &params, &State::default(), m), Ok(true)) {
                continue;
            }
        }
        let mut st = State::default();
        for s in m.state.keys() {
            st.scalars
                .insert(s.clone(), pool[rng.next_below(pool.len() as u64) as usize]);
        }
        if let Some(ms) = &m.maps {
            for (mp, &def) in ms {
                st.maps.insert(mp.clone(), BTreeMap::new());
                st.defaults.insert(mp.clone(), def);
            }
        }
        if !is_pending(from, to, &params, &st, m) {
            continue;
        }
        if !laws
            .iter()
            .all(|l| matches!(eval_law(l, &params, &st, m), Ok(true)))
        {
            continue;
        }
        let active: Vec<usize> = helpful
            .iter()
            .enumerate()
            .filter(|(_, (w, _))| matches!(eval_c(w, &params, &st, m), Ok(true)))
            .map(|(i, _)| i)
            .collect();
        let pick = if !active.is_empty() && rng.next_below(2) == 1 {
            Some(active[rng.next_below(active.len() as u64) as usize])
        } else {
            None
        };
        try_step(&params, &st, pick, &mut rng, &mut steps);
    }

    steps
}

fn step_from_witness(
    m: &Machine,
    from: &C,
    to: &C,
    helpful: &[(C, indexmap::IndexMap<String, E>)],
    fairness: Fairness,
    w: &BTreeMap<String, i64>,
    goal_name: Option<&str>,
) -> Option<SampledStep> {
    let mut params = Env::new();
    for p in &m.params {
        params.insert(p.clone(), w.get(p).copied().unwrap_or(0).max(0) as u64);
    }
    let mut st = State::default();
    for s in m.state.keys() {
        st.scalars
            .insert(s.clone(), w.get(s).copied().unwrap_or(0).max(0) as u64);
    }
    if let Some(ms) = &m.maps {
        for (mp, &def) in ms {
            st.maps.insert(mp.clone(), BTreeMap::new());
            st.defaults.insert(mp.clone(), def);
        }
    }
    let mut req = Request::default();
    for inp in &m.inputs {
        req.scalars
            .insert(inp.clone(), w.get(inp).copied().unwrap_or(0).max(0) as u64);
    }
    if !is_pending(from, to, &params, &st, m) || !matches!(allowed(m, &params, &st, &req), Ok(true))
    {
        return None;
    }
    let (next, _) = step_state(m, &params, &st, &req).ok()?;
    if !is_pending(from, to, &params, &next, m) {
        return None;
    }
    let was: Vec<bool> = helpful
        .iter()
        .map(|(wh, _)| matches!(eval_c(wh, &params, &st, m), Ok(true)))
        .collect();
    let now: Vec<bool> = helpful
        .iter()
        .map(|(wh, _)| matches!(eval_c(wh, &params, &next, m), Ok(true)))
        .collect();
    let is_help_goal = goal_name.is_some_and(|g| g.contains("helpful request"));
    let left_region = was.iter().zip(now.iter()).any(|(&a, &b)| a && !b);
    let must_lower = match fairness {
        Fairness::Weak => is_help_goal || left_region,
        Fairness::Strong => is_help_goal && helpful.len() == 1,
    };
    Some(SampledStep {
        params,
        before: st,
        after: next,
        must_lower,
    })
}

fn select_ranks(cands: &[E], steps: &[SampledStep], m: &Machine) -> Vec<Vec<E>> {
    if !steps.iter().any(|s| s.must_lower) {
        let mut out = vec![vec![E::konst(0)]];
        for c in cands.iter().take(6) {
            out.push(vec![c.clone()]);
        }
        return out;
    }
    let vals: Vec<Option<Vec<(u64, u64)>>> = cands
        .iter()
        .map(|e| {
            let mut row = Vec::with_capacity(steps.len());
            for st in steps {
                let va = eval_e(e, &st.params, &st.before, m).ok()?;
                let vb = eval_e(e, &st.params, &st.after, m).ok()?;
                row.push((va, vb));
            }
            Some(row)
        })
        .collect();

    let mut ranks = Vec::new();
    let mut seen = HashSet::new();

    // 1-component ranks
    for (ci, row_opt) in vals.iter().enumerate() {
        let Some(row) = row_opt else { continue };
        let ok = steps.iter().enumerate().all(|(i, st)| {
            if st.must_lower {
                row[i].1 < row[i].0
            } else {
                row[i].1 <= row[i].0
            }
        });
        if ok {
            let r = vec![cands[ci].clone()];
            let key = serde_json::to_string(&r).unwrap_or_default();
            if seen.insert(key) {
                ranks.push(r);
            }
        }
    }

    // Greedy lexicographic ranks up to dimension 3
    let build = |banned: &HashSet<usize>| -> Option<Vec<E>> {
        let mut left: Vec<usize> = (0..steps.len()).collect();
        let mut chosen: Vec<usize> = Vec::new();
        for _ in 0..3 {
            if !left.iter().any(|&i| steps[i].must_lower) {
                break;
            }
            let mut pick: Option<usize> = None;
            let mut most = 0usize;
            for (ci, row_opt) in vals.iter().enumerate() {
                if banned.contains(&ci) || chosen.contains(&ci) {
                    continue;
                }
                let Some(row) = row_opt else { continue };
                if !left.iter().all(|&i| row[i].1 <= row[i].0) {
                    continue;
                }
                let n = left
                    .iter()
                    .filter(|&&i| steps[i].must_lower && row[i].1 < row[i].0)
                    .count();
                if n > most {
                    most = n;
                    pick = Some(ci);
                }
            }
            let p = pick?;
            chosen.push(p);
            let row = vals[p].as_ref().unwrap();
            left.retain(|&i| !(row[i].1 < row[i].0));
        }
        if left.iter().any(|&i| steps[i].must_lower) {
            None
        } else if chosen.is_empty() {
            Some(vec![E::konst(0)])
        } else {
            Some(chosen.into_iter().map(|ci| cands[ci].clone()).collect())
        }
    };

    let empty = HashSet::new();
    if let Some(r0) = build(&empty) {
        let key = serde_json::to_string(&r0).unwrap_or_default();
        if seen.insert(key) {
            ranks.push(r0.clone());
        }
        if let Some(first_idx) = cands.iter().position(|c| c == &r0[0]) {
            let mut ban = HashSet::new();
            ban.insert(first_idx);
            if let Some(r1) = build(&ban) {
                let key = serde_json::to_string(&r1).unwrap_or_default();
                if seen.insert(key) {
                    ranks.push(r1);
                }
            }
        }
    }

    ranks
}

/// Synthesizes a lexicographic ranking function for `from ~> to` under `helpful` and `fairness`,
/// and verifies it through `gdp_wired_solver::prove_liveness` (and helper invariant inference if needed).
pub fn find_leads_to(
    m: &Machine,
    laws: &[Law],
    from: &C,
    to: &C,
    helpful: Vec<Helpful>,
    fairness: Fairness,
    opts: &mut ProveOptions,
) -> (Verdict, Option<Vec<E>>) {
    if helpful.is_empty() {
        return (
            Verdict::failed(
                Some(format!("{} leads to", m.name)),
                "refused",
                Some("liveness requires at least one helpful request".into()),
                None,
            ),
            None,
        );
    }

    let make_lv = |rank: Vec<E>| Liveness {
        name: format!("{} leads to", m.name),
        from: from.clone(),
        to: to.clone(),
        rank,
        request: None,
        helpful: Some(helpful.clone()),
        fairness: Some(fairness),
        levels: None,
    };

    let probe_lv = make_lv(vec![E::konst(0)]);
    let helpful_pairs = match liveness_helpful(&probe_lv) {
        Ok(h) => h,
        Err(e) => {
            return (
                Verdict::failed(Some(probe_lv.name), "refused", Some(e), None),
                None,
            );
        }
    };

    let plain = match plain_of(m) {
        Ok(p) => p,
        Err(e) => {
            return (
                Verdict::failed(Some(probe_lv.name), "refused", Some(e), None),
                None,
            );
        }
    };

    let mut steps = sample_liveness_steps(&plain, laws, from, to, &helpful_pairs, fairness);
    let mut tried: HashSet<String> = HashSet::new();
    let mut last_verdict = Verdict::failed(
        Some(probe_lv.name.clone()),
        "unknown",
        Some("no ranking function synthesized".into()),
        None,
    );
    let mut best_rank: Option<Vec<E>> = None;

    for _round in 0..6 {
        if opts.budget.exhausted() {
            break;
        }
        let cands = candidate_liveness_terms(&plain, laws, from, to, &helpful_pairs, &steps);
        let ranks = select_ranks(&cands, &steps, &plain);
        let mut learned = false;

        for rank in ranks {
            let key = serde_json::to_string(&rank).unwrap_or_default();
            if !tried.insert(key) {
                continue;
            }
            if best_rank.is_none() {
                best_rank = Some(rank.clone());
            }
            let lv = make_lv(rank.clone());
            let v = prove_liveness(m, laws, &lv, opts);
            if v.proven && v.checked {
                return (v, Some(rank));
            }
            if let Some(ref w) = v.witness {
                if let Some(st) = step_from_witness(
                    &plain,
                    from,
                    to,
                    &helpful_pairs,
                    fairness,
                    w,
                    v.goal.as_deref(),
                ) {
                    steps.push(st);
                    learned = true;
                }
            }
            last_verdict = v;
        }
        if !learned {
            break;
        }
    }

    // Fallback: infer inductive helper invariants on `m` and retry the best rank
    if let Some(ref rank) = best_rank {
        let inf_opts = InferOptions {
            prove_opts: opts.clone(),
            ..InferOptions::default()
        };
        let inf = infer_laws(m, laws, &inf_opts);
        if !inf.laws.is_empty() {
            let mut combined = laws.to_vec();
            combined.extend(inf.laws);
            let lv = make_lv(rank.clone());
            let v = prove_liveness(m, &combined, &lv, opts);
            if v.proven && v.checked {
                return (v, Some(rank.clone()));
            }
            last_verdict = v;
        }
    }

    // Also try constant 0 directly if not yet tried (e.g. 1-step direct transition to `to`)
    let zero = vec![E::konst(0)];
    let zkey = serde_json::to_string(&zero).unwrap_or_default();
    if tried.insert(zkey) {
        let lv = make_lv(zero.clone());
        let v = prove_liveness(m, laws, &lv, opts);
        if v.proven && v.checked {
            return (v, Some(zero));
        }
        last_verdict = v;
    }
    let _ = kernel_true_c();

    (last_verdict, None)
}
