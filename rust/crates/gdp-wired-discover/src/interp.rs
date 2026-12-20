//! McMillan/Pudlák-style Craig interpolation off `cdcl::Dag` refutations and
//! Interpolation-based Model Checking (IMC).
//!
//! Nothing here is trusted: extracted interpolants are candidate invariants, and `imc_prove`
//! verifies the final invariant set through `gdp_wired_kernel::check_laws`.

use crate::util::{collect_vars_c, is_false_c, is_true_c, lin_to_c, rename_vars_c, simp_c_const};
use gdp_wired_ir::{
    C, Constraint, E, Goal, Instances, Law, Lin, Machine, Step, StepLaw, StepWhen, Verdict,
    WorkBudget,
};
use gdp_wired_kernel::{
    Path, Subst, atom_of, check_laws, column_term, kernel_false_c, kernel_true_c, plain_of,
    step_law_obligations, subst_c,
};
use gdp_wired_solver::cdcl::{self, CdclOptions, CdclOutcome, DagNode, grow_cdcl_with_dag};
use gdp_wired_solver::{ProveOptions, ProveOutcome, SolverVerdict, grow, prove_laws, solve};
use indexmap::IndexMap;
use std::collections::{BTreeSet, HashMap, HashSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Side {
    A,
    B,
    Shared,
}

fn lin_add_scaled(x: &Lin, mx: i64, y: &Lin, my: i64) -> Option<Lin> {
    let mut terms: IndexMap<String, i64> = IndexMap::new();
    for (k, c) in x.iter_js_order() {
        let v = c.checked_mul(mx)?;
        if v != 0 {
            terms.insert(k.to_string(), v);
        }
    }
    for (k, c) in y.iter_js_order() {
        let v = c.checked_mul(my)?;
        let cur = terms.get(k).copied().unwrap_or(0);
        let next = cur.checked_add(v)?;
        if next == 0 {
            terms.shift_remove(k);
        } else {
            terms.insert(k.to_string(), next);
        }
    }
    Some(Lin { terms })
}

fn cut_lin(l: &Lin, g: i64) -> Option<Lin> {
    if g <= 0 {
        return None;
    }
    let mut terms: IndexMap<String, i64> = IndexMap::new();
    for (k, c) in l.iter_js_order() {
        if k == "1" {
            let ceil_v = if c >= 0 {
                (c + g - 1) / g
            } else {
                c / g
            };
            if ceil_v != 0 {
                terms.insert("1".to_string(), ceil_v);
            }
        } else {
            if c % g != 0 {
                return None;
            }
            let q = c / g;
            if q != 0 {
                terms.insert(k.to_string(), q);
            }
        }
    }
    Some(Lin { terms })
}

fn lin_has_vars(l: &Lin) -> bool {
    l.iter_js_order().any(|(k, c)| k != "1" && c != 0)
}

fn c_or(a: C, b: C) -> C {
    if is_true_c(&a) || is_true_c(&b) {
        kernel_true_c()
    } else if is_false_c(&a) {
        b
    } else if is_false_c(&b) || a == b {
        a
    } else {
        C::or(vec![a, b])
    }
}

fn c_and(a: C, b: C) -> C {
    if is_false_c(&a) || is_false_c(&b) {
        kernel_false_c()
    } else if is_true_c(&a) {
        b
    } else if is_true_c(&b) || a == b {
        a
    } else {
        C::and(vec![a, b])
    }
}

fn collect_lin_var_names(l: &Lin, out: &mut BTreeSet<String>) {
    for (k, c) in l.iter_js_order() {
        if k == "1" || c == 0 {
            continue;
        }
        if k.starts_with('⟦') {
            if let Some(t) = column_term(k) {
                crate::util::collect_vars_e(&t, out);
            } else {
                out.insert(k.to_string());
            }
        } else {
            out.insert(k.to_string());
        }
    }
}

fn replay_leaf_single<F>(
    steps: &[Step],
    row_fn: &F,
    name_side: &dyn Fn(&str) -> Option<Side>,
) -> Option<C>
where
    F: Fn(usize) -> Option<(Lin, bool)>,
{
    let mut tot: Vec<Lin> = Vec::with_capacity(steps.len());
    let mut ap: Vec<Lin> = Vec::with_capacity(steps.len());
    for st in steps {
        match *st {
            Step::Input { index } => {
                let (lin, is_a) = row_fn(index)?;
                ap.push(if is_a { lin.clone() } else { Lin::zero() });
                tot.push(lin);
            }
            Step::Combine { a, ma, b, mb } => {
                let t = lin_add_scaled(tot.get(a)?, ma, tot.get(b)?, mb)?;
                let p = lin_add_scaled(ap.get(a)?, ma, ap.get(b)?, mb)?;
                tot.push(t);
                ap.push(p);
            }
            Step::Cut { of, g } => {
                let t0 = tot.get(of)?;
                let a0 = ap.get(of)?;
                let b0 = lin_add_scaled(t0, 1, a0, -1)?;
                let t1 = cut_lin(t0, g)?;
                let a_vars = lin_has_vars(a0);
                let b_vars = lin_has_vars(&b0);
                if a_vars && b_vars {
                    return None;
                }
                let ap1 = if !b_vars {
                    cut_lin(a0, g)?
                } else {
                    let cb = cut_lin(&b0, g)?;
                    lin_add_scaled(&t1, 1, &cb, -1)?
                };
                tot.push(t1);
                ap.push(ap1);
            }
        }
    }
    let p = ap.last()?;
    for (k, c) in p.iter_js_order() {
        if k == "1" || c == 0 {
            continue;
        }
        if name_side(k) != Some(Side::Shared) {
            return None;
        }
    }
    if !lin_has_vars(p) {
        Some(if p.constant() > 0 {
            kernel_false_c()
        } else {
            kernel_true_c()
        })
    } else {
        Some(lin_to_c(p))
    }
}

fn replay_leaf<F>(
    steps: &[Step],
    row_fn: &F,
    name_side: &dyn Fn(&str) -> Option<Side>,
) -> Option<C>
where
    F: Fn(usize) -> Option<(Lin, bool)>,
{
    if let Some(c) = replay_leaf_single(steps, row_fn, name_side) {
        return Some(c);
    }
    // If a Gomory cut mixed A and B variables, re-refute the same input rows over Q (cut-free Farkas).
    if !steps.iter().any(|s| matches!(s, Step::Cut { .. })) {
        return None;
    }
    let mut used: Vec<usize> = Vec::new();
    for s in steps {
        if let Step::Input { index } = *s {
            if !used.contains(&index) {
                used.push(index);
            }
        }
    }
    let mut cs = Vec::with_capacity(used.len());
    for &idx in &used {
        let (lin, _) = row_fn(idx)?;
        cs.push(Constraint::new(lin, ""));
    }
    let mut budget = WorkBudget::new(200_000);
    let SolverVerdict::Refuted { steps: q_steps } = solve(&cs, false, &mut budget) else {
        return None;
    };
    let remapped: Vec<Step> = q_steps
        .into_iter()
        .map(|s| match s {
            Step::Input { index } => Step::Input { index: used[index] },
            other => other,
        })
        .collect();
    replay_leaf_single(&remapped, row_fn, name_side)
}

/// Extracts a Craig interpolant `I` over `shared_vars` from a `cdcl::Dag` refutation where
/// hypotheses in `a_hyps` belong to partition `A` and all remaining hypotheses belong to `B`.
///
/// Implements McMillan's interpolation system over linear-arithmetic resolution DAGs:
/// - `A ⊨ I`
/// - `I ∧ B` is unsatisfiable
/// - Every variable occurring in `I` lies in `shared_vars`.
pub fn extract_interpolant(
    dag: &cdcl::Dag,
    a_hyps: &[usize],
    shared_vars: &BTreeSet<String>,
) -> Option<C> {
    if dag.nodes.is_empty() || dag.top >= dag.nodes.len() {
        return None;
    }
    let a_set: HashSet<usize> = a_hyps.iter().copied().collect();

    // Infer A-local and B-local variables from hypothesis-attributed rows in the DAG.
    let mut a_vars: BTreeSet<String> = BTreeSet::new();
    let mut b_vars: BTreeSet<String> = BTreeSet::new();
    for node in &dag.nodes {
        match node {
            DagNode::Leaf {
                inputs,
                src: Some(srcs),
                ..
            } => {
                for (lin, &h) in inputs.iter().zip(srcs.iter()) {
                    if h >= 0 {
                        if a_set.contains(&(h as usize)) {
                            collect_lin_var_names(lin, &mut a_vars);
                        } else {
                            collect_lin_var_names(lin, &mut b_vars);
                        }
                    }
                }
            }
            DagNode::Hyp { hyp, lits } => {
                let target = if a_set.contains(hyp) {
                    &mut a_vars
                } else {
                    &mut b_vars
                };
                for (lin, _) in lits {
                    collect_lin_var_names(lin, target);
                }
            }
            _ => {}
        }
    }

    let name_side = |n: &str| -> Option<Side> {
        if n.starts_with('⟦') {
            let t = column_term(n)?;
            let mut vs = BTreeSet::new();
            crate::util::collect_vars_e(&t, &mut vs);
            let mut has_a = false;
            let mut has_b = false;
            for v in vs {
                if shared_vars.contains(&v) {
                    continue;
                }
                let in_a = a_vars.contains(&v);
                let in_b = b_vars.contains(&v);
                if in_a && in_b {
                    return None;
                }
                if in_a {
                    has_a = true;
                } else if in_b {
                    has_b = true;
                }
            }
            return match (has_a, has_b) {
                (true, true) => None,
                (true, false) => Some(Side::A),
                (false, true) => Some(Side::B),
                (false, false) => Some(Side::Shared),
            };
        }
        if shared_vars.contains(n) {
            return Some(Side::Shared);
        }
        let in_a = a_vars.contains(n);
        let in_b = b_vars.contains(n);
        match (in_a, in_b) {
            (true, false) => Some(Side::A),
            (false, true) => Some(Side::B),
            (false, false) => Some(Side::A),
            (true, true) => None,
        }
    };

    let lin_side = |l: &Lin| -> Option<Side> {
        let mut has_a = false;
        let mut has_b = false;
        for (k, c) in l.iter_js_order() {
            if k == "1" || c == 0 {
                continue;
            }
            match name_side(k)? {
                Side::A => has_a = true,
                Side::B => has_b = true,
                Side::Shared => {}
            }
        }
        match (has_a, has_b) {
            (true, true) => None,
            (true, false) => Some(Side::A),
            (false, true) => Some(Side::B),
            (false, false) => Some(Side::Shared),
        }
    };

    let max_formula_nodes = 50_000usize;
    let mut made = 0usize;
    let mut memo: HashMap<usize, Option<C>> = HashMap::new();
    let mut stack: Vec<usize> = vec![dag.top];

    while let Some(&idx) = stack.last() {
        if memo.contains_key(&idx) {
            stack.pop();
            continue;
        }
        match &dag.nodes[idx] {
            DagNode::Res { yes, no, on } => {
                if lin_side(on).is_none() {
                    stack.pop();
                    memo.insert(idx, None);
                    continue;
                }
                let mut pushed = false;
                if !memo.contains_key(yes) {
                    stack.push(*yes);
                    pushed = true;
                }
                if !memo.contains_key(no) {
                    stack.push(*no);
                    pushed = true;
                }
                if pushed {
                    continue;
                }
                stack.pop();
                let side = lin_side(on).unwrap();
                let res = match (memo.get(yes).and_then(|o| o.clone()), memo.get(no).and_then(|o| o.clone())) {
                    (Some(iy), Some(in_)) => {
                        made += 1;
                        if made > max_formula_nodes {
                            return None;
                        }
                        if side == Side::B {
                            Some(c_and(iy, in_))
                        } else {
                            Some(c_or(iy, in_))
                        }
                    }
                    _ => None,
                };
                memo.insert(idx, res);
            }
            DagNode::Hyp { hyp, lits } => {
                stack.pop();
                let out = if a_set.contains(hyp) {
                    kernel_false_c()
                } else {
                    let mut acc = kernel_true_c();
                    for (lin, holds) in lits {
                        if lin_side(lin) == Some(Side::Shared) {
                            acc = c_and(lin_to_c(&atom_of(lin, *holds).lin), acc);
                        }
                    }
                    acc
                };
                memo.insert(idx, Some(out));
            }
            DagNode::Leaf {
                inputs,
                steps,
                src,
                lits,
            } => {
                stack.pop();
                let row_fn = |k: usize| -> Option<(Lin, bool)> {
                    let lin = inputs.get(k)?.clone();
                    if let Some(srcs) = src {
                        if let Some(&h) = srcs.get(k) {
                            if h >= 0 {
                                return Some((lin, a_set.contains(&(h as usize))));
                            }
                        }
                    }
                    let side = lin_side(&lin)?;
                    Some((lin, side != Side::B))
                };
                let base = replay_leaf(steps, &row_fn, &name_side);
                let out = base.map(|p| {
                    let mut acc = p;
                    if let Some(ls) = lits {
                        for (lin, holds) in ls {
                            if lin_side(lin) == Some(Side::Shared) {
                                acc = c_and(lin_to_c(&atom_of(lin, *holds).lin), acc);
                            }
                        }
                    }
                    acc
                });
                if out.is_some() {
                    made += 1;
                    if made > max_formula_nodes {
                        return None;
                    }
                }
                memo.insert(idx, out);
            }
        }
    }

    let itp = memo.get(&dag.top)?.clone()?;
    let simplified = simp_c_const(&itp);

    // Final sanity check: every variable in the interpolant must be in `shared_vars`.
    let mut vars = BTreeSet::new();
    collect_vars_c(&simplified, &mut vars);
    if vars.iter().all(|v| shared_vars.contains(v)) {
        Some(simplified)
    } else {
        None
    }
}

/// Builds a stuttered copy of `m` whose transitions freeze whenever `target` is violated.
fn stutter_machine(m: &Machine, target: &Law) -> Machine {
    let bad = C::not(target.holds.clone());
    let mut next_state = IndexMap::new();
    for s in m.state.keys() {
        let orig = m
            .step
            .state
            .as_ref()
            .and_then(|st| st.get(s))
            .cloned()
            .unwrap_or_else(|| E::var(s.clone()));
        next_state.insert(s.clone(), E::ite(bad.clone(), E::var(s.clone()), orig));
    }
    let mut out = m.clone();
    out.step.state = Some(next_state);
    if let Some(assume) = &m.assume {
        out.assume = Some(C::or(vec![bad, assume.clone()]));
    }
    out
}

fn hyp_max_step(m: &Machine, h: &C) -> usize {
    let mut vars = BTreeSet::new();
    collect_vars_c(h, &mut vars);
    let mut max_s = 0usize;
    for v in vars {
        if let Some(pos) = v.rfind(['~', '@']) {
            if let Ok(n) = v[pos + 1..].parse::<usize>() {
                max_s = max_s.max(n);
                continue;
            }
        }
        if m.inputs.iter().any(|i| i == &v) {
            max_s = max_s.max(1);
        }
    }
    max_s
}

/// Checks whether `lhs => rhs` (under optional `pre`) is valid by refuting `[pre?, lhs, !rhs]`.
fn implies_valid(pre: Option<&C>, lhs: &C, rhs: &C, opts: &mut ProveOptions) -> bool {
    let mut hyps = Vec::new();
    if let Some(p) = pre {
        hyps.push(p.clone());
    }
    hyps.push(lhs.clone());
    hyps.push(C::not(rhs.clone()));
    let g = Goal::new("imc_fixpoint", hyps);
    if opts.use_cdcl {
        let cdcl_opts = CdclOptions {
            model_only: true,
            record_dag: false,
            ..CdclOptions::default()
        };
        match grow_cdcl_with_dag(&g, &Path::new(), &mut opts.budget, &cdcl_opts) {
            CdclOutcome::Refuted { .. } | CdclOutcome::Proved { .. } => return true,
            CdclOutcome::Sat { .. } => return false,
            CdclOutcome::Unknown { .. } => {}
        }
    }
    matches!(grow(&g, opts), ProveOutcome::Proved { .. })
}

/// Interpolation-based Model Checking (McMillan's IMC):
/// extracts candidate inductive invariants from bounded CDCL refutation DAGs and verifies the
/// final invariant set in `gdp_wired_kernel::check_laws`.
pub fn imc_prove(m: &Machine, target: &Law, max_k: usize, opts: &mut ProveOptions) -> Verdict {
    // Direct 1-induction check first
    let direct = prove_laws(m, std::slice::from_ref(target), opts);
    if direct.proven
        && direct.checked
        && direct
            .proof
            .as_ref()
            .is_none_or(|p| check_laws(m, std::slice::from_ref(target), p))
    {
        return direct;
    }

    let plain = match plain_of(m) {
        Ok(p) => p,
        Err(e) => return Verdict::failed(Some(target.name.clone()), "refused", Some(e), None),
    };
    if plain.maps.as_ref().is_some_and(|ms| !ms.is_empty())
        || plain.input_maps.as_ref().is_some_and(|im| !im.is_empty())
        || target.forall.is_some()
    {
        return Verdict::failed(
            Some(target.name.clone()),
            "refused",
            Some("IMC currently supports scalar machines and unquantified laws".into()),
            None,
        );
    }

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
    let target_primed = subst_c(&target.holds, &Subst::vars_only(after_vars));

    // Shared variables across the step-1 boundary: `s~1` for each state var plus `params`.
    let mut shared_vars: BTreeSet<String> = plain.params.iter().cloned().collect();
    let mut rename_back: IndexMap<String, String> = IndexMap::new();
    for s in plain.state.keys() {
        let s1 = format!("{s}~1");
        shared_vars.insert(s1.clone());
        rename_back.insert(s1, s.clone());
    }

    let sm = stutter_machine(&plain, target);
    let k_hi = max_k.clamp(2, 64);

    for k in 2..=k_hi {
        if opts.budget.exhausted() {
            break;
        }
        let mut r = start_c.clone();
        for iter in 0..24 {
            if opts.budget.exhausted() {
                break;
            }
            let sl = StepLaw {
                name: format!("imc_k{k}_i{iter}"),
                when: Some(StepWhen::One(r.clone())),
                then: target_primed.clone(),
                forall: None,
                keys: None,
                steps: Some(k),
            };
            let Ok(mut gs) = step_law_obligations(&sm, &[], &Instances::new(), &sl) else {
                break;
            };
            let g = gs.remove(0);

            // Partition hypotheses: A = step <= 1, B = step >= 2
            let a_hyps: Vec<usize> = g
                .hyps
                .iter()
                .enumerate()
                .filter(|(_, h)| hyp_max_step(&sm, h) <= 1)
                .map(|(i, _)| i)
                .collect();

            let cdcl_opts = CdclOptions {
                model_only: true,
                record_dag: true,
                ..CdclOptions::default()
            };
            match grow_cdcl_with_dag(&g, &Path::new(), &mut opts.budget, &cdcl_opts) {
                CdclOutcome::Sat { witness, .. } => {
                    if iter == 0 {
                        return Verdict::failed(
                            Some(target.name.clone()),
                            "sat",
                            Some(format!("IMC found bounded counterexample at depth {k}")),
                            Some(witness),
                        );
                    }
                    // Spurious on over-approximated R -> increase unrolling depth k
                    break;
                }
                CdclOutcome::Refuted { dag: Some(dag), .. }
                | CdclOutcome::Proved { dag, .. } => {
                    let Some(itp_at_1) = extract_interpolant(&dag, &a_hyps, &shared_vars) else {
                        break;
                    };
                    let itp = simp_c_const(&rename_vars_c(&itp_at_1, &rename_back));

                    // Check fixpoint: itp => r
                    let fixed = implies_valid(plain.pre.as_ref(), &itp, &r, opts);
                    let next_r = if fixed {
                        r.clone()
                    } else {
                        simp_c_const(&C::or(vec![r.clone(), itp.clone()]))
                    };

                    // Test candidate invariant `[inv_law, target]` in the trusted kernel!
                    let inv_law = Law::new(format!("{}$imc", target.name), next_r.clone());
                    let cand_laws = vec![inv_law, target.clone()];
                    let v = prove_laws(m, &cand_laws, opts);
                    if v.proven && v.checked {
                        let ok = v
                            .proof
                            .as_ref()
                            .is_none_or(|p| check_laws(m, &cand_laws, p));
                        if ok {
                            return v;
                        }
                    }

                    // Also try `itp` alone as helper invariant beside `target`
                    let itp_law = Law::new(format!("{}$itp", target.name), itp);
                    let cand2 = vec![itp_law, target.clone()];
                    let v2 = prove_laws(m, &cand2, opts);
                    if v2.proven && v2.checked {
                        let ok = v2.proof.as_ref().is_none_or(|p| check_laws(m, &cand2, p));
                        if ok {
                            return v2;
                        }
                    }

                    if fixed {
                        // Fixed point was reached, break to avoid looping
                        break;
                    }
                    r = next_r;
                }
                CdclOutcome::Refuted { dag: None, .. } | CdclOutcome::Unknown { .. } => {
                    break;
                }
            }
        }
    }

    Verdict::failed(
        Some(target.name.clone()),
        "unknown",
        Some(format!("IMC did not converge within max_k = {k_hi}")),
        None,
    )
}
