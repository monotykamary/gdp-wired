//! Core split-tree prover (`grow`, `grow_big`), instance discovery + MBQI model rounds,
//! and verified proof entry points (`prove_law`, `prove_laws`, `prove_laws_big`,
//! `prove_step_laws`, `prove_step_laws_big`, `prove_liveness`, `prove_progress`,
//! `prove_loop`, `prove_fold`, `prove_decision`).
//!
//! Port of `kernel/prove.ts`.
//!
//! SOUNDNESS INVARIANT: Nothing in this module is trusted. Every `Proved` outcome and every
//! `Verdict { proven: true, checked: true, .. }` is gated on a real `true` return from
//! `gdp_wired_kernel` (`check`, `check_big`, `check_laws`, `check_laws_big`,
//! `check_step_laws`, `check_step_laws_big`).

use crate::cdcl::{CdclOptions, CdclOutcome, grow_cdcl_with_dag};
use crate::dag_split::{
    DEFAULT_PRE_SPLIT_TERMS, PreSplitOutcome, count_dag_hyps, hyp_ast_info, key_value,
    pre_split_by_selector,
};
use crate::epr::{EprDecision, Patterns, decide_epr, patterns_of};
use crate::function_instances::{fn_keys, match_many, with_facts};
use crate::solver::{
    BigSolverVerdict, SolverVerdict, refute_fast, refute_fast_big, solve, solve_big,
    solve_big_with_max_rows, solve_with_max_rows,
};
use crate::word_division_cuts::word_division_cuts;
use gdp_wired_ir::{
    BigConstraint, BigInt, BigLawsProof, BigLin, BigStep, BigStepProof, BigTree, C, Constraint, E,
    Env, Fold, Goal, Instances, Law, LawsProof, Lin, Liveness, Loop, Machine, MapUpdate, Progress,
    SAFE_MAX, State, Step, StepLaw, StepProof, StepWhen, Tree, Verdict, WorkBudget, eval_c, eval_e,
    exact_big_const, safe_add, safe_mul,
};
use gdp_wired_kernel::{
    BigPath, BigPathAtom, Path, PathAtom, Subst, assumed, atom_of, bcanon, bcanon_flip, bound_of,
    canon, canon_flip, cell_parts, cell_parts_big, check, check_at, check_big, check_big_at,
    check_laws, check_laws_big, check_refutation, check_step_laws, check_step_laws_big,
    column_term, decide, decide_big, decided, decided_big, factors_of, fold_obligations, is_cell,
    is_monomial, kernel_true_c, leaf_constraints_big, linear, linear_big,
    liveness_helpful, liveness_parts, loop_obligations, obligations, plain_key, plain_of,
    progress_obligations, projected, step_law_obligations, step_zone, strongly, subst_c, subst_e,
    truth, truth_big, try_leaf_constraints, with_products, with_products_big, witnesses_of,
};
use indexmap::{IndexMap, IndexSet};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// Configuration and deterministic budget for the core prover.
#[derive(Clone, Debug)]
pub struct ProveOptions {
    pub budget: WorkBudget,
    pub use_cdcl: bool,
    pub use_epr: bool,
    pub max_splits: usize,
    pub max_instances: usize,
}

impl Default for ProveOptions {
    fn default() -> Self {
        Self {
            budget: WorkBudget::new(50_000_000),
            use_cdcl: true,
            use_epr: true,
            max_splits: 200_000,
            max_instances: 512,
        }
    }
}

impl ProveOptions {
    pub fn unlimited() -> Self {
        Self {
            budget: WorkBudget::unlimited(),
            ..Self::default()
        }
    }
}

/// Outcome of proving a single safe-integer `Goal`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProveOutcome {
    Proved { tree: Tree },
    Sat { witness: BTreeMap<String, i64> },
    Unknown { why: String },
}

/// Outcome of proving a single arbitrary-precision `BigInt` `Goal`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BigProveOutcome {
    Proved { tree: BigTree },
    Sat { witness: BTreeMap<String, BigInt> },
    Unknown { why: String },
}

// =================================================================================================
// Open atoms, cell pairs, nearness, and unit-atom detection
// =================================================================================================

/// Collects open split atoms inside expression `e` under `path`.
pub fn open_e(e: &E, path: &Path, out: &mut Vec<Lin>) {
    let mut seen_e = HashMap::new();
    let mut seen_c = HashMap::new();
    open_e_dag(e, path, out, &mut seen_e, &mut seen_c);
}

/// Collects open split atoms inside condition `c` under `path`.
pub fn open_c(c: &C, path: &Path, out: &mut Vec<Lin>) {
    let mut seen_e = HashMap::new();
    let mut seen_c = HashMap::new();
    open_c_dag(c, path, out, &mut seen_e, &mut seen_c);
}

/// Collects open split atoms inside hypothesis `c` (with polarity `positive`) under `path`.
pub fn open_h(c: &C, path: &Path, positive: bool, out: &mut Vec<Lin>) {
    let mut seen_p = HashSet::new();
    let mut seen_n = HashSet::new();
    let mut seen_e = HashMap::new();
    let mut seen_c = HashMap::new();
    open_h_dag(
        c,
        path,
        positive,
        out,
        &mut seen_p,
        &mut seen_n,
        &mut seen_e,
        &mut seen_c,
    );
}

fn open_e_dag(
    e: &E,
    path: &Path,
    out: &mut Vec<Lin>,
    seen_e: &mut HashMap<E, bool>,
    seen_c: &mut HashMap<C, bool>,
) -> bool {
    if matches!(e, E::Var { .. } | E::Const { .. }) {
        return false;
    }
    if let Some(&had) = seen_e.get(e) {
        return had;
    }
    seen_e.insert(e.clone(), false);
    let before = out.len();
    let mut had = false;
    match e {
        E::Var { .. } | E::Const { .. } => {}
        E::Mul { a, .. } => had = open_e_dag(a, path, out, seen_e, seen_c),
        E::Prod { a, b } | E::Tup { a, b } => {
            let ea = open_e_dag(a, path, out, seen_e, seen_c);
            let eb = open_e_dag(b, path, out, seen_e, seen_c);
            had = ea || eb;
        }
        E::Get { key, .. } => had = open_e_dag(key, path, out, seen_e, seen_c),
        E::Proj { k, a } => {
            let inner = match a.as_ref() {
                E::Tup { a: t0, b: t1 } => {
                    if *k == 0 {
                        t0.as_ref()
                    } else {
                        t1.as_ref()
                    }
                }
                other => other,
            };
            had = open_e_dag(inner, path, out, seen_e, seen_c);
        }
        E::If { c, then, els } => {
            had = match truth(c, path) {
                None => open_c_dag(c, path, out, seen_e, seen_c),
                Some(b) => open_e_dag(if b { then } else { els }, path, out, seen_e, seen_c),
            };
        }
        E::Add { a, b } | E::Sub { a, b } | E::Min { a, b } | E::Max { a, b } => {
            let ea = open_e_dag(a, path, out, seen_e, seen_c);
            let eb = open_e_dag(b, path, out, seen_e, seen_c);
            if !matches!(e, E::Add { .. }) {
                if let (Some(la), Some(lb)) = (linear(a, path), linear(b, path)) {
                    if !decided(e, path) {
                        out.push(if matches!(e, E::Sub { .. }) {
                            lb.sub(&la)
                        } else {
                            la.sub(&lb)
                        });
                    }
                }
            }
            had = ea || eb || out.len() > before;
        }
    }
    had = had || out.len() > before;
    if had {
        seen_e.insert(e.clone(), true);
    }
    had
}

fn open_c_dag(
    c: &C,
    path: &Path,
    out: &mut Vec<Lin>,
    seen_e: &mut HashMap<E, bool>,
    seen_c: &mut HashMap<C, bool>,
) -> bool {
    if matches!(c, C::Flag { .. } | C::All { .. }) {
        return false;
    }
    if let Some(&had) = seen_c.get(c) {
        return had;
    }
    seen_c.insert(c.clone(), false);
    if truth(c, path).is_some() {
        return false;
    }
    let before = out.len();
    let mut had = false;
    match c {
        C::Flag { .. } | C::All { .. } => {}
        C::Not { x } => had = open_c_dag(x, path, out, seen_e, seen_c),
        C::And { xs } | C::Or { xs } => {
            for y in xs {
                if open_c_dag(y, path, out, seen_e, seen_c) {
                    had = true;
                }
            }
        }
        C::Eq { a, b } if matches!(a.as_ref(), E::Tup { .. }) && matches!(b.as_ref(), E::Tup { .. }) => {
            if let (E::Tup { a: a1, b: a2 }, E::Tup { a: b1, b: b2 }) = (a.as_ref(), b.as_ref()) {
                let p0 = open_c_dag(&C::eq((**a1).clone(), (**b1).clone()), path, out, seen_e, seen_c);
                let p1 = open_c_dag(&C::eq((**a2).clone(), (**b2).clone()), path, out, seen_e, seen_c);
                had = p0 || p1;
            }
        }
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            let mut own = Vec::new();
            if let (Some(la), Some(lb)) = (linear(a, path), linear(b, path)) {
                let d = la.sub(&lb);
                match c {
                    C::Le { .. } => own.push(d),
                    C::Lt { .. } => own.push(d.add(&Lin::k(1))),
                    C::Eq { .. } => {
                        own.push(d.clone());
                        own.push(d.scale(-1));
                    }
                    _ => unreachable!(),
                }
            }
            let ea = open_e_dag(a, path, out, seen_e, seen_c);
            let eb = open_e_dag(b, path, out, seen_e, seen_c);
            out.extend(own);
            had = ea || eb || out.len() > before;
        }
    }
    had = had || out.len() > before;
    if had {
        seen_c.insert(c.clone(), true);
    }
    had
}

#[allow(clippy::too_many_arguments)]
fn open_h_dag(
    c: &C,
    path: &Path,
    positive: bool,
    out: &mut Vec<Lin>,
    seen_p: &mut HashSet<C>,
    seen_n: &mut HashSet<C>,
    seen_e: &mut HashMap<E, bool>,
    seen_c: &mut HashMap<C, bool>,
) {
    let bag = if positive { &mut *seen_p } else { &mut *seen_n };
    if !bag.insert(c.clone()) {
        return;
    }
    match c {
        C::Not { x } => open_h_dag(x, path, !positive, out, seen_p, seen_n, seen_e, seen_c),
        C::And { xs } if positive => {
            for y in xs {
                open_h_dag(y, path, positive, out, seen_p, seen_n, seen_e, seen_c);
            }
        }
        C::Or { xs } if !positive => {
            for y in xs {
                open_h_dag(y, path, positive, out, seen_p, seen_n, seen_e, seen_c);
            }
        }
        C::And { xs } | C::Or { xs } => {
            if truth(c, path).is_some() {
                return;
            }
            let open: Vec<&C> = xs
                .iter()
                .filter(|y| truth(y, path) != Some(!positive))
                .collect();
            if open.len() == 1 {
                open_h_dag(open[0], path, positive, out, seen_p, seen_n, seen_e, seen_c);
            } else {
                open_c_dag(c, path, out, seen_e, seen_c);
            }
        }
        C::Flag { .. } | C::All { .. } => {}
        C::Eq { a, b } if matches!(a.as_ref(), E::Tup { .. }) && matches!(b.as_ref(), E::Tup { .. }) => {
            if let (E::Tup { a: a1, b: a2 }, E::Tup { a: b1, b: b2 }) = (a.as_ref(), b.as_ref()) {
                let p0 = C::eq((**a1).clone(), (**b1).clone());
                let p1 = C::eq((**a2).clone(), (**b2).clone());
                let expanded = if positive {
                    C::and(vec![p0, p1])
                } else {
                    C::or(vec![C::not(p0), C::not(p1)])
                };
                open_h_dag(&expanded, path, true, out, seen_p, seen_n, seen_e, seen_c);
            }
        }
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            let ea = open_e_dag(a, path, out, seen_e, seen_c);
            let eb = open_e_dag(b, path, out, seen_e, seen_c);
            if !ea && !eb && !positive && matches!(c, C::Eq { .. }) && truth(c, path).is_none() {
                open_c_dag(c, path, out, seen_e, seen_c);
            }
        }
    }
}

/// Key difference pair `(k_a - k_b, k_b - k_a)` for two scalar-keyed cells.
pub fn cell_pair(a: &str, b: &str) -> (Lin, Lin) {
    let ka = cell_parts(a).key.unwrap_or_else(Lin::zero);
    let kb = cell_parts(b).key.unwrap_or_else(Lin::zero);
    let d = ka.sub(&kb);
    let neg = d.scale(-1);
    (d, neg)
}

/// Part-wise key differences for two tuple-keyed cells; `None` if both are scalar-keyed,
/// `Some(vec![])` if mismatched shapes.
pub fn tuple_cell_pairs(a: &str, b: &str) -> Option<Vec<(Lin, Lin)>> {
    let ca = cell_parts(a);
    let cb = cell_parts(b);
    if ca.keys.is_none() && cb.keys.is_none() {
        return None;
    }
    let (Some(ka), Some(kb)) = (ca.keys, cb.keys) else {
        return Some(Vec::new());
    };
    if ka.len() != kb.len() {
        return Some(Vec::new());
    }
    Some(
        ka.iter()
            .zip(kb.iter())
            .map(|(x, y)| {
                let d = x.sub(y);
                let neg = d.scale(-1);
                (d, neg)
            })
            .collect(),
    )
}

/// Returns key-difference atoms for pairs of reads of the same map not yet decided equal/apart.
pub fn open_cells(rows: &[Constraint], path: &Path) -> Vec<Lin> {
    let mut seen = HashSet::new();
    let mut names = Vec::new();
    for r in rows {
        for (n, _) in r.lin.iter_js_order() {
            if n != "1" && seen.insert(n.to_string()) && is_cell(n) {
                names.push(n.to_string());
            }
        }
    }
    let cs: Vec<_> = names.iter().map(|n| cell_parts(n)).collect();
    let dec = |lin: &Lin| -> Option<bool> { decide(lin, path) };
    let mut out = Vec::new();
    for i in 0..names.len() {
        for j in (i + 1)..names.len() {
            if cs[i].map != cs[j].map {
                continue;
            }
            if cs[i].keys.is_some() || cs[j].keys.is_some() {
                if let Some(parts) = tuple_cell_pairs(&names[i], &names[j]) {
                    for (d, neg) in parts {
                        match dec(&d) {
                            None => {
                                out.push(d);
                                break;
                            }
                            Some(true) => match dec(&neg) {
                                None => {
                                    out.push(neg);
                                    break;
                                }
                                Some(true) => continue,
                                Some(false) => break,
                            },
                            Some(false) => break,
                        }
                    }
                }
                continue;
            }
            let (d, neg) = cell_pair(&names[i], &names[j]);
            match dec(&d) {
                None => out.push(d),
                Some(true) if dec(&neg).is_none() => out.push(neg),
                _ => {}
            }
        }
    }
    out
}

fn names_in_c(c: &C, out: &mut HashSet<String>) {
    fn walk_e(e: &E, out: &mut HashSet<String>) {
        match e {
            E::Var { name } => {
                out.insert(name.clone());
            }
            E::Const { .. } => {}
            E::Get { map, key } => {
                out.insert(map.clone());
                walk_e(key, out);
            }
            E::Mul { a, .. } | E::Proj { a, .. } => walk_e(a, out),
            E::Add { a, b }
            | E::Sub { a, b }
            | E::Min { a, b }
            | E::Max { a, b }
            | E::Prod { a, b }
            | E::Tup { a, b } => {
                walk_e(a, out);
                walk_e(b, out);
            }
            E::If { c, then, els } => {
                names_in_c(c, out);
                walk_e(then, out);
                walk_e(els, out);
            }
        }
    }
    match c {
        C::Flag { name } => {
            out.insert(name.clone());
        }
        C::All { c: inner, .. } => names_in_c(inner, out),
        C::Not { x } => names_in_c(x, out),
        C::And { xs } | C::Or { xs } => {
            for y in xs {
                names_in_c(y, out);
            }
        }
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            walk_e(a, out);
            walk_e(b, out);
        }
    }
}

/// Marks whether each hypothesis only mentions variable/map names occurring in the conclusion.
pub fn near_of(goal: &Goal) -> Vec<bool> {
    let mut concl_names = HashSet::new();
    if let Some(last) = goal.hyps.last() {
        names_in_c(last, &mut concl_names);
    }
    goal.hyps
        .iter()
        .map(|h| {
            let mut hs = HashSet::new();
            names_in_c(h, &mut hs);
            hs.iter().all(|n| concl_names.contains(n))
        })
        .collect()
}

/// Detects open atoms already forced at the root by single-variable bounds or exact root rows.
pub fn unit_atoms(goal: &Goal) -> Vec<Lin> {
    let root = Path::new();
    let Ok(rows) = try_leaf_constraints(goal, &root) else {
        return Vec::new();
    };
    let mut given: HashSet<String> = HashSet::new();
    let mut lo: HashMap<String, i64> = HashMap::new();
    let mut hi: HashMap<String, i64> = HashMap::new();
    for r in &rows {
        given.insert(canon(&r.lin));
        let vs: Vec<(&str, i64)> = r
            .lin
            .iter_js_order()
            .filter(|(k, c)| *k != "1" && *c != 0)
            .collect();
        if vs.len() != 1 {
            continue;
        }
        let (x, c) = vs[0];
        let k0 = r.lin.constant();
        if c > 0 {
            let b = (-k0 as f64 / c as f64).floor() as i64;
            hi.entry(x.to_string())
                .and_modify(|prev| *prev = (*prev).min(b))
                .or_insert(b);
        } else {
            let b = (-k0 as f64 / c as f64).ceil() as i64;
            lo.entry(x.to_string())
                .and_modify(|prev| *prev = (*prev).max(b))
                .or_insert(b);
        }
    }

    let range = |lin: &Lin| -> (f64, f64) {
        let mut a = 0.0f64;
        let mut b = 0.0f64;
        for (x, c) in lin.iter_js_order() {
            if x == "1" {
                a += c as f64;
                b += c as f64;
            } else if c > 0 {
                let lx = lo.get(x).map_or(f64::NEG_INFINITY, |&v| v as f64);
                let hx = hi.get(x).map_or(f64::INFINITY, |&v| v as f64);
                a += (c as f64) * lx;
                b += (c as f64) * hx;
            } else if c < 0 {
                let lx = lo.get(x).map_or(f64::NEG_INFINITY, |&v| v as f64);
                let hx = hi.get(x).map_or(f64::INFINITY, |&v| v as f64);
                a += (c as f64) * hx;
                b += (c as f64) * lx;
            }
        }
        (a, b)
    };

    let mut out = Vec::new();
    let mut seen = HashSet::new();
    if goal.hyps.len() > 1 {
        for h in &goal.hyps[..goal.hyps.len() - 1] {
            let mut atoms = Vec::new();
            open_h(h, &root, true, &mut atoms);
            for lin in atoms {
                if lin.terms.keys().all(|k| k == "1") {
                    continue;
                }
                let id = canon(&lin);
                let flip = canon_flip(&lin);
                if seen.contains(&id) || seen.contains(&flip) {
                    continue;
                }
                seen.insert(id.clone());
                let (a, b) = range(&lin);
                if given.contains(&id)
                    || given.contains(&canon(&atom_of(&lin, false).lin))
                    || b <= 0.0
                    || a >= 1.0
                {
                    out.push(lin);
                }
            }
        }
    }
    out
}

/// Collects candidate split atoms in priority order: units, conclusion, near hypotheses,
/// far hypotheses, then open cell pairs.
pub fn open_at(goal: &Goal, path: &Path, rows: &[Constraint]) -> Vec<Lin> {
    open_at_opts(goal, path, rows, true)
}

fn open_at_opts(goal: &Goal, path: &Path, rows: &[Constraint], include_units: bool) -> Vec<Lin> {
    let mut open = Vec::new();
    if include_units {
        open.extend(unit_atoms(goal));
    }
    let hyps = &goal.hyps;
    if let Some((last, rest)) = hyps.split_last() {
        open_h(last, path, true, &mut open);
        let near = near_of(goal);
        for (i, h) in rest.iter().enumerate() {
            if near[i] {
                open_h(h, path, true, &mut open);
            }
        }
        for (i, h) in rest.iter().enumerate() {
            if !near[i] {
                open_h(h, path, true, &mut open);
            }
        }
    }
    open.extend(open_cells(rows, path));
    open
}

// =================================================================================================
// Lifting, widening, nonlinear products/squares, cuts, bisection
// =================================================================================================

pub fn count_leaves(t: &Tree) -> usize {
    match t {
        Tree::Leaf { .. } => 1,
        Tree::Split { yes, no, .. } => count_leaves(yes) + count_leaves(no),
    }
}

pub fn count_leaves_big(t: &BigTree) -> usize {
    match t {
        BigTree::Leaf { .. } => 1,
        BigTree::Split { yes, no, .. } => count_leaves_big(yes) + count_leaves_big(no),
    }
}

/// Lifts a tree proved under `from` (one decision deeper than `to`) to `to` if no leaf
/// depends on that decision, allowing the `no` sibling branch to be skipped!
pub fn lift(goal: &Goal, tree: &Tree, from: &Path, to: &Path) -> Option<Tree> {
    let own = to.len();
    fn reads(t: &Tree, own: usize) -> bool {
        match t {
            Tree::Leaf { leaf, products, .. } => {
                leaf.iter()
                    .any(|st| matches!(*st, Step::Input { index } if index == own))
                    || products
                        .as_deref()
                        .unwrap_or(&[])
                        .iter()
                        .any(|&(i, j)| i == own || j == own)
            }
            Tree::Split { yes, no, .. } => reads(yes, own) || reads(no, own),
        }
    }
    if reads(tree, own) {
        return None;
    }

    fn go(goal: &Goal, t: &Tree, a: &Path, b: &Path) -> Option<Tree> {
        match t {
            Tree::Split { split, yes, no } => {
                let sid = canon(split);
                if b.contains_key(&sid) || b.contains_key(&canon_flip(split)) {
                    return None;
                }
                let mut a_yes = a.clone();
                a_yes.insert(sid.clone(), PathAtom { lin: split.clone(), holds: true });
                let mut b_yes = b.clone();
                b_yes.insert(sid.clone(), PathAtom { lin: split.clone(), holds: true });
                let yes_t = go(goal, yes, &a_yes, &b_yes)?;

                let mut a_no = a.clone();
                a_no.insert(sid.clone(), PathAtom { lin: split.clone(), holds: false });
                let mut b_no = b.clone();
                b_no.insert(sid, PathAtom { lin: split.clone(), holds: false });
                let no_t = go(goal, no, &a_no, &b_no)?;
                Some(Tree::Split {
                    split: split.clone(),
                    yes: Box::new(yes_t),
                    no: Box::new(no_t),
                })
            }
            Tree::Leaf {
                leaf,
                squares,
                products,
            } => {
                let ra = try_leaf_constraints(goal, a).ok()?;
                let rb = try_leaf_constraints(goal, b).ok()?;
                let mut at: HashMap<String, usize> = HashMap::new();
                for (i, r) in rb.iter().enumerate() {
                    at.entry(canon(&r.lin)).or_insert(i);
                }
                let sq_len = squares.as_ref().map_or(0, Vec::len);
                let map_idx = |i: usize| -> Option<usize> {
                    if i < ra.len() {
                        at.get(&canon(&ra[i].lin)).copied()
                    } else if i < ra.len() + sq_len + products.as_ref().map_or(0, Vec::len) {
                        Some(i - ra.len() + rb.len())
                    } else {
                        None
                    }
                };
                let mut new_leaf = Vec::with_capacity(leaf.len());
                for st in leaf {
                    match st {
                        Step::Input { index } => {
                            new_leaf.push(Step::Input {
                                index: map_idx(*index)?,
                            });
                        }
                        other => new_leaf.push(other.clone()),
                    }
                }
                let new_products = if let Some(prods) = products {
                    let mut out_p = Vec::with_capacity(prods.len());
                    for &(i, j) in prods {
                        out_p.push((map_idx(i)?, map_idx(j)?));
                    }
                    Some(out_p)
                } else {
                    None
                };
                Some(Tree::Leaf {
                    leaf: new_leaf,
                    squares: squares.clone(),
                    products: new_products,
                })
            }
        }
    }

    go(goal, tree, from, to)
}

/// Widens a proof tree proved on `part` (a weaker goal / core subset) onto `whole`.
pub fn widen(
    part: &Goal,
    whole: &Goal,
    tree: &Tree,
    opaque: &IndexMap<String, E>,
    pp: &Path,
    wp: &Path,
    opts: &mut ProveOptions,
) -> Option<Tree> {
    if opts.budget.exhausted() {
        return None;
    }
    let rename = |lin: &Lin| -> Option<Lin> {
        if opaque.is_empty() {
            return Some(lin.clone());
        }
        let mut out: IndexMap<String, i64> = IndexMap::new();
        for (key, c) in lin.iter_js_order() {
            if let Some(e) = opaque.get(key) {
                let l = linear(e, wp)?;
                for (k2, c2) in l.iter_js_order() {
                    let prod = safe_mul(c2, c)?;
                    let cur = out.get(k2).copied().unwrap_or(0);
                    let next = safe_add(cur, prod)?;
                    if next == 0 {
                        out.shift_remove(k2);
                    } else {
                        out.insert(k2.to_string(), next);
                    }
                }
            } else if opaque.keys().any(|n| key.contains(n.as_str())) {
                return None;
            } else {
                let cur = out.get(key).copied().unwrap_or(0);
                let next = safe_add(cur, c)?;
                if next == 0 {
                    out.shift_remove(key);
                } else {
                    out.insert(key.to_string(), next);
                }
            }
        }
        Some(Lin { terms: out })
    };

    match tree {
        Tree::Split { split, yes, no } => {
            let id = canon(split);
            let Some(wl) = rename(split) else {
                return match grow_at(whole, wp, opts) {
                    ProveOutcome::Proved { tree } => Some(tree),
                    _ => None,
                };
            };
            let wid = canon(&wl);
            let known = if wl.terms.keys().all(|k| k == "1") {
                Some(wl.constant() <= 0)
            } else if let Some(a) = wp.get(&wid) {
                Some(a.holds)
            } else {
                wp.get(&canon_flip(&wl)).map(|a| !a.holds)
            };
            if let Some(kval) = known {
                let mut pp2 = pp.clone();
                pp2.insert(id, PathAtom { lin: split.clone(), holds: kval });
                return widen(
                    part,
                    whole,
                    if kval { yes } else { no },
                    opaque,
                    &pp2,
                    wp,
                    opts,
                );
            }
            let mut pp_yes = pp.clone();
            pp_yes.insert(id.clone(), PathAtom { lin: split.clone(), holds: true });
            let mut wp_yes = wp.clone();
            wp_yes.insert(wid.clone(), PathAtom { lin: wl.clone(), holds: true });
            let yes_t = widen(part, whole, yes, opaque, &pp_yes, &wp_yes, opts)?;

            let mut pp_no = pp.clone();
            pp_no.insert(id, PathAtom { lin: split.clone(), holds: false });
            let mut wp_no = wp.clone();
            wp_no.insert(wid, PathAtom { lin: wl.clone(), holds: false });
            let no_t = widen(part, whole, no, opaque, &pp_no, &wp_no, opts)?;

            Some(Tree::Split {
                split: wl,
                yes: Box::new(yes_t),
                no: Box::new(no_t),
            })
        }
        Tree::Leaf {
            leaf,
            squares,
            products,
        } => {
            let rp = try_leaf_constraints(part, pp).ok()?;
            let rw = try_leaf_constraints(whole, wp).ok()?;
            let mut at: HashMap<String, usize> = HashMap::new();
            for (i, r) in rw.iter().enumerate() {
                at.entry(canon(&r.lin)).or_insert(i);
            }
            let map_idx = |i: usize| -> Option<usize> {
                if i >= rp.len() {
                    return Some(i - rp.len() + rw.len());
                }
                let l = rename(&rp[i].lin)?;
                at.get(&canon(&l)).copied()
            };
            let mut ok = true;
            let mut new_squares = None;
            if let Some(sqs) = squares {
                let mut out_s = Vec::with_capacity(sqs.len());
                for s in sqs {
                    if let Some(rs) = rename(s) {
                        out_s.push(rs);
                    } else {
                        ok = false;
                        break;
                    }
                }
                new_squares = Some(out_s);
            }
            let mut new_leaf = Vec::with_capacity(leaf.len());
            if ok {
                for st in leaf {
                    match st {
                        Step::Input { index } => {
                            if let Some(j) = map_idx(*index) {
                                new_leaf.push(Step::Input { index: j });
                            } else {
                                ok = false;
                                break;
                            }
                        }
                        other => new_leaf.push(other.clone()),
                    }
                }
            }
            let mut new_products = None;
            if ok {
                if let Some(prods) = products {
                    let mut out_p = Vec::with_capacity(prods.len());
                    for &(i, j) in prods {
                        if let (Some(pi), Some(pj)) = (map_idx(i), map_idx(j)) {
                            out_p.push((pi, pj));
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    new_products = Some(out_p);
                }
            }
            if ok && !opaque.is_empty() {
                let all_cs = with_products(
                    &rw,
                    new_products.as_deref().unwrap_or(&[]),
                    new_squares.as_deref().unwrap_or(&[]),
                );
                if !check_refutation(&all_cs, &new_leaf, true) {
                    ok = false;
                }
            }
            if ok {
                return Some(Tree::Leaf {
                    leaf: new_leaf,
                    squares: new_squares,
                    products: new_products,
                });
            }
            if let Some(absurd) = rw
                .iter()
                .position(|r| r.lin.terms.keys().all(|k| k == "1") && r.lin.constant() > 0)
            {
                return Some(Tree::Leaf {
                    leaf: vec![Step::Input { index: absurd }],
                    squares: None,
                    products: None,
                });
            }
            match grow_at(whole, wp, opts) {
                ProveOutcome::Proved { tree } => Some(tree),
                _ => None,
            }
        }
    }
}

fn trimmed(
    n0: usize,
    steps: &[Step],
    pairs: &[(usize, usize)],
    squares: &[Lin],
) -> (Vec<Step>, Vec<(usize, usize)>, Vec<Lin>) {
    let mut used: HashSet<usize> = HashSet::new();
    for st in steps {
        if let Step::Input { index } = *st {
            if index >= n0 {
                used.insert(index);
            }
        }
    }
    for j in (0..pairs.len()).rev() {
        if used.contains(&(n0 + squares.len() + j)) {
            let (a, b) = pairs[j];
            if a >= n0 {
                used.insert(a);
            }
            if b >= n0 {
                used.insert(b);
            }
        }
    }
    let keep_s: Vec<usize> = (0..squares.len())
        .filter(|&s| used.contains(&(n0 + s)))
        .collect();
    let keep_p: Vec<usize> = (0..pairs.len())
        .filter(|&j| used.contains(&(n0 + squares.len() + j)))
        .collect();
    let mut to: HashMap<usize, usize> = HashMap::new();
    for (r, &s) in keep_s.iter().enumerate() {
        to.insert(n0 + s, n0 + r);
    }
    for (r, &j) in keep_p.iter().enumerate() {
        to.insert(n0 + squares.len() + j, n0 + keep_s.len() + r);
    }
    let re = |i: usize| if i < n0 { i } else { to[&i] };
    let new_steps: Vec<Step> = steps
        .iter()
        .map(|st| match st {
            Step::Input { index } => Step::Input { index: re(*index) },
            other => other.clone(),
        })
        .collect();
    let new_products: Vec<(usize, usize)> = keep_p
        .iter()
        .map(|&j| (re(pairs[j].0), re(pairs[j].1)))
        .collect();
    let new_squares: Vec<Lin> = keep_s.iter().map(|&s| squares[s].clone()).collect();
    (new_steps, new_products, new_squares)
}

fn product_forms(goal: &Goal, path: &Path) -> Vec<Lin> {
    let mut prods: Vec<(E, E)> = Vec::new();
    let mut seen_e: HashSet<&E> = HashSet::new();
    let mut seen_c: HashSet<&C> = HashSet::new();
    fn walk_e<'a>(
        e: &'a E,
        prods: &mut Vec<(E, E)>,
        seen_e: &mut HashSet<&'a E>,
        seen_c: &mut HashSet<&'a C>,
    ) {
        if !seen_e.insert(e) {
            return;
        }
        match e {
            E::Var { .. } | E::Const { .. } => {}
            E::Prod { a, b } => {
                prods.push(((**a).clone(), (**b).clone()));
                walk_e(a, prods, seen_e, seen_c);
                walk_e(b, prods, seen_e, seen_c);
            }
            E::Mul { a, .. } | E::Proj { a, .. } => walk_e(a, prods, seen_e, seen_c),
            E::Get { key, .. } => walk_e(key, prods, seen_e, seen_c),
            E::Add { a, b } | E::Sub { a, b } | E::Min { a, b } | E::Max { a, b } | E::Tup { a, b } => {
                walk_e(a, prods, seen_e, seen_c);
                walk_e(b, prods, seen_e, seen_c);
            }
            E::If { c, then, els } => {
                walk_c(c, prods, seen_e, seen_c);
                walk_e(then, prods, seen_e, seen_c);
                walk_e(els, prods, seen_e, seen_c);
            }
        }
    }
    fn walk_c<'a>(
        c: &'a C,
        prods: &mut Vec<(E, E)>,
        seen_e: &mut HashSet<&'a E>,
        seen_c: &mut HashSet<&'a C>,
    ) {
        if !seen_c.insert(c) {
            return;
        }
        match c {
            C::Flag { .. } => {}
            C::All { c: inner, .. } => walk_c(inner, prods, seen_e, seen_c),
            C::Not { x } => walk_c(x, prods, seen_e, seen_c),
            C::And { xs } | C::Or { xs } => {
                for y in xs {
                    walk_c(y, prods, seen_e, seen_c);
                }
            }
            C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
                walk_e(a, prods, seen_e, seen_c);
                walk_e(b, prods, seen_e, seen_c);
            }
        }
    }
    for h in &goal.hyps {
        walk_c(h, &mut prods, &mut seen_e, &mut seen_c);
    }
    let mut out = Vec::new();
    for (a, b) in prods {
        let (Some(la), Some(lb)) = (linear(&a, path), linear(&b, path)) else {
            continue;
        };
        let t = la.sub(&lb);
        if t.terms.keys().any(|k| k.contains('⟦'))
            || t.terms.iter().all(|(k, &c)| k == "1" || c == 0)
        {
            continue;
        }
        out.push(t);
    }
    out
}

fn square_forms(rows: &[Constraint]) -> Vec<Lin> {
    let mut monos: Vec<String> = rows
        .iter()
        .flat_map(|r| r.lin.terms.keys().filter(|k| is_monomial(k)).cloned())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    monos.sort_by_key(|m| factors_of(m).len());

    let mut out: IndexMap<String, Lin> = IndexMap::new();
    let join_fs = |fs: &[String]| -> String {
        let mut s = fs.to_vec();
        s.sort_by(|a, b| gdp_wired_ir::cmp_utf16(a, b));
        s.join("*")
    };
    fn halves(
        fs: &[String],
        from: usize,
        chosen: &mut Vec<usize>,
        out: &mut IndexMap<String, Lin>,
        join_fs: &dyn Fn(&[String]) -> String,
    ) {
        if out.len() >= 64 {
            return;
        }
        if chosen.len() == fs.len() / 2 {
            let u_fs: Vec<String> = chosen.iter().map(|&i| fs[i].clone()).collect();
            let w_fs: Vec<String> = (0..fs.len())
                .filter(|i| !chosen.contains(i))
                .map(|i| fs[i].clone())
                .collect();
            let u = join_fs(&u_fs);
            let w = join_fs(&w_fs);
            if u < w {
                let mut terms = IndexMap::new();
                terms.insert(u, 1);
                terms.insert(w, -1);
                let lin = Lin { terms };
                out.entry(canon(&lin)).or_insert(lin);
            }
            return;
        }
        for i in from..fs.len() {
            chosen.push(i);
            halves(fs, i + 1, chosen, out, join_fs);
            chosen.pop();
        }
    }

    for m in &monos {
        let fs = factors_of(m);
        if fs.len() > 6 {
            continue;
        }
        let mut chosen = Vec::new();
        if fs.len().is_multiple_of(2) {
            halves(&fs, 0, &mut chosen, &mut out, &join_fs);
        } else {
            for i in 0..fs.len() {
                let sub: Vec<String> = fs
                    .iter()
                    .enumerate()
                    .filter(|&(j, _)| j != i)
                    .map(|(_, f)| f.clone())
                    .collect();
                halves(&sub, 0, &mut chosen, &mut out, &join_fs);
            }
        }
        if out.len() >= 64 {
            break;
        }
    }
    out.into_values().take(64).collect()
}

fn bisect(rows: &[Constraint], path: &Path, budget: &mut WorkBudget) -> Option<Lin> {
    let mut names: IndexSet<String> = IndexSet::new();
    for r in rows {
        for (k, _) in r.lin.iter_js_order() {
            if k != "1" {
                names.insert(k.to_string());
            }
        }
    }
    let refutes = |extra: Lin, budget: &mut WorkBudget| -> bool {
        let mut ext = rows.to_vec();
        ext.push(Constraint::new(extra, ""));
        matches!(solve(&ext, true, budget), SolverVerdict::Refuted { .. })
    };
    for x in names {
        if budget.exhausted() {
            return None;
        }
        let mut hi: i64 = 1;
        while hi < (1 << 20) {
            let mut terms = IndexMap::new();
            terms.insert("1".to_string(), hi + 1);
            terms.insert(x.clone(), -1);
            if refutes(Lin { terms }, budget) {
                break;
            }
            hi *= 2;
        }
        if hi >= (1 << 20) {
            continue;
        }
        let mut lo: i64 = 0;
        let mut top = hi;
        while lo < top {
            let c = (lo + top) / 2;
            let mut terms = IndexMap::new();
            terms.insert(x.clone(), 1);
            if c != 0 {
                terms.insert("1".to_string(), -c);
            }
            if refutes(Lin { terms }, budget) {
                lo = c + 1;
            } else {
                top = c;
            }
        }
        let mid = (lo + hi) / 2;
        let cands: &[i64] = if lo == hi { &[lo, lo - 1] } else { &[mid] };
        for &c in cands {
            let mut terms = IndexMap::new();
            terms.insert(x.clone(), 1);
            if c != 0 {
                terms.insert("1".to_string(), -c);
            }
            let lin = Lin { terms };
            if !path.contains_key(&canon(&lin)) && !path.contains_key(&canon_flip(&lin)) {
                return Some(lin);
            }
        }
    }
    None
}

fn fractional(point: Option<&IndexMap<String, i64>>, path: &Path) -> Option<Lin> {
    let pt = point?;
    for (x, &val) in pt {
        if is_monomial(x) {
            continue;
        }
        let mut terms = IndexMap::new();
        terms.insert(x.clone(), 1);
        if val != 0 {
            terms.insert("1".to_string(), -val);
        }
        let lin = Lin { terms };
        if !path.contains_key(&canon(&lin)) && !path.contains_key(&canon_flip(&lin)) {
            return Some(lin);
        }
    }
    None
}

fn top_atoms(c: &C, path: &Path) -> Vec<Lin> {
    match c {
        C::Not { x } => top_atoms(x, path),
        C::And { xs } | C::Or { xs } => xs.iter().flat_map(|y| top_atoms(y, path)).collect(),
        C::Flag { .. } | C::All { .. } => Vec::new(),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            let (Some(la), Some(lb)) = (linear(a, path), linear(b, path)) else {
                return Vec::new();
            };
            let atoms = match c {
                C::Le { .. } => vec![la.sub(&lb)],
                C::Lt { .. } => vec![la.sub(&lb).add(&Lin::k(1))],
                C::Eq { .. } => vec![la.sub(&lb), lb.sub(&la)],
                _ => unreachable!(),
            };
            atoms
                .into_iter()
                .filter(|l| {
                    l.terms.keys().any(|k| k != "1")
                        && !path.contains_key(&canon(l))
                        && !path.contains_key(&canon_flip(l))
                })
                .collect()
        }
    }
}

fn solve_near(rows: &[Constraint], seeds: &[Lin], budget: &mut WorkBudget) -> SolverVerdict {
    let mut uses: HashMap<&str, usize> = HashMap::new();
    for r in rows {
        for (k, _) in r.lin.iter_js_order() {
            if k != "1" {
                *uses.entry(k).or_default() += 1;
            }
        }
    }
    let hub_lim = 16usize.max(rows.len() / 8);
    let mut reach: HashSet<String> = seeds
        .iter()
        .flat_map(|l| l.vars().map(ToString::to_string))
        .collect();
    for _hop in 0..2 {
        let from = reach.clone();
        for r in rows {
            let keys: Vec<&str> = r.lin.vars().collect();
            if keys
                .iter()
                .any(|&k| from.contains(k) && uses.get(k).copied().unwrap_or(0) <= hub_lim)
            {
                for k in keys {
                    reach.insert(k.to_string());
                }
            }
        }
    }
    let picked: Vec<usize> = rows
        .iter()
        .enumerate()
        .filter(|(_, r)| r.lin.vars().all(|k| reach.contains(k)))
        .map(|(i, _)| i)
        .collect();
    let sub: Vec<Constraint> = picked.iter().map(|&i| rows[i].clone()).collect();
    match solve(&sub, true, budget) {
        SolverVerdict::Refuted { steps } => SolverVerdict::Refuted {
            steps: steps
                .into_iter()
                .map(|st| match st {
                    Step::Input { index } => Step::Input {
                        index: picked[index],
                    },
                    other => other,
                })
                .collect(),
        },
        other => other,
    }
}

fn grow_focused(
    goal: &Goal,
    path: &Path,
    focus: &[Lin],
    nodes_left: &mut usize,
    budget: &mut WorkBudget,
) -> Option<Tree> {
    if *nodes_left == 0 || !budget.charge(1) {
        return None;
    }
    *nodes_left -= 1;
    let leaf = try_leaf_constraints(goal, path).ok()?;
    let mut seeds = focus.to_vec();
    if let Some(last) = path.values().last() {
        seeds.push(last.lin.clone());
    }
    if let SolverVerdict::Refuted { steps } = solve_near(&leaf, &seeds, budget) {
        return Some(Tree::Leaf {
            leaf: steps,
            squares: None,
            products: None,
        });
    }
    let split = focus
        .iter()
        .find(|l| !path.contains_key(&canon(l)) && !path.contains_key(&canon_flip(l)))?
        .clone();
    let id = canon(&split);
    let mut p_yes = path.clone();
    p_yes.insert(id.clone(), PathAtom { lin: split.clone(), holds: true });
    let yes = grow_focused(goal, &p_yes, focus, nodes_left, budget)?;
    let mut p_no = path.clone();
    p_no.insert(id, PathAtom { lin: split.clone(), holds: false });
    let no = grow_focused(goal, &p_no, focus, nodes_left, budget)?;
    Some(Tree::Split {
        split,
        yes: Box::new(yes),
        no: Box::new(no),
    })
}

fn with_cuts(
    goal: &Goal,
    path: &Path,
    opts: &mut ProveOptions,
    nodes_used: &mut usize,
) -> Option<ProveOutcome> {
    let rows = try_leaf_constraints(goal, path).ok()?;
    let mut col_names: Vec<(usize, String, E)> = rows
        .iter()
        .flat_map(|r| r.lin.terms.keys().filter(|k| k.starts_with('⟦')).cloned())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .filter_map(|n| {
            let e = column_term(&n)?;
            if matches!(e, E::If { .. }) && !decided(&e, path) {
                let num = n
                    .strip_prefix('⟦')?
                    .strip_suffix('⟧')?
                    .parse::<usize>()
                    .ok()?;
                Some((num, n, e))
            } else {
                None
            }
        })
        .collect();
    col_names.sort_by_key(|(num, _, _)| *num);

    let mut chain: Vec<(Lin, Tree)> = Vec::new();
    let mut at = path.clone();
    for (_, n, e) in col_names {
        if opts.budget.exhausted() {
            return None;
        }
        let E::If { c, then, els } = e else {
            continue;
        };
        let (Some(a), Some(b)) = (linear(&then, &at), linear(&els, &at)) else {
            continue;
        };
        let focus = top_atoms(&c, &at);
        if focus.is_empty() {
            continue;
        }
        let col = Lin::v(n);
        for lemma in [col.sub(&a), col.sub(&b), a.sub(&col), b.sub(&col)] {
            let id = canon(&lemma);
            if at.contains_key(&id) || lemma.terms.keys().all(|k| k == "1") {
                continue;
            }
            let mut no_path = at.clone();
            no_path.insert(id.clone(), PathAtom { lin: lemma.clone(), holds: false });
            let mut f_budget = 64usize;
            if let Some(no_tree) = grow_focused(goal, &no_path, &focus, &mut f_budget, &mut opts.budget) {
                chain.push((lemma.clone(), no_tree));
                at.insert(id, PathAtom { lin: lemma, holds: true });
            }
        }
    }
    if chain.is_empty() {
        return None;
    }
    let rest = grow_plain(goal, &at, opts, nodes_used, None, true);
    match rest {
        ProveOutcome::Proved { mut tree } => {
            for (split, no) in chain.into_iter().rev() {
                tree = Tree::Split {
                    split,
                    yes: Box::new(tree),
                    no: Box::new(no),
                };
            }
            Some(ProveOutcome::Proved { tree })
        }
        other => Some(other),
    }
}

fn fake_products(w: &BTreeMap<String, i64>) -> bool {
    w.keys().any(|k| {
        if !is_monomial(k) {
            return false;
        }
        let expected: i128 = factors_of(k)
            .iter()
            .fold(1i128, |acc, f| acc * (w.get(f).copied().unwrap_or(0) as i128));
        (w[k] as i128) != expected
    })
}

fn k_steps_of(name: &str) -> usize {
    let Some(pos) = name.rfind('@') else {
        return 1;
    };
    let rest = &name[pos + 1..];
    let Some(num_str) = rest.strip_suffix(" steps") else {
        return 1;
    };
    num_str.parse::<usize>().unwrap_or(1)
}

// =================================================================================================
// Core Split-Tree Grower (`grow` / `grow_at` / `grow_plain`)
// =================================================================================================

/// Proves a `Goal` from an empty path, guaranteeing `gdp_wired_kernel::check(goal, &tree)`
/// before ever returning `ProveOutcome::Proved`.
pub fn grow(goal: &Goal, opts: &mut ProveOptions) -> ProveOutcome {
    grow_with_patterns(goal, &Path::new(), None, opts)
}

/// Proves a `Goal` under initial `path`, guaranteeing `gdp_wired_kernel::check_at(goal, &tree, path)`.
pub fn grow_at(goal: &Goal, path: &Path, opts: &mut ProveOptions) -> ProveOutcome {
    grow_with_patterns(goal, path, None, opts)
}

pub(crate) fn grow_with_patterns(
    goal: &Goal,
    path: &Path,
    patterns: Option<&Patterns>,
    opts: &mut ProveOptions,
) -> ProveOutcome {
    let out = grow_root(goal, path, patterns, opts);
    match out {
        ProveOutcome::Proved { tree } => {
            if check_at(goal, &tree, path) {
                ProveOutcome::Proved { tree }
            } else {
                ProveOutcome::Unknown {
                    why: "produced proof tree failed trusted kernel check".into(),
                }
            }
        }
        other => other,
    }
}

fn grow_root(
    goal: &Goal,
    path: &Path,
    patterns: Option<&Patterns>,
    opts: &mut ProveOptions,
) -> ProveOutcome {
    if opts.budget.exhausted() {
        return ProveOutcome::Unknown {
            why: "work budget exhausted".into(),
        };
    }

    let is_root = path.is_empty();
    let k_steps = k_steps_of(&goal.name);

    // 1. Word-division carry cuts on 64-bit word goals
    if is_root && goal.word_division == Some(true) {
        let sub_opts = std::cell::RefCell::new(opts.clone());
        let cut_tree = word_division_cuts(
            goal,
            |g, p| match grow_at(g, p, &mut sub_opts.borrow_mut()) {
                ProveOutcome::Proved { tree } => Some(tree),
                _ => None,
            },
            |part, whole, t, opq, pp, wp| {
                widen(part, whole, t, opq, pp, wp, &mut sub_opts.borrow_mut())
            },
        );
        opts.budget = sub_opts.into_inner().budget;
        if let Some(tree) = cut_tree {
            return ProveOutcome::Proved { tree };
        }
        let mut quick_nodes = 0;
        let quick = grow_plain(goal, path, opts, &mut quick_nodes, Some(64), true);
        if matches!(quick, ProveOutcome::Proved { .. }) {
            return quick;
        }
    }

    // 2. Large-DAG bounded-selector pre-splitting
    if is_root && goal.word_division != Some(true) && k_steps <= 1 {
        let max_hyp = goal
            .hyps
            .iter()
            .map(|h| hyp_ast_info(h).nodes)
            .max()
            .unwrap_or(0);
        if max_hyp >= DEFAULT_PRE_SPLIT_TERMS {
            let orig_nodes = count_dag_hyps(&goal.hyps);
            let mut sub_budget = opts.budget.clone();
            let sub_use_cdcl = opts.use_cdcl;
            let sub_use_epr = opts.use_epr;
            let sub_max_splits = opts.max_splits;
            let sub_max_inst = opts.max_instances;
            let pre = pre_split_by_selector(
                goal,
                orig_nodes,
                &mut sub_budget,
                |sub_g, b| {
                    let mut so = ProveOptions {
                        budget: b.clone(),
                        use_cdcl: sub_use_cdcl,
                        use_epr: sub_use_epr,
                        max_splits: sub_max_splits,
                        max_instances: sub_max_inst,
                    };
                    let res = grow(sub_g, &mut so);
                    *b = so.budget;
                    match res {
                        ProveOutcome::Proved { tree } => PreSplitOutcome::Proved { tree },
                        ProveOutcome::Sat { witness } => PreSplitOutcome::Sat { witness },
                        ProveOutcome::Unknown { why } => PreSplitOutcome::Unknown { why },
                    }
                },
                |whole_g, wp, b| {
                    let mut so = ProveOptions {
                        budget: b.clone(),
                        use_cdcl: sub_use_cdcl,
                        use_epr: false,
                        max_splits: sub_max_splits,
                        max_instances: sub_max_inst,
                    };
                    let res = grow_at(whole_g, wp, &mut so);
                    *b = so.budget;
                    match res {
                        ProveOutcome::Proved { tree } => Some(tree),
                        _ => None,
                    }
                },
            );
            opts.budget = sub_budget;
            if let Some(pout) = pre {
                return match pout {
                    PreSplitOutcome::Proved { tree } => ProveOutcome::Proved { tree },
                    PreSplitOutcome::Sat { witness } => ProveOutcome::Sat { witness },
                    PreSplitOutcome::Unknown { why } => ProveOutcome::Unknown { why },
                };
            }
        }
    }

    // 3. EPR propositional abstraction & unsat-core extraction
    if is_root && opts.use_epr {
        if let Some(pats) = patterns {
            if pats.values().any(|c| c.len() > 1) {
                match decide_epr(goal, pats, &mut opts.budget) {
                    EprDecision::Sat { witness, .. } => {
                        return ProveOutcome::Sat { witness };
                    }
                    EprDecision::Unsat { mut core } => {
                        let last = goal.hyps.len().saturating_sub(1);
                        if !core.contains(&last) {
                            core.push(last);
                        }
                        core.sort_unstable();
                        core.dedup();
                        let part = Goal::new(
                            goal.name.clone(),
                            core.iter().map(|&i| goal.hyps[i].clone()).collect(),
                        );
                        let saved_epr = opts.use_epr;
                        opts.use_epr = false;
                        let part_out = grow(&part, opts);
                        opts.use_epr = saved_epr;
                        if let ProveOutcome::Proved { tree } = part_out {
                            let empty_path = Path::new();
                            let empty_opq = IndexMap::new();
                            if let Some(widened) =
                                widen(&part, goal, &tree, &empty_opq, &empty_path, &empty_path, opts)
                            {
                                return ProveOutcome::Proved { tree: widened };
                            }
                        }
                    }
                    EprDecision::Unknown { .. } => {}
                }
            }
        }
    }

    // 4. Inspect root rows to decide quick plain -> CDCL -> cuts -> full plain
    let root_rows = if is_root {
        try_leaf_constraints(goal, path).ok()
    } else {
        None
    };
    let has_monomials = root_rows
        .as_ref()
        .is_some_and(|rs| rs.iter().any(|r| r.lin.terms.keys().any(|k| is_monomial(k))));
    let can_cdcl = is_root && opts.use_cdcl && k_steps <= 1 && !has_monomials;

    if is_root {
        let mut quick_nodes = 0usize;
        let quick_cap = if can_cdcl { 16 } else { 64 };
        let quick = grow_plain(goal, path, opts, &mut quick_nodes, Some(quick_cap), false);
        match quick {
            ProveOutcome::Proved { .. } | ProveOutcome::Sat { .. } => return quick,
            ProveOutcome::Unknown { ref why } if why != "cap" => {}
            _ => {}
        }

        if can_cdcl {
            let cdcl_opts = CdclOptions {
                max_nodes: opts.max_splits,
                ..CdclOptions::default()
            };
            match grow_cdcl_with_dag(goal, path, &mut opts.budget, &cdcl_opts) {
                CdclOutcome::Proved { tree, .. } => return ProveOutcome::Proved { tree },
                CdclOutcome::Sat { witness, .. } if !fake_products(&witness) => {
                    return ProveOutcome::Sat { witness };
                }
                _ => {}
            }
        }

        let open_ifs = root_rows
            .as_ref()
            .map(|rs| {
                rs.iter()
                    .flat_map(|r| r.lin.terms.keys())
                    .filter(|n| {
                        n.starts_with('⟦')
                            && column_term(n).is_some_and(|e| matches!(e, E::If { .. }))
                    })
                    .collect::<HashSet<_>>()
                    .len()
            })
            .unwrap_or(0);
        let plain_cap = (4_000.0 / 2.0f64.powf(open_ifs as f64 / 2.0))
            .round()
            .max(32.0) as usize;
        let mut plain_nodes = 0usize;
        let plain = grow_plain(goal, path, opts, &mut plain_nodes, Some(plain_cap), true);
        match plain {
            ProveOutcome::Proved { .. } | ProveOutcome::Sat { .. } => return plain,
            ProveOutcome::Unknown { ref why } if why != "cap" => return plain,
            _ => {}
        }

        let mut cut_nodes = 0usize;
        if let Some(cut_out) = with_cuts(goal, path, opts, &mut cut_nodes) {
            return cut_out;
        }
    }

    let mut nodes_used = 0usize;
    grow_plain(goal, path, opts, &mut nodes_used, None, true)
}

fn grow_plain(
    goal: &Goal,
    path: &Path,
    opts: &mut ProveOptions,
    nodes_used: &mut usize,
    cap: Option<usize>,
    include_units: bool,
) -> ProveOutcome {
    if let Some(c) = cap {
        if *nodes_used >= c {
            return ProveOutcome::Unknown {
                why: "cap".into(),
            };
        }
    }
    *nodes_used += 1;
    if *nodes_used > opts.max_splits || !opts.budget.charge(1) {
        return ProveOutcome::Unknown {
            why: if *nodes_used > opts.max_splits {
                format!("max splits ({}) exceeded", opts.max_splits)
            } else {
                "work budget exhausted".into()
            },
        };
    }

    let full = match try_leaf_constraints(goal, path) {
        Ok(rs) => rs,
        Err(e) => return ProveOutcome::Unknown { why: e },
    };

    let columns = path
        .values()
        .any(|a| a.lin.terms.keys().any(|k| k.starts_with('⟦')));
    let idx: Vec<usize> = full
        .iter()
        .enumerate()
        .filter(|(_, r)| columns || !r.lin.terms.keys().any(|k| k.starts_with('⟦')))
        .map(|(i, _)| i)
        .collect();
    let rows: Vec<Constraint> = idx.iter().map(|&i| full[i].clone()).collect();
    let at = |i: usize| -> usize {
        if i < rows.len() {
            idx[i]
        } else {
            full.len() + i - rows.len()
        }
    };
    let leaf_of = |steps0: Vec<Step>,
                   products0: Option<Vec<(usize, usize)>>,
                   squares0: Option<Vec<Lin>>|
     -> Tree {
        let (steps, products, squares) = if products0.is_some() || squares0.is_some() {
            let (s, p, sq) = trimmed(
                rows.len(),
                &steps0,
                products0.as_deref().unwrap_or(&[]),
                squares0.as_deref().unwrap_or(&[]),
            );
            (
                s,
                (!p.is_empty()).then_some(p),
                (!sq.is_empty()).then_some(sq),
            )
        } else {
            (steps0, None, None)
        };
        let mapped_steps = steps
            .into_iter()
            .map(|st| match st {
                Step::Input { index } => Step::Input { index: at(index) },
                other => other,
            })
            .collect();
        let mapped_prods = products.map(|ps| ps.into_iter().map(|(i, j)| (at(i), at(j))).collect());
        Tree::Leaf {
            leaf: mapped_steps,
            squares,
            products: mapped_prods,
        }
    };

    let next = open_at_opts(goal, path, &rows, include_units)
        .into_iter()
        .find(|lin| {
            lin.terms.keys().any(|k| k != "1")
                && !path.contains_key(&canon(lin))
                && !path.contains_key(&canon_flip(lin))
        });

    // Fast Farkas refutation at interior nodes with > 60 rows
    if next.is_some() && rows.len() > 60 {
        if let Some(fast_steps) = refute_fast(&rows, &mut opts.budget) {
            return ProveOutcome::Proved {
                tree: leaf_of(fast_steps, None, None),
            };
        }
    }

    let verdict = if next.is_some() && rows.len() > 60 {
        solve_with_max_rows(&rows, 2 * rows.len(), true, &mut opts.budget)
    } else {
        solve(&rows, true, &mut opts.budget)
    };
    if let SolverVerdict::Refuted { steps } = verdict {
        return ProveOutcome::Proved {
            tree: leaf_of(steps, None, None),
        };
    }

    // Try term-column rows via fast Farkas before splitting
    if next.is_some() && !columns && full.len() > rows.len() {
        if let Some(fast_steps) = refute_fast(&full, &mut opts.budget) {
            return ProveOutcome::Proved {
                tree: Tree::Leaf {
                    leaf: fast_steps,
                    squares: None,
                    products: None,
                },
            };
        }
    }

    let mut split = next.or_else(|| match &verdict {
        SolverVerdict::Unknown { point } => {
            bisect(&rows, path, &mut opts.budget).or_else(|| fractional(point.as_ref(), path))
        }
        _ => None,
    });

    // Nonlinear product & sum-of-squares leaf closure
    let monomials = rows
        .iter()
        .any(|r| r.lin.terms.keys().any(|k| is_monomial(k)));
    if split.is_none() && monomials {
        if let SolverVerdict::Sat { ref witness, .. } = verdict {
            let w_btree: BTreeMap<String, i64> =
                witness.iter().map(|(k, &v)| (k.clone(), v)).collect();
            if !fake_products(&w_btree) {
                return ProveOutcome::Sat { witness: w_btree };
            }
        }

        if rows.len() > 40 {
            let mut alone: HashMap<String, Vec<usize>> = HashMap::new();
            for (i, r) in rows.iter().enumerate() {
                let ks: Vec<&str> = r.lin.vars().collect();
                if ks.len() == 1 && !is_monomial(ks[0]) {
                    alone.entry(ks[0].to_string()).or_default().push(i);
                }
            }
            let mut seen_p: HashSet<(usize, usize)> = HashSet::new();
            let mut pairs: Vec<(usize, usize)> = Vec::new();
            let monos: BTreeSet<String> = rows
                .iter()
                .flat_map(|r| r.lin.terms.keys().filter(|k| is_monomial(k)).cloned())
                .collect();
            for m in monos {
                let fs = factors_of(&m);
                if fs.len() != 2 {
                    continue;
                }
                if let (Some(is), Some(js)) = (alone.get(&fs[0]), alone.get(&fs[1])) {
                    for &i in is {
                        for &j in js {
                            let p = if i < j { (i, j) } else { (j, i) };
                            if pairs.len() < 300 && seen_p.insert(p) {
                                pairs.push(p);
                            }
                        }
                    }
                }
            }
            if !pairs.is_empty() {
                let ext = with_products(&rows, &pairs, &[]);
                if let SolverVerdict::Refuted { steps } = solve(&ext, true, &mut opts.budget) {
                    return ProveOutcome::Proved {
                        tree: leaf_of(steps, Some(pairs), None),
                    };
                }
            }
        } else {
            let factor_set: HashSet<String> = rows
                .iter()
                .flat_map(|r| {
                    r.lin
                        .terms
                        .keys()
                        .filter(|k| is_monomial(k))
                        .flat_map(|k| factors_of(k))
                })
                .collect();
            let relevant: Vec<usize> = rows
                .iter()
                .enumerate()
                .filter(|(_, r)| {
                    r.lin
                        .terms
                        .keys()
                        .all(|k| k == "1" || factors_of(k).iter().all(|f| factor_set.contains(f)))
                })
                .map(|(i, _)| i)
                .collect();
            let mut pairs: Vec<(usize, usize)> = Vec::new();
            'pair_loop: for (a, &i) in relevant.iter().enumerate() {
                for &j in &relevant[a..] {
                    pairs.push((i, j));
                    if pairs.len() >= 300 {
                        break 'pair_loop;
                    }
                }
            }
            if !pairs.is_empty() {
                let ext = with_products(&rows, &pairs, &[]);
                if let SolverVerdict::Refuted { steps } = solve(&ext, true, &mut opts.budget) {
                    return ProveOutcome::Proved {
                        tree: leaf_of(steps, Some(pairs), None),
                    };
                }
            }

            let degree = rows
                .iter()
                .flat_map(|r| r.lin.terms.keys())
                .map(|k| if k == "1" { 0 } else { factors_of(k).len() })
                .max()
                .unwrap_or(0);
            if degree >= 3 {
                let signs: Vec<usize> = rows
                    .iter()
                    .enumerate()
                    .filter(|(_, r)| {
                        r.lin.terms.len() == 1
                            && r.lin
                                .terms
                                .iter()
                                .next()
                                .is_some_and(|(k, &v)| {
                                    v < 0
                                        && !is_monomial(k)
                                        && (!is_cell(k) || factor_set.contains(k))
                                })
                    })
                    .map(|(i, _)| i)
                    .collect();
                let mut sq: Vec<(usize, usize)> = Vec::new();
                for (a, &i) in signs.iter().enumerate() {
                    for &j in &signs[a..] {
                        sq.push((i, j));
                    }
                }
                let mut cubes: Vec<(usize, usize)> = Vec::new();
                for s in 0..sq.len() {
                    for i in 0..rows.len() {
                        cubes.push((rows.len() + s, i));
                    }
                }
                let mut all_p = sq;
                all_p.extend(cubes);
                all_p.extend(pairs.iter().copied());
                let ext = with_products(&rows, &all_p, &[]);
                if let SolverVerdict::Refuted { steps } = solve(&ext, true, &mut opts.budget) {
                    return ProveOutcome::Proved {
                        tree: leaf_of(steps, Some(all_p), None),
                    };
                }
            }

            // Sums of squares: product_forms + square_forms
            let mut sq_map: IndexMap<String, Lin> = IndexMap::new();
            for t in product_forms(goal, path).into_iter().chain(square_forms(&rows)) {
                if sq_map.len() < 64 {
                    sq_map.entry(canon(&t)).or_insert(t);
                }
            }
            let squares: Vec<Lin> = sq_map.into_values().collect();
            if !squares.is_empty() {
                let ext_alone = with_products(&rows, &[], &squares);
                if let SolverVerdict::Refuted { steps } = solve(&ext_alone, true, &mut opts.budget)
                {
                    return ProveOutcome::Proved {
                        tree: leaf_of(steps, None, Some(squares)),
                    };
                }
                let ext_sos = with_products(&rows, &pairs, &squares);
                if let SolverVerdict::Refuted { steps } = solve(&ext_sos, true, &mut opts.budget) {
                    return ProveOutcome::Proved {
                        tree: leaf_of(steps, Some(pairs), Some(squares)),
                    };
                }
                if degree >= 3 {
                    let signs: Vec<usize> = rows
                        .iter()
                        .enumerate()
                        .filter(|(_, r)| {
                            r.lin.terms.len() == 1
                                && r.lin
                                    .terms
                                    .iter()
                                    .next()
                                    .is_some_and(|(k, &v)| v < 0 && factor_set.contains(k))
                        })
                        .map(|(i, _)| i)
                        .collect();
                    let mut weighted = pairs.clone();
                    for &i in &signs {
                        for s in 0..squares.len() {
                            if weighted.len() >= 600 {
                                break;
                            }
                            weighted.push((i, rows.len() + s));
                        }
                    }
                    let ext3 = with_products(&rows, &weighted, &squares);
                    if let SolverVerdict::Refuted { steps } = solve(&ext3, true, &mut opts.budget) {
                        return ProveOutcome::Proved {
                            tree: leaf_of(steps, Some(weighted), Some(squares)),
                        };
                    }
                }
            }

            // Multiplier rows for factors >= 1
            let ones: Vec<usize> = rows
                .iter()
                .enumerate()
                .filter(|(_, r)| {
                    r.lin.terms.len() == 2
                        && r.lin.get("1") == 1
                        && r.lin
                            .terms
                            .iter()
                            .any(|(k, &v)| k != "1" && v == -1 && factor_set.contains(k))
                })
                .map(|(i, _)| i)
                .collect();
            for xi in ones.into_iter().take(3) {
                let Some(x) = rows[xi].lin.vars().next().map(ToString::to_string) else {
                    continue;
                };
                let mut forms: IndexMap<String, Lin> = IndexMap::new();
                let monos: BTreeSet<String> = rows
                    .iter()
                    .flat_map(|r| r.lin.terms.keys().filter(|k| is_monomial(k)).cloned())
                    .collect();
                for m in monos {
                    let fs = factors_of(&m);
                    if fs.len() != 2 {
                        continue;
                    }
                    for (u, w) in [(&fs[0], &fs[1]), (&fs[1], &fs[0])] {
                        let mut xu = [x.clone(), u.clone()];
                        xu.sort_by(|a, b| gdp_wired_ir::cmp_utf16(a, b));
                        let mut terms = IndexMap::new();
                        terms.insert(xu.join("*"), 1);
                        terms.insert(w.clone(), -1);
                        let t = Lin { terms };
                        if forms.len() < 32 {
                            forms.entry(canon(&t)).or_insert(t);
                        }
                    }
                }
                let times_p: Vec<(usize, usize)> = relevant.iter().map(|&i| (i, xi)).collect();
                let sq: Vec<Lin> = forms.into_values().collect();
                let ext = with_products(&rows, &times_p, &sq);
                if let SolverVerdict::Refuted { steps } = solve(&ext, true, &mut opts.budget) {
                    return ProveOutcome::Proved {
                        tree: leaf_of(steps, Some(times_p), Some(sq)),
                    };
                }
            }

            // Split a factor at zero, else two factors apart
            let factors: Vec<String> = factor_set.into_iter().collect::<BTreeSet<_>>().into_iter().collect();
            let fresh = |lin: &Lin| {
                !path.contains_key(&canon(lin)) && !path.contains_key(&canon_flip(lin))
            };
            if let Some(f) = factors.iter().find(|f| fresh(&Lin::v((*f).clone()))) {
                split = Some(Lin::v(f.clone()));
            } else {
                'apart: for (i, f) in factors.iter().enumerate() {
                    for g in &factors[i + 1..] {
                        let d = Lin::v(f.clone()).sub(&Lin::v(g.clone()));
                        if fresh(&d) {
                            split = Some(d);
                            break 'apart;
                        }
                    }
                }
            }
        }
    }

    let Some(split_lin) = split else {
        return match verdict {
            SolverVerdict::Sat { witness, .. } => ProveOutcome::Sat {
                witness: witness.into_iter().collect(),
            },
            _ => ProveOutcome::Unknown {
                why: "no split".into(),
            },
        };
    };

    let id = canon(&split_lin);
    let mut yes_path = path.clone();
    yes_path.insert(
        id.clone(),
        PathAtom {
            lin: split_lin.clone(),
            holds: true,
        },
    );
    let yes = grow_plain(goal, &yes_path, opts, nodes_used, cap, include_units);
    let ProveOutcome::Proved { tree: yes_tree } = yes else {
        return yes;
    };

    // Lifting: if `yes` branch never reads the split atom, skip `no`!
    if let Some(lifted) = lift(goal, &yes_tree, &yes_path, path) {
        return ProveOutcome::Proved { tree: lifted };
    }

    let mut no_path = path.clone();
    no_path.insert(
        id,
        PathAtom {
            lin: split_lin.clone(),
            holds: false,
        },
    );
    let no = grow_plain(goal, &no_path, opts, nodes_used, cap, include_units);
    let ProveOutcome::Proved { tree: no_tree } = no else {
        return no;
    };

    ProveOutcome::Proved {
        tree: Tree::Split {
            split: split_lin,
            yes: Box::new(yes_tree),
            no: Box::new(no_tree),
        },
    }
}

// =================================================================================================
// BigInt Prover Twin (`grow_big`, `machine_needs_big`, `goal_needs_big`)
// =================================================================================================

fn horner_base(mut e: &E) -> &E {
    while let E::Mul { a, .. } | E::Add { a, .. } = e {
        e = a;
    }
    e
}

fn horner_factor(e: &E, base: &E) -> Option<BigInt> {
    if e == base {
        return Some(BigInt::one());
    }
    match e {
        E::Mul { k, a } => {
            if *k > SAFE_MAX as u64 {
                return None;
            }
            Some(&BigInt::from(*k) * &horner_factor(a, base)?)
        }
        E::Add { a, b } => Some(&horner_factor(a, base)? + &horner_factor(b, base)?),
        _ => None,
    }
}

fn expr_needs_big(e: &E, seen_e: &mut HashSet<*const E>, seen_c: &mut HashSet<*const C>) -> bool {
    if !seen_e.insert(e as *const E) {
        return false;
    }
    let safe = BigInt::from(SAFE_MAX);
    match e {
        E::Const { value } => *value > SAFE_MAX as u64,
        E::Var { .. } => false,
        E::Mul { k, a } => {
            if *k > SAFE_MAX as u64 {
                return true;
            }
            if exact_big_const(e).is_some_and(|c| c > safe) {
                return true;
            }
            if horner_factor(e, horner_base(e)).is_some_and(|f| f > safe) {
                return true;
            }
            expr_needs_big(a, seen_e, seen_c)
        }
        E::Add { a, b } => {
            if exact_big_const(e).is_some_and(|c| c > safe) {
                return true;
            }
            if horner_factor(e, horner_base(e)).is_some_and(|f| f > safe) {
                return true;
            }
            expr_needs_big(a, seen_e, seen_c) || expr_needs_big(b, seen_e, seen_c)
        }
        E::Sub { a, b } | E::Min { a, b } | E::Max { a, b } | E::Prod { a, b } | E::Tup { a, b } => {
            expr_needs_big(a, seen_e, seen_c) || expr_needs_big(b, seen_e, seen_c)
        }
        E::Proj { a, .. } => expr_needs_big(a, seen_e, seen_c),
        E::Get { map, key } => {
            if let Some(rest) = map
                .strip_prefix("div$")
                .or_else(|| map.strip_prefix("mod$"))
            {
                if let Ok(d) = rest.parse::<BigInt>() {
                    if d > safe {
                        return true;
                    }
                }
            }
            expr_needs_big(key, seen_e, seen_c)
        }
        E::If { c, then, els } => {
            cond_needs_big(c, seen_e, seen_c)
                || expr_needs_big(then, seen_e, seen_c)
                || expr_needs_big(els, seen_e, seen_c)
        }
    }
}

fn cond_needs_big(c: &C, seen_e: &mut HashSet<*const E>, seen_c: &mut HashSet<*const C>) -> bool {
    if !seen_c.insert(c as *const C) {
        return false;
    }
    match c {
        C::Flag { .. } => false,
        C::All { c: inner, .. } => cond_needs_big(inner, seen_e, seen_c),
        C::Not { x } => cond_needs_big(x, seen_e, seen_c),
        C::And { xs } | C::Or { xs } => xs.iter().any(|y| cond_needs_big(y, seen_e, seen_c)),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            expr_needs_big(a, seen_e, seen_c) || expr_needs_big(b, seen_e, seen_c)
        }
    }
}

/// Returns true if any expression or constant in `goal` exceeds safe integer bounds (`2^53 - 1`).
pub fn goal_needs_big(goal: &Goal) -> bool {
    let mut se = HashSet::new();
    let mut sc = HashSet::new();
    goal.hyps.iter().any(|h| cond_needs_big(h, &mut se, &mut sc))
}

/// Returns true if `m`, `laws`, or `step_laws` require the arbitrary-precision BigInt prover.
pub fn machine_needs_big(m: &Machine, laws: &[Law], step_laws: &[StepLaw]) -> bool {
    if m.bigint == Some(true) {
        return true;
    }
    let mut se = HashSet::new();
    let mut sc = HashSet::new();
    if m.pre.as_ref().is_some_and(|p| cond_needs_big(p, &mut se, &mut sc)) {
        return true;
    }
    if m.assume
        .as_ref()
        .is_some_and(|a| cond_needs_big(a, &mut se, &mut sc))
    {
        return true;
    }
    if m.state.values().any(|e| expr_needs_big(e, &mut se, &mut sc)) {
        return true;
    }
    if m.step
        .state
        .as_ref()
        .is_some_and(|st| st.values().any(|e| expr_needs_big(e, &mut se, &mut sc)))
    {
        return true;
    }
    if m.step.maps.as_ref().is_some_and(|ms| {
        ms.values().any(|w| match w {
            MapUpdate::Each { value, .. } => expr_needs_big(value, &mut se, &mut sc),
            MapUpdate::Point { key, value } => {
                expr_needs_big(key, &mut se, &mut sc) || expr_needs_big(value, &mut se, &mut sc)
            }
        })
    }) {
        return true;
    }
    if m.step
        .flags
        .as_ref()
        .is_some_and(|fs| fs.values().any(|c| cond_needs_big(c, &mut se, &mut sc)))
    {
        return true;
    }
    if m.facts
        .as_deref()
        .unwrap_or(&[])
        .iter()
        .any(|f| cond_needs_big(&f.holds, &mut se, &mut sc))
    {
        return true;
    }
    if laws
        .iter()
        .any(|l| cond_needs_big(&l.holds, &mut se, &mut sc))
    {
        return true;
    }
    for sl in step_laws {
        if cond_needs_big(&sl.then, &mut se, &mut sc) {
            return true;
        }
        match &sl.when {
            Some(StepWhen::One(c)) if cond_needs_big(c, &mut se, &mut sc) => return true,
            Some(StepWhen::Many(cs))
                if cs.iter().any(|c| cond_needs_big(c, &mut se, &mut sc)) =>
            {
                return true
            }
            _ => {}
        }
    }
    false
}

fn open_e_big(e: &E, path: &BigPath, out: &mut Vec<BigLin>, seen_e: &mut HashSet<E>, seen_c: &mut HashSet<C>) {
    if matches!(e, E::Var { .. } | E::Const { .. }) || !seen_e.insert(e.clone()) {
        return;
    }
    match e {
        E::Var { .. } | E::Const { .. } => {}
        E::Mul { a, .. } => open_e_big(a, path, out, seen_e, seen_c),
        E::Prod { a, b } | E::Tup { a, b } | E::Add { a, b } => {
            open_e_big(a, path, out, seen_e, seen_c);
            open_e_big(b, path, out, seen_e, seen_c);
        }
        E::Get { key, .. } => open_e_big(key, path, out, seen_e, seen_c),
        E::Proj { k, a } => {
            let inner = match a.as_ref() {
                E::Tup { a: t0, b: t1 } => {
                    if *k == 0 { t0.as_ref() } else { t1.as_ref() }
                }
                other => other,
            };
            open_e_big(inner, path, out, seen_e, seen_c);
        }
        E::If { c, then, els } => match truth_big(c, path) {
            None => open_c_big(c, path, out, seen_e, seen_c),
            Some(b) => open_e_big(if b { then } else { els }, path, out, seen_e, seen_c),
        },
        E::Sub { a, b } | E::Min { a, b } | E::Max { a, b } => {
            open_e_big(a, path, out, seen_e, seen_c);
            open_e_big(b, path, out, seen_e, seen_c);
            if let (Some(la), Some(lb)) = (linear_big(a, path), linear_big(b, path)) {
                if !decided_big(e, path) {
                    out.push(if matches!(e, E::Sub { .. }) {
                        lb.sub(&la)
                    } else {
                        la.sub(&lb)
                    });
                }
            }
        }
    }
}

fn open_c_big(c: &C, path: &BigPath, out: &mut Vec<BigLin>, seen_e: &mut HashSet<E>, seen_c: &mut HashSet<C>) {
    if matches!(c, C::Flag { .. } | C::All { .. }) || !seen_c.insert(c.clone()) {
        return;
    }
    if truth_big(c, path).is_some() {
        return;
    }
    match c {
        C::Flag { .. } | C::All { .. } => {}
        C::Not { x } => open_c_big(x, path, out, seen_e, seen_c),
        C::And { xs } | C::Or { xs } => {
            for y in xs {
                open_c_big(y, path, out, seen_e, seen_c);
            }
        }
        C::Eq { a, b } if matches!(a.as_ref(), E::Tup { .. }) && matches!(b.as_ref(), E::Tup { .. }) => {
            if let (E::Tup { a: a1, b: a2 }, E::Tup { a: b1, b: b2 }) = (a.as_ref(), b.as_ref()) {
                open_c_big(&C::eq((**a1).clone(), (**b1).clone()), path, out, seen_e, seen_c);
                open_c_big(&C::eq((**a2).clone(), (**b2).clone()), path, out, seen_e, seen_c);
            }
        }
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            let mut own = Vec::new();
            if let (Some(la), Some(lb)) = (linear_big(a, path), linear_big(b, path)) {
                let d = la.sub(&lb);
                match c {
                    C::Le { .. } => own.push(d),
                    C::Lt { .. } => own.push(d.add(&BigLin::k(BigInt::one()))),
                    C::Eq { .. } => {
                        let neg = d.scale(&BigInt::from(-1i64));
                        own.push(d);
                        own.push(neg);
                    }
                    _ => unreachable!(),
                }
            }
            open_e_big(a, path, out, seen_e, seen_c);
            open_e_big(b, path, out, seen_e, seen_c);
            out.extend(own);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn open_h_big(
    c: &C,
    path: &BigPath,
    positive: bool,
    out: &mut Vec<BigLin>,
    seen_p: &mut HashSet<C>,
    seen_n: &mut HashSet<C>,
    seen_e: &mut HashSet<E>,
    seen_c: &mut HashSet<C>,
) {
    let bag = if positive { &mut *seen_p } else { &mut *seen_n };
    if !bag.insert(c.clone()) {
        return;
    }
    match c {
        C::Not { x } => open_h_big(x, path, !positive, out, seen_p, seen_n, seen_e, seen_c),
        C::And { xs } if positive => {
            for y in xs {
                open_h_big(y, path, positive, out, seen_p, seen_n, seen_e, seen_c);
            }
        }
        C::Or { xs } if !positive => {
            for y in xs {
                open_h_big(y, path, positive, out, seen_p, seen_n, seen_e, seen_c);
            }
        }
        C::And { xs } | C::Or { xs } => {
            if truth_big(c, path).is_some() {
                return;
            }
            let open: Vec<&C> = xs
                .iter()
                .filter(|y| truth_big(y, path) != Some(!positive))
                .collect();
            if open.len() == 1 {
                open_h_big(open[0], path, positive, out, seen_p, seen_n, seen_e, seen_c);
            } else {
                open_c_big(c, path, out, seen_e, seen_c);
            }
        }
        C::Flag { .. } | C::All { .. } => {}
        C::Eq { a, b } if matches!(a.as_ref(), E::Tup { .. }) && matches!(b.as_ref(), E::Tup { .. }) => {
            if let (E::Tup { a: a1, b: a2 }, E::Tup { a: b1, b: b2 }) = (a.as_ref(), b.as_ref()) {
                let p0 = C::eq((**a1).clone(), (**b1).clone());
                let p1 = C::eq((**a2).clone(), (**b2).clone());
                let expanded = if positive {
                    C::and(vec![p0, p1])
                } else {
                    C::or(vec![C::not(p0), C::not(p1)])
                };
                open_h_big(&expanded, path, true, out, seen_p, seen_n, seen_e, seen_c);
            }
        }
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            let before = out.len();
            open_e_big(a, path, out, seen_e, seen_c);
            open_e_big(b, path, out, seen_e, seen_c);
            if out.len() == before && !positive && matches!(c, C::Eq { .. }) && truth_big(c, path).is_none() {
                open_c_big(c, path, out, seen_e, seen_c);
            }
        }
    }
}

fn open_cells_big(rows: &[BigConstraint], path: &BigPath) -> Vec<BigLin> {
    let mut seen = HashSet::new();
    let mut names = Vec::new();
    for r in rows {
        for (n, _) in r.lin.iter_js_order() {
            if n != "1" && seen.insert(n.to_string()) && is_cell(n) {
                names.push(n.to_string());
            }
        }
    }
    let cs: Vec<_> = names.iter().filter_map(|n| cell_parts_big(n)).collect();
    let neg_one = BigInt::from(-1i64);
    let mut out = Vec::new();
    for i in 0..cs.len() {
        for j in (i + 1)..cs.len() {
            if cs[i].map != cs[j].map {
                continue;
            }
            if let (Some(ki), Some(kj)) = (&cs[i].keys, &cs[j].keys) {
                if ki.len() != kj.len() {
                    continue;
                }
                for (a, b) in ki.iter().zip(kj.iter()) {
                    let d = a.sub(b);
                    let neg = d.scale(&neg_one);
                    match decide_big(&d, path) {
                        None => {
                            out.push(d);
                            break;
                        }
                        Some(true) => match decide_big(&neg, path) {
                            None => {
                                out.push(neg);
                                break;
                            }
                            Some(true) => continue,
                            Some(false) => break,
                        },
                        Some(false) => break,
                    }
                }
                continue;
            }
            if let (Some(ki), Some(kj)) = (&cs[i].key, &cs[j].key) {
                let d = ki.sub(kj);
                let neg = d.scale(&neg_one);
                match decide_big(&d, path) {
                    None => out.push(d),
                    Some(true) if decide_big(&neg, path).is_none() => out.push(neg),
                    _ => {}
                }
            }
        }
    }
    out
}

fn open_at_big(goal: &Goal, path: &BigPath, rows: &[BigConstraint]) -> Vec<BigLin> {
    let mut open = Vec::new();
    let mut seen_p = HashSet::new();
    let mut seen_n = HashSet::new();
    let mut seen_e = HashSet::new();
    let mut seen_c = HashSet::new();
    if let Some((last, rest)) = goal.hyps.split_last() {
        open_h_big(last, path, true, &mut open, &mut seen_p, &mut seen_n, &mut seen_e, &mut seen_c);
        let near = near_of(goal);
        for (i, h) in rest.iter().enumerate() {
            if near[i] {
                open_h_big(h, path, true, &mut open, &mut seen_p, &mut seen_n, &mut seen_e, &mut seen_c);
            }
        }
        for (i, h) in rest.iter().enumerate() {
            if !near[i] {
                open_h_big(h, path, true, &mut open, &mut seen_p, &mut seen_n, &mut seen_e, &mut seen_c);
            }
        }
    }
    open.extend(open_cells_big(rows, path));
    let mut uniq = Vec::new();
    let mut ids = HashSet::new();
    for a in open {
        if decide_big(&a, path).is_some() {
            continue;
        }
        let id = bcanon(&a);
        if ids.insert(id) {
            uniq.push(a);
        }
    }
    uniq
}

fn square_forms_big(rows: &[BigConstraint]) -> Vec<BigLin> {
    let mut monos: Vec<String> = rows
        .iter()
        .flat_map(|r| r.lin.terms.keys().filter(|k| is_monomial(k)).cloned())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    monos.sort_by_key(|m| factors_of(m).len());
    let mut out: IndexMap<String, BigLin> = IndexMap::new();
    let join_fs = |fs: &[String]| -> String {
        let mut s = fs.to_vec();
        s.sort_by(|a, b| gdp_wired_ir::cmp_utf16(a, b));
        s.join("*")
    };
    fn halves(
        fs: &[String],
        from: usize,
        chosen: &mut Vec<usize>,
        out: &mut IndexMap<String, BigLin>,
        join_fs: &dyn Fn(&[String]) -> String,
    ) {
        if out.len() >= 64 {
            return;
        }
        if chosen.len() == fs.len() / 2 {
            let u_fs: Vec<String> = chosen.iter().map(|&i| fs[i].clone()).collect();
            let w_fs: Vec<String> = (0..fs.len())
                .filter(|i| !chosen.contains(i))
                .map(|i| fs[i].clone())
                .collect();
            let u = join_fs(&u_fs);
            let w = join_fs(&w_fs);
            if u < w {
                let mut terms = IndexMap::new();
                terms.insert(u, BigInt::one());
                terms.insert(w, BigInt::from(-1i64));
                let lin = BigLin { terms };
                out.entry(bcanon(&lin)).or_insert(lin);
            }
            return;
        }
        for i in from..fs.len() {
            chosen.push(i);
            halves(fs, i + 1, chosen, out, join_fs);
            chosen.pop();
        }
    }
    for m in &monos {
        let fs = factors_of(m);
        if fs.len() > 6 {
            continue;
        }
        let mut chosen = Vec::new();
        if fs.len().is_multiple_of(2) {
            halves(&fs, 0, &mut chosen, &mut out, &join_fs);
        } else {
            for i in 0..fs.len() {
                let sub: Vec<String> = fs
                    .iter()
                    .enumerate()
                    .filter(|&(j, _)| j != i)
                    .map(|(_, f)| f.clone())
                    .collect();
                halves(&sub, 0, &mut chosen, &mut out, &join_fs);
            }
        }
        if out.len() >= 64 {
            break;
        }
    }
    out.into_values().take(64).collect()
}

fn product_pairs_big(rows: &[BigConstraint]) -> Vec<(usize, usize)> {
    let factor_of: HashSet<String> = rows
        .iter()
        .flat_map(|r| {
            r.lin
                .terms
                .keys()
                .filter(|k| is_monomial(k))
                .flat_map(|k| factors_of(k))
        })
        .collect();
    if factor_of.is_empty() {
        return Vec::new();
    }
    let mut cand = Vec::new();
    for (i, r) in rows.iter().enumerate() {
        let ks: Vec<&str> = r.lin.vars().collect();
        if !ks.is_empty() && ks.len() <= 3 && ks.iter().all(|&k| factor_of.contains(k)) {
            cand.push(i);
            if cand.len() >= 24 {
                break;
            }
        }
    }
    let mut pairs = Vec::new();
    for (a, &i) in cand.iter().enumerate() {
        for &j in &cand[a..] {
            pairs.push((i, j));
            if pairs.len() >= 64 {
                return pairs;
            }
        }
    }
    pairs
}

fn lift_big(goal: &Goal, tree: &BigTree, from: &BigPath, to: &BigPath) -> Option<BigTree> {
    let own = to.len();
    fn reads(t: &BigTree, own: usize) -> bool {
        match t {
            BigTree::Leaf { leaf, products, .. } => {
                leaf.iter()
                    .any(|st| matches!(*st, BigStep::Input { index } if index == own))
                    || products
                        .as_deref()
                        .unwrap_or(&[])
                        .iter()
                        .any(|&(i, j)| i == own || j == own)
            }
            BigTree::Split { yes, no, .. } => reads(yes, own) || reads(no, own),
        }
    }
    if reads(tree, own) {
        return None;
    }
    fn go(goal: &Goal, t: &BigTree, a: &BigPath, b: &BigPath) -> Option<BigTree> {
        match t {
            BigTree::Split { split, yes, no } => {
                let sid = bcanon(split);
                if b.contains_key(&sid) || b.contains_key(&bcanon_flip(split)) {
                    return None;
                }
                let mut a_yes = a.clone();
                a_yes.insert(sid.clone(), BigPathAtom { lin: split.clone(), holds: true });
                let mut b_yes = b.clone();
                b_yes.insert(sid.clone(), BigPathAtom { lin: split.clone(), holds: true });
                let yes_t = go(goal, yes, &a_yes, &b_yes)?;

                let mut a_no = a.clone();
                a_no.insert(sid.clone(), BigPathAtom { lin: split.clone(), holds: false });
                let mut b_no = b.clone();
                b_no.insert(sid, BigPathAtom { lin: split.clone(), holds: false });
                let no_t = go(goal, no, &a_no, &b_no)?;
                Some(BigTree::Split {
                    split: split.clone(),
                    yes: Box::new(yes_t),
                    no: Box::new(no_t),
                })
            }
            BigTree::Leaf {
                leaf,
                squares,
                products,
            } => {
                let ra = leaf_constraints_big(goal, a);
                let rb = leaf_constraints_big(goal, b);
                let mut at: HashMap<String, usize> = HashMap::new();
                for (i, r) in rb.iter().enumerate() {
                    at.entry(bcanon(&r.lin)).or_insert(i);
                }
                let sq_len = squares.as_ref().map_or(0, Vec::len);
                let map_idx = |i: usize| -> Option<usize> {
                    if i < ra.len() {
                        at.get(&bcanon(&ra[i].lin)).copied()
                    } else if i < ra.len() + sq_len + products.as_ref().map_or(0, Vec::len) {
                        Some(i - ra.len() + rb.len())
                    } else {
                        None
                    }
                };
                let mut new_leaf = Vec::with_capacity(leaf.len());
                for st in leaf {
                    match st {
                        BigStep::Input { index } => {
                            new_leaf.push(BigStep::Input {
                                index: map_idx(*index)?,
                            });
                        }
                        other => new_leaf.push(other.clone()),
                    }
                }
                let new_products = if let Some(prods) = products {
                    let mut out_p = Vec::with_capacity(prods.len());
                    for &(i, j) in prods {
                        out_p.push((map_idx(i)?, map_idx(j)?));
                    }
                    Some(out_p)
                } else {
                    None
                };
                Some(BigTree::Leaf {
                    leaf: new_leaf,
                    squares: squares.clone(),
                    products: new_products,
                })
            }
        }
    }
    go(goal, tree, from, to)
}

/// Arbitrary-precision BigInt split-tree grower, guaranteed to pass `gdp_wired_kernel::check_big`
/// before returning `BigProveOutcome::Proved`.
pub fn grow_big(goal: &Goal, opts: &mut ProveOptions) -> BigProveOutcome {
    grow_big_at(goal, &BigPath::new(), opts)
}

/// Arbitrary-precision BigInt split-tree grower under `path`, verified by `check_big_at`.
pub fn grow_big_at(goal: &Goal, path: &BigPath, opts: &mut ProveOptions) -> BigProveOutcome {
    let mut nodes_used = 0usize;
    let out = grow_big_inner(goal, path, opts, &mut nodes_used);
    match out {
        BigProveOutcome::Proved { tree } => {
            if check_big_at(goal, &tree, path) {
                BigProveOutcome::Proved { tree }
            } else {
                BigProveOutcome::Unknown {
                    why: "produced BigInt tree failed kernel check_big".into(),
                }
            }
        }
        other => other,
    }
}

fn grow_big_inner(
    goal: &Goal,
    path: &BigPath,
    opts: &mut ProveOptions,
    nodes_used: &mut usize,
) -> BigProveOutcome {
    *nodes_used += 1;
    if *nodes_used > opts.max_splits || !opts.budget.charge(1) {
        return BigProveOutcome::Unknown {
            why: "BigInt prover budget exhausted".into(),
        };
    }
    let rows = leaf_constraints_big(goal, path);
    if let Some(fast) = refute_fast_big(&rows, &mut opts.budget) {
        return BigProveOutcome::Proved {
            tree: BigTree::Leaf {
                leaf: fast,
                squares: None,
                products: None,
            },
        };
    }
    let open = open_at_big(goal, path, &rows);
    if let Some(split) = open.into_iter().next() {
        if let BigSolverVerdict::Refuted { steps } =
            solve_big_with_max_rows(&rows, 200, true, &mut opts.budget)
        {
            return BigProveOutcome::Proved {
                tree: BigTree::Leaf {
                    leaf: steps,
                    squares: None,
                    products: None,
                },
            };
        }
        let id = bcanon(&split);
        let mut p_yes = path.clone();
        p_yes.insert(
            id.clone(),
            BigPathAtom {
                lin: split.clone(),
                holds: true,
            },
        );
        let yes = grow_big_inner(goal, &p_yes, opts, nodes_used);
        let BigProveOutcome::Proved { tree: yes_tree } = yes else {
            return yes;
        };
        if let Some(lifted) = lift_big(goal, &yes_tree, &p_yes, path) {
            return BigProveOutcome::Proved { tree: lifted };
        }
        let mut p_no = path.clone();
        p_no.insert(
            id,
            BigPathAtom {
                lin: split.clone(),
                holds: false,
            },
        );
        let no = grow_big_inner(goal, &p_no, opts, nodes_used);
        let BigProveOutcome::Proved { tree: no_tree } = no else {
            return no;
        };
        return BigProveOutcome::Proved {
            tree: BigTree::Split {
                split,
                yes: Box::new(yes_tree),
                no: Box::new(no_tree),
            },
        };
    }

    match solve_big(&rows, true, &mut opts.budget) {
        BigSolverVerdict::Refuted { steps } => BigProveOutcome::Proved {
            tree: BigTree::Leaf {
                leaf: steps,
                squares: None,
                products: None,
            },
        },
        BigSolverVerdict::Sat { witness } => {
            let squares = square_forms_big(&rows);
            let pairs = product_pairs_big(&rows);
            if !squares.is_empty() || !pairs.is_empty() {
                let ext = with_products_big(&rows, &pairs, &squares);
                if let BigSolverVerdict::Refuted { steps } = solve_big(&ext, true, &mut opts.budget)
                {
                    return BigProveOutcome::Proved {
                        tree: BigTree::Leaf {
                            leaf: steps,
                            squares: (!squares.is_empty()).then_some(squares),
                            products: (!pairs.is_empty()).then_some(pairs),
                        },
                    };
                }
            }
            BigProveOutcome::Sat {
                witness: witness.into_iter().collect(),
            }
        }
        BigSolverVerdict::Unknown => BigProveOutcome::Unknown {
            why: "BigInt solver returned unknown".into(),
        },
    }
}

// =================================================================================================
// Instance Discovery & MBQI Model Rounds
// =================================================================================================

fn walk_reads_e(e: &E, f: &mut impl FnMut(&str, &E)) {
    match e {
        E::Var { .. } | E::Const { .. } => {}
        E::Get { map, key } => {
            f(map, key);
            walk_reads_e(key, f);
        }
        E::Mul { a, .. } | E::Proj { a, .. } => walk_reads_e(a, f),
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            walk_reads_e(a, f);
            walk_reads_e(b, f);
        }
        E::If { c, then, els } => {
            walk_reads_c(c, f);
            walk_reads_e(then, f);
            walk_reads_e(els, f);
        }
    }
}

fn walk_reads_c(c: &C, f: &mut impl FnMut(&str, &E)) {
    match c {
        C::Flag { .. } => {}
        C::All { c: inner, .. } => walk_reads_c(inner, f),
        C::Not { x } => walk_reads_c(x, f),
        C::And { xs } | C::Or { xs } => {
            for y in xs {
                walk_reads_c(y, f);
            }
        }
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            walk_reads_e(a, f);
            walk_reads_e(b, f);
        }
    }
}

fn mentions_any_var_e(e: &E, names: &HashSet<String>) -> bool {
    match e {
        E::Var { name } => names.contains(name),
        E::Const { .. } => false,
        E::Mul { a, .. } | E::Proj { a, .. } => mentions_any_var_e(a, names),
        E::Get { key, .. } => mentions_any_var_e(key, names),
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => mentions_any_var_e(a, names) || mentions_any_var_e(b, names),
        E::If { c, then, els } => {
            mentions_any_var_c(c, names)
                || mentions_any_var_e(then, names)
                || mentions_any_var_e(els, names)
        }
    }
}

fn mentions_any_var_c(c: &C, names: &HashSet<String>) -> bool {
    match c {
        C::Flag { .. } => false,
        C::All { c: inner, .. } => mentions_any_var_c(inner, names),
        C::Not { x } => mentions_any_var_c(x, names),
        C::And { xs } | C::Or { xs } => xs.iter().any(|y| mentions_any_var_c(y, names)),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            mentions_any_var_e(a, names) || mentions_any_var_e(b, names)
        }
    }
}

fn has_flag_e(e: &E) -> bool {
    match e {
        E::Var { .. } | E::Const { .. } => false,
        E::Mul { a, .. } | E::Proj { a, .. } => has_flag_e(a),
        E::Get { key, .. } => has_flag_e(key),
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => has_flag_e(a) || has_flag_e(b),
        E::If { c, then, els } => has_flag_c(c) || has_flag_e(then) || has_flag_e(els),
    }
}

fn has_flag_c(c: &C) -> bool {
    match c {
        C::Flag { .. } => true,
        C::All { c: inner, .. } => has_flag_c(inner),
        C::Not { x } => has_flag_c(x),
        C::And { xs } | C::Or { xs } => xs.iter().any(has_flag_c),
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => has_flag_e(a) || has_flag_e(b),
    }
}

fn keys_inlined(m: &Machine, keys: Vec<E>) -> Vec<E> {
    if !keys.iter().any(has_flag_e) {
        return keys;
    }
    let mut flags: IndexMap<String, C> = IndexMap::new();
    if let Some(fs) = &m.step.flags {
        for (f, c) in fs {
            let inlined = if matches!(c, C::All { .. }) {
                C::eq(E::var(format!("?{f}")), E::konst(1))
            } else {
                subst_c(
                    c,
                    &Subst {
                        vars: IndexMap::new(),
                        maps: IndexMap::new(),
                        flags: flags.clone(),
                    },
                )
            };
            flags.insert(f.clone(), inlined);
        }
    }
    let sub = Subst {
        vars: IndexMap::new(),
        maps: IndexMap::new(),
        flags,
    };
    let mut out: IndexSet<E> = IndexSet::new();
    for e in keys {
        out.insert(subst_e(&e, &sub));
    }
    out.into_iter().collect()
}

fn read_keys(m: &Machine, laws: &[Law]) -> Vec<E> {
    let mut bound: HashSet<String> = HashSet::new();
    if let Some(fs) = &m.step.flags {
        for c in fs.values() {
            if matches!(c, C::All { .. }) {
                for b in bound_of(c) {
                    bound.insert(b);
                }
            }
        }
    }
    if let Some(ms) = &m.step.maps {
        for w in ms.values() {
            if let MapUpdate::Each { each, .. } = w {
                bound.insert(each.clone());
            }
        }
    }
    let mut out: IndexSet<E> = IndexSet::new();
    fn put_key(key: &E, bound: &HashSet<String>, out: &mut IndexSet<E>) {
        for p in key.tuple_parts() {
            if !mentions_any_var_e(&p, bound) {
                out.insert(p);
            }
        }
    }
    if let Some(st) = &m.step.state {
        for e in st.values() {
            walk_reads_e(e, &mut |_, k| put_key(k, &bound, &mut out));
        }
    }
    if let Some(fs) = &m.step.flags {
        for c in fs.values() {
            walk_reads_c(c, &mut |_, k| put_key(k, &bound, &mut out));
        }
    }
    if let Some(ms) = &m.step.maps {
        for w in ms.values() {
            match w {
                MapUpdate::Point { key, value } => {
                    for p in key.tuple_parts() {
                        out.insert(p);
                    }
                    walk_reads_e(key, &mut |_, k| put_key(k, &bound, &mut out));
                    walk_reads_e(value, &mut |_, k| put_key(k, &bound, &mut out));
                }
                MapUpdate::Each { value, .. } => {
                    walk_reads_e(value, &mut |_, k| put_key(k, &bound, &mut out));
                }
            }
        }
    }
    for l in laws.iter().filter(|l| l.forall.is_none()) {
        walk_reads_c(&l.holds, &mut |_, k| put_key(k, &bound, &mut out));
    }
    keys_inlined(m, out.into_iter().collect())
}

fn read_keys_c(c: &C) -> Vec<E> {
    let mut out = Vec::new();
    walk_reads_c(c, &mut |_, k| {
        out.extend(k.tuple_parts());
    });
    out
}

fn witnesses(m: &Machine) -> Vec<E> {
    let mut out = Vec::new();
    if let Some(fs) = &m.step.flags {
        for (f, c) in fs {
            if matches!(c, C::All { .. }) {
                for w in witnesses_of(f, c) {
                    out.push(E::var(w));
                }
            }
        }
    }
    out
}

fn shifts(m: &Machine) -> bool {
    m.step.maps.as_ref().is_some_and(|ms| {
        ms.values().any(|w| match w {
            MapUpdate::Each { each, value } => !plain_key(&C::eq(value.clone(), E::konst(0)), each),
            _ => false,
        })
    })
}

fn pair_flags(m: &Machine) -> bool {
    m.step.flags.as_ref().is_some_and(|fs| {
        fs.values()
            .any(|c| matches!(c, C::All { keys: Some(ks), .. } if !ks.is_empty()))
    })
}

fn arity_of(m: Option<&Machine>, laws: &[Law], name: &str) -> usize {
    if let Some(fname) = name.strip_prefix('?') {
        if let Some(c) = m
            .and_then(|mm| mm.step.flags.as_ref())
            .and_then(|fs| fs.get(fname))
        {
            if matches!(c, C::All { .. }) {
                return bound_of(c).len();
            }
        }
    }
    laws.iter()
        .find(|l| l.name == name)
        .map_or(1, |l| 1 + l.keys.as_ref().map_or(0, Vec::len))
}

fn map_reads(goals: &[Goal]) -> (Vec<E>, HashMap<String, Vec<E>>) {
    let mut all: IndexSet<E> = IndexSet::new();
    let mut by_map: HashMap<String, IndexSet<E>> = HashMap::new();
    for g in goals {
        for h in &g.hyps {
            walk_reads_c(h, &mut |mp, key0| {
                let key = if matches!(key0, E::Tup { .. } | E::Proj { .. }) {
                    projected(key0)
                } else {
                    key0.clone()
                };
                for p in key.tuple_parts() {
                    all.insert(p);
                }
                by_map.entry(mp.to_string()).or_default().insert(key);
            });
        }
    }
    let bm = by_map
        .into_iter()
        .map(|(k, v)| (k, v.into_iter().collect()))
        .collect();
    (all.into_iter().collect(), bm)
}

fn flat_tuples(keys: &[E], n: usize, limit: usize) -> Vec<E> {
    if n == 0 || keys.is_empty() {
        return Vec::new();
    }
    if n == 1 {
        return keys.iter().take(limit).cloned().collect();
    }
    let mut out = Vec::new();
    let mut cur = Vec::with_capacity(n);
    fn go(keys: &[E], n: usize, limit: usize, cur: &mut Vec<E>, out: &mut Vec<E>) {
        if out.len() / n >= limit {
            return;
        }
        if cur.len() == n {
            out.extend(cur.iter().cloned());
            return;
        }
        for k in keys {
            cur.push(k.clone());
            go(keys, n, limit, cur, out);
            cur.pop();
            if out.len() / n >= limit {
                return;
            }
        }
    }
    go(keys, n, limit, &mut cur, &mut out);
    out
}

fn related(keys: &[E], focus: &[String], n: usize, most: usize) -> Vec<Vec<E>> {
    if focus.is_empty() {
        let flat = flat_tuples(keys, n, most);
        return flat.chunks(n).map(|c| c.to_vec()).collect();
    }
    let reads = |e: &E, x: &str| -> bool {
        let mut s = HashSet::new();
        s.insert(x.to_string());
        mentions_any_var_e(e, &s)
    };
    let focus_set: HashSet<String> = focus.iter().cloned().collect();
    let owns: Vec<Vec<E>> = (0..n)
        .map(|i| {
            let f = focus.get(i).unwrap_or(&focus[0]);
            keys.iter()
                .filter(|e| {
                    reads(e, f) && focus.iter().all(|g| g == f || !reads(e, g))
                })
                .cloned()
                .collect()
        })
        .collect();
    let r_rest: Vec<E> = keys
        .iter()
        .filter(|e| !mentions_any_var_e(e, &focus_set))
        .cloned()
        .collect();
    let mut out = Vec::new();
    #[allow(clippy::too_many_arguments)]
    fn go(
        i: usize,
        n: usize,
        owns: &[Vec<E>],
        r_rest: &[E],
        most: usize,
        tuple: &mut Vec<E>,
        used_rest: bool,
        out: &mut Vec<Vec<E>>,
    ) {
        if out.len() >= most {
            return;
        }
        if i == n {
            out.push(tuple.clone());
            return;
        }
        for e in &owns[i] {
            tuple.push(e.clone());
            go(i + 1, n, owns, r_rest, most, tuple, used_rest, out);
            tuple.pop();
        }
        if !used_rest {
            for e in r_rest {
                tuple.push(e.clone());
                go(i + 1, n, owns, r_rest, most, tuple, true, out);
                tuple.pop();
            }
        }
    }
    let mut cur = Vec::with_capacity(n);
    go(0, n, &owns, &r_rest, most, &mut cur, false, &mut out);
    // If focus produced no tuples (e.g., all keys are constants/other vars), fall back to full tuples
    if out.is_empty() && !keys.is_empty() {
        let flat = flat_tuples(keys, n, most);
        return flat.chunks(n).map(|c| c.to_vec()).collect();
    }
    out
}

fn matched_law(l: &Law, keys: &[E], most: usize) -> Vec<Vec<E>> {
    let Some(ref forall) = l.forall else {
        return Vec::new();
    };
    let mut vars = vec![forall.clone()];
    if let Some(ks) = &l.keys {
        vars.extend(ks.iter().cloned());
    }
    let mut pats: IndexSet<E> = IndexSet::new();
    walk_reads_c(&l.holds, &mut |_, key| {
        let count = vars
            .iter()
            .filter(|x| {
                let mut s = HashSet::new();
                s.insert((*x).clone());
                mentions_any_var_e(key, &s)
            })
            .count();
        if count == vars.len() || count > 1 {
            pats.insert(key.clone());
        }
    });
    let mut partial: Vec<IndexMap<String, E>> = Vec::new();
    for p in &pats {
        for key in keys {
            if let Some(b) = match_many(p, key, &vars) {
                partial.push(b);
            }
        }
    }
    let is_whole = |b: &IndexMap<String, E>| vars.iter().all(|x| b.contains_key(x));
    let mut out_b: Vec<IndexMap<String, E>> = partial
        .iter()
        .filter(|b| is_whole(b))
        .cloned()
        .collect();
    for i in 0..partial.len() {
        if out_b.len() >= most || is_whole(&partial[i]) {
            continue;
        }
        for j in (i + 1)..partial.len() {
            if out_b.len() >= most || is_whole(&partial[j]) {
                continue;
            }
            if !vars
                .iter()
                .all(|x| partial[i].contains_key(x) || partial[j].contains_key(x))
            {
                continue;
            }
            let mut m1 = partial[j].clone();
            for (k, v) in &partial[i] {
                m1.insert(k.clone(), v.clone());
            }
            let mut m2 = partial[i].clone();
            for (k, v) in &partial[j] {
                m2.insert(k.clone(), v.clone());
            }
            out_b.push(m1);
            out_b.push(m2);
        }
    }
    out_b
        .into_iter()
        .take(most)
        .map(|b| vars.iter().map(|x| b[x].clone()).collect())
        .collect()
}

fn flag_instances(m: &Machine, keys: &[E], focus: &[String], most: usize) -> Instances {
    let mut out = Instances::new();
    if let Some(fs) = &m.step.flags {
        for (f, c) in fs {
            if matches!(c, C::All { .. }) {
                let n = bound_of(c).len();
                let insts = if n == 1 {
                    keys.to_vec()
                } else if !focus.is_empty() {
                    related(keys, focus, n, most)
                        .into_iter()
                        .flatten()
                        .collect()
                } else {
                    flat_tuples(keys, n, most)
                };
                out.insert(format!("?{f}"), insts);
            }
        }
    }
    out
}

fn with_reads(
    laws: &[Law],
    inst: &Instances,
    keys: &[E],
    focus: &[String],
    most: usize,
) -> Instances {
    let mut out = inst.clone();
    for l in laws.iter().filter(|l| l.forall.is_some()) {
        let had = out.get(&l.name).cloned().unwrap_or_default();
        if let Some(ref extra) = l.keys {
            if !extra.is_empty() {
                let n = 1 + extra.len();
                let mut uniq: IndexSet<Vec<E>> = IndexSet::new();
                for chunk in had.chunks(n) {
                    if chunk.len() == n {
                        uniq.insert(chunk.to_vec());
                    }
                }
                for t in related(keys, focus, n, most)
                    .into_iter()
                    .chain(matched_law(l, keys, most))
                {
                    if uniq.len() >= most {
                        break;
                    }
                    uniq.insert(t);
                }
                out.insert(l.name.clone(), uniq.into_iter().flatten().collect());
                continue;
            }
        }
        let mut uniq: IndexSet<E> = had.into_iter().collect();
        for k in keys {
            uniq.insert(k.clone());
        }
        out.insert(l.name.clone(), uniq.into_iter().collect());
    }
    out
}

fn union_instances(a: &Instances, b: &Instances, m: Option<&Machine>, laws: &[Law]) -> Instances {
    let mut out = a.clone();
    for (n, keys) in b {
        let k = arity_of(m, laws, n);
        let entry = out.entry(n.clone()).or_default();
        let mut seen: IndexSet<Vec<E>> = entry
            .chunks(k)
            .filter(|c| c.len() == k)
            .map(|c| c.to_vec())
            .collect();
        for chunk in keys.chunks(k) {
            if chunk.len() == k && seen.insert(chunk.to_vec()) {
                entry.extend(chunk.iter().cloned());
            }
        }
    }
    out
}

fn same_instances(a: &Instances, b: &Instances) -> bool {
    b.iter()
        .all(|(k, v)| a.get(k).map_or(0, Vec::len) == v.len())
}

fn avoiding(inst: &Instances, names: &[String], laws: &[Law], m: Option<&Machine>) -> Instances {
    if names.is_empty() {
        return inst.clone();
    }
    let bad: HashSet<String> = names.iter().cloned().collect();
    let mut out = Instances::new();
    for (n, keys) in inst {
        let a = arity_of(m, laws, n);
        let mut kept = Vec::new();
        for chunk in keys.chunks(a) {
            if chunk.len() == a && !chunk.iter().any(|e| mentions_any_var_e(e, &bad)) {
                kept.extend(chunk.iter().cloned());
            }
        }
        out.insert(n.clone(), kept);
    }
    out
}

fn instances_for<B>(
    m: &Machine,
    laws: &[Law],
    mut build: B,
    seed: Option<Vec<E>>,
    focus: &[String],
    reads_override: Option<bool>,
    max_instances: usize,
) -> Instances
where
    B: FnMut(&Instances) -> Result<Vec<Goal>, String>,
{
    let mut inst = Instances::new();
    if let Some(ref s) = seed {
        let uniq: Vec<E> = s.iter().cloned().collect::<IndexSet<_>>().into_iter().collect();
        for l in laws.iter().filter(|l| l.forall.is_some()) {
            let ks = if l.keys.as_ref().is_some_and(|ks| !ks.is_empty()) {
                Vec::new()
            } else {
                uniq.clone()
            };
            inst.insert(l.name.clone(), ks);
        }
        let fi = flag_instances(m, &uniq, focus, max_instances);
        inst = union_instances(&inst, &fi, Some(m), laws);
    }
    let do_reads = reads_override.unwrap_or_else(|| {
        seed.is_none()
            || shifts(m)
            || laws
                .iter()
                .any(|l| l.keys.as_ref().is_some_and(|ks| !ks.is_empty()))
            || pair_flags(m)
    });
    for _round in 0..2 {
        if m.facts.as_ref().is_some_and(|f| !f.is_empty()) {
            if let Ok(gs) = build(&inst) {
                inst = with_facts(m, &inst, &fn_keys(m, &gs));
            }
        }
        if do_reads {
            if let Ok(gs) = build(&inst) {
                let (keys, _) = map_reads(&gs);
                let wr = with_reads(laws, &inst, &keys, focus, max_instances);
                let fi = flag_instances(m, &keys, focus, max_instances);
                inst = union_instances(&wr, &fi, Some(m), laws);
            }
        }
    }
    inst
}

/// Model-based quantifier instantiation (MBQI): checks candidate witness `w` against every
/// `forall` law/fact and active quantified flag over the goal's key domain, returning extended
/// `Instances` if any violation is discovered (or `(None, confirmed)`).
fn model_instances(
    m: &Machine,
    laws: &[Law],
    inst: &Instances,
    goal: &Goal,
    w: &BTreeMap<String, i64>,
    max_add: usize,
) -> (Option<Instances>, bool) {
    let Ok(pm) = plain_of(m) else {
        return (None, false);
    };
    let qs: Vec<(String, C)> = pm
        .step
        .flags
        .as_ref()
        .map(|fs| {
            fs.iter()
                .filter(|(f, c)| matches!(c, C::All { .. }) && w.get(&format!("?{f}")) == Some(&1))
                .map(|(f, c)| (f.clone(), c.clone()))
                .collect()
        })
        .unwrap_or_default();
    let mut keyed: Vec<&Law> = pm
        .facts
        .as_deref()
        .unwrap_or(&[])
        .iter()
        .filter(|l| l.forall.is_some())
        .collect();
    if !goal.name.ends_with(" @start") {
        keyed.extend(laws.iter().filter(|l| l.forall.is_some()));
    }
    if keyed.is_empty() && qs.is_empty() {
        return (None, true);
    }

    // Reconstruct state maps from witness cells
    let mut mm = pm.clone();
    mm.fns = None;
    let mut all_maps = mm.maps.clone().unwrap_or_default();
    if let Some(fns) = &pm.fns {
        for f in fns.keys() {
            all_maps.entry(f.clone()).or_insert(0);
        }
    }
    if let Some(ims) = &pm.input_maps {
        for im in ims {
            all_maps.entry(im.clone()).or_insert(0);
        }
    }
    mm.maps = Some(all_maps.clone());

    let mut st = State::default();
    for mp in all_maps.keys() {
        st.maps.insert(mp.clone(), BTreeMap::new());
    }
    for (cell, &val) in w {
        if val < 0 {
            continue;
        }
        if let Some(br) = cell.find('[') {
            if cell.ends_with(']') {
                let mp = &cell[..br];
                if st.maps.contains_key(mp) {
                    if let Some(k) = key_value(cell, w) {
                        st.maps.get_mut(mp).unwrap().insert(k, val as u64);
                    }
                }
            }
        }
    }

    let mut base_env = Env::new();
    for (k, &v) in w {
        if v >= 0 {
            base_env.insert(k.clone(), v as u64);
        }
    }
    // Default any free vars mentioned in goal/laws to 0
    let mut mentioned = HashSet::new();
    for h in &goal.hyps {
        names_in_c(h, &mut mentioned);
    }
    for l in &keyed {
        names_in_c(&l.holds, &mut mentioned);
    }
    for nm in mentioned {
        base_env.entry(nm).or_insert(0);
    }

    let (keys, _) = map_reads(std::slice::from_ref(goal));
    let mut val_to_term: BTreeMap<u64, E> = BTreeMap::new();
    for e in &keys {
        if let Ok(v) = eval_e(e, &base_env, &st, &mm) {
            val_to_term.entry(v).or_insert_with(|| e.clone());
        }
    }
    val_to_term.entry(0).or_insert_with(|| E::konst(0));
    let domain: Vec<(u64, E)> = val_to_term.into_iter().collect();

    let mut out = inst.clone();
    let mut added = 0usize;
    let mut evals = 0usize;
    let mut violated = false;
    let mut incomplete = false;

    let mut check_quant = |id: &str, names: &[String], body: &C| {
        let n = names.len();
        let had = out.get(id).cloned().unwrap_or_default();
        let mut have: HashSet<Vec<E>> = had
            .chunks(n)
            .filter(|c| c.len() == n)
            .map(|c| c.to_vec())
            .collect();
        let mut cur_terms = Vec::with_capacity(n);
        let mut env = base_env.clone();

        #[allow(clippy::too_many_arguments)]
        fn go(
            i: usize,
            id: &str,
            names: &[String],
            body: &C,
            domain: &[(u64, E)],
            st: &State,
            mm: &Machine,
            env: &mut Env,
            cur_terms: &mut Vec<E>,
            have: &mut HashSet<Vec<E>>,
            out: &mut Instances,
            added: &mut usize,
            max_add: usize,
            evals: &mut usize,
            violated: &mut bool,
            incomplete: &mut bool,
        ) {
            if *added >= max_add || *evals > 20_000 {
                *incomplete = true;
                return;
            }
            if i == names.len() {
                *evals += 1;
                match eval_c(body, env, st, mm) {
                    Ok(false) => {
                        *violated = true;
                        if have.insert(cur_terms.clone()) {
                            out.entry(id.to_string())
                                .or_default()
                                .extend(cur_terms.iter().cloned());
                            *added += 1;
                        }
                    }
                    Ok(true) => {}
                    Err(_) => {
                        *incomplete = true;
                    }
                }
                return;
            }
            let prev = env.get(&names[i]).copied();
            for (v, e) in domain {
                env.insert(names[i].clone(), *v);
                cur_terms.push(e.clone());
                go(
                    i + 1,
                    id,
                    names,
                    body,
                    domain,
                    st,
                    mm,
                    env,
                    cur_terms,
                    have,
                    out,
                    added,
                    max_add,
                    evals,
                    violated,
                    incomplete,
                );
                cur_terms.pop();
            }
            if let Some(p) = prev {
                env.insert(names[i].clone(), p);
            } else {
                env.remove(&names[i]);
            }
        }

        go(
            0,
            id,
            names,
            body,
            &domain,
            &st,
            &mm,
            &mut env,
            &mut cur_terms,
            &mut have,
            &mut out,
            &mut added,
            max_add,
            &mut evals,
            &mut violated,
            &mut incomplete,
        );
    };

    for l in &keyed {
        let mut names = vec![l.forall.clone().unwrap()];
        if let Some(ks) = &l.keys {
            names.extend(ks.iter().cloned());
        }
        check_quant(&l.name, &names, &l.holds);
    }
    for (f, q) in &qs {
        if let C::All { c: body, .. } = q {
            let names = bound_of(q);
            check_quant(&format!("?{f}"), &names, body);
        }
    }

    let confirmed = !incomplete && !violated;
    if added > 0 {
        (Some(out), false)
    } else {
        (None, confirmed)
    }
}

/// Returns instantiated `m.facts` hypotheses needed by `goal`.
pub fn facts_for(m: &Machine, goal: &Goal, max_instances: usize) -> Vec<C> {
    let Some(facts) = &m.facts else {
        return Vec::new();
    };
    let inst = instances_for(
        m,
        &[],
        |inst| {
            let mut hyps = assumed(facts, inst);
            hyps.extend(goal.hyps.iter().cloned());
            Ok(vec![Goal {
                name: goal.name.clone(),
                hyps,
                word_division: goal.word_division,
            }])
        },
        None,
        &[],
        Some(false),
        max_instances,
    );
    assumed(facts, &inst)
}

/// Computes automatic instances for law `i` of `laws` on `m`.
pub fn law_instances(m: &Machine, laws: &[Law], i: usize, max_instances: usize) -> Instances {
    let Ok(pm) = plain_of(m) else {
        return Instances::new();
    };
    let law = &laws[i];
    let mut seed = read_keys(&pm, laws);
    seed.extend(witnesses(&pm));
    let mut focus = Vec::new();
    if let Some(ref f) = law.forall {
        let sk = format!("{f}#");
        seed.push(E::var(sk.clone()));
        focus.push(sk);
    }
    if let Some(ref ks) = law.keys {
        for k in ks {
            seed.push(E::var(k.clone()));
            focus.push(k.clone());
        }
    }
    instances_for(
        &pm,
        laws,
        |inst| {
            let mut map = IndexMap::new();
            map.insert(law.name.clone(), inst.clone());
            obligations(m, laws, &map, Some(i))
        },
        Some(seed),
        &focus,
        None,
        max_instances,
    )
}

fn own_step_keys(plain: &Machine, sl: &StepLaw) -> Vec<E> {
    let mut raw = read_keys_c(&sl.then);
    match &sl.when {
        Some(StepWhen::One(c)) => raw.extend(read_keys_c(c)),
        Some(StepWhen::Many(cs)) => {
            for c in cs {
                raw.extend(read_keys_c(c));
            }
        }
        None => {}
    }
    let mut out = keys_inlined(plain, raw);
    if let Some(ref f) = sl.forall {
        out.push(E::var(f.clone()));
    }
    if let Some(ref ks) = sl.keys {
        for k in ks {
            out.push(E::var(k.clone()));
        }
    }
    out
}

/// Computes automatic instances for step law `sl` on `m` with invariants `laws`.
pub fn step_law_instances(
    m: &Machine,
    laws: &[Law],
    sl: &StepLaw,
    max_instances: usize,
) -> Instances {
    let Ok(plain) = plain_of(m) else {
        return Instances::new();
    };
    let mut shared = read_keys(&plain, laws);
    shared.extend(witnesses(&plain));
    shared.extend(own_step_keys(&plain, sl));

    let mut named: Vec<Law> = laws.to_vec();
    if let Some(fs) = &plain.facts {
        named.extend(fs.iter().cloned());
    }
    let zone = step_zone(&plain, sl.steps.unwrap_or(1));
    let mut focus = Vec::new();
    if let Some(ref f) = sl.forall {
        focus.push(f.clone());
    }
    if let Some(ref ks) = sl.keys {
        focus.extend(ks.iter().cloned());
    }
    let do_reads = shifts(&plain)
        || laws
            .iter()
            .any(|l| l.keys.as_ref().is_some_and(|ks| !ks.is_empty()))
        || pair_flags(&plain);
    let raw = instances_for(
        &plain,
        laws,
        |inst| {
            let clean = avoiding(inst, &zone, &named, Some(&plain));
            step_law_obligations(m, laws, &clean, sl)
        },
        Some(shared),
        &focus,
        Some(do_reads),
        max_instances,
    );
    avoiding(&raw, &zone, &named, Some(&plain))
}

fn kept_across(
    plain: &Machine,
    laws: &[Law],
    inst: &Instances,
    own: &[E],
    k: usize,
) -> Vec<Instances> {
    if k < 2 {
        return Vec::new();
    }
    let Some(fs) = &plain.step.flags else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for (f, c) in fs {
        let C::All { keys, .. } = c else {
            continue;
        };
        if keys.as_ref().is_some_and(|ks| !ks.is_empty()) {
            continue;
        }
        let ws: Vec<E> = (0..k)
            .map(|i| {
                if i == 0 {
                    E::var(format!("w?{f}"))
                } else {
                    E::var(format!("w?{f}@{}", i + 1))
                }
            })
            .collect();
        let mut base_keys: Vec<E> = own.to_vec();
        base_keys.push(ws[0].clone());
        let keep_set: HashSet<E> = base_keys.iter().cloned().collect();
        let mut new_inst = Instances::new();
        for (n, ks) in inst {
            if n == &format!("?{f}") {
                let mut combined: IndexSet<E> = base_keys.iter().cloned().collect();
                for w in &ws[1..] {
                    combined.insert(w.clone());
                }
                new_inst.insert(n.clone(), combined.into_iter().collect());
            } else if arity_of(Some(plain), laws, n) == 1 {
                new_inst.insert(
                    n.clone(),
                    ks.iter().filter(|e| keep_set.contains(*e)).cloned().collect(),
                );
            } else {
                new_inst.insert(n.clone(), ks.clone());
            }
        }
        out.push(new_inst);
    }
    out
}

fn safe_big_witness(w: &BTreeMap<String, BigInt>) -> Option<BTreeMap<String, i64>> {
    let mut out = BTreeMap::new();
    for (k, v) in w {
        let n = v.to_i64()?;
        if !(-SAFE_MAX..=SAFE_MAX).contains(&n) {
            return None;
        }
        out.insert(k.clone(), n);
    }
    Some(out)
}

// =================================================================================================
// Top-Level Proving Entry Points (ALL Kernel-Checked!)
// =================================================================================================

/// Proves a single law `law` on `m`, verified by `gdp_wired_kernel::check_laws` (or `check_laws_big`).
pub fn prove_law(m: &Machine, law: &Law, opts: &mut ProveOptions) -> Verdict {
    prove_laws(m, std::slice::from_ref(law), opts)
}

/// Proves a set of inductive invariants `laws` on `m` (automatic instance collection for
/// `forall` laws, multi-key laws, `facts` (`div$k`/`mod$k`/user fns), quantified flags `?flag`,
/// `History`, and `Sum`), verified by `gdp_wired_kernel::check_laws` (or `check_laws_big` if BigInt).
pub fn prove_laws(m: &Machine, laws: &[Law], opts: &mut ProveOptions) -> Verdict {
    if machine_needs_big(m, laws, &[]) {
        return prove_laws_big(m, laws, opts);
    }
    let pm = match plain_of(m) {
        Ok(p) => p,
        Err(e) => return Verdict::failed(None, "refused", Some(e), None),
    };
    let pats = if opts.use_epr {
        let p = patterns_of(&pm, laws);
        p.values().any(|c| c.len() > 1).then_some(p)
    } else {
        None
    };

    let mut instances: IndexMap<String, Instances> = IndexMap::new();
    for (i, law) in laws.iter().enumerate() {
        instances.insert(
            law.name.clone(),
            law_instances(m, laws, i, opts.max_instances),
        );
    }

    type LawFailure = (String, String, Option<String>, Option<BTreeMap<String, i64>>);
    let mut trees: IndexMap<String, Tree> = IndexMap::new();
    for (i, law) in laws.iter().enumerate() {
        let mut cur_inst = instances[&law.name].clone();
        let mut proved_law = false;
        let mut last_fail: Option<LawFailure> = None;

        for _round in 0..=4 {
            instances.insert(law.name.clone(), cur_inst.clone());
            let goals = match obligations(m, laws, &instances, Some(i)) {
                Ok(gs) => gs,
                Err(e) => return Verdict::failed(Some(law.name.clone()), "refused", Some(e), None),
            };
            let mut round_trees: IndexMap<String, Tree> = IndexMap::new();
            let mut round_model: Option<(Goal, BTreeMap<String, i64>)> = None;
            let mut round_unknown: Option<(String, String)> = None;

            for g in goals {
                match grow_with_patterns(&g, &Path::new(), pats.as_ref(), opts) {
                    ProveOutcome::Proved { tree } => {
                        round_trees.insert(g.name, tree);
                    }
                    ProveOutcome::Sat { witness } => {
                        round_model = Some((g, witness));
                        break;
                    }
                    ProveOutcome::Unknown { why } => {
                        round_unknown = Some((g.name, why));
                        break;
                    }
                }
            }

            if let Some((gname, why)) = round_unknown {
                last_fail = Some((gname, "unknown".to_string(), Some(why), None));
                break;
            }
            if let Some((mg, witness)) = round_model {
                let (more, confirmed) =
                    model_instances(m, laws, &cur_inst, &mg, &witness, 64);
                if confirmed {
                    return Verdict::failed(
                        Some(mg.name),
                        "sat",
                        Some("counterexample found".into()),
                        Some(witness),
                    );
                }
                if let Some(next_inst) = more {
                    if !same_instances(&cur_inst, &next_inst) {
                        cur_inst = next_inst;
                        continue;
                    }
                }
                // Model wasn't refined further: if all hypotheses of the goal are satisfied
                // when there are no uninstantiated quantifiers, report SAT; otherwise unknown.
                let has_quant = laws.iter().any(|l| l.forall.is_some())
                    || pm.step.flags.as_ref().is_some_and(|fs| {
                        fs.values().any(|c| matches!(c, C::All { .. }))
                    });
                if !has_quant {
                    return Verdict::failed(
                        Some(mg.name),
                        "sat",
                        Some("counterexample found".into()),
                        Some(witness),
                    );
                }
                last_fail = Some((
                    mg.name,
                    "sat".to_string(),
                    Some("candidate counterexample".into()),
                    Some(witness),
                ));
                break;
            }

            for (k, v) in round_trees {
                trees.insert(k, v);
            }
            proved_law = true;
            break;
        }

        if !proved_law {
            let (g, stuck, why, w) = last_fail.unwrap_or_else(|| {
                (
                    law.name.clone(),
                    "unknown".to_string(),
                    Some("could not prove law".into()),
                    None,
                )
            });
            return Verdict::failed(Some(g), &stuck, why, w);
        }
    }

    // Prove any side goals (History record/prune goals, Sum @init/@cover goals)
    let all_goals = match obligations(m, laws, &instances, None) {
        Ok(gs) => gs,
        Err(e) => return Verdict::failed(None, "refused", Some(e), None),
    };
    for g in &all_goals {
        if trees.contains_key(&g.name) {
            continue;
        }
        match grow_with_patterns(g, &Path::new(), pats.as_ref(), opts) {
            ProveOutcome::Proved { tree } => {
                trees.insert(g.name.clone(), tree);
            }
            ProveOutcome::Sat { witness } => {
                return Verdict::failed(
                    Some(g.name.clone()),
                    "sat",
                    Some("counterexample found".into()),
                    Some(witness),
                );
            }
            ProveOutcome::Unknown { why } => {
                return Verdict::failed(Some(g.name.clone()), "unknown", Some(why), None);
            }
        }
    }

    let proof = LawsProof { instances, trees };
    // MANDATORY trusted kernel verification!
    if !check_laws(m, laws, &proof) {
        return Verdict::failed(
            None,
            "unknown",
            Some("proof failed gdp_wired_kernel::check_laws".into()),
            None,
        );
    }
    Verdict::proven_checked(Some(proof))
}

/// BigInt twin of `prove_laws`, returning both `Verdict` and the `BigLawsProof` checked by
/// `gdp_wired_kernel::check_laws_big`.
pub fn prove_laws_big_with_proof(
    m: &Machine,
    laws: &[Law],
    opts: &mut ProveOptions,
) -> (Verdict, Option<BigLawsProof>) {
    let mut instances: IndexMap<String, Instances> = IndexMap::new();
    for (i, law) in laws.iter().enumerate() {
        instances.insert(
            law.name.clone(),
            law_instances(m, laws, i, opts.max_instances),
        );
    }
    let goals = match obligations(m, laws, &instances, None) {
        Ok(gs) => gs,
        Err(e) => return (Verdict::failed(None, "refused", Some(e), None), None),
    };
    let mut trees: IndexMap<String, BigTree> = IndexMap::new();
    for g in &goals {
        match grow_big(g, opts) {
            BigProveOutcome::Proved { tree } => {
                trees.insert(g.name.clone(), tree);
            }
            BigProveOutcome::Sat { witness } => {
                let sw = safe_big_witness(&witness);
                return (
                    Verdict::failed(
                        Some(g.name.clone()),
                        "sat",
                        Some("BigInt counterexample found".into()),
                        sw,
                    ),
                    None,
                );
            }
            BigProveOutcome::Unknown { why } => {
                return (
                    Verdict::failed(Some(g.name.clone()), "unknown", Some(why), None),
                    None,
                );
            }
        }
    }
    let big_proof = BigLawsProof { instances, trees };
    // MANDATORY trusted BigInt kernel check!
    if !check_laws_big(m, laws, &big_proof) {
        return (
            Verdict::failed(
                None,
                "unknown",
                Some("proof failed gdp_wired_kernel::check_laws_big".into()),
                None,
            ),
            None,
        );
    }
    (Verdict::proven_checked(None), Some(big_proof))
}

/// BigInt twin of `prove_laws`, verified by `gdp_wired_kernel::check_laws_big`.
pub fn prove_laws_big(m: &Machine, laws: &[Law], opts: &mut ProveOptions) -> Verdict {
    prove_laws_big_with_proof(m, laws, opts).0
}

/// Proves invariants `laws` + 1-step & k-step laws `step_laws` (up to 64 steps), verified by
/// `gdp_wired_kernel::check_step_laws` (or `check_step_laws_big` if BigInt).
pub fn prove_step_laws(
    m: &Machine,
    laws: &[Law],
    step_laws: &[StepLaw],
    opts: &mut ProveOptions,
) -> Verdict {
    if machine_needs_big(m, laws, step_laws) {
        return prove_step_laws_big(m, laws, step_laws, opts);
    }
    let base = prove_laws(m, laws, opts);
    if !base.proven || !base.checked {
        return base;
    }
    let Some(base_proof) = base.proof else {
        return Verdict::failed(
            None,
            "unknown",
            Some("missing base LawsProof".into()),
            None,
        );
    };
    let plain = match plain_of(m) {
        Ok(p) => p,
        Err(e) => return Verdict::failed(None, "refused", Some(e), None),
    };
    let pats = if opts.use_epr {
        let p = patterns_of(&plain, laws);
        p.values().any(|c| c.len() > 1).then_some(p)
    } else {
        None
    };

    let mut per_step: IndexMap<String, Instances> = IndexMap::new();
    for sl in step_laws {
        per_step.insert(
            sl.name.clone(),
            step_law_instances(m, laws, sl, opts.max_instances),
        );
    }
    let instances = step_laws
        .first()
        .and_then(|sl| per_step.get(&sl.name).cloned())
        .unwrap_or_default();
    let mut trees: IndexMap<String, Tree> = IndexMap::new();

    for sl in step_laws {
        let cur_inst = per_step
            .get(&sl.name)
            .cloned()
            .unwrap_or_else(|| instances.clone());
        let goals = match step_law_obligations(m, laws, &cur_inst, sl) {
            Ok(gs) => gs,
            Err(e) => return Verdict::failed(Some(sl.name.clone()), "refused", Some(e), None),
        };
        for g in goals {
            let mut out = grow_with_patterns(&g, &Path::new(), pats.as_ref(), opts);
            if !matches!(out, ProveOutcome::Proved { .. }) {
                // Try kept_across instances for k-step laws with quantified flags
                for kept in kept_across(
                    &plain,
                    laws,
                    &cur_inst,
                    &own_step_keys(&plain, sl),
                    sl.steps.unwrap_or(1),
                ) {
                    if let Ok(kgs) = step_law_obligations(m, laws, &kept, sl) {
                        if let Some(kg) = kgs.first() {
                            let again = grow_with_patterns(kg, &Path::new(), pats.as_ref(), opts);
                            if matches!(again, ProveOutcome::Proved { .. }) {
                                out = again;
                                per_step.insert(sl.name.clone(), kept);
                                break;
                            }
                        }
                    }
                }
            }
            match out {
                ProveOutcome::Proved { tree } => {
                    trees.insert(g.name, tree);
                }
                ProveOutcome::Sat { witness } => {
                    return Verdict::failed(
                        Some(g.name),
                        "sat",
                        Some("step law counterexample found".into()),
                        Some(witness),
                    );
                }
                ProveOutcome::Unknown { why } => {
                    return Verdict::failed(Some(g.name), "unknown", Some(why), None);
                }
            }
        }
    }

    let step_proof = StepProof {
        laws: base_proof.clone(),
        instances,
        per_step: (!per_step.is_empty()).then_some(per_step),
        trees,
    };
    // MANDATORY trusted kernel verification!
    if !check_step_laws(m, laws, step_laws, &step_proof) {
        return Verdict::failed(
            None,
            "unknown",
            Some("step proof failed gdp_wired_kernel::check_step_laws".into()),
            None,
        );
    }
    let mut v = Verdict::proven_checked(Some(base_proof));
    v.step_proof = Some(step_proof);
    v
}

/// BigInt twin of `prove_step_laws`, verified by `gdp_wired_kernel::check_step_laws_big`.
pub fn prove_step_laws_big(
    m: &Machine,
    laws: &[Law],
    step_laws: &[StepLaw],
    opts: &mut ProveOptions,
) -> Verdict {
    let (base_v, base_big) = prove_laws_big_with_proof(m, laws, opts);
    if !base_v.proven || !base_v.checked {
        return base_v;
    }
    let Some(base_proof) = base_big else {
        return Verdict::failed(None, "unknown", Some("missing BigLawsProof".into()), None);
    };
    let plain = match plain_of(m) {
        Ok(p) => p,
        Err(e) => return Verdict::failed(None, "refused", Some(e), None),
    };
    let mut per_step: IndexMap<String, Instances> = IndexMap::new();
    for sl in step_laws {
        per_step.insert(
            sl.name.clone(),
            step_law_instances(m, laws, sl, opts.max_instances),
        );
    }
    let instances = step_laws
        .first()
        .and_then(|sl| per_step.get(&sl.name).cloned())
        .unwrap_or_default();
    let mut trees: IndexMap<String, BigTree> = IndexMap::new();
    for sl in step_laws {
        let cur_inst = per_step
            .get(&sl.name)
            .cloned()
            .unwrap_or_else(|| instances.clone());
        let goals = match step_law_obligations(m, laws, &cur_inst, sl) {
            Ok(gs) => gs,
            Err(e) => return Verdict::failed(Some(sl.name.clone()), "refused", Some(e), None),
        };
        for g in goals {
            let mut out = grow_big(&g, opts);
            if !matches!(out, BigProveOutcome::Proved { .. }) {
                for kept in kept_across(
                    &plain,
                    laws,
                    &cur_inst,
                    &own_step_keys(&plain, sl),
                    sl.steps.unwrap_or(1),
                ) {
                    if let Ok(kgs) = step_law_obligations(m, laws, &kept, sl) {
                        if let Some(kg) = kgs.first() {
                            let again = grow_big(kg, opts);
                            if matches!(again, BigProveOutcome::Proved { .. }) {
                                out = again;
                                per_step.insert(sl.name.clone(), kept);
                                break;
                            }
                        }
                    }
                }
            }
            match out {
                BigProveOutcome::Proved { tree } => {
                    trees.insert(g.name, tree);
                }
                BigProveOutcome::Sat { witness } => {
                    return Verdict::failed(
                        Some(g.name),
                        "sat",
                        Some("BigInt step law counterexample found".into()),
                        safe_big_witness(&witness),
                    );
                }
                BigProveOutcome::Unknown { why } => {
                    return Verdict::failed(Some(g.name), "unknown", Some(why), None);
                }
            }
        }
    }
    let big_step_proof = BigStepProof {
        laws: base_proof,
        instances,
        per_step: (!per_step.is_empty()).then_some(per_step),
        trees,
    };
    if !check_step_laws_big(m, laws, step_laws, &big_step_proof) {
        return Verdict::failed(
            None,
            "unknown",
            Some("BigInt step proof failed gdp_wired_kernel::check_step_laws_big".into()),
            None,
        );
    }
    Verdict::proven_checked(None)
}

/// Proves a `Progress` claim on `m` under invariants `laws`, verified by `check_laws` + `check`
/// (or `check_laws_big` + `check_big`).
pub fn prove_progress(
    m: &Machine,
    laws: &[Law],
    progress: &Progress,
    opts: &mut ProveOptions,
) -> Verdict {
    let mut probe_hyps = vec![progress.when.clone(), progress.then.clone()];
    for e in progress.request.values() {
        probe_hyps.push(C::eq(e.clone(), e.clone()));
    }
    let needs_big = machine_needs_big(m, laws, &[])
        || goal_needs_big(&Goal::new(progress.name.clone(), probe_hyps));

    let base = prove_laws(m, laws, opts);
    if !base.proven || !base.checked {
        return base;
    }
    let plain = match plain_of(m) {
        Ok(p) => p,
        Err(e) => return Verdict::failed(Some(progress.name.clone()), "refused", Some(e), None),
    };
    let instances = instances_for(
        &plain,
        laws,
        |inst| progress_obligations(m, laws, inst, progress),
        None,
        &[],
        None,
        opts.max_instances,
    );
    let goals = match progress_obligations(m, laws, &instances, progress) {
        Ok(gs) => gs,
        Err(e) => return Verdict::failed(Some(progress.name.clone()), "refused", Some(e), None),
    };

    if needs_big {
        for g in &goals {
            match grow_big(g, opts) {
                BigProveOutcome::Proved { tree } => {
                    if !check_big(g, &tree) {
                        return Verdict::failed(
                            Some(g.name.clone()),
                            "unknown",
                            Some("progress BigInt tree failed check_big".into()),
                            None,
                        );
                    }
                }
                BigProveOutcome::Sat { witness } => {
                    return Verdict::failed(
                        Some(g.name.clone()),
                        "sat",
                        Some("progress counterexample found".into()),
                        safe_big_witness(&witness),
                    );
                }
                BigProveOutcome::Unknown { why } => {
                    return Verdict::failed(Some(g.name.clone()), "unknown", Some(why), None);
                }
            }
        }
        return Verdict::proven_checked(None);
    }

    let mut trees: IndexMap<String, Tree> = IndexMap::new();
    for g in &goals {
        match grow(g, opts) {
            ProveOutcome::Proved { tree } => {
                if !check(g, &tree) {
                    return Verdict::failed(
                        Some(g.name.clone()),
                        "unknown",
                        Some("progress tree failed kernel check".into()),
                        None,
                    );
                }
                trees.insert(g.name.clone(), tree);
            }
            ProveOutcome::Sat { witness } => {
                return Verdict::failed(
                    Some(g.name.clone()),
                    "sat",
                    Some("progress counterexample found".into()),
                    Some(witness),
                );
            }
            ProveOutcome::Unknown { why } => {
                return Verdict::failed(Some(g.name.clone()), "unknown", Some(why), None);
            }
        }
    }
    // Re-verify all progress obligations explicitly through kernel::check
    if !goals
        .iter()
        .all(|g| trees.get(&g.name).is_some_and(|t| check(g, t)))
    {
        return Verdict::failed(
            Some(progress.name.clone()),
            "unknown",
            Some("progress verification failed".into()),
            None,
        );
    }
    Verdict::proven_checked(base.proof)
}

fn choose_levels(
    m: &Machine,
    laws: &[Law],
    l: &Liveness,
    opts: &mut ProveOptions,
) -> Option<Vec<usize>> {
    let n = liveness_helpful(l).ok()?.len();
    let at = |j: Option<usize>| -> Vec<usize> {
        (0..n).map(|x| if Some(x) == j { 1 } else { 0 }).collect()
    };
    let mut proves = |i: usize, j: Option<usize>| -> bool {
        let mut l2 = l.clone();
        l2.levels = Some(at(j));
        let Ok(parts) = liveness_parts(m, &l2) else {
            return false;
        };
        let v = prove_step_laws(m, laws, std::slice::from_ref(&parts.helps[i]), opts);
        v.proven && v.checked
    };
    let mut dist: Vec<Option<usize>> = (0..n)
        .map(|i| if proves(i, None) { Some(0) } else { None })
        .collect();
    if dist.iter().all(|d| *d == Some(0)) {
        return Some(vec![0; n]);
    }
    let edges: Vec<Vec<usize>> = (0..n)
        .map(|i| {
            if dist[i] == Some(0) {
                Vec::new()
            } else {
                (0..n).filter(|&j| j != i && proves(i, Some(j))).collect()
            }
        })
        .collect();
    for _ in 0..n {
        for i in 0..n {
            if dist[i].is_none() {
                if let Some(min_d) = edges[i].iter().filter_map(|&j| dist[j]).min() {
                    dist[i] = Some(min_d + 1);
                }
            }
        }
    }
    if dist.iter().any(Option::is_none) {
        return None;
    }
    let ds: Vec<usize> = dist.into_iter().map(Option::unwrap).collect();
    let top = ds.iter().copied().max().unwrap_or(0);
    Some(ds.into_iter().map(|d| top - d).collect())
}

fn find_input_witness(
    m: &Machine,
    plain: &Machine,
    laws: &[Law],
    when_c: &C,
    base_req: &IndexMap<String, E>,
    name: &str,
    opts: &mut ProveOptions,
) -> Option<Verdict> {
    let missing: Vec<String> = plain
        .inputs
        .iter()
        .filter(|inp| !base_req.contains_key(*inp))
        .cloned()
        .collect();
    if missing.is_empty() {
        let p = Progress {
            name: name.to_string(),
            when: when_c.clone(),
            then: kernel_true_c(),
            request: base_req.clone(),
        };
        let v = prove_progress(m, laws, &p, opts);
        return (v.proven && v.checked).then_some(v);
    }
    let mut cands: Vec<E> = vec![E::konst(0), E::konst(1)];
    for p in &plain.params {
        cands.push(E::var(p.clone()));
    }
    for s in plain.state.keys() {
        cands.push(E::var(s.clone()));
    }
    #[allow(clippy::too_many_arguments)]
    fn search(
        idx: usize,
        missing: &[String],
        cands: &[E],
        cur_req: &mut IndexMap<String, E>,
        m: &Machine,
        laws: &[Law],
        when_c: &C,
        name: &str,
        opts: &mut ProveOptions,
    ) -> Option<Verdict> {
        if idx == missing.len() {
            let p = Progress {
                name: name.to_string(),
                when: when_c.clone(),
                then: kernel_true_c(),
                request: cur_req.clone(),
            };
            let v = prove_progress(m, laws, &p, opts);
            return (v.proven && v.checked).then_some(v);
        }
        for c in cands {
            cur_req.insert(missing[idx].clone(), c.clone());
            if let Some(v) = search(idx + 1, missing, cands, cur_req, m, laws, when_c, name, opts) {
                return Some(v);
            }
        }
        cur_req.shift_remove(&missing[idx]);
        None
    }
    let mut req = base_req.clone();
    search(0, &missing, &cands, &mut req, m, laws, when_c, name, opts)
}

/// Proves a weak- or strong-fairness `Liveness` property via `liveness_parts` + `prove_step_laws`
/// (and verifies helpful requests are allowed via `prove_progress`).
pub fn prove_liveness(
    m: &Machine,
    laws: &[Law],
    given: &Liveness,
    opts: &mut ProveOptions,
) -> Verdict {
    let helpful_list = match liveness_helpful(given) {
        Ok(h) => h,
        Err(e) => return Verdict::failed(Some(given.name.clone()), "refused", Some(e), None),
    };
    let mut l = given.clone();
    if strongly(given) && given.levels.is_none() && helpful_list.len() > 1 {
        if let Some(lv) = choose_levels(m, laws, given, opts) {
            l.levels = Some(lv);
        }
    }
    let parts = match liveness_parts(m, &l) {
        Ok(p) => p,
        Err(e) => return Verdict::failed(Some(l.name.clone()), "refused", Some(e), None),
    };
    let mut step_laws = vec![parts.stay, parts.cover];
    step_laws.extend(parts.helps);

    let step_v = prove_step_laws(m, laws, &step_laws, opts);
    if !step_v.proven || !step_v.checked {
        return step_v;
    }

    let plain = match plain_of(m) {
        Ok(p) => p,
        Err(e) => return Verdict::failed(Some(l.name.clone()), "refused", Some(e), None),
    };
    let has_sums = m.sums.as_ref().is_some_and(|s| !s.is_empty());
    let own_assume = if has_sums { &m.assume } else { &plain.assume };
    let target_m = if has_sums { m } else { &plain };

    for (i, (when_h, req)) in helpful_list.iter().enumerate() {
        let goal_name = format!("{}: helpful request {} is allowed", l.name, i + 1);
        let when_c = C::and(vec![l.from.clone(), C::not(l.to.clone()), when_h.clone()]);
        if strongly(&l) {
            if m.history.is_some()
                || plain.input_maps.as_ref().is_some_and(|im| !im.is_empty())
            {
                return Verdict::failed(
                    Some(goal_name),
                    "refused",
                    Some("a history or carried maps: no request allowed shown under strong fairness".into()),
                    None,
                );
            }
            if own_assume.is_none() {
                continue;
            }
            if find_input_witness(target_m, &plain, laws, &when_c, req, &goal_name, opts).is_none()
            {
                return Verdict::failed(
                    Some(goal_name),
                    "unknown",
                    Some("no request with its terms the assumption allows".into()),
                    None,
                );
            }
        } else {
            if m.history.is_some()
                || plain.input_maps.as_ref().is_some_and(|im| !im.is_empty())
                || own_assume.is_none()
                || !plain.inputs.iter().all(|inp| req.contains_key(inp))
            {
                continue;
            }
            let p = Progress {
                name: goal_name,
                when: when_c,
                then: kernel_true_c(),
                request: req.clone(),
            };
            let pv = prove_progress(target_m, laws, &p, opts);
            if !pv.proven || !pv.checked {
                return pv;
            }
        }
    }

    step_v
}

/// Proves termination and invariants of a `Loop` with lexicographic `rank`, verified by
/// `gdp_wired_kernel::check` (or `check_big`) on every `loop_obligations` goal.
pub fn prove_loop(lp: &Loop, laws: &[Law], rank: &[E], opts: &mut ProveOptions) -> Verdict {
    let goals = match loop_obligations(lp, laws, rank) {
        Ok(gs) => gs,
        Err(e) => return Verdict::failed(Some(lp.name.clone()), "refused", Some(e), None),
    };
    prove_goal_list(&goals, opts)
}

/// Proves structural induction invariants `laws` on a binary-tree `Fold`, verified by
/// `gdp_wired_kernel::check` (or `check_big`) on every `fold_obligations` goal.
pub fn prove_fold(fold: &Fold, laws: &[Law], opts: &mut ProveOptions) -> Verdict {
    let goals = match fold_obligations(fold, laws) {
        Ok(gs) => gs,
        Err(e) => return Verdict::failed(Some(fold.name.clone()), "refused", Some(e), None),
    };
    prove_goal_list(&goals, opts)
}

/// Proves stateless decision function laws on `m`.
///
/// Supports both:
/// Build the flat decision-proving [`Goal`] list for a stateless machine whose `laws` reference
/// `m.inputs` or non-quantified `m.step.flags`.
///
/// Returns `None` if `m` has state/map transitions or quantified (`C::All`) flags.
pub fn decision_goals(m: &Machine, laws: &[Law], max_instances: usize) -> Option<Vec<Goal>> {
    let has_transitions = m.step.state.as_ref().is_some_and(|s| !s.is_empty())
        || m.step.maps.as_ref().is_some_and(|s| !s.is_empty());
    if has_transitions {
        return None;
    }

    let mut inlined_flags: IndexMap<String, C> = IndexMap::new();
    if let Some(fs) = &m.step.flags {
        for (f, c) in fs {
            if matches!(c, C::All { .. }) {
                return None;
            }
            let ic = subst_c(
                c,
                &Subst {
                    vars: IndexMap::new(),
                    maps: IndexMap::new(),
                    flags: inlined_flags.clone(),
                },
            );
            inlined_flags.insert(f.clone(), ic);
        }
    }
    let flag_sub = Subst {
        vars: IndexMap::new(),
        maps: IndexMap::new(),
        flags: inlined_flags,
    };
    let state_sub = Subst {
        vars: m.state.clone(),
        maps: IndexMap::new(),
        flags: flag_sub.flags.clone(),
    };

    let mut goals = Vec::with_capacity(laws.len());
    for l in laws {
        let mut hyps = Vec::new();
        if let Some(ref pre) = m.pre {
            hyps.push(subst_c(pre, &flag_sub));
        }
        if let Some(ref assume) = m.assume {
            hyps.push(subst_c(assume, &flag_sub));
        }
        let concl = subst_c(&l.holds, &state_sub);
        hyps.push(C::not(concl));
        let mut g = Goal::new(l.name.clone(), hyps);
        let extra_facts = facts_for(m, &g, max_instances);
        if !extra_facts.is_empty() {
            let mut full = extra_facts;
            full.extend(g.hyps);
            g.hyps = full;
        }
        goals.push(g);
    }
    Some(goals)
}

/// 1. `gdp_fun!`-style machines (`inputs` empty, `state` holds `out.<field>` expressions over
///    `params`, `laws` over `params` + `state`), verified via `check_laws` / `check_laws_big`.
/// 2. Stateless machines whose `laws` reference `m.inputs` or `m.step.flags` directly (with no
///    state/map transitions), verified via `gdp_wired_kernel::check` / `check_big` on every
///    decision goal.
pub fn prove_decision(m: &Machine, laws: &[Law], opts: &mut ProveOptions) -> Verdict {
    // Fast path: if `obligations` accepts `(m, laws)` directly (the exact `gdp_fun!` shape like
    // `DocumentAccess`), prove and verify with `check_laws` / `check_laws_big`!
    if obligations(m, laws, &IndexMap::new(), None).is_ok() {
        return prove_laws(m, laws, opts);
    }

    // Stateless decision with inputs/flags referenced directly in laws:
    let has_transitions = m.step.state.as_ref().is_some_and(|s| !s.is_empty())
        || m.step.maps.as_ref().is_some_and(|s| !s.is_empty());
    if has_transitions {
        return Verdict::failed(
            Some(m.name.clone()),
            "refused",
            Some("prove_decision expects a stateless decision machine".into()),
            None,
        );
    }

    // Delegate quantified flag decisions to 1-step StepLaws so the kernel closes the flags.
    if let Some(fs) = &m.step.flags {
        if fs.values().any(|c| matches!(c, C::All { .. })) {
            let sls: Vec<StepLaw> = laws
                .iter()
                .map(|l| StepLaw {
                    name: l.name.clone(),
                    when: None,
                    then: l.holds.clone(),
                    forall: l.forall.clone(),
                    keys: l.keys.clone(),
                    steps: Some(1),
                })
                .collect();
            return prove_step_laws(m, &[], &sls, opts);
        }
    }

    let Some(goals) = decision_goals(m, laws, opts.max_instances) else {
        return Verdict::failed(
            Some(m.name.clone()),
            "refused",
            Some("prove_decision expects a stateless decision machine".into()),
            None,
        );
    };
    prove_goal_list(&goals, opts)
}

fn prove_goal_list(goals: &[Goal], opts: &mut ProveOptions) -> Verdict {
    let any_big = goals.iter().any(goal_needs_big);
    if any_big {
        for g in goals {
            match grow_big(g, opts) {
                BigProveOutcome::Proved { tree } => {
                    if !check_big(g, &tree) {
                        return Verdict::failed(
                            Some(g.name.clone()),
                            "unknown",
                            Some("BigInt tree failed kernel check_big".into()),
                            None,
                        );
                    }
                }
                BigProveOutcome::Sat { witness } => {
                    return Verdict::failed(
                        Some(g.name.clone()),
                        "sat",
                        Some("counterexample found".into()),
                        safe_big_witness(&witness),
                    );
                }
                BigProveOutcome::Unknown { why } => {
                    return Verdict::failed(Some(g.name.clone()), "unknown", Some(why), None);
                }
            }
        }
        return Verdict::proven_checked(None);
    }

    let mut trees: IndexMap<String, Tree> = IndexMap::new();
    for g in goals {
        match grow(g, opts) {
            ProveOutcome::Proved { tree } => {
                if !check(g, &tree) {
                    return Verdict::failed(
                        Some(g.name.clone()),
                        "unknown",
                        Some("tree failed kernel check".into()),
                        None,
                    );
                }
                trees.insert(g.name.clone(), tree);
            }
            ProveOutcome::Sat { witness } => {
                return Verdict::failed(
                    Some(g.name.clone()),
                    "sat",
                    Some("counterexample found".into()),
                    Some(witness),
                );
            }
            ProveOutcome::Unknown { why } => {
                return Verdict::failed(Some(g.name.clone()), "unknown", Some(why), None);
            }
        }
    }
    if !goals
        .iter()
        .all(|g| trees.get(&g.name).is_some_and(|t| check(g, t)))
    {
        return Verdict::failed(
            None,
            "unknown",
            Some("goal list verification failed".into()),
            None,
        );
    }
    Verdict::proven_checked(Some(LawsProof {
        instances: IndexMap::new(),
        trees,
    }))
}
