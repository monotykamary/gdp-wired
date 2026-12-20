//! Counted goals, conditional lemma/frame/mono/linear cuts, counted machines, and ghost maps
//! (1:1 port of `kernel/kernel.ts` lines 511-800 and lines 2076-2593).

use crate::kernel::{Path, PathAtom, check, check_at, decide, try_truth};
use crate::obligations::{
    MapSubst, Reads, Subst, assumed, at_end, bound_of, check_laws, closing, given, has_all_c,
    has_flag_c, in_scope_es, inline_flags, kernel_true_c, make_goal, mentions, natural, natural_c,
    plain_name, pre_of, quantified, reads_c, reads_e, run_from, run_holds, run_step, scope,
    start_of, subst_c, subst_e, try_subst_e, unquantified_e, update_of, witnesses_of,
};
use crate::word_division::{
    has_word_division_instances, has_word_division_law, has_word_division_machine,
};
use gdp_wired_ir::{
    C, Counted, E, GhostDef, Goal, Instances, Law, Lin, Machine, MapUpdate, SAFE_MAX, Tree,
    is_safe_int,
};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;

// --- Conditional cuts (LemmaCut, FrameCut, MonoCut, LinCut) --------------------------------------

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct LemmaCut {
    pub when: Vec<Lin>,
    pub cut: Lin,
    pub tree: Tree,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub slice: Option<Vec<usize>>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct FrameCut {
    pub when: Vec<Lin>,
    pub post: String,
    pub pre: String,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct MonoCut {
    pub when: Vec<C>,
    pub post: String,
    pub pre: String,
    pub tree: Tree,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct LinCut {
    pub when: Vec<C>,
    pub pos: Vec<(i64, String)>,
    pub neg: Vec<(i64, String)>,
    pub tree: Tree,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Count {
    pub v: String,
    pub key: String,
    pub below: E,
    pub body: E,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct CountInst {
    pub wit: String,
    pub below: E,
    pub terms: Vec<(i64, String)>,
    pub unit: i64,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct CountedGoal {
    pub name: String,
    pub hyps: Vec<C>,
    pub counts: Vec<Count>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct CountDecl {
    pub map: String,
    pub j: String,
    pub key: String,
    pub below: E,
    pub body: E,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lo: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub base: Option<u64>,
}

pub type MapRead = (String, String, E);

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct CountCert {
    pub reads: Vec<MapRead>,
    pub insts: Vec<CountInst>,
    pub tree: Tree,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub picks: Option<Vec<(String, Vec<E>)>>,
    #[serde(default)]
    pub lemmas: Vec<LemmaCut>,
    #[serde(default)]
    pub frames: Vec<FrameCut>,
    #[serde(default)]
    pub monos: Vec<MonoCut>,
    #[serde(default)]
    pub lins: Vec<LinCut>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct CountedProof {
    pub instances: IndexMap<String, Instances>,
    pub certs: IndexMap<String, CountCert>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CountedObligation {
    pub goal: Goal,
    pub decls: Vec<CountDecl>,
}

fn prepend_atoms(front: Vec<PathAtom>, path: &Path) -> Path {
    let mut out = Path::new();
    let mut duplicate: usize = 0;
    for atom in front.into_iter().chain(path.values().cloned()) {
        let id = atom.lin.canon();
        let key = if out.contains_key(&id) {
            let k = format!("@{duplicate}");
            duplicate += 1;
            k
        } else {
            id
        };
        out.insert(key, atom);
    }
    out
}

pub fn lemma_path(lemmas: &[LemmaCut], path: &Path) -> Path {
    let active: Vec<PathAtom> = lemmas
        .iter()
        .filter(|l| {
            l.when.iter().all(|w| {
                let norm = if w.terms.iter().all(|(k, &v)| k == "1" || v == 0) {
                    Lin::k(w.constant())
                } else {
                    w.clone()
                };
                decide(&norm, path) == Some(true)
            })
        })
        .map(|l| PathAtom {
            lin: l.cut.clone(),
            holds: true,
        })
        .collect();
    if active.is_empty() {
        path.clone()
    } else {
        prepend_atoms(active, path)
    }
}

fn mentions_key_e(e: &E, name: &str) -> bool {
    match e {
        E::Var { name: n } => n == name,
        E::Const { .. } => false,
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => mentions_key_e(a, name) || mentions_key_e(b, name),
        E::Mul { a, .. } | E::Proj { a, .. } | E::Get { key: a, .. } => mentions_key_e(a, name),
        E::If { c, then, els } => {
            mentions_key_c(c, name) || mentions_key_e(then, name) || mentions_key_e(els, name)
        }
    }
}

fn mentions_key_c(c: &C, name: &str) -> bool {
    match c {
        C::Flag { .. } => false,
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            mentions_key_e(a, name) || mentions_key_e(b, name)
        }
        C::And { xs } | C::Or { xs } => xs.iter().any(|x| mentions_key_c(x, name)),
        C::Not { x } => mentions_key_c(x, name),
        C::All { c, .. } => mentions_key_c(c, name),
    }
}

fn mono_e(e: &E) -> bool {
    match e {
        E::Var { .. } | E::Const { .. } => true,
        E::Add { a, b } | E::Min { a, b } | E::Max { a, b } | E::Prod { a, b } => {
            mono_e(a) && mono_e(b)
        }
        E::Mul { a, .. } => mono_e(a),
        _ => false,
    }
}

fn zero_k(e: &E, key: &str) -> E {
    match e {
        E::Var { name } if name == key => E::konst(0),
        E::Var { .. } | E::Const { .. } => e.clone(),
        E::Add { a, b } => E::add(zero_k(a, key), zero_k(b, key)),
        E::Sub { a, b } => E::sub(zero_k(a, key), zero_k(b, key)),
        E::Min { a, b } => E::min(zero_k(a, key), zero_k(b, key)),
        E::Max { a, b } => E::max(zero_k(a, key), zero_k(b, key)),
        E::Prod { a, b } => E::prod(zero_k(a, key), zero_k(b, key)),
        E::Tup { a, b } => E::tup(zero_k(a, key), zero_k(b, key)),
        E::Mul { k, a } => E::mul(*k, zero_k(a, key)),
        E::Proj { k, a } => E::Proj {
            k: *k,
            a: Box::new(zero_k(a, key)),
        },
        E::Get { map, key: k } => E::get(map.clone(), zero_k(k, key)),
        E::If { c, then, els } => E::ite((**c).clone(), zero_k(then, key), zero_k(els, key)),
    }
}

fn atom_k(is_lt: bool, a: &E, b: &E, path: &Path, key: &str) -> Option<bool> {
    if mentions_key_e(a, key) && !mentions_key_e(b, key) && mono_e(a) {
        let c = if is_lt {
            C::lt(zero_k(a, key), b.clone())
        } else {
            C::le(zero_k(a, key), b.clone())
        };
        return if try_truth(&c, path).ok().flatten() == Some(false) {
            Some(false)
        } else {
            None
        };
    }
    if !mentions_key_e(a, key) && mentions_key_e(b, key) && mono_e(b) {
        let c = if is_lt {
            C::lt(a.clone(), zero_k(b, key))
        } else {
            C::le(a.clone(), zero_k(b, key))
        };
        return if try_truth(&c, path).ok().flatten() == Some(true) {
            Some(true)
        } else {
            None
        };
    }
    None
}

pub fn truth_k(c: &C, path: &Path, key: &str) -> Option<bool> {
    match c {
        C::And { xs } => {
            let mut open = false;
            for x in xs {
                match truth_k(x, path, key) {
                    Some(false) => return Some(false),
                    None => open = true,
                    Some(true) => {}
                }
            }
            if open { None } else { Some(true) }
        }
        C::Or { xs } => {
            let mut open = false;
            for x in xs {
                match truth_k(x, path, key) {
                    Some(true) => return Some(true),
                    None => open = true,
                    Some(false) => {}
                }
            }
            if open { None } else { Some(false) }
        }
        C::Not { x } => truth_k(x, path, key).map(|t| !t),
        C::Flag { .. } | C::All { .. } => None,
        C::Lt { a, b } => {
            if mentions_key_c(c, key) {
                atom_k(true, a, b, path, key)
            } else {
                try_truth(c, path).ok().flatten()
            }
        }
        C::Le { a, b } => {
            if mentions_key_c(c, key) {
                atom_k(false, a, b, path, key)
            } else {
                try_truth(c, path).ok().flatten()
            }
        }
        C::Eq { a, b } => {
            if !mentions_key_c(c, key) {
                try_truth(c, path).ok().flatten()
            } else if atom_k(false, a, b, path, key) == Some(false)
                || atom_k(false, b, a, path, key) == Some(false)
            {
                Some(false)
            } else {
                None
            }
        }
    }
}

fn is_true_c(c: &C) -> bool {
    matches!(c, C::And { xs } if xs.is_empty())
}

fn is_false_c(c: &C) -> bool {
    matches!(c, C::Or { xs } if xs.is_empty())
}

fn not_c(y: C) -> C {
    if is_true_c(&y) {
        C::false_c()
    } else if is_false_c(&y) {
        C::true_c()
    } else if let C::Not { x } = y {
        *x
    } else {
        C::not(y)
    }
}

fn zero_one_if(e: &E) -> Option<C> {
    if let E::If { c, then, els } = e {
        if matches!(then.as_ref(), E::Const { value: 1 })
            && matches!(els.as_ref(), E::Const { value: 0 })
        {
            return Some((**c).clone());
        }
    }
    None
}

pub fn simp_c(c: &C, path: &Path, key: &str) -> C {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            let sa = simp_e(a, path, key);
            let sb = simp_e(b, path, key);
            if matches!(c, C::Eq { .. }) {
                if let (Some(ca), E::Const { value: v @ (0 | 1) }) = (zero_one_if(&sa), &sb) {
                    return if *v == 1 { ca } else { not_c(ca) };
                }
                if let (Some(cb), E::Const { value: v @ (0 | 1) }) = (zero_one_if(&sb), &sa) {
                    return if *v == 1 { cb } else { not_c(cb) };
                }
            }
            let out = match c {
                C::Lt { .. } => C::lt(sa, sb),
                C::Le { .. } => C::le(sa, sb),
                C::Eq { .. } => C::eq(sa, sb),
                _ => unreachable!(),
            };
            match truth_k(&out, path, key) {
                Some(true) => C::true_c(),
                Some(false) => C::false_c(),
                None => out,
            }
        }
        C::And { xs } => {
            let mut out = Vec::new();
            for x in xs {
                let y = simp_c(x, path, key);
                if is_false_c(&y) {
                    return C::false_c();
                }
                if !is_true_c(&y) {
                    match y {
                        C::And { xs: inner } => out.extend(inner),
                        other => out.push(other),
                    }
                }
            }
            if out.len() == 1 {
                out.into_iter().next().unwrap()
            } else {
                C::and(out)
            }
        }
        C::Or { xs } => {
            let mut out = Vec::new();
            for x in xs {
                let y = simp_c(x, path, key);
                if is_true_c(&y) {
                    return C::true_c();
                }
                if !is_false_c(&y) {
                    match y {
                        C::Or { xs: inner } => out.extend(inner),
                        other => out.push(other),
                    }
                }
            }
            if out.len() == 1 {
                out.into_iter().next().unwrap()
            } else {
                C::or(out)
            }
        }
        C::Not { x } => not_c(simp_c(x, path, key)),
        C::Flag { .. } | C::All { .. } => c.clone(),
    }
}

pub fn simp_e(e: &E, path: &Path, key: &str) -> E {
    match e {
        E::Var { .. } | E::Const { .. } => e.clone(),
        E::Add { a, b } => E::add(simp_e(a, path, key), simp_e(b, path, key)),
        E::Sub { a, b } => E::sub(simp_e(a, path, key), simp_e(b, path, key)),
        E::Min { a, b } => E::min(simp_e(a, path, key), simp_e(b, path, key)),
        E::Max { a, b } => E::max(simp_e(a, path, key), simp_e(b, path, key)),
        E::Prod { a, b } => E::prod(simp_e(a, path, key), simp_e(b, path, key)),
        E::Tup { a, b } => E::tup(simp_e(a, path, key), simp_e(b, path, key)),
        E::Mul { k, a } => E::mul(*k, simp_e(a, path, key)),
        E::Proj { k, a } => E::Proj {
            k: *k,
            a: Box::new(simp_e(a, path, key)),
        },
        E::Get { map, key: k } => E::get(map.clone(), simp_e(k, path, key)),
        E::If { c, then, els } => {
            let t = simp_e(then, path, key);
            let f = simp_e(els, path, key);
            let sc = simp_c(c, path, key);
            if is_true_c(&sc) {
                t
            } else if is_false_c(&sc) {
                f
            } else {
                E::ite(sc, t, f)
            }
        }
    }
}

pub fn when_path(f: &FrameCut) -> Path {
    let mut out = Path::new();
    for w in &f.when {
        out.insert(
            w.canon(),
            PathAtom {
                lin: w.clone(),
                holds: true,
            },
        );
    }
    out
}

pub fn frame_ok(counts: &[Count], f: &FrameCut) -> bool {
    let Some(post) = counts.iter().find(|c| c.v == f.post) else {
        return false;
    };
    let Some(pre) = counts.iter().find(|c| c.v == f.pre) else {
        return false;
    };
    if post.key != pre.key {
        return false;
    }
    let path = when_path(f);
    simp_e(&post.below, &path, &post.key) == simp_e(&pre.below, &path, &post.key)
        && simp_e(&post.body, &path, &post.key) == simp_e(&pre.body, &path, &post.key)
}

pub fn frame_rows(f: &FrameCut) -> Vec<Lin> {
    let mut r1 = IndexMap::new();
    r1.insert(f.post.clone(), 1);
    r1.insert(f.pre.clone(), -1);
    let mut r2 = IndexMap::new();
    r2.insert(f.pre.clone(), 1);
    r2.insert(f.post.clone(), -1);
    vec![Lin { terms: r1 }, Lin { terms: r2 }]
}

pub fn frame_active(f: &FrameCut, path: &Path) -> bool {
    f.when.iter().all(|w| decide(w, path) == Some(true))
}

pub fn mono_ok(counts: &[Count], m: &MonoCut) -> bool {
    let Some(post) = counts.iter().find(|c| c.v == m.post) else {
        return false;
    };
    let Some(pre) = counts.iter().find(|c| c.v == m.pre) else {
        return false;
    };
    if post.key != pre.key
        || post.below != pre.below
        || mentions_key_e(&post.below, &post.key)
        || m.when.iter().any(|c| mentions_key_c(c, &post.key))
    {
        return false;
    }
    let mut hyps = m.when.clone();
    hyps.push(C::lt(E::var(post.key.clone()), post.below.clone()));
    hyps.push(C::lt(pre.body.clone(), post.body.clone()));
    check(&Goal::new("per-key cut", hyps), &m.tree)
}

pub fn mono_rows(m: &MonoCut) -> Vec<Lin> {
    let mut r = IndexMap::new();
    r.insert(m.post.clone(), 1);
    r.insert(m.pre.clone(), -1);
    vec![Lin { terms: r }]
}

pub fn mono_active(m: &MonoCut, path: &Path) -> bool {
    m.when.iter().all(|c| try_truth(c, path).ok().flatten() == Some(true))
}

fn lin_counts<'a>(counts: &'a [Count], side: &[(i64, String)]) -> Option<Vec<(u64, &'a Count)>> {
    let mut out = Vec::with_capacity(side.len());
    let mut total: i64 = 0;
    for (m, v) in side {
        let c = counts.iter().find(|k| &k.v == v)?;
        if !is_safe_int(*m) || *m < 0 || *m > SAFE_MAX - total {
            return None;
        }
        total += *m;
        out.push((*m as u64, c));
    }
    Some(out)
}

fn lin_term(xs: &[(u64, &Count)]) -> E {
    xs.iter().rev().fold(E::konst(0), |rest, (m, c)| {
        E::add(E::mul(*m, c.body.clone()), rest)
    })
}

fn lin_side(side: &[(i64, String)], sign: i64) -> Lin {
    let mut terms = IndexMap::new();
    for (m, v) in side {
        let cur = terms.get(v).copied().unwrap_or(0);
        terms.insert(v.clone(), cur + sign * (*m));
    }
    Lin { terms }
}

pub fn lin_ok(counts: &[Count], l: &LinCut) -> bool {
    let Some(ps) = lin_counts(counts, &l.pos) else {
        return false;
    };
    let Some(ns) = lin_counts(counts, &l.neg) else {
        return false;
    };
    if ps.is_empty() && ns.is_empty() {
        return false;
    }
    let c0 = ps.first().or_else(|| ns.first()).unwrap().1;
    let same_shape = |xs: &[(u64, &Count)]| {
        xs.iter()
            .all(|(_, c)| c.key == c0.key && c.below == c0.below)
    };
    if !same_shape(&ps)
        || !same_shape(&ns)
        || mentions_key_e(&c0.below, &c0.key)
        || l.when.iter().any(|c| mentions_key_c(c, &c0.key))
    {
        return false;
    }
    let mut hyps = l.when.clone();
    hyps.push(C::lt(E::var(c0.key.clone()), c0.below.clone()));
    hyps.push(C::lt(lin_term(&ns), lin_term(&ps)));
    check(&Goal::new("linear cut", hyps), &l.tree)
}

pub fn lin_rows(l: &LinCut) -> Vec<Lin> {
    vec![lin_side(&l.pos, 1).add(&lin_side(&l.neg, -1))]
}

pub fn lin_active(l: &LinCut, path: &Path) -> bool {
    l.when.iter().all(|c| try_truth(c, path).ok().flatten() == Some(true))
}

pub fn frame_path(
    frames: &[FrameCut],
    lemmas: &[LemmaCut],
    path: &Path,
    monos: &[MonoCut],
    lins: &[LinCut],
) -> Path {
    let mut front: Vec<PathAtom> = Vec::new();
    for l in lins.iter().filter(|l| lin_active(l, path)) {
        for lin in lin_rows(l) {
            front.push(PathAtom { lin, holds: true });
        }
    }
    for m in monos.iter().filter(|m| mono_active(m, path)) {
        for lin in mono_rows(m) {
            front.push(PathAtom { lin, holds: true });
        }
    }
    for f in frames.iter().filter(|f| frame_active(f, path)) {
        for lin in frame_rows(f) {
            front.push(PathAtom { lin, holds: true });
        }
    }
    prepend_atoms(front, &lemma_path(lemmas, path))
}

pub fn check_goal_lemmas(
    goal: &Goal,
    tree: &Tree,
    lemmas: &[LemmaCut],
    frames: &[FrameCut],
    counts: &[Count],
    monos: &[MonoCut],
    lins: &[LinCut],
) -> bool {
    if lemmas.is_empty() && frames.is_empty() && monos.is_empty() && lins.is_empty() {
        return check(goal, tree);
    }
    if !frames.iter().all(|f| {
        f.when.iter().all(|w| w.is_exact()) && frame_ok(counts, f)
    }) {
        return false;
    }
    if !monos.iter().all(|m| mono_ok(counts, m)) {
        return false;
    }
    if !lins.iter().all(|l| {
        l.pos.iter().chain(l.neg.iter()).all(|(m, _)| is_safe_int(*m) && *m >= 0)
            && lin_ok(counts, l)
    }) {
        return false;
    }
    for l in lemmas {
        if !l.when.iter().all(|w| w.is_exact()) || !l.cut.is_exact() {
            return false;
        }
        if let Some(slice) = &l.slice {
            if !slice.iter().all(|&i| i < goal.hyps.len()) {
                return false;
            }
        }
        let hyps: Vec<C> = match &l.slice {
            None => goal.hyps.clone(),
            Some(slice) => slice.iter().map(|&i| goal.hyps[i].clone()).collect(),
        };
        let mut front = vec![PathAtom {
            lin: l.cut.clone(),
            holds: false,
        }];
        for w in &l.when {
            front.push(PathAtom {
                lin: w.clone(),
                holds: true,
            });
        }
        let path = prepend_atoms(front, &Path::new());
        let sub_goal = Goal {
            name: goal.name.clone(),
            hyps,
            word_division: goal.word_division,
        };
        if !check_at(&sub_goal, &l.tree, &path) {
            return false;
        }
    }

    fn visit(
        goal: &Goal,
        t: &Tree,
        path: &Path,
        lemmas: &[LemmaCut],
        frames: &[FrameCut],
        monos: &[MonoCut],
        lins: &[LinCut],
    ) -> bool {
        match t {
            Tree::Leaf { .. } => {
                check_at(goal, t, &frame_path(frames, lemmas, path, monos, lins))
            }
            Tree::Split { split, yes, no } => {
                let id = split.canon();
                if path.contains_key(&id) || split.terms.keys().all(|k| k == "1") {
                    return false;
                }
                let mut yes_path = path.clone();
                yes_path.insert(
                    id.clone(),
                    PathAtom {
                        lin: split.clone(),
                        holds: true,
                    },
                );
                let mut no_path = path.clone();
                no_path.insert(
                    id,
                    PathAtom {
                        lin: split.clone(),
                        holds: false,
                    },
                );
                visit(goal, yes, &yes_path, lemmas, frames, monos, lins)
                    && visit(goal, no, &no_path, lemmas, frames, monos, lins)
            }
        }
    }

    visit(goal, tree, &Path::new(), lemmas, frames, monos, lins)
}

// --- Counted goals (Count.lean) ------------------------------------------------------------------

fn resolve_counts<'a>(
    cs: &'a [Count],
    below: &E,
    ts: &[(i64, String)],
) -> Option<Vec<(i64, &'a Count)>> {
    let mut out = Vec::with_capacity(ts.len());
    for (z, v) in ts {
        let c = cs.iter().find(|k| &k.v == v)?;
        if &c.below != below {
            return None;
        }
        out.push((*z, c));
    }
    Some(out)
}

fn sum_e(es: Vec<E>) -> E {
    es.into_iter()
        .rev()
        .fold(E::konst(0), |acc, e| E::add(e, acc))
}

fn pos_p(z: i64) -> u64 {
    if z > 0 { z as u64 } else { 0 }
}

fn neg_p(z: i64) -> u64 {
    if z < 0 { (-z) as u64 } else { 0 }
}

fn count_side(
    part: fn(i64) -> u64,
    rd: &dyn Fn(&Count) -> E,
    one: &E,
    u: i64,
    rs: &[(i64, &Count)],
) -> E {
    let terms = rs
        .iter()
        .map(|(z, c)| E::mul(part(*z), rd(c)))
        .collect();
    E::add(sum_e(terms), E::mul(part(u), one.clone()))
}

pub fn count_hyp(cs: &[Count], inst: &CountInst) -> Option<C> {
    let rs = resolve_counts(cs, &inst.below, &inst.terms)?;
    let one = E::konst(1);
    let at_count = |c: &Count| E::var(c.v.clone());
    let wit_name = inst.wit.clone();
    let at_wit = |c: &Count| {
        let mut vars = IndexMap::new();
        vars.insert(c.key.clone(), E::var(wit_name.clone()));
        subst_e(&c.body, &Subst::vars_only(vars))
    };
    Some(C::or(vec![
        C::le(
            count_side(pos_p, &at_count, &inst.below, inst.unit, &rs),
            count_side(neg_p, &at_count, &inst.below, inst.unit, &rs),
        ),
        C::and(vec![
            C::lt(E::var(inst.wit.clone()), inst.below.clone()),
            C::lt(
                count_side(neg_p, &at_wit, &one, inst.unit, &rs),
                count_side(pos_p, &at_wit, &one, inst.unit, &rs),
            ),
        ]),
    ]))
}

pub fn count_hyps(cs: &[Count], is: &[CountInst]) -> Option<Vec<C>> {
    let mut out = Vec::with_capacity(is.len());
    for i in is {
        out.push(count_hyp(cs, i)?);
    }
    Some(out)
}

fn reads_var_e(e: &E, w: &str) -> bool {
    let mut r = Reads::default();
    if reads_e(e, &mut r).is_err() {
        return true;
    }
    r.vars.contains(w)
}

fn reads_var_c(c: &C, w: &str) -> bool {
    let mut r = Reads::default();
    if reads_c(c, &mut r).is_err() {
        return true;
    }
    r.vars.contains(w)
}

pub fn wit_fresh(hyps: &[C], cs: &[Count], is: &[CountInst], w: &str) -> bool {
    hyps.iter().all(|h| !reads_var_c(h, w))
        && cs
            .iter()
            .all(|c| c.v != w && !reads_var_e(&c.below, w) && !reads_var_e(&c.body, w))
        && is.iter().all(|j| !reads_var_e(&j.below, w))
}

pub fn counted_ok(hyps: &[C], cs: &[Count], is: &[CountInst]) -> bool {
    let mut ws = HashSet::new();
    is.iter().all(|i| ws.insert(i.wit.as_str()))
        && is.iter().all(|i| wit_fresh(hyps, cs, is, &i.wit))
}

fn typed_insts(is: &[CountInst]) -> bool {
    is.iter()
        .all(|i| is_safe_int(i.unit) && i.terms.iter().all(|(z, _)| is_safe_int(*z)))
}

pub fn counted_goal(g: &CountedGoal, insts: &[CountInst]) -> Option<Goal> {
    let hs = count_hyps(&g.counts, insts)?;
    let mut hyps = g.hyps.clone();
    hyps.extend(hs);
    Some(Goal::new(g.name.clone(), hyps))
}

pub fn check_counted(
    g: &CountedGoal,
    insts: &[CountInst],
    tree: &Tree,
    lemmas: &[LemmaCut],
    frames: &[FrameCut],
    monos: &[MonoCut],
    lins: &[LinCut],
) -> bool {
    if !(counted_ok(&g.hyps, &g.counts, insts) && typed_insts(insts)) {
        return false;
    }
    let Some(goal) = counted_goal(g, insts) else {
        return false;
    };
    check_goal_lemmas(&goal, tree, lemmas, frames, &g.counts, monos, lins)
}

// --- Counts in a machine (CountMachine.lean) -----------------------------------------------------

pub fn post_name(map: &str) -> String {
    format!("{map}#")
}

fn decls_of(m: &Machine) -> Vec<CountDecl> {
    m.counts
        .as_ref()
        .map(|cs| {
            cs.iter()
                .map(|(map, c)| CountDecl {
                    map: map.clone(),
                    j: c.j.clone(),
                    key: c.key.clone(),
                    below: c.below.clone(),
                    body: c.body.clone(),
                    lo: if c.base.is_some_and(|b| b > 0) {
                        c.lo.clone()
                    } else {
                        None
                    },
                    base: if c.base.is_some_and(|b| b > 0) {
                        c.base
                    } else {
                        None
                    },
                })
                .collect()
        })
        .unwrap_or_default()
}

fn lo_of(d: &CountDecl) -> &str {
    d.lo.as_deref().unwrap_or(&d.j)
}

fn base_of(d: &CountDecl) -> u64 {
    d.base.unwrap_or(0)
}

fn state_only(m: &Machine, d: &Counted) -> bool {
    let mut carried: Vec<&str> = m
        .input_maps
        .as_deref()
        .unwrap_or(&[])
        .iter()
        .map(|s| s.as_str())
        .collect();
    if let Some(cs) = &m.counts {
        carried.extend(cs.keys().map(|s| s.as_str()));
    }
    [&d.below, &d.body].iter().all(|t| {
        let mut r = Reads::default();
        if reads_e(t, &mut r).is_err() {
            return false;
        }
        m.inputs.iter().all(|i| !r.vars.contains(i))
            && carried.iter().all(|mp| !r.maps.contains(*mp))
    })
}

pub fn state_counts(m: &Machine) -> Vec<String> {
    m.counts
        .as_ref()
        .map(|cs| {
            cs.iter()
                .filter(|(_, d)| state_only(m, d))
                .map(|(c, _)| c.clone())
                .collect()
        })
        .unwrap_or_default()
}

pub fn counts_scope(m: &Machine, laws: &[Law]) -> Result<(), String> {
    let Some(counts) = &m.counts else {
        return Ok(());
    };
    if counts.is_empty() {
        return Ok(());
    }
    let state: Vec<String> = m.state.keys().cloned().collect();
    let maps: Vec<String> = m
        .maps
        .as_ref()
        .map(|ms| ms.keys().cloned().collect())
        .unwrap_or_default();
    let carried: Vec<String> = m.input_maps.clone().unwrap_or_default();
    let fns: Vec<String> = m
        .fns
        .as_ref()
        .map(|fs| fs.keys().cloned().collect())
        .unwrap_or_default();
    let mut names = m.params.clone();
    names.extend(m.inputs.iter().cloned());
    names.extend(state.iter().cloned());

    let mut declared = names.clone();
    declared.extend(maps.iter().cloned());
    declared.extend(carried.iter().cloned());
    declared.extend(fns.iter().cloned());
    declared.extend(counts.keys().cloned());
    if let Some(fs) = &m.step.flags {
        declared.extend(fs.keys().cloned());
    }

    let mut bound = Vec::new();
    for (f, q) in quantified(m) {
        bound.push(format!("?{f}"));
        bound.extend(witnesses_of(f, q));
        bound.extend(bound_of(q));
    }
    if let Some(ms) = &m.step.maps {
        for w in ms.values() {
            if let MapUpdate::Each { each, .. } = w {
                bound.push(each.clone());
            }
        }
    }

    let mut law_names = Vec::new();
    for l in laws.iter().chain(m.facts.as_deref().unwrap_or(&[]).iter()) {
        if let Some(k) = &l.forall {
            law_names.push(k.clone());
            law_names.push(format!("{k}#"));
        }
        if let Some(ks) = &l.keys {
            for k in ks {
                law_names.push(k.clone());
                law_names.push(format!("{k}#"));
            }
        }
    }

    let mut scope_maps = maps.clone();
    scope_maps.extend(carried.iter().cloned());
    scope_maps.extend(fns.iter().cloned());

    for (c, d) in counts {
        let what = format!("{}'s count {c}", m.name);
        let pn = post_name(c);
        if declared.iter().any(|n| n == &pn) {
            return Err(format!(
                "{what}: its post name {pn} is already a name of {}",
                m.name
            ));
        }
        if d.lo.is_some() != d.base.is_some()
            || d.base
                .is_some_and(|b| b == 0 || b > SAFE_MAX as u64)
        {
            return Err(format!(
                "{what}: lo and base go together, base a positive integer"
            ));
        }
        let ps: Vec<&str> = match &d.lo {
            None => vec![d.j.as_str()],
            Some(lo) => vec![d.j.as_str(), lo.as_str()],
        };
        let mut all_p = ps.clone();
        all_p.push(d.key.as_str());
        for &x in &all_p {
            plain_name(&what, x)?;
        }
        let uniq: HashSet<&str> = all_p.iter().copied().collect();
        if uniq.len() != all_p.len() {
            return Err(format!("{what}: j, lo and key are one name"));
        }
        for &x in &all_p {
            if declared
                .iter()
                .chain(bound.iter())
                .chain(law_names.iter())
                .any(|n| n == x)
            {
                return Err(format!(
                    "{what}: {x} is already a name of {} or a law",
                    m.name
                ));
            }
        }
        unquantified_e(&what, &d.below)?;
        unquantified_e(&what, &d.body)?;
        let mut bound_vars = names.clone();
        bound_vars.extend(ps.iter().map(|s| s.to_string()));
        in_scope_es(&format!("{what}'s bound"), [&d.below], &bound_vars, &scope_maps, &[])?;
        let mut body_vars = bound_vars;
        body_vars.push(d.key.clone());
        in_scope_es(&format!("{what}'s body"), [&d.body], &body_vars, &scope_maps, &[])?;
        if !natural(&d.below) || !natural(&d.body) {
            return Err(format!(
                "{what}: a negative constant or factor is outside the kernel"
            ));
        }
    }
    Ok(())
}

fn count_key_parts(d: &CountDecl, e: &E) -> Option<(E, E)> {
    let base = base_of(d);
    if base == 0 {
        Some((E::konst(0), e.clone()))
    } else if let E::Add { a, b } = e {
        if let E::Mul { k, a: inner } = a.as_ref() {
            if *k == base {
                return Some(((**inner).clone(), (**b).clone()));
            }
        }
        None
    } else {
        None
    }
}

fn to_count(ds: &[CountDecl], r: &MapRead) -> Option<Count> {
    let d = ds.iter().find(|x| x.map == r.1)?;
    let (p0, p1) = count_key_parts(d, &r.2)?;
    let mut vars = IndexMap::new();
    vars.insert(d.j.clone(), p0);
    vars.insert(lo_of(d).to_string(), p1);
    let at = Subst::vars_only(vars);
    Some(Count {
        v: r.0.clone(),
        key: d.key.clone(),
        below: subst_e(&d.below, &at),
        body: subst_e(&d.body, &at),
    })
}

fn to_counts(ds: &[CountDecl], rs: &[MapRead]) -> Option<Vec<Count>> {
    let mut out = Vec::with_capacity(rs.len());
    for r in rs {
        out.push(to_count(ds, r)?);
    }
    Some(out)
}

fn read_hyp(ds: &[CountDecl], r: &MapRead) -> C {
    let eq = C::eq(E::var(r.0.clone()), E::get(r.1.clone(), r.2.clone()));
    if let Some(d) = ds.iter().find(|x| x.map == r.1) {
        let base = base_of(d);
        if base > 0 {
            if let Some((_, p1)) = count_key_parts(d, &r.2) {
                return C::or(vec![C::le(E::konst(base), p1), eq]);
            }
        }
    }
    eq
}

fn all_ne(k: &E, ks: &[E]) -> C {
    if ks.is_empty() {
        kernel_true_c()
    } else {
        C::and(vec![
            C::not(C::eq(k.clone(), ks[0].clone())),
            all_ne(k, &ks[1..]),
        ])
    }
}

fn distinct_below(b: &E, ks: &[E]) -> C {
    if ks.is_empty() {
        kernel_true_c()
    } else {
        C::and(vec![
            C::lt(ks[0].clone(), b.clone()),
            C::and(vec![all_ne(&ks[0], &ks[1..]), distinct_below(b, &ks[1..])]),
        ])
    }
}

fn pick_hyp(c: &Count, ks: &[E]) -> C {
    let terms = ks
        .iter()
        .map(|k| {
            let mut vars = IndexMap::new();
            vars.insert(c.key.clone(), k.clone());
            subst_e(&c.body, &Subst::vars_only(vars))
        })
        .collect();
    C::or(vec![
        C::not(distinct_below(&c.below, ks)),
        C::le(sum_e(terms), E::var(c.v.clone())),
    ])
}

fn pick_hyps(ds: &[CountDecl], rs: &[MapRead], ps: &[(String, Vec<E>)]) -> Vec<C> {
    let mut out = Vec::new();
    for (v, ks) in ps {
        if let Some(r) = rs.iter().find(|x| &x.0 == v) {
            if let Some(c) = to_count(ds, r) {
                out.push(pick_hyp(&c, ks));
            }
        }
    }
    out
}

fn safe_term(e: &E) -> bool {
    match e {
        E::Var { .. } => true,
        E::Const { value } => *value <= SAFE_MAX as u64,
        E::Mul { k, a } => *k <= SAFE_MAX as u64 && safe_term(a),
        E::Get { key, .. } => safe_term(key),
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b } => safe_term(a) && safe_term(b),
        E::If { c, then, els } => safe_cond(c) && safe_term(then) && safe_term(els),
        E::Tup { .. } | E::Proj { .. } => false,
    }
}

fn safe_cond(c: &C) -> bool {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => safe_term(a) && safe_term(b),
        C::Not { x } => safe_cond(x),
        C::And { xs } | C::Or { xs } => xs.iter().all(safe_cond),
        C::Flag { .. } | C::All { .. } => false,
    }
}

fn read_fresh(hyps: &[C], ds: &[CountDecl], rs: &[MapRead], v: &str) -> bool {
    hyps.iter().all(|h| !reads_var_c(h, v))
        && ds.iter().all(|d| {
            !reads_var_e(&d.below, v)
                && !reads_var_e(&d.body, v)
                && d.j != v
                && lo_of(d) != v
                && d.key != v
        })
        && rs.iter().all(|r| !reads_var_e(&r.2, v))
}

fn reads_ok(hyps: &[C], ds: &[CountDecl], rs: &[MapRead]) -> bool {
    let mut names = HashSet::new();
    rs.iter().all(|r| names.insert(r.0.as_str()))
        && rs.iter().all(|r| {
            read_fresh(hyps, ds, rs, &r.0) && ds.iter().all(|d| !reads_var_e(&r.2, &d.key))
        })
}

fn wit_fresh_w(cs: &[Count], is: &[CountInst], w: &str) -> bool {
    cs.iter()
        .all(|c| c.v != w && !reads_var_e(&c.below, w) && !reads_var_e(&c.body, w))
        && is.iter().all(|j| !reads_var_e(&j.below, w))
}

fn counted_ok_w(cs: &[Count], is: &[CountInst]) -> bool {
    let mut ws = HashSet::new();
    is.iter().all(|i| ws.insert(i.wit.as_str()))
        && is.iter().all(|i| wit_fresh_w(cs, is, &i.wit))
}

fn check_counted_w(hyps: &[C], cs: &[Count], cert: &CountCert) -> bool {
    if !(counted_ok_w(cs, &cert.insts) && typed_insts(&cert.insts)) {
        return false;
    }
    let Some(hs) = count_hyps(cs, &cert.insts) else {
        return false;
    };
    let mut all_hyps = hyps.to_vec();
    all_hyps.extend(hs);
    check_goal_lemmas(
        &Goal::new("counted", all_hyps),
        &cert.tree,
        &cert.lemmas,
        &cert.frames,
        cs,
        &cert.monos,
        &cert.lins,
    )
}

pub fn check_mc(hyps: &[C], ds: &[CountDecl], k: &CountCert) -> bool {
    if !ds.iter().all(|d| d.j != d.key && lo_of(d) != d.key) {
        return false;
    }
    if let Some(picks) = &k.picks {
        if !picks.iter().all(|(_, ks)| ks.iter().all(safe_term)) {
            return false;
        }
    }
    if !k.reads.iter().all(|r| safe_term(&r.2))
        || !k.insts.iter().all(|i| safe_term(&i.below))
        || !reads_ok(hyps, ds, &k.reads)
    {
        return false;
    }
    if !k
        .reads
        .iter()
        .all(|r| k.insts.iter().all(|i| i.wit != r.0 && !reads_var_e(&r.2, &i.wit)))
    {
        return false;
    }
    let Some(cs) = to_counts(ds, &k.reads) else {
        return false;
    };
    let mut all_hyps = hyps.to_vec();
    all_hyps.extend(k.reads.iter().map(|r| read_hyp(ds, r)));
    if let Some(picks) = &k.picks {
        all_hyps.extend(pick_hyps(ds, &k.reads, picks));
    }
    check_counted_w(&all_hyps, &cs, k)
}

pub fn mc_goal(hyps: &[C], ds: &[CountDecl], k: &CountCert) -> Option<Goal> {
    let cs = to_counts(ds, &k.reads)?;
    let mut all_hyps = hyps.to_vec();
    all_hyps.extend(k.reads.iter().map(|r| read_hyp(ds, r)));
    if let Some(picks) = &k.picks {
        all_hyps.extend(pick_hyps(ds, &k.reads, picks));
    }
    counted_goal(
        &CountedGoal {
            name: "counted".into(),
            hyps: all_hyps,
            counts: cs,
        },
        &k.insts,
    )
}

pub fn counted_obligations(
    m: &Machine,
    laws: &[Law],
    instances: &IndexMap<String, Instances>,
    only: Option<usize>,
) -> Result<Vec<CountedObligation>, String> {
    if m.history.is_some() || m.sums.as_ref().is_some_and(|s| !s.is_empty()) {
        return Err(format!(
            "{}: counts go with no history and no sums",
            m.name
        ));
    }
    scope(m, laws)?;
    let ok = m.state.values().all(natural)
        && m.step
            .state
            .as_ref()
            .is_none_or(|st| st.values().all(natural))
        && m.step.maps.as_ref().is_none_or(|ms| {
            ms.values().all(|w| match w {
                MapUpdate::Each { value, .. } => natural(value),
                MapUpdate::Point { key, value } => natural(key) && natural(value),
            })
        })
        && m.step
            .flags
            .as_ref()
            .is_none_or(|fs| fs.values().all(natural_c))
        && laws.iter().all(|l| natural_c(&l.holds));
    if !ok
        || !m
            .facts
            .as_deref()
            .unwrap_or(&[])
            .iter()
            .all(|l| natural_c(&l.holds))
        || laws.iter().any(|l| mentions(&l.holds, &m.inputs))
    {
        return Err(
            "a negative constant or factor, or a law about a request, is outside the kernel".into(),
        );
    }

    let mut ren_maps = IndexMap::new();
    if let Some(cs) = &m.counts {
        for c in cs.keys() {
            ren_maps.insert(c.clone(), MapSubst::rename(post_name(c)));
        }
    }
    let ren = Subst {
        vars: IndexMap::new(),
        maps: ren_maps,
        flags: IndexMap::new(),
    };
    let proven = |law: &Law| -> C {
        let h = subst_c(&law.holds, &ren);
        match &law.forall {
            Some(forall) => {
                let mut vars = IndexMap::new();
                vars.insert(forall.clone(), E::var(format!("{forall}#")));
                subst_c(&h, &Subst::vars_only(vars))
            }
            None => h,
        }
    };

    let all_decls = decls_of(m);
    let st_decls: Vec<CountDecl> = all_decls
        .iter()
        .filter(|d| {
            let c = Counted {
                j: d.j.clone(),
                key: d.key.clone(),
                below: d.below.clone(),
                body: d.body.clone(),
                lo: d.lo.clone(),
                base: d.base,
            };
            state_only(m, &c)
        })
        .cloned()
        .collect();
    let after = |at: &Subst| -> Result<Vec<CountDecl>, String> {
        let mut out = Vec::with_capacity(st_decls.len());
        for d in &st_decls {
            out.push(CountDecl {
                map: post_name(&d.map),
                j: d.j.clone(),
                key: d.key.clone(),
                below: try_subst_e(&d.below, at)?,
                body: try_subst_e(&d.body, at)?,
                lo: d.lo.clone(),
                base: d.base,
            });
        }
        Ok(out)
    };

    let pre = pre_of(&m.params, m.pre.as_ref())?;
    let u = update_of(m)?;
    let assume: Vec<C> = match &m.assume {
        Some(a) => vec![inline_flags(m, a)?],
        None => Vec::new(),
    };
    let has_word = has_word_division_machine(m)
        || laws.iter().any(has_word_division_law)
        || instances.values().any(has_word_division_instances);

    let empty_inst = Instances::new();
    let mut out = Vec::new();
    for (i, law) in laws.iter().enumerate() {
        if only.is_some_and(|idx| idx != i) {
            continue;
        }
        let inst = instances.get(&law.name).unwrap_or(&empty_inst);
        let start = given(m, run_holds(run_from(start_of(m)), &pre)?, inst);
        let mut step_hyps = pre.clone();
        step_hyps.extend(assume.iter().cloned());
        step_hyps.extend(assumed(laws, inst));
        step_hyps.extend(closing(m, inst)?);
        let turn = run_step(
            run_holds(given(m, run_from(Subst::empty()), inst), &step_hyps)?,
            &u,
        )?;
        let p = proven(law);
        let start_decls = after(&start.at)?;
        let mut step_decls = all_decls.clone();
        step_decls.extend(after(&turn.at)?);
        out.push(CountedObligation {
            goal: make_goal(
                format!("{} @start", law.name),
                &start,
                at_end(&start, &p)?,
                has_word,
            ),
            decls: start_decls,
        });
        out.push(CountedObligation {
            goal: make_goal(
                format!("{} @step", law.name),
                &turn,
                at_end(&turn, &p)?,
                has_word,
            ),
            decls: step_decls,
        });
    }
    Ok(out)
}

fn wits_ok(m: &Machine, laws: &[Law], k: &CountCert) -> bool {
    let mut taken: HashSet<String> = HashSet::new();
    taken.extend(m.params.iter().cloned());
    taken.extend(m.inputs.iter().cloned());
    taken.extend(m.state.keys().cloned());
    if let Some(ms) = &m.maps {
        taken.extend(ms.keys().cloned());
    }
    if let Some(im) = &m.input_maps {
        taken.extend(im.iter().cloned());
    }
    if let Some(fns) = &m.fns {
        taken.extend(fns.keys().cloned());
    }
    if let Some(cs) = &m.counts {
        taken.extend(cs.keys().cloned());
    }
    if let Some(fs) = &m.step.flags {
        for f in fs.keys() {
            taken.insert(f.clone());
            taken.insert(format!("?{f}"));
        }
    }
    for (f, q) in quantified(m) {
        taken.extend(witnesses_of(f, q));
        taken.extend(bound_of(q));
    }
    if let Some(ms) = &m.step.maps {
        for w in ms.values() {
            if let MapUpdate::Each { each, .. } = w {
                taken.insert(each.clone());
            }
        }
    }
    for l in laws.iter().chain(m.facts.as_deref().unwrap_or(&[]).iter()) {
        if let Some(x) = &l.forall {
            taken.insert(x.clone());
            taken.insert(format!("{x}#"));
        }
        if let Some(ks) = &l.keys {
            for x in ks {
                taken.insert(x.clone());
                taken.insert(format!("{x}#"));
            }
        }
    }
    k.insts.iter().all(|i| !taken.contains(&i.wit))
}

pub fn check_counted_laws(m: &Machine, laws: &[Law], proof: &CountedProof) -> bool {
    let Ok(obs) = counted_obligations(m, laws, &proof.instances, None) else {
        return false;
    };
    obs.iter().all(|ob| {
        proof
            .certs
            .get(&ob.goal.name)
            .is_some_and(|k| wits_ok(m, laws, k) && check_mc(&ob.goal.hyps, &ob.decls, k))
    })
}

// --- Ghost maps (GhostMap.lean) ------------------------------------------------------------------

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct GhostMap {
    pub start: u64,
    pub write: MapUpdate,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Ghosted {
    pub orig: Machine,
    pub vars: IndexMap<String, GhostDef>,
    pub maps: IndexMap<String, GhostMap>,
}

pub fn ghosted_machine(g: &Ghosted) -> Machine {
    let mut out = g.orig.clone();
    for (name, x) in &g.vars {
        out.state.insert(name.clone(), x.start.clone());
    }
    if !g.maps.is_empty() {
        let maps = out.maps.get_or_insert_with(IndexMap::new);
        for (name, x) in &g.maps {
            maps.insert(name.clone(), x.start);
        }
    }
    if !g.vars.is_empty() {
        let st = out.step.state.get_or_insert_with(IndexMap::new);
        for (name, x) in &g.vars {
            st.insert(name.clone(), x.step.clone());
        }
    }
    if !g.maps.is_empty() {
        let ms = out.step.maps.get_or_insert_with(IndexMap::new);
        for (name, x) in &g.maps {
            ms.insert(name.clone(), x.write.clone());
        }
    }
    out
}

pub fn ghosted_ok(g: &Ghosted) -> bool {
    let o = &g.orig;
    if o.history.is_some() || o.sums.as_ref().is_some_and(|s| !s.is_empty()) {
        return false;
    }
    let vs: Vec<&str> = g.vars.keys().map(|s| s.as_str()).collect();
    let ms: Vec<&str> = g.maps.keys().map(|s| s.as_str()).collect();

    let mut var_names: Vec<String> = o.inputs.clone();
    for (f, q) in quantified(o) {
        var_names.push(format!("?{f}"));
        var_names.extend(witnesses_of(f, q));
        var_names.extend(bound_of(q));
    }
    var_names.extend(o.state.keys().cloned());
    if let Some(st) = &o.step.state {
        var_names.extend(st.keys().cloned());
    }
    if let Some(fs) = &o.step.flags {
        for f in fs.keys() {
            var_names.push(format!("?{f}"));
        }
    }
    if let Some(step_ms) = &o.step.maps {
        for w in step_ms.values() {
            if let MapUpdate::Each { each, .. } = w {
                var_names.push(each.clone());
            }
        }
    }

    let mut map_names: Vec<String> = Vec::new();
    if let Some(om) = &o.maps {
        map_names.extend(om.keys().cloned());
    }
    if let Some(sm) = &o.step.maps {
        map_names.extend(sm.keys().cloned());
    }
    if let Some(im) = &o.input_maps {
        map_names.extend(im.iter().cloned());
    }

    if !vs.iter().all(|v| !var_names.iter().any(|n| n == v))
        || !ms.iter().all(|mp| !map_names.iter().any(|n| n == mp))
    {
        return false;
    }

    let apart_reads = |r: &Reads| -> bool {
        vs.iter().all(|v| {
            !r.vars.contains(*v)
                && !v
                    .strip_prefix('?')
                    .is_some_and(|f| r.flags.contains(f))
        }) && ms.iter().all(|mp| !r.maps.contains(*mp))
    };
    let apart_e = |e: &E| -> bool {
        let mut r = Reads::default();
        reads_e(e, &mut r).is_ok() && apart_reads(&r)
    };
    let apart_c = |c: &C| -> bool {
        let mut r = Reads::default();
        reads_c(c, &mut r).is_ok() && apart_reads(&r)
    };

    o.pre.as_ref().is_none_or(apart_c)
        && o.assume.as_ref().is_none_or(apart_c)
        && o.step
            .flags
            .as_ref()
            .is_none_or(|fs| fs.values().all(apart_c))
        && o.state.values().all(apart_e)
        && o.step
            .state
            .as_ref()
            .is_none_or(|st| st.values().all(apart_e))
        && o.step.maps.as_ref().is_none_or(|ws| {
            ws.values().all(|w| match w {
                MapUpdate::Each { value, .. } => apart_e(value),
                MapUpdate::Point { key, value } => apart_e(key) && apart_e(value),
            })
        })
        && o.facts
            .as_deref()
            .unwrap_or(&[])
            .iter()
            .all(|l| apart_c(&l.holds))
}

pub fn check_ghosted_laws(
    g: &Ghosted,
    laws: &[Law],
    proof: &gdp_wired_ir::LawsProof,
) -> bool {
    ghosted_ok(g) && check_laws(&ghosted_machine(g), laws, proof)
}

pub fn some_of_ghosts_ok(
    g: &Ghosted,
    law: &Law,
    plain: &Law,
    sub: &IndexMap<String, E>,
) -> bool {
    let xs = law.some.as_deref().unwrap_or(&[]);
    if xs.is_empty() || !ghosted_ok(g) {
        return false;
    }
    let uniq: HashSet<&str> = xs.iter().map(|s| s.as_str()).collect();
    if uniq.len() != xs.len() || sub.len() != xs.len() || !xs.iter().all(|x| sub.contains_key(x)) {
        return false;
    }
    if has_all_c(&law.holds)
        || has_flag_c(&law.holds)
        || plain.some.as_ref().is_some_and(|s| !s.is_empty())
    {
        return false;
    }
    if plain.forall != law.forall
        || plain.keys.as_deref().unwrap_or(&[]) != law.keys.as_deref().unwrap_or(&[])
    {
        return false;
    }
    let substituted = subst_c(&law.holds, &Subst::vars_only(sub.clone()));
    if plain.holds != substituted {
        return false;
    }
    let mut r = Reads::default();
    if reads_c(&law.holds, &mut r).is_err() {
        return false;
    }
    if !g.vars.keys().all(|v| !r.vars.contains(v)) || !g.maps.keys().all(|mp| !r.maps.contains(mp)) {
        return false;
    }
    let mut keys = Vec::new();
    if let Some(f) = &law.forall {
        keys.push(f.as_str());
    }
    if let Some(ks) = &law.keys {
        keys.extend(ks.iter().map(|s| s.as_str()));
    }
    let o = &g.orig;
    let mut names: Vec<&str> = Vec::new();
    names.extend(o.params.iter().map(|s| s.as_str()));
    names.extend(o.inputs.iter().map(|s| s.as_str()));
    names.extend(o.state.keys().map(|s| s.as_str()));
    if let Some(ms) = &o.maps {
        names.extend(ms.keys().map(|s| s.as_str()));
    }
    if let Some(im) = &o.input_maps {
        names.extend(im.iter().map(|s| s.as_str()));
    }
    if let Some(fns) = &o.fns {
        names.extend(fns.keys().map(|s| s.as_str()));
    }
    names.extend(g.vars.keys().map(|s| s.as_str()));
    names.extend(g.maps.keys().map(|s| s.as_str()));

    xs.iter()
        .all(|x| !keys.contains(&x.as_str()) && !names.contains(&x.as_str()))
}
