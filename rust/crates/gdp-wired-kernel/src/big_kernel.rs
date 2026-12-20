//! Arbitrary-precision BigInt kernel twin (1:1 port of `kernel/kernel.ts` lines 2595-2748).

use crate::check::check_refutation_big;
use crate::kernel::{column_term, factors_of, is_cell, plain_map, split_outer, term_column, tuple_eq};
use crate::obligations::{
    assumed, closing, laws_only, mentions, obligations, plain_of, step_law_obligations, step_zone,
};
use gdp_wired_ir::{
    BigConstraint, BigInt, BigLawsProof, BigLin, BigStepProof, BigTree, C, E, Goal, Law, Machine,
    RowSrc, SAFE_MAX, StepLaw, cmp_utf16,
};
use indexmap::{IndexMap, IndexSet};
use std::collections::HashSet;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BigPathAtom {
    pub lin: BigLin,
    pub holds: bool,
}

pub type BigPath = IndexMap<String, BigPathAtom>;

/// Canonical text of a `BigLin`, dropping zero entries and sorting keys by UTF-16 code units.
pub fn bcanon(lin: &BigLin) -> String {
    let mut keys: Vec<&str> = lin
        .terms
        .iter()
        .filter(|(_, v)| !v.is_zero())
        .map(|(k, _)| k.as_str())
        .collect();
    keys.sort_by(|a, b| cmp_utf16(a, b));
    let mut out = String::new();
    for (i, k) in keys.into_iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(k);
        out.push(':');
        out.push_str(&lin.terms[k].to_string());
    }
    out
}

/// Canonical text of `1 - lin` over `BigInt`.
pub fn bcanon_flip(lin: &BigLin) -> String {
    lin.canon_flip()
}

pub fn decide_big(lin: &BigLin, path: &BigPath) -> Option<bool> {
    let constant = lin.terms.iter().all(|(k, v)| k == "1" || v.is_zero());
    if constant {
        return Some(!lin.constant().is_positive());
    }
    if let Some(a) = path.get(&bcanon(lin)) {
        return Some(a.holds);
    }
    if let Some(a) = path.get(&bcanon_flip(lin)) {
        return Some(!a.holds);
    }
    None
}

fn btimes(a: &BigLin, b: &BigLin) -> Option<BigLin> {
    let mut out: IndexMap<String, BigInt> = IndexMap::new();
    for (p, cp) in a.iter_js_order() {
        for (q, cq) in b.iter_js_order() {
            if p.contains('⟦') || q.contains('⟦') {
                return None;
            }
            let mut fs: Vec<String> = Vec::new();
            if p != "1" {
                fs.extend(factors_of(p));
            }
            if q != "1" {
                fs.extend(factors_of(q));
            }
            fs.sort_by(|x, y| cmp_utf16(x, y));
            let key = if fs.is_empty() {
                "1".to_string()
            } else {
                fs.join("*")
            };
            let prod = cp * cq;
            let next = match out.get(&key) {
                Some(cur) => cur + &prod,
                None => prod,
            };
            out.insert(key, next);
        }
    }
    out.retain(|_, v| !v.is_zero());
    Some(BigLin { terms: out })
}

#[inline]
fn is_bad_var_name(name: &str) -> bool {
    name == "1"
        || name
            .chars()
            .any(|ch| matches!(ch, '*' | '[' | ']' | ',' | ':' | '⟦' | '⟨' | '⟩' | '|'))
}

fn try_key_parts_big(e: &E, path: &BigPath) -> Result<Option<Vec<BigLin>>, String> {
    match e {
        E::Proj { k, a } => {
            if *k == 0 {
                return Ok(None);
            }
            let Some(ps) = try_key_parts_big(a, path)? else {
                return Ok(None);
            };
            if ps.len() >= 3 {
                Ok(Some(ps[1..].to_vec()))
            } else {
                Ok(None)
            }
        }
        E::Tup { a, b } => {
            let Some(la) = try_linear_big(a, path)? else {
                return Ok(None);
            };
            if !matches!(b.as_ref(), E::Tup { .. }) {
                let Some(lb) = try_linear_big(b, path)? else {
                    return Ok(None);
                };
                return Ok(Some(vec![la, lb]));
            }
            let Some(rest) = try_key_parts_big(b, path)? else {
                return Ok(None);
            };
            let mut out = Vec::with_capacity(1 + rest.len());
            out.push(la);
            out.extend(rest);
            Ok(Some(out))
        }
        _ => Ok(None),
    }
}

pub fn try_linear_big(e: &E, path: &BigPath) -> Result<Option<BigLin>, String> {
    match e {
        E::Var { name } => {
            if is_bad_var_name(name) {
                Ok(None)
            } else {
                Ok(Some(BigLin::v(name.clone())))
            }
        }
        E::Const { value } => {
            if *value <= SAFE_MAX as u64 {
                Ok(Some(BigLin::k(BigInt::from(*value))))
            } else {
                Ok(None)
            }
        }
        E::Mul { k, a } => {
            let Some(la) = try_linear_big(a, path)? else {
                return Ok(None);
            };
            if *k <= SAFE_MAX as u64 {
                Ok(Some(la.scale(&BigInt::from(*k))))
            } else {
                Ok(None)
            }
        }
        E::Prod { a, b } => {
            let Some(la) = try_linear_big(a, path)? else {
                return Ok(None);
            };
            let Some(lb) = try_linear_big(b, path)? else {
                return Ok(None);
            };
            Ok(btimes(&la, &lb))
        }
        E::Add { a, b } => {
            let Some(la) = try_linear_big(a, path)? else {
                return Ok(None);
            };
            let Some(lb) = try_linear_big(b, path)? else {
                return Ok(None);
            };
            Ok(Some(la.add(&lb)))
        }
        E::Sub { a, b } | E::Min { a, b } | E::Max { a, b } => {
            let Some(la) = try_linear_big(a, path)? else {
                return Ok(None);
            };
            let Some(lb) = try_linear_big(b, path)? else {
                return Ok(None);
            };
            let ab = la.sub(&lb);
            let ba = lb.sub(&la);
            let a_le_b = decide_big(&ab, path);
            let b_le_a = decide_big(&ba, path);
            match e {
                E::Sub { .. } => match b_le_a {
                    Some(true) => Ok(Some(ab)),
                    Some(false) => Ok(Some(BigLin::zero())),
                    None => Ok(Some(BigLin::v(term_column(e)))),
                },
                E::Min { .. } => match a_le_b {
                    None => Ok(Some(BigLin::v(term_column(e)))),
                    Some(true) => Ok(Some(la)),
                    Some(false) => Ok(Some(lb)),
                },
                E::Max { .. } => match a_le_b {
                    None => Ok(Some(BigLin::v(term_column(e)))),
                    Some(true) => Ok(Some(lb)),
                    Some(false) => Ok(Some(la)),
                },
                _ => unreachable!(),
            }
        }
        E::If { c, then, els } => match try_truth_big(c, path)? {
            None => Ok(Some(BigLin::v(term_column(e)))),
            Some(true) => try_linear_big(then, path),
            Some(false) => try_linear_big(els, path),
        },
        E::Get { map, key } => {
            if !plain_map(map) {
                return Ok(None);
            }
            if matches!(key.as_ref(), E::Tup { .. } | E::Proj { .. }) {
                if let Some(keys) = try_key_parts_big(key, path)? {
                    let inner = keys
                        .iter()
                        .map(bcanon)
                        .collect::<Vec<_>>()
                        .join("|");
                    return Ok(Some(BigLin::v(format!("{map}[⟨{inner}⟩]"))));
                }
                if matches!(key.as_ref(), E::Tup { .. }) {
                    return Ok(None);
                }
            }
            let Some(kl) = try_linear_big(key, path)? else {
                return Ok(None);
            };
            Ok(Some(BigLin::v(format!("{map}[{}]", bcanon(&kl)))))
        }
        E::Tup { .. } => Ok(None),
        E::Proj { k, a } => {
            let Some(ps) = try_key_parts_big(a, path)? else {
                return Ok(None);
            };
            if *k == 0 {
                Ok(Some(ps[0].clone()))
            } else if ps.len() == 2 {
                Ok(Some(ps[1].clone()))
            } else {
                Ok(None)
            }
        }
    }
}

pub fn linear_big(e: &E, path: &BigPath) -> Option<BigLin> {
    try_linear_big(e, path).expect("flags are inlined before the kernel sees them")
}

pub fn try_decided_big(e: &E, path: &BigPath) -> Result<bool, String> {
    match e {
        E::If { c, .. } => Ok(try_truth_big(c, path)?.is_some()),
        E::Sub { a, b } | E::Min { a, b } | E::Max { a, b } => {
            let Some(la) = try_linear_big(a, path)? else {
                return Ok(false);
            };
            let Some(lb) = try_linear_big(b, path)? else {
                return Ok(false);
            };
            let diff = if matches!(e, E::Sub { .. }) {
                lb.sub(&la)
            } else {
                la.sub(&lb)
            };
            Ok(decide_big(&diff, path).is_some())
        }
        _ => Ok(true),
    }
}

pub fn decided_big(e: &E, path: &BigPath) -> bool {
    try_decided_big(e, path).expect("flags are inlined before the kernel sees them")
}

struct BigComparison {
    when: Vec<BigLin>,
    unless: Vec<Vec<BigLin>>,
}

fn try_comparison_big(c: &C, path: &BigPath) -> Result<Option<BigComparison>, String> {
    let (a, b) = match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => (a, b),
        _ => return Ok(None),
    };
    let Some(la) = try_linear_big(a, path)? else {
        return Ok(None);
    };
    let Some(lb) = try_linear_big(b, path)? else {
        return Ok(None);
    };
    let ab = la.sub(&lb);
    let ba = lb.sub(&la);
    let one = BigLin::k(BigInt::one());
    let cmp = match c {
        C::Le { .. } => BigComparison {
            when: vec![ab],
            unless: vec![vec![ba.add(&one)]],
        },
        C::Lt { .. } => BigComparison {
            when: vec![ab.add(&one)],
            unless: vec![vec![ba]],
        },
        C::Eq { .. } => BigComparison {
            when: vec![ab.clone(), ba.clone()],
            unless: vec![vec![ab.add(&one)], vec![ba.add(&one)]],
        },
        _ => unreachable!(),
    };
    Ok(Some(cmp))
}

pub fn try_truth_big(c: &C, path: &BigPath) -> Result<Option<bool>, String> {
    match c {
        C::Flag { .. } => Err("flags are inlined before the kernel sees them".into()),
        C::All { .. } => Ok(None),
        C::Not { x } => Ok(try_truth_big(x, path)?.map(|t| !t)),
        C::And { xs } | C::Or { xs } => {
            let mut ts = Vec::with_capacity(xs.len());
            for y in xs {
                ts.push(try_truth_big(y, path)?);
            }
            let dominant = matches!(c, C::Or { .. });
            if ts.contains(&Some(dominant)) {
                Ok(Some(dominant))
            } else if ts.iter().all(|&t| t == Some(!dominant)) {
                Ok(Some(!dominant))
            } else {
                Ok(None)
            }
        }
        C::Lt { .. } | C::Le { .. } | C::Eq { .. } => {
            if let Some((p0, p1)) = tuple_eq(c) {
                let a = try_truth_big(&p0, path)?;
                let b = try_truth_big(&p1, path)?;
                return Ok(if a == Some(false) || b == Some(false) {
                    Some(false)
                } else if a == Some(true) && b == Some(true) {
                    Some(true)
                } else {
                    None
                });
            }
            let Some(cmp) = try_comparison_big(c, path)? else {
                return Ok(None);
            };
            let ts: Vec<Option<bool>> = cmp.when.iter().map(|l| decide_big(l, path)).collect();
            if ts.contains(&Some(false)) {
                Ok(Some(false))
            } else if ts.iter().all(|&t| t == Some(true)) {
                Ok(Some(true))
            } else {
                Ok(None)
            }
        }
    }
}

pub fn truth_big(c: &C, path: &BigPath) -> Option<bool> {
    try_truth_big(c, path).expect("flags are inlined before the kernel sees them")
}

pub fn try_facts_big(c: &C, path: &BigPath, positive: bool) -> Result<Vec<BigLin>, String> {
    match c {
        C::Flag { .. } => Err("flags are inlined before the kernel sees them".into()),
        C::All { .. } => Ok(Vec::new()),
        C::Not { x } => try_facts_big(x, path, !positive),
        C::And { xs } | C::Or { xs } => {
            if matches!(c, C::And { .. }) == positive {
                let mut out = Vec::new();
                for y in xs {
                    out.extend(try_facts_big(y, path, positive)?);
                }
                Ok(out)
            } else {
                let mut open = Vec::new();
                for y in xs {
                    if try_truth_big(y, path)? != Some(!positive) {
                        open.push(y);
                    }
                }
                if open.is_empty() {
                    Ok(vec![BigLin::k(BigInt::one())])
                } else if open.len() == 1 {
                    try_facts_big(open[0], path, positive)
                } else {
                    Ok(Vec::new())
                }
            }
        }
        C::Lt { .. } | C::Le { .. } | C::Eq { .. } => {
            if let Some((p0, p1)) = tuple_eq(c) {
                let expanded = if positive {
                    C::and(vec![p0, p1])
                } else {
                    C::or(vec![C::not(p0), C::not(p1)])
                };
                return try_facts_big(&expanded, path, true);
            }
            let Some(cmp) = try_comparison_big(c, path)? else {
                return Ok(Vec::new());
            };
            if positive {
                return Ok(cmp.when);
            }
            let open: Vec<Vec<BigLin>> = cmp
                .unless
                .into_iter()
                .filter(|cs| !cs.iter().any(|l| decide_big(l, path) == Some(false)))
                .collect();
            if open.is_empty() {
                Ok(vec![BigLin::k(BigInt::one())])
            } else if open.len() == 1 {
                Ok(open.into_iter().next().unwrap())
            } else {
                Ok(Vec::new())
            }
        }
    }
}

pub fn facts_big(c: &C, path: &BigPath, positive: bool) -> Vec<BigLin> {
    try_facts_big(c, path, positive).expect("flags are inlined before the kernel sees them")
}

fn try_term_rows_big(name: &str, path: &BigPath) -> Result<Vec<BigLin>, String> {
    let Some(e) = column_term(name) else {
        return Err(format!("unknown term column {name}"));
    };
    let col = BigLin::v(name.to_string());
    let mut out = Vec::new();
    match &e {
        E::Min { a, b } | E::Max { a, b } | E::Sub { a, b } => {
            if let (Some(la), Some(lb)) = (try_linear_big(a, path)?, try_linear_big(b, path)?) {
                match &e {
                    E::Min { .. } => {
                        out.push(col.sub(&la));
                        out.push(col.sub(&lb));
                    }
                    E::Max { .. } => {
                        out.push(la.sub(&col));
                        out.push(lb.sub(&col));
                    }
                    E::Sub { .. } => {
                        out.push(la.sub(&lb).sub(&col));
                        out.push(col.sub(&la));
                    }
                    _ => unreachable!(),
                }
            }
        }
        E::If { then, els, .. } => {
            if let (Some(la), Some(lb)) =
                (try_linear_big(then, path)?, try_linear_big(els, path)?)
            {
                let is_const = |l: &BigLin| l.terms.iter().all(|(k, c)| k == "1" || c.is_zero());
                if is_const(&la) && is_const(&lb) {
                    out.push(col.sub(&la.add(&lb)));
                }
            }
        }
        _ => {}
    }
    if try_decided_big(&e, path)? {
        if let Some(r) = try_linear_big(&e, path)? {
            out.push(col.sub(&r));
            out.push(r.sub(&col));
        }
    }
    Ok(out)
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BigCellParts {
    pub map: String,
    pub key: Option<BigLin>,
    pub keys: Option<Vec<BigLin>>,
}

fn blin_of(text: &str) -> Option<BigLin> {
    let mut terms = IndexMap::new();
    for part in split_outer(text, ',') {
        if !part.is_empty() {
            let at = part.rfind(':')?;
            let k = part[..at].to_string();
            let v: BigInt = part[at + 1..].parse().ok()?;
            terms.insert(k, v);
        }
    }
    Some(BigLin { terms })
}

pub fn cell_parts_big(cell: &str) -> Option<BigCellParts> {
    let open = cell.find('[')?;
    let map = cell[..open].to_string();
    let rest = &cell[open + 1..];
    let inner = rest.strip_suffix(']').unwrap_or(rest);
    if let Some(tuple_inner) = inner.strip_prefix('⟨').and_then(|s| s.strip_suffix('⟩')) {
        let mut keys = Vec::new();
        for part in split_outer(tuple_inner, '|') {
            keys.push(blin_of(part)?);
        }
        Some(BigCellParts {
            map,
            key: None,
            keys: Some(keys),
        })
    } else {
        Some(BigCellParts {
            map,
            key: Some(blin_of(inner)?),
            keys: None,
        })
    }
}

fn same_key_big(p: &BigCellParts, q: &BigCellParts, path: &BigPath) -> bool {
    let neg_one = BigInt::from(-1i64);
    let zero = |a: &BigLin, b: &BigLin| -> bool {
        let d = a.sub(b);
        decide_big(&d, path) == Some(true) && decide_big(&d.scale(&neg_one), path) == Some(true)
    };
    if let (Some(pk), Some(qk)) = (&p.key, &q.key) {
        return zero(pk, qk);
    }
    if let (Some(pks), Some(qks)) = (&p.keys, &q.keys) {
        return pks.len() == qks.len() && pks.iter().zip(qks.iter()).all(|(a, b)| zero(a, b));
    }
    false
}

pub fn try_leaf_constraints_big(goal: &Goal, path: &BigPath) -> Result<Vec<BigConstraint>, String> {
    let mut rows: Vec<BigConstraint> = Vec::new();
    let one = BigLin::k(BigInt::one());
    let neg_one = BigInt::from(-1i64);
    for (atom_idx, a) in path.values().enumerate() {
        let lin = if a.holds {
            a.lin.clone()
        } else {
            one.add(&a.lin.scale(&neg_one))
        };
        rows.push(BigConstraint {
            lin,
            label: String::new(),
            src: Some(RowSrc::Atom(atom_idx)),
            strict: false,
        });
    }
    for (i, h) in goal.hyps.iter().enumerate() {
        for lin in try_facts_big(h, path, true)? {
            rows.push(BigConstraint {
                lin,
                label: String::new(),
                src: Some(RowSrc::Fact(i)),
                strict: false,
            });
        }
    }
    let mut names: IndexSet<String> = IndexSet::new();
    for row in &rows {
        for (key, _) in row.lin.iter_js_order() {
            if key != "1" {
                names.insert(key.to_string());
            }
        }
    }
    let mut cells: Vec<(String, BigCellParts)> = Vec::new();
    for n in &names {
        if is_cell(n) {
            if let Some(cp) = cell_parts_big(n) {
                cells.push((n.clone(), cp));
            }
        }
    }
    for i in 0..cells.len() {
        for j in (i + 1)..cells.len() {
            let (p_name, p) = &cells[i];
            let (q_name, q) = &cells[j];
            if p.map != q.map || !same_key_big(p, q, path) {
                continue;
            }
            let p_row = BigLin::v(p_name.clone());
            let q_row = BigLin::v(q_name.clone());
            rows.push(BigConstraint {
                lin: p_row.sub(&q_row),
                label: String::new(),
                src: Some(RowSrc::Pair(p_name.clone(), q_name.clone())),
                strict: false,
            });
            rows.push(BigConstraint {
                lin: q_row.sub(&p_row),
                label: String::new(),
                src: Some(RowSrc::Pair(p_name.clone(), q_name.clone())),
                strict: false,
            });
        }
    }
    let mut seen: HashSet<String> = HashSet::new();
    let mut todo: Vec<String> = names
        .iter()
        .filter(|n| n.starts_with('⟦'))
        .cloned()
        .collect();
    while let Some(name) = todo.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        for lin in try_term_rows_big(&name, path)? {
            for (key, _) in lin.iter_js_order() {
                if key != "1" {
                    names.insert(key.to_string());
                    if key.starts_with('⟦') && !seen.contains(key) {
                        todo.push(key.to_string());
                    }
                }
            }
            rows.push(BigConstraint {
                lin,
                label: String::new(),
                src: Some(RowSrc::Term(name.clone())),
                strict: false,
            });
        }
    }
    for name in &names {
        let mut terms = IndexMap::new();
        terms.insert(name.clone(), BigInt::from(-1i64));
        rows.push(BigConstraint {
            lin: BigLin { terms },
            label: String::new(),
            src: Some(RowSrc::Nat(name.clone())),
            strict: false,
        });
    }
    Ok(rows)
}

pub fn leaf_constraints_big(goal: &Goal, path: &BigPath) -> Vec<BigConstraint> {
    try_leaf_constraints_big(goal, path).expect("valid goal without flags or unknown columns")
}

pub fn with_products_big(
    rows: &[BigConstraint],
    pairs: &[(usize, usize)],
    squares: &[BigLin],
) -> Vec<BigConstraint> {
    let neg_one = BigInt::from(-1i64);
    let mut out = rows.to_vec();
    for t in squares {
        let lin = btimes(t, t)
            .map(|tt| tt.scale(&neg_one))
            .unwrap_or_else(BigLin::zero);
        out.push(BigConstraint::new(lin, ""));
    }
    for &(i, j) in pairs {
        let lin = match (out.get(i), out.get(j)) {
            (Some(p), Some(q)) => btimes(&p.lin, &q.lin)
                .map(|pq| pq.scale(&neg_one))
                .unwrap_or_else(BigLin::zero),
            _ => BigLin::zero(),
        };
        out.push(BigConstraint::new(lin, ""));
    }
    out
}

pub fn check_big_at(goal: &Goal, tree: &BigTree, path: &BigPath) -> bool {
    match tree {
        BigTree::Leaf {
            leaf,
            squares,
            products,
        } => {
            let Ok(rows) = try_leaf_constraints_big(goal, path) else {
                return false;
            };
            let all = with_products_big(
                &rows,
                products.as_deref().unwrap_or(&[]),
                squares.as_deref().unwrap_or(&[]),
            );
            check_refutation_big(&all, leaf, true)
        }
        BigTree::Split { split, yes, no } => {
            let id = bcanon(split);
            if path.contains_key(&id) || split.terms.iter().all(|(k, v)| k == "1" || v.is_zero()) {
                return false;
            }
            let mut yes_path = path.clone();
            yes_path.insert(
                id.clone(),
                BigPathAtom {
                    lin: split.clone(),
                    holds: true,
                },
            );
            let mut no_path = path.clone();
            no_path.insert(
                id,
                BigPathAtom {
                    lin: split.clone(),
                    holds: false,
                },
            );
            check_big_at(goal, yes, &yes_path) && check_big_at(goal, no, &no_path)
        }
    }
}

pub fn check_big(goal: &Goal, tree: &BigTree) -> bool {
    check_big_at(goal, tree, &BigPath::new())
}

pub fn check_laws_big(m: &Machine, laws: &[Law], proof: &BigLawsProof) -> bool {
    let Ok(goals) = obligations(m, laws, &proof.instances, None) else {
        return false;
    };
    goals
        .iter()
        .all(|g| proof.trees.get(&g.name).is_some_and(|t| check_big(g, t)))
}

pub fn check_step_laws_big(
    m: &Machine,
    laws: &[Law],
    step_laws: &[StepLaw],
    proof: &BigStepProof,
) -> bool {
    if !check_laws_big(m, laws, &proof.laws) {
        return false;
    }
    let Ok(plain) = plain_of(m) else {
        return false;
    };
    step_laws.iter().all(|sl| {
        let inst = proof
            .per_step
            .as_ref()
            .and_then(|ps| ps.get(&sl.name))
            .unwrap_or(&proof.instances);
        let zone = step_zone(&plain, sl.steps.unwrap_or(1));
        let Ok(closed) = closing(&plain, &laws_only(inst)) else {
            return false;
        };
        let clean = assumed(laws, inst)
            .iter()
            .chain(assumed(plain.facts.as_deref().unwrap_or(&[]), inst).iter())
            .chain(closed.iter())
            .all(|c| !mentions(c, &zone));
        if !clean {
            return false;
        }
        let Ok(goals) = step_law_obligations(m, laws, inst, sl) else {
            return false;
        };
        goals
            .iter()
            .all(|g| proof.trees.get(&g.name).is_some_and(|t| check_big(g, t)))
    })
}
