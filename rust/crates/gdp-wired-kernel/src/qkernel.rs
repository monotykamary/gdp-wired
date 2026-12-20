//! Rational linear arithmetic kernel (1:1 port of `kernel/kernel.ts` `Rationals.lean` twin).

use crate::check::check_refutation;
use crate::kernel::{Path, PathAtom};
use gdp_wired_ir::{
    BigInt, BigRat, Constraint, Lin, QC, QE, QGoal, QLaw, QMachine, QTreePair, Tree, is_safe_int,
};
use indexmap::IndexMap;

/// Exact rational linear row `Σ cs[x] * x + c` (integer coefficients, zero entries omitted).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QRow {
    pub cs: IndexMap<String, BigInt>,
    pub c: BigInt,
}

/// Exact linear form `row / den` with `den > 0`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LF {
    pub row: QRow,
    pub den: BigInt,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QObligations {
    pub start: QGoal,
    pub step: QGoal,
}

/// Normalizes a rational `q`, rejecting non-positive denominators.
pub fn rat_norm(q: &BigRat) -> Result<BigRat, String> {
    if !q.den.is_positive() {
        return Err("a rational has a positive denominator".into());
    }
    let g = q.num.gcd(&q.den);
    let g = if g.is_zero() { BigInt::one() } else { g };
    Ok(BigRat {
        num: &q.num / &g,
        den: &q.den / &g,
    })
}

fn rscale(m: &BigInt, r: &QRow) -> QRow {
    let mut cs = IndexMap::new();
    if !m.is_zero() {
        for (x, c) in &r.cs {
            cs.insert(x.clone(), m * c);
        }
    }
    QRow { cs, c: m * &r.c }
}

fn radd(a: &QRow, b: &QRow) -> QRow {
    let mut cs = a.cs.clone();
    for (x, c) in &b.cs {
        let s = match cs.get(x) {
            Some(prev) => prev + c,
            None => c.clone(),
        };
        if s.is_zero() {
            cs.shift_remove(x);
        } else {
            cs.insert(x.clone(), s);
        }
    }
    QRow {
        cs,
        c: &a.c + &b.c,
    }
}

/// Numerator of `a - b` over common denominator `a.den * b.den`.
pub fn q_dif(a: &LF, b: &LF) -> QRow {
    radd(&rscale(&b.den, &a.row), &rscale(&(-&a.den), &b.row))
}

/// Converts a `QRow` to a safe-integer `Lin`, returning `None` if any coefficient exceeds `2^53 - 1`.
pub fn q_lin(r: &QRow) -> Option<Lin> {
    let mut terms = IndexMap::new();
    for (x, c) in &r.cs {
        let v = c.to_i64()?;
        if !is_safe_int(v) {
            return None;
        }
        terms.insert(x.clone(), v);
    }
    if !r.c.is_zero() {
        let v = r.c.to_i64()?;
        if !is_safe_int(v) {
            return None;
        }
        terms.insert("1".to_string(), v);
    }
    Some(Lin { terms })
}

fn lin_row(lin: &Lin) -> Option<QRow> {
    if !lin.is_exact() {
        return None;
    }
    let mut cs = IndexMap::new();
    let mut constant = BigInt::zero();
    for (x, c) in lin.iter_js_order() {
        if x == "1" {
            constant = BigInt::from(c);
        } else if c != 0 {
            cs.insert(x.to_string(), BigInt::from(c));
        }
    }
    Some(QRow { cs, c: constant })
}

fn row_key(r: &QRow) -> Option<String> {
    q_lin(r).map(|l| l.canon())
}

pub fn q_dec(path: &Path, r: &QRow) -> Option<bool> {
    if r.cs.is_empty() {
        return Some(!r.c.is_positive());
    }
    let key = row_key(r)?;
    path.get(&key).map(|a| a.holds)
}

#[inline]
fn is_bad_q_var(name: &str) -> bool {
    name == "1"
        || name
            .chars()
            .any(|ch| matches!(ch, '*' | '[' | ']' | ',' | ':' | '⟦'))
}

pub fn try_q_linear(e: &QE, path: &Path) -> Result<Option<LF>, String> {
    match e {
        QE::Var { name } => {
            if is_bad_q_var(name) {
                Ok(None)
            } else {
                let mut cs = IndexMap::new();
                cs.insert(name.clone(), BigInt::one());
                Ok(Some(LF {
                    row: QRow {
                        cs,
                        c: BigInt::zero(),
                    },
                    den: BigInt::one(),
                }))
            }
        }
        QE::Const { q } => {
            let q = rat_norm(q)?;
            Ok(Some(LF {
                row: QRow {
                    cs: IndexMap::new(),
                    c: q.num,
                },
                den: q.den,
            }))
        }
        QE::Add { a, b } | QE::Sub { a, b } => {
            let Some(la) = try_q_linear(a, path)? else {
                return Ok(None);
            };
            let Some(lb) = try_q_linear(b, path)? else {
                return Ok(None);
            };
            let row = if matches!(e, QE::Add { .. }) {
                radd(&rscale(&lb.den, &la.row), &rscale(&la.den, &lb.row))
            } else {
                q_dif(&la, &lb)
            };
            Ok(Some(LF {
                row,
                den: &la.den * &lb.den,
            }))
        }
        QE::Mul { k, a } => {
            let k = rat_norm(k)?;
            let Some(la) = try_q_linear(a, path)? else {
                return Ok(None);
            };
            Ok(Some(LF {
                row: rscale(&k.num, &la.row),
                den: &k.den * &la.den,
            }))
        }
        QE::Min { a, b } | QE::Max { a, b } => {
            let Some(la) = try_q_linear(a, path)? else {
                return Ok(None);
            };
            let Some(lb) = try_q_linear(b, path)? else {
                return Ok(None);
            };
            let Some(d) = q_dec(path, &q_dif(&la, &lb)) else {
                return Ok(None);
            };
            if d == matches!(e, QE::Min { .. }) {
                Ok(Some(la))
            } else {
                Ok(Some(lb))
            }
        }
        QE::If { c, then, els } => match try_q_truth(c, path)? {
            None => Ok(None),
            Some(true) => try_q_linear(then, path),
            Some(false) => try_q_linear(els, path),
        },
    }
}

pub fn q_linear(e: &QE, path: &Path) -> Option<LF> {
    try_q_linear(e, path).expect("a rational has a positive denominator")
}

pub fn try_q_truth(c: &QC, path: &Path) -> Result<Option<bool>, String> {
    match c {
        QC::Le { a, b } | QC::Lt { a, b } | QC::Eq { a, b } => {
            let Some(la) = try_q_linear(a, path)? else {
                return Ok(None);
            };
            let Some(lb) = try_q_linear(b, path)? else {
                return Ok(None);
            };
            match c {
                QC::Le { .. } => Ok(q_dec(path, &q_dif(&la, &lb))),
                QC::Lt { .. } => Ok(q_dec(path, &q_dif(&lb, &la)).map(|d| !d)),
                QC::Eq { .. } => {
                    let d1 = q_dec(path, &q_dif(&la, &lb));
                    let d2 = q_dec(path, &q_dif(&lb, &la));
                    Ok(if d1 == Some(false) || d2 == Some(false) {
                        Some(false)
                    } else if d1 == Some(true) && d2 == Some(true) {
                        Some(true)
                    } else {
                        None
                    })
                }
                _ => unreachable!(),
            }
        }
        QC::And { a, b } | QC::Or { a, b } => {
            let ta = try_q_truth(a, path)?;
            let tb = try_q_truth(b, path)?;
            let dominant = matches!(c, QC::Or { .. });
            Ok(if ta == Some(dominant) || tb == Some(dominant) {
                Some(dominant)
            } else if ta == Some(!dominant) && tb == Some(!dominant) {
                Some(!dominant)
            } else {
                None
            })
        }
        QC::Not { x } => Ok(try_q_truth(x, path)?.map(|t| !t)),
    }
}

pub fn q_truth(c: &QC, path: &Path) -> Option<bool> {
    try_q_truth(c, path).expect("a rational has a positive denominator")
}

pub fn try_q_facts(c: &QC, path: &Path, pos: bool) -> Result<Vec<(QRow, bool)>, String> {
    match c {
        QC::Not { x } => try_q_facts(x, path, !pos),
        QC::And { a, b } | QC::Or { a, b } => {
            if matches!(c, QC::And { .. }) == pos {
                let mut out = try_q_facts(a, path, pos)?;
                out.extend(try_q_facts(b, path, pos)?);
                return Ok(out);
            }
            if try_q_truth(a, path)? == Some(!pos) {
                return try_q_facts(b, path, pos);
            }
            if try_q_truth(b, path)? == Some(!pos) {
                return try_q_facts(a, path, pos);
            }
            Ok(Vec::new())
        }
        QC::Le { a, b } | QC::Lt { a, b } | QC::Eq { a, b } => {
            let Some(la) = try_q_linear(a, path)? else {
                return Ok(Vec::new());
            };
            let Some(lb) = try_q_linear(b, path)? else {
                return Ok(Vec::new());
            };
            match c {
                QC::Le { .. } => Ok(if pos {
                    vec![(q_dif(&la, &lb), false)]
                } else {
                    vec![(q_dif(&lb, &la), true)]
                }),
                QC::Lt { .. } => Ok(if pos {
                    vec![(q_dif(&la, &lb), true)]
                } else {
                    vec![(q_dif(&lb, &la), false)]
                }),
                QC::Eq { .. } => {
                    if pos {
                        return Ok(vec![(q_dif(&la, &lb), false), (q_dif(&lb, &la), false)]);
                    }
                    let dab = q_dif(&la, &lb);
                    if q_dec(path, &dab) == Some(true) {
                        return Ok(vec![(dab, true)]);
                    }
                    let dba = q_dif(&lb, &la);
                    if q_dec(path, &dba) == Some(true) {
                        return Ok(vec![(dba, true)]);
                    }
                    Ok(Vec::new())
                }
                _ => unreachable!(),
            }
        }
    }
}

pub fn q_facts(c: &QC, path: &Path, pos: bool) -> Vec<(QRow, bool)> {
    try_q_facts(c, path, pos).expect("a rational has a positive denominator")
}

pub fn try_q_leaf_rows(goal: &QGoal, path: &Path) -> Result<Vec<Constraint>, String> {
    let mut rows: Vec<(QRow, bool)> = Vec::new();
    let neg_one = BigInt::from(-1i64);
    for a in path.values() {
        let Some(r) = lin_row(&a.lin) else {
            return Err("non-safe split row on rational path".into());
        };
        if a.holds {
            rows.push((r, false));
        } else {
            rows.push((rscale(&neg_one, &r), true));
        }
    }
    for h in &goal.hyps {
        rows.extend(try_q_facts(h, path, true)?);
    }
    let mut out = Vec::with_capacity(rows.len());
    for (r, strict) in rows {
        if let Some(lin) = q_lin(&r) {
            out.push(Constraint {
                lin,
                label: String::new(),
                src: None,
                strict,
            });
        }
    }
    Ok(out)
}

pub fn q_leaf_rows(goal: &QGoal, path: &Path) -> Vec<Constraint> {
    try_q_leaf_rows(goal, path).expect("valid rational goal and path")
}

pub fn check_q_tree_at(goal: &QGoal, tree: &Tree, path: &Path) -> bool {
    match tree {
        Tree::Leaf {
            leaf,
            squares,
            products,
        } => {
            if products.as_ref().is_some_and(|p| !p.is_empty())
                || squares.as_ref().is_some_and(|s| !s.is_empty())
            {
                return false;
            }
            let Ok(rows) = try_q_leaf_rows(goal, path) else {
                return false;
            };
            check_refutation(&rows, leaf, false)
        }
        Tree::Split { split, yes, no } => {
            let Some(row) = lin_row(split) else {
                return false;
            };
            let Some(lin) = q_lin(&row) else {
                return false;
            };
            if q_dec(path, &row).is_some() {
                return false;
            }
            let key = lin.canon();
            let mut yes_path = path.clone();
            yes_path.insert(
                key.clone(),
                PathAtom {
                    lin: lin.clone(),
                    holds: true,
                },
            );
            let mut no_path = path.clone();
            no_path.insert(key, PathAtom { lin, holds: false });
            check_q_tree_at(goal, yes, &yes_path) && check_q_tree_at(goal, no, &no_path)
        }
    }
}

pub fn check_q_tree(goal: &QGoal, tree: &Tree) -> bool {
    check_q_tree_at(goal, tree, &Path::new())
}

pub fn q_true() -> QC {
    QC::Le {
        a: Box::new(QE::Const { q: BigRat::zero() }),
        b: Box::new(QE::Const { q: BigRat::zero() }),
    }
}

pub fn q_subst_e(e: &QE, s: &IndexMap<String, QE>) -> QE {
    match e {
        QE::Var { name } => s.get(name).cloned().unwrap_or_else(|| e.clone()),
        QE::Const { .. } => e.clone(),
        QE::Mul { k, a } => QE::Mul {
            k: k.clone(),
            a: Box::new(q_subst_e(a, s)),
        },
        QE::If { c, then, els } => QE::If {
            c: Box::new(q_subst_c(c, s)),
            then: Box::new(q_subst_e(then, s)),
            els: Box::new(q_subst_e(els, s)),
        },
        QE::Add { a, b } => QE::Add {
            a: Box::new(q_subst_e(a, s)),
            b: Box::new(q_subst_e(b, s)),
        },
        QE::Sub { a, b } => QE::Sub {
            a: Box::new(q_subst_e(a, s)),
            b: Box::new(q_subst_e(b, s)),
        },
        QE::Min { a, b } => QE::Min {
            a: Box::new(q_subst_e(a, s)),
            b: Box::new(q_subst_e(b, s)),
        },
        QE::Max { a, b } => QE::Max {
            a: Box::new(q_subst_e(a, s)),
            b: Box::new(q_subst_e(b, s)),
        },
    }
}

pub fn q_subst_c(c: &QC, s: &IndexMap<String, QE>) -> QC {
    match c {
        QC::Not { x } => QC::Not {
            x: Box::new(q_subst_c(x, s)),
        },
        QC::And { a, b } => QC::And {
            a: Box::new(q_subst_c(a, s)),
            b: Box::new(q_subst_c(b, s)),
        },
        QC::Or { a, b } => QC::Or {
            a: Box::new(q_subst_c(a, s)),
            b: Box::new(q_subst_c(b, s)),
        },
        QC::Le { a, b } => QC::Le {
            a: Box::new(q_subst_e(a, s)),
            b: Box::new(q_subst_e(b, s)),
        },
        QC::Lt { a, b } => QC::Lt {
            a: Box::new(q_subst_e(a, s)),
            b: Box::new(q_subst_e(b, s)),
        },
        QC::Eq { a, b } => QC::Eq {
            a: Box::new(q_subst_e(a, s)),
            b: Box::new(q_subst_e(b, s)),
        },
    }
}

pub fn q_occurs_e(t: &QE, names: &[String]) -> bool {
    match t {
        QE::Var { name } => names.iter().any(|n| n == name),
        QE::Const { .. } => false,
        QE::Mul { a, .. } => q_occurs_e(a, names),
        QE::If { c, then, els } => {
            q_occurs_c(c, names) || q_occurs_e(then, names) || q_occurs_e(els, names)
        }
        QE::Add { a, b } | QE::Sub { a, b } | QE::Min { a, b } | QE::Max { a, b } => {
            q_occurs_e(a, names) || q_occurs_e(b, names)
        }
    }
}

pub fn q_occurs_c(t: &QC, names: &[String]) -> bool {
    match t {
        QC::Not { x } => q_occurs_c(x, names),
        QC::And { a, b } | QC::Or { a, b } => q_occurs_c(a, names) || q_occurs_c(b, names),
        QC::Le { a, b } | QC::Lt { a, b } | QC::Eq { a, b } => {
            q_occurs_e(a, names) || q_occurs_e(b, names)
        }
    }
}

pub fn q_obligations(m: &QMachine, laws: &[QLaw], law: &QLaw) -> QObligations {
    let pre = m.pre.clone().unwrap_or_else(q_true);
    let assume = m.assume.clone().unwrap_or_else(q_true);
    let start = QGoal {
        name: format!("{} @start", law.name),
        hyps: vec![
            pre.clone(),
            QC::Not {
                x: Box::new(q_subst_c(&law.holds, &m.state)),
            },
        ],
    };
    let mut step_hyps = vec![pre, assume];
    for l in laws {
        step_hyps.push(l.holds.clone());
    }
    step_hyps.push(QC::Not {
        x: Box::new(q_subst_c(&law.holds, &m.step)),
    });
    let step = QGoal {
        name: format!("{} @step", law.name),
        hyps: step_hyps,
    };
    QObligations { start, step }
}

pub fn check_q_machine(
    m: &QMachine,
    laws: &[QLaw],
    trees: &IndexMap<String, QTreePair>,
) -> bool {
    let mut assigned = m.inputs.clone();
    assigned.extend(m.state.keys().cloned());
    assigned.extend(m.step.keys().cloned());
    if m.pre.as_ref().is_some_and(|p| q_occurs_c(p, &assigned)) {
        return false;
    }
    laws.iter().all(|law| {
        let Some(t) = trees.get(&law.name) else {
            return false;
        };
        if q_occurs_c(&law.holds, &m.inputs) {
            return false;
        }
        let goals = q_obligations(m, laws, law);
        check_q_tree(&goals.start, &t.start) && check_q_tree(&goals.step, &t.step)
    })
}
