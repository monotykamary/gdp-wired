//! Exact, kernel-certifying linear arithmetic solver over `ℤ` and `ℚ` (safe-int and arbitrary-precision `BigInt`),
//! fast Farkas refutation pre-screen, and Fourier–Motzkin variable projection.
//!
//! 1:1 Rust port of `core/solver.ts` and `core/synth.ts`'s `projectLinear`, with exact safe-integer
//! bounds enforcement matching `core/check.ts` and Lean's `Cert.lean` / `Rationals.lean`.

use gdp_wired_ir::{
    BigConstraint, BigInt, BigLin, BigRat, BigStep, Constraint, E, Lin, SAFE_MAX, SAFE_MIN, Step,
    WorkBudget, ceil_div_i64, cmp_utf16, gcd_i64, is_safe_int, safe_add, safe_mul,
};
use indexmap::{IndexMap, IndexSet};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

/// Default maximum number of live rows kept per elimination round before returning `Unknown`.
pub const DEFAULT_MAX_ROWS: usize = 20_000;

/// Verdict of the safe-integer / rational linear arithmetic solver (`solve`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SolverVerdict {
    /// Refuted by a pruned, kernel-checkable derivation ending in `c > 0` (or `c >= 0` strict over `ℚ`).
    Refuted { steps: Vec<Step> },
    /// Satisfiable with a verified witness. Over `ℚ` (`integral == false`), `rational` holds the exact `BigRat` model.
    Sat {
        witness: IndexMap<String, i64>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        rational: Option<IndexMap<String, BigRat>>,
    },
    /// Elimination was inexact for `ℤ`, hit row/work budget, or exceeded safe integers (never a wrong answer).
    /// `point` carries floored rational coordinates as a branch-and-bound split hint when available.
    Unknown {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        point: Option<IndexMap<String, i64>>,
    },
}

/// Verdict of the arbitrary-precision `BigInt` solver (`solve_big`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum BigSolverVerdict {
    Refuted { steps: Vec<BigStep> },
    Sat { witness: IndexMap<String, BigInt> },
    Unknown,
}

// -------------------------------------------------------------------------------------------------
// Helper constructors
// -------------------------------------------------------------------------------------------------

/// `a <= b` as `a - b <= 0`.
pub fn le(a: &Lin, b: &Lin, label: Option<&str>) -> Constraint {
    let lbl = label
        .map(ToString::to_string)
        .unwrap_or_else(|| format!("{} <= {}", a.show(), b.show()));
    Constraint::new(a.sub(b), lbl)
}

/// Integer strict `a < b` as `a - b + 1 <= 0`.
pub fn lt(a: &Lin, b: &Lin, label: Option<&str>) -> Constraint {
    let lbl = label
        .map(ToString::to_string)
        .unwrap_or_else(|| format!("{} < {}", a.show(), b.show()));
    Constraint::new(a.sub(b).add(&Lin::k(1)), lbl)
}

/// Rational strict `a < b` as `a - b < 0` (`strict = true`).
pub fn lt_strict(a: &Lin, b: &Lin, label: Option<&str>) -> Constraint {
    let lbl = label
        .map(ToString::to_string)
        .unwrap_or_else(|| format!("{} < {}", a.show(), b.show()));
    Constraint::strict(a.sub(b), lbl)
}

/// `a = b` as `[a <= b, b <= a]`.
pub fn eq(a: &Lin, b: &Lin, label: Option<&str>) -> Vec<Constraint> {
    let lbl = label
        .map(ToString::to_string)
        .unwrap_or_else(|| format!("{} = {}", a.show(), b.show()));
    vec![le(a, b, Some(&lbl)), le(b, a, Some(&lbl))]
}

/// Naturality constraints `name >= 0` (i.e. `-name <= 0`) for each name.
pub fn nat(names: &[&str]) -> Vec<Constraint> {
    let zero = Lin::k(0);
    names
        .iter()
        .map(|&name| le(&zero, &Lin::v(name), Some(&format!("{name} >= 0"))))
        .collect()
}

/// Integer negation: `not (lin <= 0)` is `1 - lin <= 0`.
pub fn negate(c: &Constraint) -> Constraint {
    Constraint::new(
        Lin::k(1).add(&c.lin.scale(-1)),
        format!("not ({})", c.label),
    )
}

/// Rational negation: `not (lin <= 0)` is `-lin < 0`, and `not (lin < 0)` is `-lin <= 0`.
pub fn negate_q(c: &Constraint) -> Constraint {
    Constraint {
        lin: c.lin.scale(-1),
        label: format!("not ({})", c.label),
        src: None,
        strict: !c.strict,
    }
}

/// Converts a purely linear `E` term (`var`, `const`, `add`, `mul`) into a safe-integer `Lin`.
pub fn lin_of_e(e: &E) -> Option<Lin> {
    match e {
        E::Var { name } => Some(Lin::v(name.as_str())),
        E::Const { value } => {
            if *value > SAFE_MAX as u64 {
                None
            } else {
                Some(Lin::k(*value as i64))
            }
        }
        E::Add { a, b } => {
            let la = lin_of_e(a)?;
            let lb = lin_of_e(b)?;
            la.checked_add(&lb)
        }
        E::Mul { k, a } => {
            if *k > SAFE_MAX as u64 {
                return None;
            }
            let la = lin_of_e(a)?;
            la.checked_scale(*k as i64)
        }
        E::Sub { .. }
        | E::Prod { .. }
        | E::Min { .. }
        | E::Max { .. }
        | E::If { .. }
        | E::Get { .. }
        | E::Tup { .. }
        | E::Proj { .. } => None,
    }
}

/// Substitutes each variable present in `map` with its linear form inside `lin`.
pub fn subst_lin(lin: &Lin, map: &IndexMap<String, Lin>) -> Lin {
    let mut out = Lin::zero();
    for (x, c) in lin.iter_js_order() {
        if x != "1" {
            if let Some(rep) = map.get(x) {
                out = out.add(&rep.scale(c));
                continue;
            }
        }
        let mut single = IndexMap::new();
        single.insert(x.to_string(), c);
        out = out.add(&Lin { terms: single });
    }
    out
}

/// `BigConstraint` helper constructors.
pub fn big_le(a: &BigLin, b: &BigLin, label: Option<&str>) -> BigConstraint {
    let lbl = label
        .map(ToString::to_string)
        .unwrap_or_else(|| format!("{} <= {}", a.canon(), b.canon()));
    BigConstraint::new(a.sub(b), lbl)
}

pub fn big_lt(a: &BigLin, b: &BigLin, label: Option<&str>) -> BigConstraint {
    let lbl = label
        .map(ToString::to_string)
        .unwrap_or_else(|| format!("{} < {}", a.canon(), b.canon()));
    BigConstraint::new(a.sub(b).add(&BigLin::k(BigInt::one())), lbl)
}

pub fn big_eq(a: &BigLin, b: &BigLin, label: Option<&str>) -> Vec<BigConstraint> {
    let lbl = label
        .map(ToString::to_string)
        .unwrap_or_else(|| format!("{} = {}", a.canon(), b.canon()));
    vec![big_le(a, b, Some(&lbl)), big_le(b, a, Some(&lbl))]
}

pub fn big_nat(names: &[&str]) -> Vec<BigConstraint> {
    let zero = BigLin::zero();
    names
        .iter()
        .map(|&name| big_le(&zero, &BigLin::v(name), Some(&format!("{name} >= 0"))))
        .collect()
}

pub fn big_negate(c: &BigConstraint) -> BigConstraint {
    BigConstraint::new(
        BigLin::k(BigInt::one()).add(&c.lin.scale(&BigInt::from(-1i64))),
        format!("not ({})", c.label),
    )
}

// -------------------------------------------------------------------------------------------------
// Internal arithmetic & canonicalization helpers
// -------------------------------------------------------------------------------------------------

fn normalize_lin(lin: &Lin) -> Option<Lin> {
    let mut terms = IndexMap::new();
    for (k, v) in lin.iter_js_order() {
        if !is_safe_int(v) {
            return None;
        }
        if v != 0 {
            terms.insert(k.to_string(), v);
        }
    }
    Some(Lin { terms })
}

fn checked_combine(la: &Lin, ma: i64, lb: &Lin, mb: i64) -> Option<Lin> {
    if !is_safe_int(ma) || !is_safe_int(mb) || ma <= 0 || mb <= 0 {
        return None;
    }
    let mut out = IndexMap::new();
    for (k, v) in la.iter_js_order() {
        if v == 0 {
            continue;
        }
        let p = safe_mul(ma, v)?;
        if p != 0 {
            out.insert(k.to_string(), p);
        }
    }
    for (k, v) in lb.iter_js_order() {
        if v == 0 {
            continue;
        }
        let p = safe_mul(mb, v)?;
        let cur = out.get(k).copied().unwrap_or(0);
        let sum = safe_add(cur, p)?;
        out.insert(k.to_string(), sum);
    }
    out.retain(|_, v| *v != 0);
    Some(Lin { terms: out })
}

fn lin_key(lin: &Lin) -> Vec<(String, i64)> {
    let mut entries: Vec<(String, i64)> = lin
        .terms
        .iter()
        .filter(|(_, &c)| c != 0)
        .map(|(k, &c)| (k.clone(), c))
        .collect();
    entries.sort_by(|a, b| cmp_utf16(&a.0, &b.0));
    entries
}

fn lin_neg_key(lin: &Lin) -> Vec<(String, i64)> {
    let mut entries: Vec<(String, i64)> = lin
        .terms
        .iter()
        .filter(|(_, &c)| c != 0)
        .map(|(k, &c)| (k.clone(), -c))
        .collect();
    entries.sort_by(|a, b| cmp_utf16(&a.0, &b.0));
    entries
}

fn lin_var_sig(lin: &Lin) -> Vec<(String, i64)> {
    let mut entries: Vec<(String, i64)> = lin
        .terms
        .iter()
        .filter(|(k, &c)| k.as_str() != "1" && c != 0)
        .map(|(k, &c)| (k.clone(), c))
        .collect();
    entries.sort_by(|a, b| cmp_utf16(&a.0, &b.0));
    entries
}

fn is_lin_contra(lin: &Lin, strict: bool) -> bool {
    let no_vars = lin.terms.iter().all(|(k, &c)| k == "1" || c == 0);
    if !no_vars {
        return false;
    }
    let c = lin.constant();
    c > 0 || (strict && c >= 0)
}

fn eval_lin_rat(lin: &Lin, at: &IndexMap<String, BigRat>) -> BigRat {
    let mut sum = BigRat::zero();
    for (k, c) in lin.iter_js_order() {
        if c == 0 {
            continue;
        }
        let coeff = BigRat::from_int(c);
        if k == "1" {
            sum = sum.add(&coeff);
        } else if let Some(val) = at.get(k) {
            sum = sum.add(&coeff.mul(val));
        }
    }
    sum
}

fn eval_lin_rat_excluding(lin: &Lin, exclude: &str, at: &IndexMap<String, BigRat>) -> BigRat {
    let mut sum = BigRat::zero();
    for (k, c) in lin.iter_js_order() {
        if c == 0 || k == exclude {
            continue;
        }
        let coeff = BigRat::from_int(c);
        if k == "1" {
            sum = sum.add(&coeff);
        } else if let Some(val) = at.get(k) {
            sum = sum.add(&coeff.mul(val));
        }
    }
    sum
}

fn prune_steps(steps: &[Step], last: usize) -> Vec<Step> {
    let mut keep = vec![false; steps.len()];
    let mut stack = vec![last];
    while let Some(i) = stack.pop() {
        if keep[i] {
            continue;
        }
        keep[i] = true;
        match steps[i] {
            Step::Input { .. } => {}
            Step::Combine { a, b, .. } => {
                stack.push(a);
                stack.push(b);
            }
            Step::Cut { of, .. } => {
                stack.push(of);
            }
        }
    }
    let mut remap = vec![0usize; steps.len()];
    let mut order = Vec::new();
    for (old, &kept) in keep.iter().enumerate() {
        if kept {
            remap[old] = order.len();
            order.push(old);
        }
    }
    order
        .into_iter()
        .map(|old| match steps[old] {
            Step::Input { index } => Step::Input { index },
            Step::Combine { a, b, ma, mb } => Step::Combine {
                a: remap[a],
                b: remap[b],
                ma,
                mb,
            },
            Step::Cut { of, g } => Step::Cut { of: remap[of], g },
        })
        .collect()
}

// -------------------------------------------------------------------------------------------------
// Safe-integer & Rational Fourier–Motzkin solver (`solve`)
// -------------------------------------------------------------------------------------------------

/// Solves a conjunction of linear constraints (`lin <= 0`, or `lin < 0` when `!integral && strict`)
/// using exact Fourier–Motzkin elimination with unit-equality substitution, Omega exact shadow
/// ordering, and Gomory-style integer GCD cuts (`Step::Cut`, when `integral == true`).
pub fn solve(constraints: &[Constraint], integral: bool, budget: &mut WorkBudget) -> SolverVerdict {
    solve_with_max_rows(constraints, DEFAULT_MAX_ROWS, integral, budget)
}

/// Same as [`solve`], with an explicit per-round `max_rows` limit.
pub fn solve_with_max_rows(
    constraints: &[Constraint],
    max_rows: usize,
    integral: bool,
    budget: &mut WorkBudget,
) -> SolverVerdict {
    if budget.exhausted() || !budget.charge(constraints.len() as u64) {
        return SolverVerdict::Unknown { point: None };
    }
    if constraints.is_empty() {
        return SolverVerdict::Sat {
            witness: IndexMap::new(),
            rational: (!integral).then(IndexMap::new),
        };
    }

    let mut steps: Vec<Step> = Vec::with_capacity(constraints.len() * 2);
    let mut lins: Vec<Lin> = Vec::with_capacity(constraints.len() * 2);
    let mut stricts: Vec<bool> = Vec::with_capacity(constraints.len() * 2);
    let mut contra_cache: Vec<bool> = Vec::with_capacity(constraints.len() * 2);

    let push_row = |steps: &mut Vec<Step>,
                    lins: &mut Vec<Lin>,
                    stricts: &mut Vec<bool>,
                    contra_cache: &mut Vec<bool>,
                    step: Step,
                    lin: Lin,
                    strict: bool|
     -> usize {
        let is_c = is_lin_contra(&lin, strict);
        steps.push(step);
        lins.push(lin);
        stricts.push(strict);
        contra_cache.push(is_c);
        lins.len() - 1
    };

    let tighten = |index: usize,
                   integral: bool,
                   steps: &mut Vec<Step>,
                   lins: &mut Vec<Lin>,
                   stricts: &mut Vec<bool>,
                   contra_cache: &mut Vec<bool>|
     -> usize {
        if !integral {
            return index;
        }
        let lin = &lins[index];
        let mut g: i64 = 0;
        for (k, &v) in &lin.terms {
            if k != "1" && v != 0 {
                g = gcd_i64(g, v);
                if g == 1 {
                    return index;
                }
            }
        }
        if g <= 1 {
            return index;
        }
        let mut cut_terms = IndexMap::new();
        for (k, v) in lin.iter_js_order() {
            if k != "1" && v != 0 {
                cut_terms.insert(k.to_string(), v / g);
            }
        }
        let c = ceil_div_i64(lin.constant(), g);
        if c != 0 {
            cut_terms.insert("1".to_string(), c);
        }
        push_row(
            steps,
            lins,
            stricts,
            contra_cache,
            Step::Cut { of: index, g },
            Lin { terms: cut_terms },
            false,
        )
    };

    let mut rows: Vec<usize> = Vec::with_capacity(constraints.len());
    for (index, c) in constraints.iter().enumerate() {
        let Some(norm) = normalize_lin(&c.lin) else {
            return SolverVerdict::Unknown { point: None };
        };
        let r = push_row(
            &mut steps,
            &mut lins,
            &mut stricts,
            &mut contra_cache,
            Step::Input { index },
            norm,
            !integral && c.strict,
        );
        let t = tighten(
            r,
            integral,
            &mut steps,
            &mut lins,
            &mut stricts,
            &mut contra_cache,
        );
        if contra_cache[t] {
            return SolverVerdict::Refuted {
                steps: prune_steps(&steps, t),
            };
        }
        rows.push(t);
    }

    let mut eliminated: Vec<(String, Vec<usize>)> = Vec::new();
    let mut keys_cache: Vec<Option<Vec<(String, i64)>>> = Vec::new();
    let mut neg_keys_cache: Vec<Option<Vec<(String, i64)>>> = Vec::new();

    // Phase 1: Exact unit-equality substitution (`r` and `-r` with a ±1 variable).
    loop {
        if let Some(&found) = rows.iter().find(|&&r| contra_cache[r]) {
            return SolverVerdict::Refuted {
                steps: prune_steps(&steps, found),
            };
        }
        if budget.exhausted() {
            return SolverVerdict::Unknown { point: None };
        }
        if keys_cache.len() < lins.len() {
            keys_cache.resize(lins.len(), None);
            neg_keys_cache.resize(lins.len(), None);
        }
        let mut by_key: HashMap<Vec<(String, i64)>, usize> = HashMap::with_capacity(rows.len());
        for &r in &rows {
            let k = keys_cache[r].get_or_insert_with(|| lin_key(&lins[r]));
            by_key.insert(k.clone(), r);
        }

        let mut picked: Option<(String, usize, usize)> = None;
        for &r in &rows {
            if stricts[r] {
                continue;
            }
            let nk = neg_keys_cache[r].get_or_insert_with(|| lin_neg_key(&lins[r]));
            let Some(&neg) = by_key.get(nk) else {
                continue;
            };
            if neg == r || stricts[neg] {
                continue;
            }
            let unit_var = lins[r]
                .iter_js_order()
                .find(|&(name, c)| name != "1" && c.abs() == 1)
                .map(|(name, c)| (name.to_string(), c));
            let Some((x, cx)) = unit_var else {
                continue;
            };
            let (up, down) = if cx == 1 { (r, neg) } else { (neg, r) };
            picked = Some((x, up, down));
            break;
        }

        let Some((x, up, down)) = picked else {
            break;
        };

        let mut next = Vec::with_capacity(rows.len());
        for &o in &rows {
            if o == up || o == down {
                continue;
            }
            let c = lins[o].get(&x);
            if c == 0 {
                next.push(o);
                continue;
            }
            if !budget.charge(1) {
                return SolverVerdict::Unknown { point: None };
            }
            let target = if c > 0 { down } else { up };
            let mb = c.abs();
            let Some(combined_lin) = checked_combine(&lins[o], 1, &lins[target], mb) else {
                return if !integral {
                    facial_fallback(constraints, budget)
                } else {
                    SolverVerdict::Unknown { point: None }
                };
            };
            let is_strict = stricts[o];
            let r_comb = push_row(
                &mut steps,
                &mut lins,
                &mut stricts,
                &mut contra_cache,
                Step::Combine {
                    a: o,
                    b: target,
                    ma: 1,
                    mb,
                },
                combined_lin,
                is_strict,
            );
            let t = tighten(
                r_comb,
                integral,
                &mut steps,
                &mut lins,
                &mut stricts,
                &mut contra_cache,
            );
            if contra_cache[t] {
                return SolverVerdict::Refuted {
                    steps: prune_steps(&steps, t),
                };
            }
            next.push(t);
        }
        eliminated.push((x, vec![up, down]));
        rows = next;
    }

    // Phase 2: Fourier–Motzkin elimination preferring exact-shadow variables and minimal pair count.
    let mut sigs_cache: Vec<Option<Vec<(String, i64)>>> = Vec::new();
    loop {
        if let Some(&found) = rows.iter().find(|&&r| contra_cache[r]) {
            return SolverVerdict::Refuted {
                steps: prune_steps(&steps, found),
            };
        }
        if budget.exhausted() {
            return SolverVerdict::Unknown { point: None };
        }

        struct VarEntry {
            pos: Vec<usize>,
            neg: Vec<usize>,
            pos_unit: bool,
            neg_unit: bool,
        }
        let mut index: IndexMap<String, VarEntry> = IndexMap::new();
        for &r in &rows {
            for (x, c) in lins[r].iter_js_order() {
                if x == "1" || c == 0 {
                    continue;
                }
                let entry = index.entry(x.to_string()).or_insert_with(|| VarEntry {
                    pos: Vec::new(),
                    neg: Vec::new(),
                    pos_unit: true,
                    neg_unit: true,
                });
                if c > 0 {
                    entry.pos.push(r);
                    entry.pos_unit &= c == 1;
                } else {
                    entry.neg.push(r);
                    entry.neg_unit &= c == -1;
                }
            }
        }
        if index.is_empty() {
            break;
        }

        type ElimChoice = (String, Vec<usize>, Vec<usize>, bool, isize);
        let mut choice: Option<ElimChoice> = None;
        for (x, e) in index {
            let is_exact = e.pos_unit || e.neg_unit;
            let size = (e.pos.len() as isize) * (e.neg.len() as isize)
                - (e.pos.len() as isize)
                - (e.neg.len() as isize);
            let better = match &choice {
                None => true,
                Some((_, _, _, prev_exact, prev_size)) => {
                    (is_exact && !*prev_exact) || (is_exact == *prev_exact && size < *prev_size)
                }
            };
            if better {
                choice = Some((x, e.pos, e.neg, is_exact, size));
            }
        }
        let Some((x, pos, neg, _is_exact, _size)) = choice else {
            break;
        };

        let pairs = pos.len().saturating_mul(neg.len());
        if pairs > 5usize.saturating_mul(max_rows) {
            return if !integral {
                facial_fallback(constraints, budget)
            } else {
                SolverVerdict::Unknown { point: None }
            };
        }

        let mut bounds = Vec::with_capacity(pos.len() + neg.len());
        bounds.extend_from_slice(&pos);
        bounds.extend_from_slice(&neg);
        eliminated.push((x.clone(), bounds));

        let mut next: Vec<usize> = rows
            .iter()
            .copied()
            .filter(|&r| lins[r].get(&x) == 0)
            .collect();

        for &p in &pos {
            for &n in &neg {
                if !budget.charge(1) {
                    return SolverVerdict::Unknown { point: None };
                }
                let a = lins[p].get(&x);
                let b = -lins[n].get(&x);
                let g = gcd_i64(a, b);
                let ma = b / g;
                let mb = a / g;
                let Some(combined_lin) = checked_combine(&lins[p], ma, &lins[n], mb) else {
                    return if !integral {
                        facial_fallback(constraints, budget)
                    } else {
                        SolverVerdict::Unknown { point: None }
                    };
                };
                let is_strict = stricts[p] || stricts[n];
                let r_comb = push_row(
                    &mut steps,
                    &mut lins,
                    &mut stricts,
                    &mut contra_cache,
                    Step::Combine { a: p, b: n, ma, mb },
                    combined_lin,
                    is_strict,
                );
                let t = tighten(
                    r_comb,
                    integral,
                    &mut steps,
                    &mut lins,
                    &mut stricts,
                    &mut contra_cache,
                );
                if contra_cache[t] {
                    return SolverVerdict::Refuted {
                        steps: prune_steps(&steps, t),
                    };
                }
                next.push(t);
            }
        }

        if sigs_cache.len() < lins.len() {
            sigs_cache.resize(lins.len(), None);
        }
        let mut best: IndexMap<Vec<(String, i64)>, usize> = IndexMap::with_capacity(next.len());
        for r in next {
            let sig = sigs_cache[r].get_or_insert_with(|| lin_var_sig(&lins[r]));
            if sig.is_empty() && !contra_cache[r] {
                continue;
            }
            match best.get_mut(sig) {
                None => {
                    best.insert(sig.clone(), r);
                }
                Some(seen) => {
                    let seen_c = lins[*seen].constant();
                    let cur_c = lins[r].constant();
                    if seen_c < cur_c || (stricts[r] && !stricts[*seen] && seen_c == cur_c) {
                        *seen = r;
                    }
                }
            }
        }
        rows = best.into_values().collect();
        if rows.len() > max_rows {
            return if !integral {
                facial_fallback(constraints, budget)
            } else {
                SolverVerdict::Unknown { point: None }
            };
        }
    }

    if let Some(&found) = rows.iter().find(|&&r| contra_cache[r]) {
        return SolverVerdict::Refuted {
            steps: prune_steps(&steps, found),
        };
    }

    if !integral {
        let sat_q = sat_over_q(constraints, &eliminated, &lins, &stricts);
        return if matches!(sat_q, SolverVerdict::Unknown { .. }) {
            facial_fallback(constraints, budget)
        } else {
            sat_q
        };
    }

    // Back-substitution over ℤ (last eliminated first).
    let mut point: IndexMap<String, i64> = IndexMap::new();
    let mut witness_safe = true;
    for (x, bounds) in eliminated.iter().rev() {
        let mut lower: Option<BigInt> = None;
        let mut upper: Option<BigInt> = None;
        for &r in bounds {
            let lin = &lins[r];
            let a = BigInt::from(lin.get(x));
            let mut rest = BigInt::zero();
            for (k, c) in lin.iter_js_order() {
                if k == x || c == 0 {
                    continue;
                }
                let val = if k == "1" {
                    BigInt::one()
                } else {
                    BigInt::from(point.get(k).copied().unwrap_or(0))
                };
                rest = &rest + &(&BigInt::from(c) * &val);
            }
            if a.is_positive() {
                let b = (-&rest).floor_div(&a);
                if upper.as_ref().is_none_or(|u| &b < u) {
                    upper = Some(b);
                }
            } else {
                let neg_a = -&a;
                let b = rest.ceil_div(&neg_a);
                if lower.as_ref().is_none_or(|l| &b > l) {
                    lower = Some(b);
                }
            }
        }
        let chosen = match lower {
            None => match upper {
                Some(u) if u.is_negative() => u,
                _ => BigInt::zero(),
            },
            Some(l) => l,
        };
        match chosen.to_i64() {
            Some(v) if is_safe_int(v) => {
                point.insert(x.clone(), v);
            }
            _ => {
                witness_safe = false;
                point.insert(x.clone(), 0);
            }
        }
    }
    for c in constraints {
        for k in c.lin.vars() {
            point.entry(k.to_string()).or_insert(0);
        }
    }

    if witness_safe && replay_witness(constraints, &point) {
        return SolverVerdict::Sat {
            witness: point,
            rational: None,
        };
    }

    // Elimination was inexact for ℤ: try Tier-3 LLL cuts/branching fallback before returning Unknown.
    if let Some(verdict) = crate::lll_branch::lll_fallback_solve(constraints, budget) {
        return verdict;
    }
    let hint = rational_hint(constraints, &eliminated, &lins);
    SolverVerdict::Unknown { point: Some(hint) }
}

fn facial_fallback(constraints: &[Constraint], budget: &mut WorkBudget) -> SolverVerdict {
    if budget.exhausted() {
        return SolverVerdict::Unknown { point: None };
    }
    let opts = crate::facial_lp::FacialLpOptions::default();
    match crate::facial_lp::solve_facial_lp(constraints, &opts, budget) {
        crate::facial_lp::FacialLpVerdict::Refuted { steps, .. } => {
            SolverVerdict::Refuted { steps }
        }
        crate::facial_lp::FacialLpVerdict::Sat {
            witness, rational, ..
        } => SolverVerdict::Sat {
            witness,
            rational: Some(rational),
        },
        crate::facial_lp::FacialLpVerdict::Unknown { .. } => {
            SolverVerdict::Unknown { point: None }
        }
    }
}

fn facial_big_fallback(constraints: &[BigConstraint], budget: &mut WorkBudget) -> BigSolverVerdict {
    if budget.exhausted() {
        return BigSolverVerdict::Unknown;
    }
    let opts = crate::facial_lp::FacialLpOptions::default();
    match crate::facial_lp::solve_facial_lp_big(constraints, &opts, budget) {
        crate::facial_lp::BigFacialLpVerdict::Refuted { steps, .. } => {
            BigSolverVerdict::Refuted { steps }
        }
        crate::facial_lp::BigFacialLpVerdict::Sat { witness, .. } => {
            BigSolverVerdict::Sat { witness }
        }
        crate::facial_lp::BigFacialLpVerdict::Unknown { .. } => BigSolverVerdict::Unknown,
    }
}

fn rational_hint(
    constraints: &[Constraint],
    eliminated: &[(String, Vec<usize>)],
    lins: &[Lin],
) -> IndexMap<String, i64> {
    let mut at: IndexMap<String, BigRat> = IndexMap::new();
    for (x, bounds) in eliminated.iter().rev() {
        let mut lower: Option<BigRat> = None;
        let mut upper: Option<BigRat> = None;
        for &r in bounds {
            let lin = &lins[r];
            let a = lin.get(x);
            let rest = eval_lin_rat_excluding(lin, x, &at);
            let b = rest.neg().div(&BigRat::from_int(a));
            if a > 0 {
                if upper.as_ref().is_none_or(|u| &b < u) {
                    upper = Some(b);
                }
            } else if lower.as_ref().is_none_or(|l| &b > l) {
                lower = Some(b);
            }
        }
        let val = match lower {
            None => match upper {
                Some(u) if u.is_negative() => u,
                _ => BigRat::zero(),
            },
            Some(l) => l,
        };
        at.insert(x.clone(), val);
    }
    for c in constraints {
        for k in c.lin.vars() {
            at.entry(k.to_string()).or_insert_with(BigRat::zero);
        }
    }
    let mut hint = IndexMap::new();
    for (k, q) in at {
        let fl = q.num.floor_div(&q.den);
        if let Some(v) = fl.to_i64() {
            if is_safe_int(v) {
                hint.insert(k, v);
            }
        }
    }
    hint
}

fn sat_over_q(
    constraints: &[Constraint],
    eliminated: &[(String, Vec<usize>)],
    lins: &[Lin],
    stricts: &[bool],
) -> SolverVerdict {
    let mut at: IndexMap<String, BigRat> = IndexMap::new();
    let q0 = BigRat::zero();
    let q1 = BigRat::one();
    let q2 = BigRat::from_int(2i64);

    for (x, bounds) in eliminated.iter().rev() {
        let mut lo: Option<(BigRat, bool)> = None;
        let mut hi: Option<(BigRat, bool)> = None;
        for &r in bounds {
            let lin = &lins[r];
            let a = lin.get(x);
            let rest = eval_lin_rat_excluding(lin, x, &at);
            let b = rest.neg().div(&BigRat::from_int(a));
            let strict = stricts[r];
            if a > 0 {
                let replace = match &hi {
                    None => true,
                    Some((hv, _)) => &b < hv || (&b == hv && strict),
                };
                if replace {
                    hi = Some((b, strict));
                }
            } else {
                let replace = match &lo {
                    None => true,
                    Some((lv, _)) => &b > lv || (&b == lv && strict),
                };
                if replace {
                    lo = Some((b, strict));
                }
            }
        }
        let fits = |v: &BigRat| -> bool {
            let lo_ok = match &lo {
                None => true,
                Some((lv, strict)) => v > lv || (!*strict && v == lv),
            };
            let hi_ok = match &hi {
                None => true,
                Some((hv, strict)) => v < hv || (!*strict && v == hv),
            };
            lo_ok && hi_ok
        };
        let rat_floor = |v: &BigRat| BigRat::from_int(v.num.floor_div(&v.den));

        let mut tries: Vec<BigRat> = vec![q0.clone()];
        if let Some((lv, _)) = &lo {
            let fl = rat_floor(lv);
            tries.push(fl.clone());
            tries.push(fl.add(&q1));
        }
        if let Some((hv, _)) = &hi {
            let fl = rat_floor(hv);
            tries.push(fl.clone());
            tries.push(fl.sub(&q1));
        }

        let chosen = tries.into_iter().find(|t| fits(t)).unwrap_or_else(|| {
            match (&lo, &hi) {
                (Some((lv, _)), Some((hv, _))) => lv.add(hv).div(&q2),
                (Some((lv, _)), None) => lv.add(&q1),
                (None, Some((hv, _))) => hv.sub(&q1),
                (None, None) => q0.clone(),
            }
        });
        at.insert(x.clone(), chosen);
    }

    for c in constraints {
        for k in c.lin.vars() {
            at.entry(k.to_string()).or_insert_with(BigRat::zero);
        }
    }

    if !replay_witness_rat(constraints, &at) {
        return SolverVerdict::Unknown { point: None };
    }

    let mut witness = IndexMap::with_capacity(at.len());
    for (k, v) in &at {
        let approx = v
            .num
            .floor_div(&v.den)
            .to_i64()
            .map(|n| n.clamp(SAFE_MIN, SAFE_MAX))
            .unwrap_or(0);
        witness.insert(k.clone(), approx);
    }

    SolverVerdict::Sat {
        witness,
        rational: Some(at),
    }
}

// -------------------------------------------------------------------------------------------------
// Fast Farkas float simplex pre-screen (`refute_fast` & `refute_fast_big`)
// -------------------------------------------------------------------------------------------------

/// Bland's minimum-ratio leaving row selection on a dense `f64` simplex tableau `T` of shape `r_count x (cols + 1)`.
pub(crate) fn ratio_row(
    t: &[f64],
    r_count: usize,
    stride: usize,
    basis: &[usize],
    enter: usize,
    cols: usize,
    eps: f64,
) -> (Option<usize>, f64) {
    let mut leave: Option<usize> = None;
    let mut best = f64::INFINITY;
    for r in 0..r_count {
        let a = t[r * stride + enter];
        if a > eps {
            let ratio = t[r * stride + cols] / a;
            let better = match leave {
                None => true,
                Some(prev) => {
                    ratio < best - eps
                        || ((ratio - best).abs() <= eps && basis[r] < basis[prev])
                }
            };
            if better {
                best = ratio;
                leave = Some(r);
            }
        }
    }
    (leave, best)
}

/// Pivots dense `f64` simplex tableau `T` and optional reduced-cost row `z`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn pivot_tableau(
    t: &mut [f64],
    z: Option<&mut [f64]>,
    r_count: usize,
    stride: usize,
    basis: &mut [usize],
    leave: usize,
    enter: usize,
    cols: usize,
) {
    let p_off = leave * stride;
    let pv = t[p_off + enter];
    for j in 0..=cols {
        t[p_off + j] /= pv;
    }
    for r in 0..r_count {
        if r == leave {
            continue;
        }
        let r_off = r * stride;
        let f = t[r_off + enter];
        if f != 0.0 {
            for j in 0..=cols {
                let p_val = t[p_off + j];
                t[r_off + j] -= f * p_val;
            }
        }
    }
    if let Some(z_row) = z {
        let f = z_row[enter];
        if f != 0.0 {
            for j in 0..=cols {
                z_row[j] -= f * t[p_off + j];
            }
        }
    }
    basis[leave] = enter;
}

/// Fast Farkas pre-screen + bounded exact elimination on the active support rows.
/// Returns `Some(steps)` if a kernel-valid refutation is found, else `None`.
pub fn refute_fast(constraints: &[Constraint], budget: &mut WorkBudget) -> Option<Vec<Step>> {
    refute_fast_with_opts(constraints, 2_000, true, budget)
}

/// Same as [`refute_fast`], allowing custom `max_rows` and `integral` mode.
pub fn refute_fast_with_opts(
    constraints: &[Constraint],
    max_rows: usize,
    integral: bool,
    budget: &mut WorkBudget,
) -> Option<Vec<Step>> {
    let m = constraints.len();
    if m == 0 || budget.exhausted() {
        return None;
    }

    // Immediate O(m) trivial contradiction check.
    for (i, c) in constraints.iter().enumerate() {
        if c.lin.is_exact() && is_lin_contra(&c.lin, !integral && c.strict) {
            return Some(vec![Step::Input { index: i }]);
        }
    }

    let mut names_set: IndexSet<String> = IndexSet::new();
    for c in constraints {
        for k in c.lin.vars() {
            if c.lin.get(k) != 0 {
                names_set.insert(k.to_string());
            }
        }
    }
    let n = names_set.len();
    if m > max_rows || n > max_rows {
        return None;
    }

    let r_count = n + 1;
    let cols = m + r_count;
    let stride = cols + 1;
    let mut t = vec![0.0f64; r_count * stride];
    for (i, c) in constraints.iter().enumerate() {
        for (k, v) in c.lin.iter_js_order() {
            if v == 0 {
                continue;
            }
            if k == "1" {
                t[n * stride + i] = v as f64;
            } else if let Some(row_idx) = names_set.get_index_of(k) {
                t[row_idx * stride + i] = v as f64;
            }
        }
    }
    // Normalize each row by its max absolute entry (> 1.0) so large constants (up to 2^53)
    // keep Farkas multipliers O(1) instead of underflowing `eps`.
    for r in 0..r_count {
        let mut row_max = 0.0f64;
        for j in 0..m {
            let a = t[r * stride + j].abs();
            if a > row_max {
                row_max = a;
            }
        }
        if row_max > 1.0 {
            for j in 0..m {
                t[r * stride + j] /= row_max;
            }
        }
    }
    t[n * stride + cols] = 1.0;
    for r in 0..r_count {
        t[r * stride + (m + r)] = 1.0;
    }
    let mut basis: Vec<usize> = (0..r_count).map(|r| m + r).collect();
    let mut z = vec![0.0f64; stride];
    for r in 0..r_count {
        for j in 0..m {
            z[j] -= t[r * stride + j];
        }
        z[cols] -= t[r * stride + cols];
    }

    let eps = 1e-9;
    let max_iters = 50 * (r_count + m);
    let cell_work = 1 + ((r_count * cols) >> 8) as u64;
    for _ in 0..max_iters {
        if !budget.charge(cell_work) {
            return None;
        }
        let enter = (0..cols).find(|&j| z[j] < -eps);
        let Some(enter) = enter else {
            break;
        };
        let (leave, _) = ratio_row(&t, r_count, stride, &basis, enter, cols, eps);
        let leave = leave?;
        pivot_tableau(
            &mut t,
            Some(&mut z),
            r_count,
            stride,
            &mut basis,
            leave,
            enter,
            cols,
        );
    }

    if -z[cols] > 1e-7 {
        return None;
    }
    let mut support: Vec<usize> = Vec::new();
    for r in 0..r_count {
        if basis[r] < m && t[r * stride + cols] > eps {
            support.push(basis[r]);
        }
    }
    if support.is_empty() {
        return None;
    }
    support.sort_unstable();
    support.dedup();
    let sub_cs: Vec<Constraint> = support.iter().map(|&i| constraints[i].clone()).collect();
    match solve_with_max_rows(&sub_cs, DEFAULT_MAX_ROWS, integral, budget) {
        SolverVerdict::Refuted { steps } => Some(
            steps
                .into_iter()
                .map(|st| match st {
                    Step::Input { index } => Step::Input {
                        index: support[index],
                    },
                    other => other,
                })
                .collect(),
        ),
        _ => None,
    }
}

// -------------------------------------------------------------------------------------------------
// Arbitrary-precision `BigInt` solver (`solve_big` & `refute_fast_big`)
// -------------------------------------------------------------------------------------------------

fn normalize_big_lin(lin: &BigLin) -> BigLin {
    let mut terms = IndexMap::new();
    for (k, v) in lin.iter_js_order() {
        if !v.is_zero() {
            terms.insert(k.to_string(), v.clone());
        }
    }
    BigLin { terms }
}

fn big_combine(la: &BigLin, ma: &BigInt, lb: &BigLin, mb: &BigInt) -> BigLin {
    let mut out = IndexMap::new();
    for (k, v) in la.iter_js_order() {
        if !v.is_zero() {
            let p = v * ma;
            if !p.is_zero() {
                out.insert(k.to_string(), p);
            }
        }
    }
    for (k, v) in lb.iter_js_order() {
        if !v.is_zero() {
            let p = v * mb;
            let cur = out.get(k).cloned().unwrap_or_else(BigInt::zero);
            let s = &cur + &p;
            out.insert(k.to_string(), s);
        }
    }
    out.retain(|_, v| !v.is_zero());
    BigLin { terms: out }
}

fn big_lin_key(lin: &BigLin) -> Vec<(String, BigInt)> {
    let mut entries: Vec<(String, BigInt)> = lin
        .terms
        .iter()
        .filter(|(_, c)| !c.is_zero())
        .map(|(k, c)| (k.clone(), c.clone()))
        .collect();
    entries.sort_by(|a, b| cmp_utf16(&a.0, &b.0));
    entries
}

fn big_lin_neg_key(lin: &BigLin) -> Vec<(String, BigInt)> {
    let mut entries: Vec<(String, BigInt)> = lin
        .terms
        .iter()
        .filter(|(_, c)| !c.is_zero())
        .map(|(k, c)| (k.clone(), -c))
        .collect();
    entries.sort_by(|a, b| cmp_utf16(&a.0, &b.0));
    entries
}

fn big_lin_var_sig(lin: &BigLin) -> Vec<(String, BigInt)> {
    let mut entries: Vec<(String, BigInt)> = lin
        .terms
        .iter()
        .filter(|(k, c)| k.as_str() != "1" && !c.is_zero())
        .map(|(k, c)| (k.clone(), c.clone()))
        .collect();
    entries.sort_by(|a, b| cmp_utf16(&a.0, &b.0));
    entries
}

fn is_big_lin_contra(lin: &BigLin, strict: bool) -> bool {
    let no_vars = lin.terms.iter().all(|(k, c)| k == "1" || c.is_zero());
    if !no_vars {
        return false;
    }
    let c = lin.constant();
    c.is_positive() || (strict && !c.is_negative())
}

fn prune_big_steps(steps: &[BigStep], last: usize) -> Vec<BigStep> {
    let mut keep = vec![false; steps.len()];
    let mut stack = vec![last];
    while let Some(i) = stack.pop() {
        if keep[i] {
            continue;
        }
        keep[i] = true;
        match &steps[i] {
            BigStep::Input { .. } => {}
            BigStep::Combine { a, b, .. } => {
                stack.push(*a);
                stack.push(*b);
            }
            BigStep::Cut { of, .. } => {
                stack.push(*of);
            }
        }
    }
    let mut remap = vec![0usize; steps.len()];
    let mut order = Vec::new();
    for (old, &kept) in keep.iter().enumerate() {
        if kept {
            remap[old] = order.len();
            order.push(old);
        }
    }
    order
        .into_iter()
        .map(|old| match &steps[old] {
            BigStep::Input { index } => BigStep::Input { index: *index },
            BigStep::Combine { a, b, ma, mb } => BigStep::Combine {
                a: remap[*a],
                b: remap[*b],
                ma: ma.clone(),
                mb: mb.clone(),
            },
            BigStep::Cut { of, g } => BigStep::Cut {
                of: remap[*of],
                g: g.clone(),
            },
        })
        .collect()
}

/// Arbitrary-precision `BigInt` solver twin of [`solve`].
pub fn solve_big(
    constraints: &[BigConstraint],
    integral: bool,
    budget: &mut WorkBudget,
) -> BigSolverVerdict {
    solve_big_with_max_rows(constraints, DEFAULT_MAX_ROWS, integral, budget)
}

/// Same as [`solve_big`], with an explicit per-round `max_rows` limit.
pub fn solve_big_with_max_rows(
    constraints: &[BigConstraint],
    max_rows: usize,
    integral: bool,
    budget: &mut WorkBudget,
) -> BigSolverVerdict {
    if budget.exhausted() || !budget.charge(constraints.len() as u64) {
        return BigSolverVerdict::Unknown;
    }
    if constraints.is_empty() {
        return BigSolverVerdict::Sat {
            witness: IndexMap::new(),
        };
    }

    let one = BigInt::one();
    let neg_one = BigInt::from(-1i64);

    let mut steps: Vec<BigStep> = Vec::with_capacity(constraints.len() * 2);
    let mut lins: Vec<BigLin> = Vec::with_capacity(constraints.len() * 2);
    let mut stricts: Vec<bool> = Vec::with_capacity(constraints.len() * 2);
    let mut contra_cache: Vec<bool> = Vec::with_capacity(constraints.len() * 2);

    let push_row = |steps: &mut Vec<BigStep>,
                    lins: &mut Vec<BigLin>,
                    stricts: &mut Vec<bool>,
                    contra_cache: &mut Vec<bool>,
                    step: BigStep,
                    lin: BigLin,
                    strict: bool|
     -> usize {
        let is_c = is_big_lin_contra(&lin, strict);
        steps.push(step);
        lins.push(lin);
        stricts.push(strict);
        contra_cache.push(is_c);
        lins.len() - 1
    };

    let tighten = |index: usize,
                   integral: bool,
                   steps: &mut Vec<BigStep>,
                   lins: &mut Vec<BigLin>,
                   stricts: &mut Vec<bool>,
                   contra_cache: &mut Vec<bool>|
     -> usize {
        if !integral {
            return index;
        }
        let lin = &lins[index];
        let mut g = BigInt::zero();
        for (k, v) in &lin.terms {
            if k != "1" && !v.is_zero() {
                g = g.gcd(v);
                if g == BigInt::one() {
                    return index;
                }
            }
        }
        if g <= BigInt::one() {
            return index;
        }
        let mut cut_terms = IndexMap::new();
        for (k, v) in lin.iter_js_order() {
            if k != "1" && !v.is_zero() {
                cut_terms.insert(k.to_string(), v / &g);
            }
        }
        let c = lin.constant().ceil_div(&g);
        if !c.is_zero() {
            cut_terms.insert("1".to_string(), c);
        }
        push_row(
            steps,
            lins,
            stricts,
            contra_cache,
            BigStep::Cut {
                of: index,
                g: g.clone(),
            },
            BigLin { terms: cut_terms },
            false,
        )
    };

    let mut rows: Vec<usize> = Vec::with_capacity(constraints.len());
    for (index, c) in constraints.iter().enumerate() {
        let norm = normalize_big_lin(&c.lin);
        let r = push_row(
            &mut steps,
            &mut lins,
            &mut stricts,
            &mut contra_cache,
            BigStep::Input { index },
            norm,
            !integral && c.strict,
        );
        let t = tighten(
            r,
            integral,
            &mut steps,
            &mut lins,
            &mut stricts,
            &mut contra_cache,
        );
        if contra_cache[t] {
            return BigSolverVerdict::Refuted {
                steps: prune_big_steps(&steps, t),
            };
        }
        rows.push(t);
    }

    let mut eliminated: Vec<(String, Vec<usize>)> = Vec::new();
    let mut keys_cache: Vec<Option<Vec<(String, BigInt)>>> = Vec::new();
    let mut neg_keys_cache: Vec<Option<Vec<(String, BigInt)>>> = Vec::new();

    // Phase 1: Unit-equality substitution.
    loop {
        if let Some(&found) = rows.iter().find(|&&r| contra_cache[r]) {
            return BigSolverVerdict::Refuted {
                steps: prune_big_steps(&steps, found),
            };
        }
        if budget.exhausted() {
            return BigSolverVerdict::Unknown;
        }
        if keys_cache.len() < lins.len() {
            keys_cache.resize(lins.len(), None);
            neg_keys_cache.resize(lins.len(), None);
        }
        let mut by_key: HashMap<Vec<(String, BigInt)>, usize> = HashMap::with_capacity(rows.len());
        for &r in &rows {
            let k = keys_cache[r].get_or_insert_with(|| big_lin_key(&lins[r]));
            by_key.insert(k.clone(), r);
        }
        let mut picked: Option<(String, usize, usize)> = None;
        for &r in &rows {
            if stricts[r] {
                continue;
            }
            let nk = neg_keys_cache[r].get_or_insert_with(|| big_lin_neg_key(&lins[r]));
            let Some(&neg) = by_key.get(nk) else {
                continue;
            };
            if neg == r || stricts[neg] {
                continue;
            }
            let unit_var = lins[r]
                .iter_js_order()
                .find(|&(name, c)| name != "1" && (c == &one || c == &neg_one))
                .map(|(name, c)| (name.to_string(), c == &one));
            let Some((x, is_pos)) = unit_var else {
                continue;
            };
            let (up, down) = if is_pos { (r, neg) } else { (neg, r) };
            picked = Some((x, up, down));
            break;
        }
        let Some((x, up, down)) = picked else {
            break;
        };
        let mut next = Vec::with_capacity(rows.len());
        for &o in &rows {
            if o == up || o == down {
                continue;
            }
            let Some(c) = lins[o].terms.get(&x).cloned() else {
                next.push(o);
                continue;
            };
            if c.is_zero() {
                next.push(o);
                continue;
            }
            if !budget.charge(1) {
                return BigSolverVerdict::Unknown;
            }
            let target = if c.is_positive() { down } else { up };
            let ac = c.abs();
            let combined_lin = big_combine(&lins[o], &one, &lins[target], &ac);
            let is_strict = stricts[o];
            let r_comb = push_row(
                &mut steps,
                &mut lins,
                &mut stricts,
                &mut contra_cache,
                BigStep::Combine {
                    a: o,
                    b: target,
                    ma: one.clone(),
                    mb: ac,
                },
                combined_lin,
                is_strict,
            );
            let t = tighten(
                r_comb,
                integral,
                &mut steps,
                &mut lins,
                &mut stricts,
                &mut contra_cache,
            );
            if contra_cache[t] {
                return BigSolverVerdict::Refuted {
                    steps: prune_big_steps(&steps, t),
                };
            }
            next.push(t);
        }
        eliminated.push((x, vec![up, down]));
        rows = next;
    }

    // Phase 2: Fourier–Motzkin elimination.
    let mut sigs_cache: Vec<Option<Vec<(String, BigInt)>>> = Vec::new();
    loop {
        if let Some(&found) = rows.iter().find(|&&r| contra_cache[r]) {
            return BigSolverVerdict::Refuted {
                steps: prune_big_steps(&steps, found),
            };
        }
        if budget.exhausted() {
            return BigSolverVerdict::Unknown;
        }

        struct VarEntry {
            pos: Vec<usize>,
            neg: Vec<usize>,
            pos_unit: bool,
            neg_unit: bool,
        }
        let mut index: IndexMap<String, VarEntry> = IndexMap::new();
        for &r in &rows {
            for (x, c) in lins[r].iter_js_order() {
                if x == "1" || c.is_zero() {
                    continue;
                }
                let entry = index.entry(x.to_string()).or_insert_with(|| VarEntry {
                    pos: Vec::new(),
                    neg: Vec::new(),
                    pos_unit: true,
                    neg_unit: true,
                });
                if c.is_positive() {
                    entry.pos.push(r);
                    entry.pos_unit &= c == &one;
                } else {
                    entry.neg.push(r);
                    entry.neg_unit &= c == &neg_one;
                }
            }
        }
        if index.is_empty() {
            break;
        }
        type ElimChoice = (String, Vec<usize>, Vec<usize>, bool, isize);
        let mut choice: Option<ElimChoice> = None;
        for (x, e) in index {
            let is_exact = e.pos_unit || e.neg_unit;
            let size = (e.pos.len() as isize) * (e.neg.len() as isize)
                - (e.pos.len() as isize)
                - (e.neg.len() as isize);
            let better = match &choice {
                None => true,
                Some((_, _, _, prev_exact, prev_size)) => {
                    (is_exact && !*prev_exact) || (is_exact == *prev_exact && size < *prev_size)
                }
            };
            if better {
                choice = Some((x, e.pos, e.neg, is_exact, size));
            }
        }
        let Some((x, pos, neg, _, _)) = choice else {
            break;
        };
        if pos.len().saturating_mul(neg.len()) > 5usize.saturating_mul(max_rows) {
            return if !integral {
                facial_big_fallback(constraints, budget)
            } else {
                BigSolverVerdict::Unknown
            };
        }

        let mut bounds = Vec::with_capacity(pos.len() + neg.len());
        bounds.extend_from_slice(&pos);
        bounds.extend_from_slice(&neg);
        eliminated.push((x.clone(), bounds));

        let mut next: Vec<usize> = rows
            .iter()
            .copied()
            .filter(|&r| lins[r].terms.get(&x).is_none_or(|c| c.is_zero()))
            .collect();

        for &p in &pos {
            for &n in &neg {
                if !budget.charge(1) {
                    return BigSolverVerdict::Unknown;
                }
                let a = lins[p].terms[&x].clone();
                let b = -&lins[n].terms[&x];
                let g = a.gcd(&b);
                let ma = &b / &g;
                let mb = &a / &g;
                let combined_lin = big_combine(&lins[p], &ma, &lins[n], &mb);
                let is_strict = stricts[p] || stricts[n];
                let r_comb = push_row(
                    &mut steps,
                    &mut lins,
                    &mut stricts,
                    &mut contra_cache,
                    BigStep::Combine { a: p, b: n, ma, mb },
                    combined_lin,
                    is_strict,
                );
                let t = tighten(
                    r_comb,
                    integral,
                    &mut steps,
                    &mut lins,
                    &mut stricts,
                    &mut contra_cache,
                );
                if contra_cache[t] {
                    return BigSolverVerdict::Refuted {
                        steps: prune_big_steps(&steps, t),
                    };
                }
                next.push(t);
            }
        }

        if sigs_cache.len() < lins.len() {
            sigs_cache.resize(lins.len(), None);
        }
        let mut best: IndexMap<Vec<(String, BigInt)>, usize> = IndexMap::with_capacity(next.len());
        for r in next {
            let sig = sigs_cache[r].get_or_insert_with(|| big_lin_var_sig(&lins[r]));
            if sig.is_empty() && !contra_cache[r] {
                continue;
            }
            match best.get_mut(sig) {
                None => {
                    best.insert(sig.clone(), r);
                }
                Some(seen) => {
                    let seen_c = lins[*seen].constant();
                    let cur_c = lins[r].constant();
                    if seen_c < cur_c || (stricts[r] && !stricts[*seen] && seen_c == cur_c) {
                        *seen = r;
                    }
                }
            }
        }
        rows = best.into_values().collect();
        if rows.len() > max_rows {
            return if !integral {
                facial_big_fallback(constraints, budget)
            } else {
                BigSolverVerdict::Unknown
            };
        }
    }

    if let Some(&found) = rows.iter().find(|&&r| contra_cache[r]) {
        return BigSolverVerdict::Refuted {
            steps: prune_big_steps(&steps, found),
        };
    }

    // Back-substitution over BigInt.
    let mut point: IndexMap<String, BigInt> = IndexMap::new();
    for (x, bounds) in eliminated.iter().rev() {
        let mut lower: Option<BigInt> = None;
        let mut upper: Option<BigInt> = None;
        for &r in bounds {
            let lin = &lins[r];
            let a = &lin.terms[x];
            let mut rest = BigInt::zero();
            for (k, c) in lin.iter_js_order() {
                if k == x || c.is_zero() {
                    continue;
                }
                let val = if k == "1" {
                    BigInt::one()
                } else {
                    point.get(k).cloned().unwrap_or_else(BigInt::zero)
                };
                rest = &rest + &(c * &val);
            }
            if a.is_positive() {
                let mut b = (-&rest).floor_div(a);
                if !integral && stricts[r] && &(a * &b) + &rest == BigInt::zero() {
                    b = &b - &one;
                }
                if upper.as_ref().is_none_or(|u| &b < u) {
                    upper = Some(b);
                }
            } else {
                let neg_a = -a;
                let mut b = rest.ceil_div(&neg_a);
                if !integral && stricts[r] && &(a * &b) + &rest == BigInt::zero() {
                    b = &b + &one;
                }
                if lower.as_ref().is_none_or(|l| &b > l) {
                    lower = Some(b);
                }
            }
        }
        let chosen = match lower {
            None => match upper {
                Some(u) if u.is_negative() => u,
                _ => BigInt::zero(),
            },
            Some(l) => l,
        };
        point.insert(x.clone(), chosen);
    }
    for c in constraints {
        for k in c.lin.vars() {
            point.entry(k.to_string()).or_insert_with(BigInt::zero);
        }
    }

    let holds = constraints.iter().all(|c| {
        let mut sum = BigInt::zero();
        for (k, a) in c.lin.iter_js_order() {
            let val = if k == "1" {
                BigInt::one()
            } else {
                point.get(k).cloned().unwrap_or_else(BigInt::zero)
            };
            sum = &sum + &(a * &val);
        }
        if !integral && c.strict {
            sum.is_negative()
        } else {
            !sum.is_positive()
        }
    });
    if holds {
        BigSolverVerdict::Sat { witness: point }
    } else if !integral {
        facial_big_fallback(constraints, budget)
    } else {
        BigSolverVerdict::Unknown
    }
}

fn bigint_to_f64(b: &BigInt) -> Option<f64> {
    let v = if let Some(n) = b.to_i128() {
        n as f64
    } else {
        b.to_string().parse::<f64>().ok()?
    };
    v.is_finite().then_some(v)
}

/// Fast Farkas pre-screen + bounded exact `solve_big` refutation on support rows.
pub fn refute_fast_big(
    constraints: &[BigConstraint],
    budget: &mut WorkBudget,
) -> Option<Vec<BigStep>> {
    refute_fast_big_with_opts(constraints, 2_000, true, budget)
}

/// Same as [`refute_fast_big`], with custom `max_rows` and `integral` mode.
pub fn refute_fast_big_with_opts(
    constraints: &[BigConstraint],
    max_rows: usize,
    integral: bool,
    budget: &mut WorkBudget,
) -> Option<Vec<BigStep>> {
    let m = constraints.len();
    if m == 0 || budget.exhausted() {
        return None;
    }

    for (i, c) in constraints.iter().enumerate() {
        if is_big_lin_contra(&c.lin, !integral && c.strict) {
            return Some(vec![BigStep::Input { index: i }]);
        }
    }

    let mut names_set: IndexSet<String> = IndexSet::new();
    for c in constraints {
        for (k, v) in c.lin.iter_js_order() {
            if k != "1" && !v.is_zero() {
                names_set.insert(k.to_string());
            }
        }
    }
    let n = names_set.len();
    if m > max_rows || n > max_rows {
        return None;
    }

    let r_count = n + 1;
    let cols = m + r_count;
    let stride = cols + 1;
    let mut t = vec![0.0f64; r_count * stride];
    for (i, c) in constraints.iter().enumerate() {
        for (k, v) in c.lin.iter_js_order() {
            if v.is_zero() {
                continue;
            }
            let fv = bigint_to_f64(v)?;
            if k == "1" {
                t[n * stride + i] = fv;
            } else if let Some(row_idx) = names_set.get_index_of(k) {
                t[row_idx * stride + i] = fv;
            }
        }
    }
    // Normalize each row by its max absolute entry (> 1.0) so huge BigInt constants (e.g. 10^30)
    // keep Farkas multipliers O(1) instead of underflowing `eps`.
    for r in 0..r_count {
        let mut row_max = 0.0f64;
        for j in 0..m {
            let a = t[r * stride + j].abs();
            if a > row_max {
                row_max = a;
            }
        }
        if row_max > 1.0 {
            for j in 0..m {
                t[r * stride + j] /= row_max;
            }
        }
    }
    t[n * stride + cols] = 1.0;
    for r in 0..r_count {
        t[r * stride + (m + r)] = 1.0;
    }
    let mut basis: Vec<usize> = (0..r_count).map(|r| m + r).collect();
    let mut z = vec![0.0f64; stride];
    for r in 0..r_count {
        for j in 0..m {
            z[j] -= t[r * stride + j];
        }
        z[cols] -= t[r * stride + cols];
    }

    let eps = 1e-9;
    let max_iters = 50 * (r_count + m);
    let cell_work = 1 + ((r_count * cols) >> 8) as u64;
    for _ in 0..max_iters {
        if !budget.charge(cell_work) {
            return None;
        }
        let enter = (0..cols).find(|&j| z[j] < -eps);
        let Some(enter) = enter else {
            break;
        };
        let (leave, _) = ratio_row(&t, r_count, stride, &basis, enter, cols, eps);
        let leave = leave?;
        pivot_tableau(
            &mut t,
            Some(&mut z),
            r_count,
            stride,
            &mut basis,
            leave,
            enter,
            cols,
        );
    }

    if -z[cols] > 1e-7 {
        return None;
    }
    let mut support: Vec<usize> = Vec::new();
    for r in 0..r_count {
        if basis[r] < m && t[r * stride + cols] > eps {
            support.push(basis[r]);
        }
    }
    if support.is_empty() {
        return None;
    }
    support.sort_unstable();
    support.dedup();
    let sub_cs: Vec<BigConstraint> = support.iter().map(|&i| constraints[i].clone()).collect();
    match solve_big_with_max_rows(&sub_cs, DEFAULT_MAX_ROWS, integral, budget) {
        BigSolverVerdict::Refuted { steps } => Some(
            steps
                .into_iter()
                .map(|st| match st {
                    BigStep::Input { index } => BigStep::Input {
                        index: support[index],
                    },
                    other => other,
                })
                .collect(),
        ),
        _ => None,
    }
}

// -------------------------------------------------------------------------------------------------
// Fourier–Motzkin variable projection (`project_var`, `project_out`, `project_onto`)
// -------------------------------------------------------------------------------------------------

fn tighten_projected_lin(lin: &Lin, integral: bool) -> Lin {
    let mut g: i64 = 0;
    for (k, &v) in &lin.terms {
        if k != "1" && v != 0 {
            g = gcd_i64(g, v);
        }
    }
    if g <= 1 {
        return lin.clone();
    }
    if integral {
        let mut terms = IndexMap::new();
        for (k, v) in lin.iter_js_order() {
            if k != "1" && v != 0 {
                terms.insert(k.to_string(), v / g);
            }
        }
        let c = ceil_div_i64(lin.constant(), g);
        if c != 0 {
            terms.insert("1".to_string(), c);
        }
        Lin { terms }
    } else {
        let g_all = gcd_i64(g, lin.constant());
        if g_all <= 1 {
            return lin.clone();
        }
        let mut terms = IndexMap::new();
        for (k, v) in lin.iter_js_order() {
            if v != 0 {
                terms.insert(k.to_string(), v / g_all);
            }
        }
        Lin { terms }
    }
}

fn project_var_pairs(
    rows: &[(Lin, bool)],
    var: &str,
    integral: bool,
    max_rows: usize,
) -> Option<Vec<(Lin, bool)>> {
    // Check for an exact unit equality `r` and `-r` on `var` first to avoid quadratic blowup.
    let mut eq_pair: Option<(usize, usize)> = None;
    let mut by_key: HashMap<Vec<(String, i64)>, usize> = HashMap::with_capacity(rows.len());
    for (i, (lin, strict)) in rows.iter().enumerate() {
        if !*strict && lin.get(var).abs() == 1 {
            let k = lin_key(lin);
            let nk = lin_neg_key(lin);
            if let Some(&other) = by_key.get(&nk) {
                if lin.get(var) == 1 {
                    eq_pair = Some((i, other));
                } else {
                    eq_pair = Some((other, i));
                }
                break;
            }
            by_key.insert(k, i);
        }
    }

    let mut raw_next: Vec<(Lin, bool)> = Vec::new();
    if let Some((up, down)) = eq_pair {
        for (i, (lin, strict)) in rows.iter().enumerate() {
            if i == up || i == down {
                continue;
            }
            let c = lin.get(var);
            if c == 0 {
                raw_next.push((lin.clone(), *strict));
                continue;
            }
            let target = if c > 0 { &rows[down].0 } else { &rows[up].0 };
            let comb = checked_combine(lin, 1, target, c.abs())?;
            let norm = tighten_projected_lin(&comb, integral);
            raw_next.push((norm, *strict));
        }
    } else {
        let mut pos: Vec<usize> = Vec::new();
        let mut neg: Vec<usize> = Vec::new();
        for (i, (lin, strict)) in rows.iter().enumerate() {
            let c = lin.get(var);
            if c > 0 {
                pos.push(i);
            } else if c < 0 {
                neg.push(i);
            } else {
                raw_next.push((lin.clone(), *strict));
            }
        }
        for &p in &pos {
            for &n in &neg {
                let a = rows[p].0.get(var);
                let b = -rows[n].0.get(var);
                let g = gcd_i64(a, b);
                let comb = checked_combine(&rows[p].0, b / g, &rows[n].0, a / g)?;
                let strict = !integral && (rows[p].1 || rows[n].1);
                let norm = tighten_projected_lin(&comb, integral);
                raw_next.push((norm, strict));
                if raw_next.len() > 5usize.saturating_mul(max_rows) {
                    return None;
                }
            }
        }
    }

    // Deduplicate by variable signature, keeping the tightest constant and dropping tautologies.
    let mut best: IndexMap<Vec<(String, i64)>, (Lin, bool)> = IndexMap::new();
    for (lin, strict) in raw_next {
        let sig = lin_var_sig(&lin);
        if sig.is_empty() && !is_lin_contra(&lin, strict) {
            continue;
        }
        match best.get_mut(&sig) {
            None => {
                best.insert(sig, (lin, strict));
                if best.len() > max_rows {
                    return None;
                }
            }
            Some((seen_lin, seen_strict)) => {
                let sc = seen_lin.constant();
                let cc = lin.constant();
                if sc < cc || (strict && !*seen_strict && sc == cc) {
                    *seen_lin = lin;
                    *seen_strict = strict;
                }
            }
        }
    }
    Some(best.into_values().collect())
}

/// Eliminates a single variable `var` from `rows` (`lin <= 0`) via Fourier–Motzkin projection.
/// Returns `None` if intermediate row count exceeds `max_rows` or safe-int overflow occurs.
pub fn project_var(rows: &[Lin], var: &str, integral: bool, max_rows: usize) -> Option<Vec<Lin>> {
    let mut pairs = Vec::with_capacity(rows.len());
    for r in rows {
        let norm = normalize_lin(r)?;
        pairs.push((tighten_projected_lin(&norm, integral), false));
    }
    let out = project_var_pairs(&pairs, var, integral, max_rows)?;
    Some(out.into_iter().map(|(lin, _)| lin).collect())
}

/// Eliminates all variables in `eliminate` from `constraints` via Fourier–Motzkin projection.
/// Eliminates variables in minimal pair-count order (preferring exact-shadow variables) to limit blowup.
pub fn project_out(
    constraints: &[Constraint],
    eliminate: &[&str],
    integral: bool,
    max_rows: usize,
) -> Option<Vec<Constraint>> {
    let mut rows: Vec<(Lin, bool)> = Vec::with_capacity(constraints.len());
    for c in constraints {
        let norm = normalize_lin(&c.lin)?;
        let strict = !integral && c.strict;
        rows.push((tighten_projected_lin(&norm, integral), strict));
    }

    let mut remaining: IndexSet<String> = eliminate.iter().map(|s| (*s).to_string()).collect();
    while !remaining.is_empty() {
        // Choose next variable to eliminate with fewest resulting pairs (preferring exact-shadow).
        let mut best_var: Option<(String, bool, isize)> = None;
        for var in &remaining {
            let mut pos = 0isize;
            let mut neg = 0isize;
            let mut pos_unit = true;
            let mut neg_unit = true;
            for (lin, _) in &rows {
                let c = lin.get(var);
                if c > 0 {
                    pos += 1;
                    pos_unit &= c == 1;
                } else if c < 0 {
                    neg += 1;
                    neg_unit &= c == -1;
                }
            }
            let is_exact = pos_unit || neg_unit;
            let size = pos * neg - pos - neg;
            let better = match &best_var {
                None => true,
                Some((_, prev_exact, prev_size)) => {
                    (is_exact && !*prev_exact) || (is_exact == *prev_exact && size < *prev_size)
                }
            };
            if better {
                best_var = Some((var.clone(), is_exact, size));
            }
        }
        let Some((var, _, _)) = best_var else {
            break;
        };
        remaining.shift_remove(&var);
        rows = project_var_pairs(&rows, &var, integral, max_rows)?;
    }

    Some(
        rows.into_iter()
            .map(|(lin, strict)| {
                let label = if strict {
                    format!("{} < 0", lin.show())
                } else {
                    format!("{} <= 0", lin.show())
                };
                Constraint {
                    lin,
                    label,
                    src: None,
                    strict,
                }
            })
            .collect(),
    )
}

/// Projects `constraints` onto the variables listed in `keep` (eliminating all other variables),
/// matching `core/synth.ts`'s `projectLinear`.
pub fn project_onto(
    constraints: &[Constraint],
    keep: &[&str],
    integral: bool,
    max_rows: usize,
) -> Option<Vec<Lin>> {
    let keep_set: IndexSet<&str> = keep.iter().copied().collect();
    let mut to_elim: IndexSet<String> = IndexSet::new();
    for c in constraints {
        for v in c.lin.vars() {
            if c.lin.get(v) != 0 && !keep_set.contains(v) {
                to_elim.insert(v.to_string());
            }
        }
    }
    let elim_refs: Vec<&str> = to_elim.iter().map(|s| s.as_str()).collect();
    let projected = project_out(constraints, &elim_refs, integral, max_rows)?;
    Some(projected.into_iter().map(|c| c.lin).collect())
}

// -------------------------------------------------------------------------------------------------
// Exact certificate replay checkers (1:1 twin of `core/check.ts`)
// -------------------------------------------------------------------------------------------------

/// Replays and verifies a `Step` refutation derivation via the trusted kernel (`gdp_wired_kernel::check_refutation`).
pub fn replay_refutation(constraints: &[Constraint], steps: &[Step], integral: bool) -> bool {
    gdp_wired_kernel::check_refutation(constraints, steps, integral)
}

/// Verifies an integer witness via the trusted kernel (`gdp_wired_kernel::check_witness`).
pub fn replay_witness(constraints: &[Constraint], witness: &IndexMap<String, i64>) -> bool {
    gdp_wired_kernel::check_witness(constraints, witness)
}

/// Verifies an exact rational witness against every constraint (honoring `c.strict`).
pub fn replay_witness_rat(constraints: &[Constraint], witness: &IndexMap<String, BigRat>) -> bool {
    constraints.iter().all(|c| {
        for k in c.lin.vars() {
            if c.lin.get(k) != 0 && !witness.contains_key(k) {
                return false;
            }
        }
        let s = eval_lin_rat(&c.lin, witness);
        if c.strict {
            s.is_negative()
        } else {
            !s.is_positive()
        }
    })
}

/// Replays and verifies a `BigStep` refutation derivation via the trusted kernel (`gdp_wired_kernel::check_refutation_big`).
pub fn replay_refutation_big(
    constraints: &[BigConstraint],
    steps: &[BigStep],
    integral: bool,
) -> bool {
    gdp_wired_kernel::check_refutation_big(constraints, steps, integral)
}

/// Verifies a `BigInt` witness via the trusted kernel (`gdp_wired_kernel::check_witness_big`).
pub fn replay_witness_big(
    constraints: &[BigConstraint],
    witness: &IndexMap<String, BigInt>,
) -> bool {
    gdp_wired_kernel::check_witness_big(constraints, witness)
}
