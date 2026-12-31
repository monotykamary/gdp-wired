//! Tier 3 — Deterministic Exact LLL Lattice-Basis Reduction & Thin-Direction Integer Branching.
//!
//! When Fourier–Motzkin hits an inexact integer shadow (non-unit coefficients, returning `Unknown`
//! with a fractional rational point), Tier 3:
//! 1. Runs deterministic exact-`BigRat` LLL lattice basis reduction (`lll_reduce`) on the polytope's
//!    chord/shape lattice to find flat/thin integer directions `d ∈ ℤ^n` (Lenstra / Kannan / Reis–Rothvoss).
//! 2. Emits kernel-checked Chvátal–Gomory, modular, and exact Gomory fractional cuts (`Input` /
//!    `Combine` / `Cut`) directly along thin directions and active simplex bases, closing non-unit
//!    integer systems (`2x + 3y = 1`, sheared thin simplices, Frobenius constraints) into flat `Step` proofs.
//! 3. Searches for verified integer witnesses via LLL-guided rounding and thin-direction branching.
//! 4. Produces compact kernel-checked split-tree proofs (`LllSplitTree`) branching along
//!    `d · x <= floor(d · x*)` vs `d · x >= ceil(d · x*)` when flat cuts alone do not close within budget.
//!
//! Zero TCB expansion: every flat `Step` refutation and every `LllSplitTree` leaf replays cleanly
//! through unmodified `gdp_wired_kernel::check_refutation`, and every witness passes `check_witness`.

use crate::facial_lp::{ExactOptResult, FacialLpOptions, FacialLpVerdict, optimize_linear_exact, solve_facial_lp};
use gdp_wired_ir::{
    BigInt, BigRat, Constraint, Lin, SAFE_MAX, Step, WorkBudget, ceil_div_i64, cmp_utf16,
    is_safe_int, safe_add, safe_mul,
};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Kernel-verifiable thin-direction split tree (every leaf is a `Step` refutation checked by
/// unmodified `gdp_wired_kernel::check_refutation`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum LllSplitTree {
    Leaf {
        steps: Vec<Step>,
    },
    Split {
        atom: Lin,
        yes: Box<LllSplitTree>,
        no: Box<LllSplitTree>,
    },
}

/// Thin integer branching direction discovered by LLL basis reduction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThinDirection {
    pub direction: BTreeMap<String, i64>,
    pub min_val: BigRat,
    pub max_val: BigRat,
    pub int_slices: BigInt,
    pub split_at: i64,
}

/// Telemetry reported by Tier-3 LLL branching and cutting-plane closure.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct LllStats {
    pub lll_swaps: usize,
    pub cut_rounds: usize,
    pub cuts_emitted: usize,
    pub branch_nodes: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub thin_direction: Option<BTreeMap<String, i64>>,
}

/// Options controlling Tier-3 LLL thin-direction branch-and-cut.
#[derive(Clone, Debug)]
pub struct LllBranchOptions {
    pub max_cut_rounds: usize,
    pub max_branch_nodes: usize,
    pub max_depth: usize,
    pub max_opt_pivots: usize,
}

impl Default for LllBranchOptions {
    fn default() -> Self {
        Self {
            max_cut_rounds: 8,
            max_branch_nodes: 64,
            max_depth: 16,
            max_opt_pivots: 2_000,
        }
    }
}

/// Verdict returned by [`solve_lll_branch`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LllBranchVerdict {
    Refuted {
        steps: Vec<Step>,
        stats: LllStats,
    },
    SplitRefuted {
        tree: LllSplitTree,
        stats: LllStats,
    },
    Sat {
        witness: IndexMap<String, i64>,
        stats: LllStats,
    },
    Unknown {
        thin_direction: Option<ThinDirection>,
        stats: LllStats,
    },
}

fn q_floor(a: &BigRat) -> BigInt {
    a.num.floor_div(&a.den)
}

fn q_ceil(a: &BigRat) -> BigInt {
    a.num.ceil_div(&a.den)
}

fn q_round(a: &BigRat) -> BigInt {
    let two = BigInt::from(2i64);
    let num = &(&two * &a.num) + &a.den;
    let den = &two * &a.den;
    num.floor_div(&den)
}

fn dot_big(a: &[BigInt], b: &[BigInt]) -> BigInt {
    let mut s = BigInt::zero();
    for (x, y) in a.iter().zip(b.iter()) {
        s = &s + &(x * y);
    }
    s
}

fn dot_rat(a: &[BigRat], b: &[BigRat]) -> BigRat {
    let mut s = BigRat::zero();
    for (x, y) in a.iter().zip(b.iter()) {
        if !x.is_zero() && !y.is_zero() {
            s = s.add(&x.mul(y));
        }
    }
    s
}

// -------------------------------------------------------------------------------------------------
// 1. Deterministic Exact-BigRat LLL Lattice Basis Reduction
// -------------------------------------------------------------------------------------------------

/// Runs deterministic exact-rational Lenstra–Lenstra–Lovász (LLL) reduction with Lovász parameter
/// `delta = 3/4` on integer basis rows `basis_input`, returning the reduced basis sorted by
/// ascending Euclidean norm and the number of Lovász swaps performed.
pub fn lll_reduce(basis_input: &[Vec<BigInt>], max_swaps: usize) -> (Vec<Vec<BigInt>>, usize) {
    let mut b: Vec<Vec<BigInt>> = basis_input
        .iter()
        .filter(|row| row.iter().any(|v| !v.is_zero()))
        .cloned()
        .collect();
    let m = b.len();
    if m <= 1 {
        return (b, 0);
    }
    let d = b[0].len();
    let delta = BigRat::new(BigInt::from(3i64), BigInt::from(4i64));

    let mut b_star: Vec<Vec<BigRat>> = vec![vec![BigRat::zero(); d]; m];
    let mut mu: Vec<Vec<BigRat>> = vec![vec![BigRat::zero(); m]; m];
    let mut norm2: Vec<BigRat> = vec![BigRat::zero(); m];

    let recompute_gs = |from: usize,
                        b: &[Vec<BigInt>],
                        b_star: &mut [Vec<BigRat>],
                        mu: &mut [Vec<BigRat>],
                        norm2: &mut [BigRat]| {
        for i in from..m {
            let mut bs: Vec<BigRat> = b[i].iter().map(|v| BigRat::from_int(v.clone())).collect();
            for j in 0..i {
                if norm2[j].is_zero() {
                    mu[i][j] = BigRat::zero();
                    continue;
                }
                let mut ip = BigRat::zero();
                for c in 0..d {
                    if !b[i][c].is_zero() && !b_star[j][c].is_zero() {
                        ip = ip.add(&BigRat::from_int(b[i][c].clone()).mul(&b_star[j][c]));
                    }
                }
                let mij = ip.div(&norm2[j]);
                mu[i][j] = mij.clone();
                if !mij.is_zero() {
                    for c in 0..d {
                        if !b_star[j][c].is_zero() {
                            bs[c] = bs[c].sub(&mij.mul(&b_star[j][c]));
                        }
                    }
                }
            }
            norm2[i] = dot_rat(&bs, &bs);
            b_star[i] = bs;
        }
    };

    recompute_gs(0, &b, &mut b_star, &mut mu, &mut norm2);

    let mut k = 1usize;
    let mut swaps = 0usize;
    while k < m && swaps < max_swaps {
        for j in (0..k).rev() {
            let q_int = q_round(&mu[k][j]);
            if !q_int.is_zero() {
                let bj = b[j].clone();
                for c in 0..d {
                    b[k][c] = &b[k][c] - &(&q_int * &bj[c]);
                }
                let q_rat = BigRat::from_int(q_int);
                for l in 0..j {
                    let sub = q_rat.mul(&mu[j][l]);
                    mu[k][l] = mu[k][l].sub(&sub);
                }
                mu[k][j] = mu[k][j].sub(&q_rat);
            }
        }
        let mu_prev = &mu[k][k - 1];
        let factor = delta.sub(&mu_prev.mul(mu_prev));
        let rhs = factor.mul(&norm2[k - 1]);
        if norm2[k] < rhs {
            b.swap(k, k - 1);
            recompute_gs(k - 1, &b, &mut b_star, &mut mu, &mut norm2);
            k = (k - 1).max(1);
            swaps += 1;
        } else {
            k += 1;
        }
    }

    b.retain(|r| r.iter().any(|v| !v.is_zero()));
    b.sort_by_key(|x| dot_big(x, x));
    (b, swaps)
}

// -------------------------------------------------------------------------------------------------
// 2. Kernel-Checkable StepBuilder (derives exact Chvátal–Gomory, modular, & Gomory fractional cuts)
// -------------------------------------------------------------------------------------------------

fn lin_var_sig(lin: &Lin) -> Vec<(String, i64)> {
    let mut out: Vec<(String, i64)> = lin
        .terms
        .iter()
        .filter(|(k, &c)| k.as_str() != "1" && c != 0)
        .map(|(k, &c)| (k.clone(), c))
        .collect();
    out.sort_by(|a, b| cmp_utf16(&a.0, &b.0));
    out
}

fn is_contra_lin(lin: &Lin) -> bool {
    lin.terms.iter().all(|(k, &c)| k == "1" || c == 0) && lin.constant() > 0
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
            Step::Cut { of, .. } => stack.push(of),
        }
    }
    let mut remap = vec![0usize; steps.len()];
    let mut order = Vec::new();
    for (old, &k) in keep.iter().enumerate() {
        if k {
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

struct StepBuilder {
    steps: Vec<Step>,
    rows: Vec<Lin>,
    active: Vec<usize>,
    by_sig: BTreeMap<Vec<(String, i64)>, usize>,
    contradiction: Option<usize>,
}

impl StepBuilder {
    fn new(constraints: &[Constraint]) -> Self {
        let mut sb = Self {
            steps: Vec::with_capacity(constraints.len() * 2),
            rows: Vec::with_capacity(constraints.len() * 2),
            active: Vec::with_capacity(constraints.len()),
            by_sig: BTreeMap::new(),
            contradiction: None,
        };
        for (i, c) in constraints.iter().enumerate() {
            let mut terms = IndexMap::new();
            for (k, v) in c.lin.iter_js_order() {
                if v != 0 {
                    terms.insert(k.to_string(), v);
                }
            }
            let idx = sb.push_step(Step::Input { index: i }, Lin { terms });
            let cut_idx = sb.maybe_cut(idx);
            sb.register_active(cut_idx);
            if sb.contradiction.is_some() {
                break;
            }
        }
        sb
    }

    fn push_step(&mut self, step: Step, lin: Lin) -> usize {
        let idx = self.steps.len();
        if self.contradiction.is_none() && is_contra_lin(&lin) {
            self.contradiction = Some(idx);
        }
        self.steps.push(step);
        self.rows.push(lin);
        idx
    }

    fn maybe_cut(&mut self, row_idx: usize) -> usize {
        let lin = &self.rows[row_idx];
        let mut g = BigInt::zero();
        for (k, &c) in &lin.terms {
            if k != "1" && c != 0 {
                g = g.gcd(&BigInt::from(c));
            }
        }
        if g <= BigInt::one() {
            return row_idx;
        }
        let Some(gn) = g.to_i64() else {
            return row_idx;
        };
        if !is_safe_int(gn) || gn <= 1 {
            return row_idx;
        }
        let mut cut_terms = IndexMap::new();
        for (k, c) in lin.iter_js_order() {
            if k != "1" && c != 0 {
                cut_terms.insert(k.to_string(), c / gn);
            }
        }
        let c0 = ceil_div_i64(lin.constant(), gn);
        if c0 != 0 {
            cut_terms.insert("1".to_string(), c0);
        }
        self.push_step(Step::Cut { of: row_idx, g: gn }, Lin { terms: cut_terms })
    }

    fn register_active(&mut self, row_idx: usize) -> bool {
        if is_contra_lin(&self.rows[row_idx]) {
            self.contradiction = Some(row_idx);
            return true;
        }
        let sig = lin_var_sig(&self.rows[row_idx]);
        if sig.is_empty() {
            return false;
        }
        let cur_c = self.rows[row_idx].constant();
        if let Some(&prev) = self.by_sig.get(&sig) {
            if cur_c <= self.rows[prev].constant() {
                return false;
            }
            if let Some(pos) = self.active.iter().position(|&r| r == prev) {
                self.active[pos] = row_idx;
            } else {
                self.active.push(row_idx);
            }
            self.by_sig.insert(sig, row_idx);
            return true;
        }
        self.by_sig.insert(sig, row_idx);
        self.active.push(row_idx);
        true
    }

    fn active_constraints(&self) -> Vec<Constraint> {
        self.active
            .iter()
            .map(|&r| Constraint::new(self.rows[r].clone(), ""))
            .collect()
    }

    fn add_weighted_active_cut(&mut self, active_mults: &[(usize, BigRat)]) -> bool {
        let raw: Vec<(usize, BigRat)> = active_mults
            .iter()
            .filter(|&&(pos, ref lam)| lam.is_positive() && pos < self.active.len())
            .map(|&(pos, ref lam)| (self.active[pos], lam.clone()))
            .collect();
        self.add_weighted_row_cut(&raw)
    }

    fn add_weighted_row_cut(&mut self, row_mults: &[(usize, BigRat)]) -> bool {
        if row_mults.is_empty() {
            return false;
        }
        let mut merged: BTreeMap<usize, BigRat> = BTreeMap::new();
        for (r, lam) in row_mults {
            if !lam.is_positive() {
                continue;
            }
            merged
                .entry(*r)
                .and_modify(|v| *v = v.add(lam))
                .or_insert_with(|| lam.clone());
        }
        if merged.is_empty() {
            return false;
        }

        let mut lcm_den = BigInt::one();
        for lam in merged.values() {
            lcm_den = lcm_den.lcm(&lam.den);
        }
        let mut weights: Vec<(usize, BigInt)> = merged
            .into_iter()
            .map(|(r, lam)| (r, &lam.num * &(&lcm_den / &lam.den)))
            .collect();
        let mut g = BigInt::zero();
        for (_, w) in &weights {
            g = g.gcd(w);
        }
        if g > BigInt::one() {
            for (_, w) in &mut weights {
                *w = &*w / &g;
            }
        }

        let safe_max_big = BigInt::from(SAFE_MAX);
        for (r, w) in &weights {
            if !w.is_positive() || w > &safe_max_big {
                return false;
            }
            for (_, c) in self.rows[*r].iter_js_order() {
                if (w * &BigInt::from(c)).abs() > safe_max_big {
                    return false;
                }
            }
        }

        if weights.len() == 1 {
            let cut_idx = self.maybe_cut(weights[0].0);
            return self.register_active(cut_idx);
        }

        // Greedy cancellation order to keep intermediate partial sums within SAFE_MAX.
        let weighted: Vec<BTreeMap<String, BigInt>> = weights
            .iter()
            .map(|(r, w)| {
                let mut m = BTreeMap::new();
                for (k, c) in self.rows[*r].iter_js_order() {
                    let v = &BigInt::from(c) * w;
                    if !v.is_zero() {
                        m.insert(k.to_string(), v);
                    }
                }
                m
            })
            .collect();
        let peak_of = |m: &BTreeMap<String, BigInt>| -> BigInt {
            let mut p = BigInt::zero();
            for v in m.values() {
                let a = v.abs();
                if a > p {
                    p = a;
                }
            }
            p
        };
        let k_len = weights.len();
        let mut used = vec![false; k_len];
        let mut first = 0usize;
        let mut first_peak = BigInt::zero();
        for (i, w) in weighted.iter().enumerate() {
            let p = peak_of(w);
            if i == 0 || p > first_peak {
                first_peak = p;
                first = i;
            }
        }
        let mut order = Vec::with_capacity(k_len);
        order.push(first);
        used[first] = true;
        let mut acc = weighted[first].clone();

        for _ in 1..k_len {
            let mut best: Option<(usize, BigInt)> = None;
            for i in 0..k_len {
                if used[i] {
                    continue;
                }
                let mut pk = BigInt::zero();
                for (k, v) in &acc {
                    let s = match weighted[i].get(k) {
                        Some(w) => v + w,
                        None => v.clone(),
                    };
                    let a = s.abs();
                    if a > pk {
                        pk = a;
                    }
                }
                for (k, v) in &weighted[i] {
                    if acc.contains_key(k) {
                        continue;
                    }
                    let a = v.abs();
                    if a > pk {
                        pk = a;
                    }
                }
                if best.as_ref().is_none_or(|(_, bp)| &pk < bp) {
                    best = Some((i, pk));
                }
            }
            let Some((best_idx, best_peak)) = best else {
                return false;
            };
            if best_peak > safe_max_big {
                return false;
            }
            used[best_idx] = true;
            order.push(best_idx);
            for (k, v) in &weighted[best_idx] {
                let s = match acc.get(k) {
                    Some(prev) => prev + v,
                    None => v.clone(),
                };
                if s.is_zero() {
                    acc.remove(k);
                } else {
                    acc.insert(k.clone(), s);
                }
            }
        }

        // Check whether the final cut row is actually new/tighter before emitting steps.
        let mut g_var = BigInt::zero();
        for (k, v) in &acc {
            if k != "1" && !v.is_zero() {
                g_var = g_var.gcd(v);
            }
        }
        let mut final_terms = IndexMap::new();
        if g_var > BigInt::one() {
            for (k, v) in &acc {
                if k != "1" && !v.is_zero() {
                    let Some(q) = (v / &g_var).to_i64() else {
                        return false;
                    };
                    final_terms.insert(k.clone(), q);
                }
            }
            let c0 = acc.get("1").cloned().unwrap_or_else(BigInt::zero);
            let Some(cut_c) = c0.ceil_div(&g_var).to_i64() else {
                return false;
            };
            if cut_c != 0 {
                final_terms.insert("1".to_string(), cut_c);
            }
        } else {
            for (k, v) in &acc {
                if !v.is_zero() {
                    let Some(iv) = v.to_i64() else {
                        return false;
                    };
                    final_terms.insert(k.clone(), iv);
                }
            }
        }
        let final_lin = Lin { terms: final_terms };
        if !is_contra_lin(&final_lin) {
            let sig = lin_var_sig(&final_lin);
            if sig.is_empty() {
                return false;
            }
            if let Some(&prev) = self.by_sig.get(&sig) {
                if final_lin.constant() <= self.rows[prev].constant() {
                    return false;
                }
            }
        }

        let combine_two = |sb: &mut Self, a: usize, ma: i64, b: usize, mb: i64| -> Option<usize> {
            let mut out: IndexMap<String, i64> = IndexMap::new();
            for (k, c) in sb.rows[a].iter_js_order() {
                let p = safe_mul(c, ma)?;
                if p != 0 {
                    out.insert(k.to_string(), p);
                }
            }
            for (k, c) in sb.rows[b].iter_js_order() {
                let p = safe_mul(c, mb)?;
                let cur = out.get(k).copied().unwrap_or(0);
                let s = safe_add(cur, p)?;
                if s == 0 {
                    out.shift_remove(k);
                } else {
                    out.insert(k.to_string(), s);
                }
            }
            Some(sb.push_step(Step::Combine { a, b, ma, mb }, Lin { terms: out }))
        };

        let (r0, ref w0) = weights[order[0]];
        let (r1, ref w1) = weights[order[1]];
        let (Some(m0), Some(m1)) = (w0.to_i64(), w1.to_i64()) else {
            return false;
        };
        let Some(mut cur) = combine_two(self, r0, m0, r1, m1) else {
            return false;
        };
        for &pos in order.iter().skip(2) {
            let (rt, ref wt) = weights[pos];
            let Some(mt) = wt.to_i64() else {
                return false;
            };
            let Some(next) = combine_two(self, cur, 1, rt, mt) else {
                return false;
            };
            cur = next;
        }
        let cut_idx = self.maybe_cut(cur);
        self.register_active(cut_idx)
    }

    fn add_modular_cuts(&mut self) -> usize {
        let mut lo_bound: BTreeMap<String, usize> = BTreeMap::new();
        let mut hi_bound: BTreeMap<String, usize> = BTreeMap::new();
        for &r in &self.active {
            let lin = &self.rows[r];
            let ks: Vec<(&str, i64)> = lin
                .iter_js_order()
                .filter(|&(k, c)| k != "1" && c != 0)
                .collect();
            if ks.len() != 1 {
                continue;
            }
            let (x, c) = ks[0];
            if c == -1 {
                lo_bound.insert(x.to_string(), r);
            } else if c == 1 {
                hi_bound.insert(x.to_string(), r);
            }
        }
        let mut added = 0usize;
        let snapshot = self.active.clone();
        for r in snapshot {
            if self.contradiction.is_some() {
                break;
            }
            let entries: Vec<(String, i64)> = self.rows[r]
                .iter_js_order()
                .filter(|&(k, c)| k != "1" && c != 0)
                .map(|(k, c)| (k.to_string(), c))
                .collect();
            if entries.len() < 2 || entries.len() > 8 {
                continue;
            }
            for skip in 0..entries.len() {
                let mut g = BigInt::zero();
                for (j, (_, c)) in entries.iter().enumerate() {
                    if j != skip {
                        g = g.gcd(&BigInt::from(*c));
                    }
                }
                if g <= BigInt::one() {
                    continue;
                }
                let (ref v, cv) = entries[skip];
                let cv_big = BigInt::from(cv);
                let rem = &(&(&cv_big % &g) + &g) % &g;
                if rem.is_zero() {
                    continue;
                }
                if let Some(&lo_r) = lo_bound.get(v) {
                    if self.add_weighted_row_cut(&[
                        (r, BigRat::one()),
                        (lo_r, BigRat::from_int(rem.clone())),
                    ]) {
                        added += 1;
                    }
                    if self.contradiction.is_some() {
                        return added;
                    }
                }
                if let Some(&hi_r) = hi_bound.get(v) {
                    if self.add_weighted_row_cut(&[
                        (r, BigRat::one()),
                        (hi_r, BigRat::from_int(&g - &rem)),
                    ]) {
                        added += 1;
                    }
                    if self.contradiction.is_some() {
                        return added;
                    }
                }
            }
        }
        added
    }

    fn add_gomory_vertex_cuts(
        &mut self,
        var_names: &[String],
        x_star: &IndexMap<String, BigRat>,
    ) -> usize {
        let n = var_names.len();
        if n == 0 || n > 24 {
            return 0;
        }
        let any_frac = var_names
            .iter()
            .any(|nm| x_star.get(nm).is_some_and(|v| v.den != BigInt::one()));
        if !any_frac {
            return 0;
        }

        let mut tight: Vec<usize> = Vec::new();
        for &r in &self.active {
            let lin = &self.rows[r];
            let mut val = BigRat::from_int(lin.constant());
            for (k, c) in lin.iter_js_order() {
                if k != "1" && c != 0 {
                    let xv = x_star.get(k).cloned().unwrap_or_else(BigRat::zero);
                    val = val.add(&BigRat::from_int(c).mul(&xv));
                }
            }
            if val.is_zero() {
                tight.push(r);
            }
        }
        if tight.len() < n {
            return 0;
        }

        let mut basis_rows: Vec<usize> = Vec::with_capacity(n);
        let mut ech: Vec<Vec<BigRat>> = Vec::with_capacity(n);
        let mut piv_col: Vec<usize> = Vec::with_capacity(n);
        for r in tight {
            if basis_rows.len() == n {
                break;
            }
            let lin = &self.rows[r];
            let mut work: Vec<BigRat> = var_names
                .iter()
                .map(|nm| BigRat::from_int(lin.get(nm)))
                .collect();
            for (i, erow) in ech.iter().enumerate() {
                let pc = piv_col[i];
                let f = work[pc].clone();
                if f.is_zero() {
                    continue;
                }
                for j in pc..n {
                    let sub = f.mul(&erow[j]);
                    work[j] = work[j].sub(&sub);
                }
            }
            let Some(p) = work.iter().position(|v| !v.is_zero()) else {
                continue;
            };
            let pv = work[p].clone();
            for w in &mut work[p..n] {
                *w = w.div(&pv);
            }
            ech.push(work);
            piv_col.push(p);
            basis_rows.push(r);
        }
        if basis_rows.len() < n {
            return 0;
        }

        let mut aug: Vec<Vec<BigRat>> = vec![vec![BigRat::zero(); 2 * n]; n];
        for i in 0..n {
            let lin = &self.rows[basis_rows[i]];
            for j in 0..n {
                aug[i][j] = BigRat::from_int(lin.get(&var_names[j]));
            }
            aug[i][n + i] = BigRat::one();
        }
        for c in 0..n {
            let Some(piv) = (c..n).find(|&i| !aug[i][c].is_zero()) else {
                return 0;
            };
            if piv != c {
                aug.swap(c, piv);
            }
            let pv = aug[c][c].clone();
            for cell in aug[c].iter_mut().take(2 * n).skip(c) {
                *cell = cell.div(&pv);
            }
            let piv_row = aug[c].clone();
            for (i, row) in aug.iter_mut().enumerate().take(n) {
                if i == c {
                    continue;
                }
                let f = row[c].clone();
                if f.is_zero() {
                    continue;
                }
                for (cell, piv_val) in row.iter_mut().zip(piv_row.iter()).take(2 * n).skip(c) {
                    let sub = f.mul(piv_val);
                    *cell = cell.sub(&sub);
                }
            }
        }

        let mut added = 0usize;
        for i in 0..n {
            if self.contradiction.is_some() {
                break;
            }
            if x_star
                .get(&var_names[i])
                .is_none_or(|v| v.den == BigInt::one())
            {
                continue;
            }
            for flip in [false, true] {
                let mut mults: Vec<(usize, BigRat)> = Vec::new();
                for t in 0..n {
                    let u = if flip {
                        aug[i][n + t].neg()
                    } else {
                        aug[i][n + t].clone()
                    };
                    let frac = u.sub(&BigRat::from_int(q_floor(&u)));
                    if frac.is_positive() {
                        mults.push((basis_rows[t], frac));
                    }
                }
                if !mults.is_empty() && self.add_weighted_row_cut(&mults) {
                    added += 1;
                }
                if self.contradiction.is_some() {
                    return added;
                }
            }
        }
        added
    }

    fn pruned_refutation(&self) -> Option<Vec<Step>> {
        self.contradiction.map(|c| prune_steps(&self.steps, c))
    }
}

// -------------------------------------------------------------------------------------------------
// 3. Witness Rounding & Polytope Thin-Direction Discovery via LLL
// -------------------------------------------------------------------------------------------------

fn to_safe_i64(x: &BigInt) -> Option<i64> {
    let v = x.to_i64()?;
    is_safe_int(v).then_some(v)
}

fn try_round_witness(
    constraints: &[Constraint],
    var_names: &[String],
    points: &[IndexMap<String, BigRat>],
    directions: &[Vec<BigInt>],
) -> Option<IndexMap<String, i64>> {
    for rpt in points {
        for mode in 0..3 {
            let mut cand: IndexMap<String, i64> = IndexMap::with_capacity(var_names.len());
            let mut ok = true;
            for nm in var_names {
                let v = rpt.get(nm).cloned().unwrap_or_else(BigRat::zero);
                let iv = match mode {
                    0 => q_round(&v),
                    1 => q_floor(&v),
                    _ => q_ceil(&v),
                };
                let Some(sv) = to_safe_i64(&iv) else {
                    ok = false;
                    break;
                };
                cand.insert(nm.clone(), sv);
            }
            if ok && gdp_wired_kernel::check_witness(constraints, &cand) {
                return Some(cand);
            }
        }

        if var_names.len() <= 12 {
            let mut base: IndexMap<String, i64> = IndexMap::with_capacity(var_names.len());
            let mut ok = true;
            for nm in var_names {
                let v = rpt.get(nm).cloned().unwrap_or_else(BigRat::zero);
                let Some(sv) = to_safe_i64(&q_round(&v)) else {
                    ok = false;
                    break;
                };
                base.insert(nm.clone(), sv);
            }
            if ok {
                for nm in var_names {
                    for d in [-1i64, 1i64] {
                        let mut c = base.clone();
                        let Some(nv) = safe_add(c[nm], d) else {
                            continue;
                        };
                        c.insert(nm.clone(), nv);
                        if gdp_wired_kernel::check_witness(constraints, &c) {
                            return Some(c);
                        }
                    }
                }
                for dir in directions.iter().take(6) {
                    for step in [-1i64, 1i64] {
                        let mut c = base.clone();
                        let mut safe = true;
                        for (j, nm) in var_names.iter().enumerate() {
                            let nv = &BigInt::from(c[nm]) + &(&BigInt::from(step) * &dir[j]);
                            let Some(sv) = to_safe_i64(&nv) else {
                                safe = false;
                                break;
                            };
                            c.insert(nm.clone(), sv);
                        }
                        if safe && gdp_wired_kernel::check_witness(constraints, &c) {
                            return Some(c);
                        }
                    }
                }
            }
        }
    }
    None
}

fn normalize_dir_vec(v: &[BigInt]) -> Option<Vec<BigInt>> {
    let mut g = BigInt::zero();
    for x in v {
        g = g.gcd(x);
    }
    if g.is_zero() {
        return None;
    }
    let out: Vec<BigInt> = v.iter().map(|x| x / &g).collect();
    for x in &out {
        if x.is_negative() {
            return Some(out.into_iter().map(|y| -y).collect());
        }
        if x.is_positive() {
            return Some(out);
        }
    }
    None
}

fn build_lll_candidate_directions(
    var_names: &[String],
    constraints: &[Constraint],
    base_point: &IndexMap<String, BigRat>,
    sample_points: &[IndexMap<String, BigRat>],
) -> (Vec<Vec<BigInt>>, usize) {
    let n = var_names.len();
    let max_coef = BigInt::from(1_000_000i64);
    let mut seen: BTreeSet<Vec<BigInt>> = BTreeSet::new();
    let mut dirs: Vec<Vec<BigInt>> = Vec::new();
    let mut push_dir = |raw: &[BigInt]| {
        if let Some(norm) = normalize_dir_vec(raw) {
            if norm.iter().all(|x| x.abs() <= max_coef) && seen.insert(norm.clone()) {
                dirs.push(norm);
            }
        }
    };

    let scale = BigRat::from_int(256i64);
    let mut chords: Vec<Vec<BigInt>> = Vec::new();
    for pt in sample_points {
        let mut ch = Vec::with_capacity(n);
        let mut any = false;
        for nm in var_names {
            let p = pt.get(nm).cloned().unwrap_or_else(BigRat::zero);
            let b = base_point.get(nm).cloned().unwrap_or_else(BigRat::zero);
            let scaled = q_round(&p.sub(&b).mul(&scale));
            if !scaled.is_zero() {
                any = true;
            }
            ch.push(scaled);
        }
        if any {
            chords.push(ch);
        }
    }

    let mut swaps = 0usize;
    if (2..=20).contains(&n) && !chords.is_empty() {
        let s = chords.len();
        let mut lattice: Vec<Vec<BigInt>> = vec![vec![BigInt::zero(); s + n]; n];
        for i in 0..n {
            for t in 0..s {
                lattice[i][t] = chords[t][i].clone();
            }
            lattice[i][s + i] = BigInt::one();
        }
        let (red, sw) = lll_reduce(&lattice, 2_000);
        swaps += sw;
        for row in red {
            push_dir(&row[s..]);
        }
    }

    for c in constraints {
        let vec: Vec<BigInt> = var_names
            .iter()
            .map(|nm| BigInt::from(c.lin.get(nm)))
            .collect();
        if vec.iter().any(|v| !v.is_zero()) {
            push_dir(&vec);
        }
    }
    for i in 0..n {
        let mut u = vec![BigInt::zero(); n];
        u[i] = BigInt::one();
        push_dir(&u);
    }

    (dirs, swaps)
}

/// Finds a flat/thin integer direction `d ∈ ℤ^n` for the polytope defined by `constraints`
/// using exact LLL reduction on the polytope's chord lattice.
pub fn find_thin_direction(
    constraints: &[Constraint],
    point_hint: Option<&IndexMap<String, BigRat>>,
    max_opt_pivots: usize,
    budget: &mut WorkBudget,
) -> (Option<ThinDirection>, Option<IndexMap<String, i64>>, usize) {
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut var_names: Vec<String> = Vec::new();
    for c in constraints {
        for (k, v) in c.lin.iter_js_order() {
            if k != "1" && v != 0 && seen.insert(k.to_string()) {
                var_names.push(k.to_string());
            }
        }
    }
    var_names.sort_by(|a, b| cmp_utf16(a, b));
    let n = var_names.len();
    if n == 0 {
        return (None, None, 0);
    }

    let base_pt = match point_hint {
        Some(p) => p.clone(),
        None => match solve_facial_lp(constraints, &FacialLpOptions::default(), budget) {
            FacialLpVerdict::Sat { rational, .. } => rational,
            _ => return (None, None, 0),
        },
    };

    let mut samples = vec![base_pt.clone()];
    for nm in &var_names {
        for sign in [1i64, -1i64] {
            let mut obj = BTreeMap::new();
            obj.insert(nm.clone(), BigInt::from(sign));
            if let ExactOptResult::Optimal { primal, .. } =
                optimize_linear_exact(constraints, &obj, max_opt_pivots, budget)
            {
                samples.push(primal);
            }
        }
    }

    let (dirs, swaps) = build_lll_candidate_directions(&var_names, constraints, &base_pt, &samples);
    if let Some(w) = try_round_witness(constraints, &var_names, &samples, &dirs) {
        return (None, Some(w), swaps);
    }

    let mut best: Option<(ThinDirection, i64, bool)> = None;
    for dir in dirs {
        let mut obj_pos = BTreeMap::new();
        let mut obj_neg = BTreeMap::new();
        let mut dir_map = BTreeMap::new();
        let mut norm1 = 0i64;
        for (j, nm) in var_names.iter().enumerate() {
            if !dir[j].is_zero() {
                let Some(dj) = dir[j].to_i64() else {
                    continue;
                };
                obj_pos.insert(nm.clone(), dir[j].clone());
                obj_neg.insert(nm.clone(), -&dir[j]);
                dir_map.insert(nm.clone(), dj);
                norm1 = norm1.saturating_add(dj.abs());
            }
        }
        let max_opt = optimize_linear_exact(constraints, &obj_pos, max_opt_pivots, budget);
        let min_opt = optimize_linear_exact(constraints, &obj_neg, max_opt_pivots, budget);
        let (ExactOptResult::Optimal { value: max_val, .. }, ExactOptResult::Optimal { value: neg_min, .. }) =
            (max_opt, min_opt)
        else {
            continue;
        };
        let min_val = neg_min.neg();
        if min_val == max_val && min_val.den == BigInt::one() {
            continue;
        }
        let lo_int = q_ceil(&min_val);
        let hi_int = q_floor(&max_val);
        let slices = &(&hi_int - &lo_int) + &BigInt::one();

        let mut dot_pt = BigRat::zero();
        for (nm, &c) in &dir_map {
            let x = base_point_val(&base_pt, nm);
            dot_pt = dot_pt.add(&BigRat::from_int(c).mul(&x));
        }
        let is_frac = dot_pt.den != BigInt::one();
        let split_big = if is_frac {
            q_floor(&dot_pt)
        } else {
            (&lo_int + &hi_int).floor_div(&BigInt::from(2i64))
        };
        let clamped = if split_big < lo_int {
            lo_int.clone()
        } else if split_big >= hi_int && hi_int > lo_int {
            &hi_int - &BigInt::one()
        } else {
            split_big
        };
        let Some(split_at) = to_safe_i64(&clamped) else {
            continue;
        };
        let cand = ThinDirection {
            direction: dir_map,
            min_val,
            max_val,
            int_slices: slices.clone(),
            split_at,
        };
        let better = match &best {
            None => true,
            Some((b, b_n1, b_frac)) => {
                slices < b.int_slices
                    || (slices == b.int_slices && is_frac && !*b_frac)
                    || (slices == b.int_slices && is_frac == *b_frac && norm1 < *b_n1)
            }
        };
        if better {
            best = Some((cand, norm1, is_frac));
        }
    }

    (best.map(|(t, _, _)| t), None, swaps)
}

fn base_point_val(pt: &IndexMap<String, BigRat>, nm: &str) -> BigRat {
    pt.get(nm).cloned().unwrap_or_else(BigRat::zero)
}

// -------------------------------------------------------------------------------------------------
// 4. Cutting-Plane Closure + Thin-Direction Branch-and-Cut
// -------------------------------------------------------------------------------------------------

enum CutClosure {
    Refuted(Vec<Step>),
    Sat(IndexMap<String, i64>),
    Open {
        thin: Option<ThinDirection>,
    },
}

fn run_lll_cut_closure(
    constraints: &[Constraint],
    var_names: &[String],
    max_cut_rounds: usize,
    max_opt_pivots: usize,
    stats: &mut LllStats,
    budget: &mut WorkBudget,
) -> CutClosure {
    let mut builder = StepBuilder::new(constraints);
    if let Some(steps) = builder.pruned_refutation() {
        if gdp_wired_kernel::check_refutation(constraints, &steps, true) {
            return CutClosure::Refuted(steps);
        }
    }

    let mut last_thin: Option<ThinDirection> = None;

    for _round in 0..max_cut_rounds {
        if budget.exhausted() {
            break;
        }
        stats.cut_rounds += 1;
        let active_cs = builder.active_constraints();
        let lp_opts = FacialLpOptions {
            max_pivots: max_opt_pivots * 2,
            ..FacialLpOptions::default()
        };
        let lp = solve_facial_lp(&active_cs, &lp_opts, budget);
        let base_pt = match lp {
            FacialLpVerdict::Refuted { core, .. } => {
                builder.add_weighted_active_cut(&core.multipliers);
                if let Some(steps) = builder.pruned_refutation() {
                    if gdp_wired_kernel::check_refutation(constraints, &steps, true) {
                        return CutClosure::Refuted(steps);
                    }
                }
                break;
            }
            FacialLpVerdict::Sat { rational, .. } => rational,
            FacialLpVerdict::Unknown { .. } => break,
        };

        let mut cuts_added = 0usize;
        let mut samples: Vec<IndexMap<String, BigRat>> = vec![base_pt.clone()];

        // Step A: Optimize unit directions ±e_i -> collect vertices & emit Chvátal cuts.
        for nm in var_names {
            if budget.exhausted() {
                break;
            }
            for sign in [1i64, -1i64] {
                let mut obj = BTreeMap::new();
                obj.insert(nm.clone(), BigInt::from(sign));
                match optimize_linear_exact(&active_cs, &obj, max_opt_pivots, budget) {
                    ExactOptResult::Infeasible { core, .. } => {
                        builder.add_weighted_active_cut(&core.multipliers);
                        if let Some(steps) = builder.pruned_refutation() {
                            if gdp_wired_kernel::check_refutation(constraints, &steps, true) {
                                return CutClosure::Refuted(steps);
                            }
                        }
                    }
                    ExactOptResult::Optimal {
                        value,
                        dual,
                        primal,
                        ..
                    } => {
                        samples.push(primal);
                        if (value.den != BigInt::one() || !dual.is_empty())
                            && builder.add_weighted_active_cut(&dual)
                        {
                            cuts_added += 1;
                            stats.cuts_emitted += 1;
                            if let Some(steps) = builder.pruned_refutation() {
                                if gdp_wired_kernel::check_refutation(constraints, &steps, true) {
                                    return CutClosure::Refuted(steps);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        // Step B: Build LLL shape lattice & check for integer witness via rounding.
        let (dirs, swaps) = build_lll_candidate_directions(var_names, &active_cs, &base_pt, &samples);
        stats.lll_swaps += swaps;
        if let Some(w) = try_round_witness(constraints, var_names, &samples, &dirs) {
            return CutClosure::Sat(w);
        }

        // Step C: Evaluate LLL thin directions (emit Chvátal cuts & check for empty slab).
        let mut best_thin: Option<(ThinDirection, i64, bool)> = None;
        let max_eval = dirs.len().min((var_names.len() * 3).max(12));
        for dir in dirs.iter().take(max_eval) {
            if budget.exhausted() {
                break;
            }
            let mut obj_pos = BTreeMap::new();
            let mut obj_neg = BTreeMap::new();
            let mut dir_map = BTreeMap::new();
            let mut dir_lin_terms = IndexMap::new();
            let mut neg_lin_terms = IndexMap::new();
            let mut norm1 = 0i64;
            for (j, nm) in var_names.iter().enumerate() {
                if !dir[j].is_zero() {
                    let Some(dj) = dir[j].to_i64() else {
                        continue;
                    };
                    obj_pos.insert(nm.clone(), dir[j].clone());
                    obj_neg.insert(nm.clone(), -&dir[j]);
                    dir_map.insert(nm.clone(), dj);
                    dir_lin_terms.insert(nm.clone(), dj);
                    neg_lin_terms.insert(nm.clone(), -dj);
                    norm1 = norm1.saturating_add(dj.abs());
                }
            }

            let max_opt = optimize_linear_exact(&active_cs, &obj_pos, max_opt_pivots, budget);
            if let ExactOptResult::Infeasible { core, .. } = max_opt {
                builder.add_weighted_active_cut(&core.multipliers);
                if let Some(steps) = builder.pruned_refutation() {
                    if gdp_wired_kernel::check_refutation(constraints, &steps, true) {
                        return CutClosure::Refuted(steps);
                    }
                }
                continue;
            }
            let min_opt = optimize_linear_exact(&active_cs, &obj_neg, max_opt_pivots, budget);
            if let ExactOptResult::Infeasible { core, .. } = min_opt {
                builder.add_weighted_active_cut(&core.multipliers);
                if let Some(steps) = builder.pruned_refutation() {
                    if gdp_wired_kernel::check_refutation(constraints, &steps, true) {
                        return CutClosure::Refuted(steps);
                    }
                }
                continue;
            }
            let (
                ExactOptResult::Optimal {
                    value: max_val,
                    dual: max_dual,
                    primal: max_pt,
                    ..
                },
                ExactOptResult::Optimal {
                    value: neg_min,
                    dual: min_dual,
                    primal: min_pt,
                    ..
                },
            ) = (max_opt, min_opt)
            else {
                continue;
            };
            samples.push(max_pt.clone());
            samples.push(min_pt.clone());
            if let Some(w) = try_round_witness(constraints, var_names, &[max_pt, min_pt], &[]) {
                return CutClosure::Sat(w);
            }

            let min_val = neg_min.neg();
            let lo_int = q_ceil(&min_val);
            let hi_int = q_floor(&max_val);
            if (max_val.den != BigInt::one() || lo_int > hi_int)
                && builder.add_weighted_active_cut(&max_dual)
            {
                cuts_added += 1;
                stats.cuts_emitted += 1;
            }
            if (min_val.den != BigInt::one() || lo_int > hi_int)
                && builder.add_weighted_active_cut(&min_dual)
            {
                cuts_added += 1;
                stats.cuts_emitted += 1;
            }
            if lo_int > hi_int {
                let pos_sig = lin_var_sig(&Lin {
                    terms: dir_lin_terms,
                });
                let neg_sig = lin_var_sig(&Lin {
                    terms: neg_lin_terms,
                });
                let r_pos = builder
                    .active
                    .iter()
                    .copied()
                    .find(|&r| lin_var_sig(&builder.rows[r]) == pos_sig);
                let r_neg = builder
                    .active
                    .iter()
                    .copied()
                    .find(|&r| lin_var_sig(&builder.rows[r]) == neg_sig);
                if let (Some(rp), Some(rn)) = (r_pos, r_neg) {
                    builder.add_weighted_row_cut(&[(rp, BigRat::one()), (rn, BigRat::one())]);
                }
            }
            if let Some(steps) = builder.pruned_refutation() {
                if gdp_wired_kernel::check_refutation(constraints, &steps, true) {
                    return CutClosure::Refuted(steps);
                }
            }

            if min_val == max_val && min_val.den == BigInt::one() {
                continue;
            }
            let slices = &(&hi_int - &lo_int) + &BigInt::one();
            let mut dot_pt = BigRat::zero();
            for (nm, &c) in &dir_map {
                dot_pt = dot_pt.add(&BigRat::from_int(c).mul(&base_point_val(&base_pt, nm)));
            }
            let is_frac = dot_pt.den != BigInt::one();
            let split_big = if is_frac {
                q_floor(&dot_pt)
            } else {
                (&lo_int + &hi_int).floor_div(&BigInt::from(2i64))
            };
            let clamped = if split_big < lo_int {
                lo_int.clone()
            } else if split_big >= hi_int && hi_int > lo_int {
                &hi_int - &BigInt::one()
            } else {
                split_big
            };
            if let Some(split_at) = to_safe_i64(&clamped) {
                let cand = ThinDirection {
                    direction: dir_map,
                    min_val,
                    max_val,
                    int_slices: slices.clone(),
                    split_at,
                };
                let better = match &best_thin {
                    None => true,
                    Some((b, b_n1, b_frac)) => {
                        slices < b.int_slices
                            || (slices == b.int_slices && is_frac && !*b_frac)
                            || (slices == b.int_slices && is_frac == *b_frac && norm1 < *b_n1)
                    }
                };
                if better {
                    best_thin = Some((cand, norm1, is_frac));
                }
            }
        }
        last_thin = best_thin.map(|(t, _, _)| t);

        // Step D: Modular sub-row cuts + exact Gomory fractional cuts.
        let mod_added = builder.add_modular_cuts();
        cuts_added += mod_added;
        stats.cuts_emitted += mod_added;
        if let Some(steps) = builder.pruned_refutation() {
            if gdp_wired_kernel::check_refutation(constraints, &steps, true) {
                return CutClosure::Refuted(steps);
            }
        }

        for pt in samples.iter().take(6) {
            let g_added = builder.add_gomory_vertex_cuts(var_names, pt);
            cuts_added += g_added;
            stats.cuts_emitted += g_added;
            if let Some(steps) = builder.pruned_refutation() {
                if gdp_wired_kernel::check_refutation(constraints, &steps, true) {
                    return CutClosure::Refuted(steps);
                }
            }
        }

        if cuts_added == 0 {
            break;
        }
    }

    CutClosure::Open { thin: last_thin }
}

fn make_split_atom(thin: &ThinDirection) -> Lin {
    let mut terms = IndexMap::new();
    for (k, &c) in &thin.direction {
        if c != 0 {
            terms.insert(k.clone(), c);
        }
    }
    if thin.split_at != 0 {
        terms.insert("1".to_string(), -thin.split_at);
    }
    Lin { terms }
}

fn negate_atom(atom: &Lin) -> Option<Lin> {
    let mut terms = IndexMap::new();
    for (k, c) in atom.iter_js_order() {
        if k != "1" && c != 0 {
            let nc = safe_mul(c, -1)?;
            terms.insert(k.to_string(), nc);
        }
    }
    let c0 = safe_add(1, safe_mul(atom.constant(), -1)?)?;
    if c0 != 0 {
        terms.insert("1".to_string(), c0);
    }
    Some(Lin { terms })
}

enum BranchRec {
    Refuted(LllSplitTree),
    Sat(IndexMap<String, i64>),
    Unknown(Option<ThinDirection>),
}

/// Full Tier-3 LLL thin-direction Branch-and-Cut integer solver, returning either a verified integer
/// witness, a flat `Step` Chvátal–Gomory refutation, or a compact kernel-verifiable `LllSplitTree`.
pub fn solve_lll_branch(
    constraints: &[Constraint],
    opts: &LllBranchOptions,
    budget: &mut WorkBudget,
) -> LllBranchVerdict {
    let mut stats = LllStats::default();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut var_names: Vec<String> = Vec::new();
    for c in constraints {
        for (k, v) in c.lin.iter_js_order() {
            if !is_safe_int(v) {
                return LllBranchVerdict::Unknown {
                    thin_direction: None,
                    stats,
                };
            }
            if k != "1" && v != 0 && seen.insert(k.to_string()) {
                var_names.push(k.to_string());
            }
        }
    }
    var_names.sort_by(|a, b| cmp_utf16(a, b));

    #[allow(clippy::too_many_arguments)]
    fn go(
        root_cs: &[Constraint],
        cur_cs: &[Constraint],
        var_names: &[String],
        depth: usize,
        opts: &LllBranchOptions,
        stats: &mut LllStats,
        budget: &mut WorkBudget,
    ) -> BranchRec {
        if budget.exhausted() {
            return BranchRec::Unknown(None);
        }
        stats.branch_nodes += 1;
        if stats.branch_nodes > opts.max_branch_nodes {
            return BranchRec::Unknown(None);
        }

        let cut_budget = if depth == 0 {
            opts.max_cut_rounds
        } else {
            opts.max_cut_rounds.min(4)
        };
        let closed = run_lll_cut_closure(
            cur_cs,
            var_names,
            cut_budget,
            opts.max_opt_pivots,
            stats,
            budget,
        );
        let thin = match closed {
            CutClosure::Refuted(steps) => return BranchRec::Refuted(LllSplitTree::Leaf { steps }),
            CutClosure::Sat(w) => {
                if gdp_wired_kernel::check_witness(root_cs, &w) {
                    return BranchRec::Sat(w);
                }
                None
            }
            CutClosure::Open { thin } => thin,
        };

        if depth >= opts.max_depth {
            return BranchRec::Unknown(thin);
        }
        let Some(thin) = thin else {
            return BranchRec::Unknown(None);
        };
        if depth == 0 && stats.thin_direction.is_none() {
            stats.thin_direction = Some(thin.direction.clone());
        }

        let atom = make_split_atom(&thin);
        let Some(neg) = negate_atom(&atom) else {
            return BranchRec::Unknown(Some(thin));
        };

        let mut yes_cs = cur_cs.to_vec();
        yes_cs.push(Constraint::new(atom.clone(), "lll-yes"));
        let yes_tree = match go(root_cs, &yes_cs, var_names, depth + 1, opts, stats, budget) {
            BranchRec::Sat(w) => return BranchRec::Sat(w),
            BranchRec::Refuted(t) => t,
            BranchRec::Unknown(_) => return BranchRec::Unknown(Some(thin)),
        };

        let mut no_cs = cur_cs.to_vec();
        no_cs.push(Constraint::new(neg, "lll-no"));
        let no_tree = match go(root_cs, &no_cs, var_names, depth + 1, opts, stats, budget) {
            BranchRec::Sat(w) => return BranchRec::Sat(w),
            BranchRec::Refuted(t) => t,
            BranchRec::Unknown(_) => return BranchRec::Unknown(Some(thin)),
        };

        BranchRec::Refuted(LllSplitTree::Split {
            atom,
            yes: Box::new(yes_tree),
            no: Box::new(no_tree),
        })
    }

    match go(constraints, constraints, &var_names, 0, opts, &mut stats, budget) {
        BranchRec::Sat(witness) => LllBranchVerdict::Sat { witness, stats },
        BranchRec::Refuted(LllSplitTree::Leaf { steps }) => {
            LllBranchVerdict::Refuted { steps, stats }
        }
        BranchRec::Refuted(tree) => LllBranchVerdict::SplitRefuted { tree, stats },
        BranchRec::Unknown(thin_direction) => LllBranchVerdict::Unknown {
            thin_direction,
            stats,
        },
    }
}

/// Verifies an [`LllSplitTree`] against `constraints` using unmodified trusted
/// `gdp_wired_kernel::check_refutation` on every leaf!
pub fn check_lll_split_tree(constraints: &[Constraint], tree: &LllSplitTree) -> bool {
    match tree {
        LllSplitTree::Leaf { steps } => {
            gdp_wired_kernel::check_refutation(constraints, steps, true)
        }
        LllSplitTree::Split { atom, yes, no } => {
            if !atom.is_exact() {
                return false;
            }
            let Some(neg) = negate_atom(atom) else {
                return false;
            };
            let mut yes_cs = constraints.to_vec();
            yes_cs.push(Constraint::new(atom.clone(), ""));
            if !check_lll_split_tree(&yes_cs, yes) {
                return false;
            }
            let mut no_cs = constraints.to_vec();
            no_cs.push(Constraint::new(neg, ""));
            check_lll_split_tree(&no_cs, no)
        }
    }
}

/// Surgical fallback hook for `solver::solve_with_max_rows(..., integral = true)` on inexact
/// integer shadows: returns a flat kernel-checked `Step` refutation or verified integer witness.
pub(crate) fn lll_fallback_solve(
    constraints: &[Constraint],
    budget: &mut WorkBudget,
) -> Option<crate::solver::SolverVerdict> {
    if budget.exhausted() {
        return None;
    }
    let mut vars: BTreeSet<&str> = BTreeSet::new();
    for c in constraints {
        if !c.lin.is_exact() {
            return None;
        }
        for (k, v) in c.lin.iter_js_order() {
            if k != "1" && v != 0 {
                vars.insert(k);
            }
        }
    }
    if vars.is_empty() || vars.len() > 16 || constraints.len() > 128 {
        return None;
    }
    let opts = LllBranchOptions {
        max_cut_rounds: 6,
        max_branch_nodes: 24,
        max_depth: 6,
        max_opt_pivots: 1_500,
    };
    match solve_lll_branch(constraints, &opts, budget) {
        LllBranchVerdict::Refuted { steps, .. }
            if gdp_wired_kernel::check_refutation(constraints, &steps, true) =>
        {
            Some(crate::solver::SolverVerdict::Refuted { steps })
        }
        LllBranchVerdict::Sat { witness, .. }
            if gdp_wired_kernel::check_witness(constraints, &witness) =>
        {
            Some(crate::solver::SolverVerdict::Sat {
                witness,
                rational: None,
            })
        }
        _ => None,
    }
}
