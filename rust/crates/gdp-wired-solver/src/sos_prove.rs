//! Untrusted SOS / S-procedure synthesizer for degree-2 polynomial invariants and `Kern.Goal`s
//! (1:1 Rust twin of `core/sos-prove.ts`).
//!
//! Nothing here is trusted: every certificate synthesized here is checked by the trusted
//! `gdp_wired_kernel::sos_leaf` checker (`check_sos`, `check_quad_implies`, `check_sos_refute`,
//! `check_sos_goal`) before returning `proven = true, checked = true`.

use gdp_wired_ir::{BigInt, BigRat, C, E, Goal, Lin, is_safe_int};
use gdp_wired_kernel::{
    AffineForm, Path, PathAtom, QuadImpliesCert, QuadPoly, SosCert, SosLeafData, SosTerm, SosTree,
    canon, canon_flip, canon_poly, check_quad_implies, check_sos, check_sos_goal, check_sos_refute,
    check_sos_tree_at, eval_quad, factors_of, mul_affine, try_leaf_constraints,
};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

fn rat_half() -> BigRat {
    BigRat::new(BigInt::one(), BigInt::from(2i64))
}

fn rat_to_f64(q: &BigRat) -> f64 {
    let n = q
        .num
        .to_i128()
        .map(|v| v as f64)
        .unwrap_or_else(|| q.num.to_string().parse::<f64>().unwrap_or(0.0));
    let d = q
        .den
        .to_i128()
        .map(|v| v as f64)
        .unwrap_or_else(|| q.den.to_string().parse::<f64>().unwrap_or(1.0));
    if d == 0.0 { 0.0 } else { n / d }
}

fn approx_rational(x: f64, max_den: i64) -> BigRat {
    if !x.is_finite() || x <= 1e-12 {
        return BigRat::zero();
    }
    let max_d = BigInt::from(max_den);
    let mut p0 = BigInt::zero();
    let mut q0 = BigInt::one();
    let mut p1 = BigInt::one();
    let mut q1 = BigInt::zero();
    let mut rem = x;
    for _ in 0..32 {
        let a_f = rem.floor();
        if !a_f.is_finite() || a_f < 0.0 || a_f > 1e15 {
            break;
        }
        let a = BigInt::from(a_f as i64);
        let p2 = &(&a * &p1) + &p0;
        let q2 = &(&a * &q1) + &q0;
        if q2 > max_d {
            let k_max = (&max_d - &q0) / q1.clone();
            if k_max.is_positive() {
                let cand_p = &(&k_max * &p1) + &p0;
                let cand_q = &(&k_max * &q1) + &q0;
                let r1 = BigRat::new(p1.clone(), q1.clone());
                let r2 = BigRat::new(cand_p, cand_q);
                return if (rat_to_f64(&r2) - x).abs() < (rat_to_f64(&r1) - x).abs() {
                    r2
                } else {
                    r1
                };
            }
            return BigRat::new(p1, q1);
        }
        p0 = p1;
        q0 = q1;
        p1 = p2;
        q1 = q2;
        let frac = rem - a_f;
        if frac <= 1e-12 {
            break;
        }
        rem = 1.0 / frac;
    }
    if q1.is_zero() {
        BigRat::zero()
    } else {
        BigRat::new(p1, q1)
    }
}

// --- Ergonomic Degree-2 Polynomial Builder -------------------------------------------------------

#[derive(Clone, Debug)]
pub struct QuadExpr {
    pub poly: QuadPoly,
    pub degree: u8,
}

impl QuadExpr {
    pub fn konst(c: impl Into<BigInt>) -> Self {
        Self {
            poly: QuadPoly {
                quad: Vec::new(),
                lin: Vec::new(),
                constant: c.into(),
            },
            degree: 0,
        }
    }

    pub fn var(idx: usize) -> Self {
        Self {
            poly: QuadPoly {
                quad: Vec::new(),
                lin: vec![(idx, BigInt::one())],
                constant: BigInt::zero(),
            },
            degree: 1,
        }
    }

    fn from_poly(p: QuadPoly) -> Self {
        let c = canon_poly(&p);
        let deg = if !c.quad.is_empty() {
            2
        } else if !c.lin.is_empty() {
            1
        } else {
            0
        };
        Self {
            poly: c,
            degree: deg,
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        let mut quad = self.poly.quad.clone();
        quad.extend_from_slice(&other.poly.quad);
        let mut lin = self.poly.lin.clone();
        lin.extend_from_slice(&other.poly.lin);
        Self::from_poly(QuadPoly {
            quad,
            lin,
            constant: &self.poly.constant + &other.poly.constant,
        })
    }

    pub fn scale(&self, s: impl Into<BigInt>) -> Self {
        let sb = s.into();
        if sb.is_zero() {
            return Self::konst(0i64);
        }
        Self::from_poly(QuadPoly {
            quad: self
                .poly
                .quad
                .iter()
                .map(|(i, j, c)| (*i, *j, &sb * c))
                .collect(),
            lin: self.poly.lin.iter().map(|(i, c)| (*i, &sb * c)).collect(),
            constant: &sb * &self.poly.constant,
        })
    }

    pub fn sub(&self, other: &Self) -> Self {
        self.add(&other.scale(-1i64))
    }

    pub fn mul(&self, other: &Self) -> Option<Self> {
        if self.degree == 0 {
            return Some(other.scale(self.poly.constant.clone()));
        }
        if other.degree == 0 {
            return Some(self.scale(other.poly.constant.clone()));
        }
        if self.degree + other.degree > 2 {
            return None;
        }
        let fa = AffineForm {
            coefs: self.poly.lin.clone(),
            constant: self.poly.constant.clone(),
        };
        let fb = AffineForm {
            coefs: other.poly.lin.clone(),
            constant: other.poly.constant.clone(),
        };
        Some(Self::from_poly(mul_affine(&fa, &fb)))
    }

    pub fn sq(&self) -> Option<Self> {
        self.mul(self)
    }

    pub fn into_poly(self) -> QuadPoly {
        self.poly
    }
}

// --- Homogeneous Gram Matrix & Exact Pivoted LDL^T -----------------------------------------------

fn max_var_count(polys: &[QuadPoly]) -> usize {
    let mut n = 0usize;
    for p in polys {
        for &(i, j, _) in &p.quad {
            n = n.max(i + 1).max(j + 1);
        }
        for &(i, _) in &p.lin {
            n = n.max(i + 1);
        }
    }
    n
}

fn poly_to_gram_q(p: &QuadPoly, n_vars: usize) -> Vec<Vec<BigRat>> {
    let d = n_vars + 1;
    let mut g = vec![vec![BigRat::zero(); d]; d];
    let half = rat_half();
    for (i, j, c) in &p.quad {
        if i == j {
            g[*i][*i] = g[*i][*i].add(&BigRat::from_int(c.clone()));
        } else {
            let h = BigRat::from_int(c.clone()).mul(&half);
            g[*i][*j] = g[*i][*j].add(&h);
            g[*j][*i] = g[*j][*i].add(&h);
        }
    }
    for (i, c) in &p.lin {
        let h = BigRat::from_int(c.clone()).mul(&half);
        g[*i][n_vars] = g[*i][n_vars].add(&h);
        g[n_vars][*i] = g[n_vars][*i].add(&h);
    }
    g[n_vars][n_vars] = BigRat::from_int(p.constant.clone());
    g
}

fn combine_gram_q(
    goal_g: &[Vec<BigRat>],
    hyp_gs: &[Vec<Vec<BigRat>>],
    lambdas: &[BigRat],
) -> Vec<Vec<BigRat>> {
    let d = goal_g.len();
    let mut r = goal_g.to_vec();
    for (k, lam) in lambdas.iter().enumerate() {
        if lam.is_zero() {
            continue;
        }
        let h = &hyp_gs[k];
        for i in 0..d {
            for j in 0..d {
                if !h[i][j].is_zero() {
                    r[i][j] = r[i][j].sub(&lam.mul(&h[i][j]));
                }
            }
        }
    }
    r
}

struct RationalSosTerm {
    weight: BigRat,
    form: AffineForm,
}

fn ldl_decompose_q(r0: &[Vec<BigRat>], n_vars: usize) -> Option<Vec<RationalSosTerm>> {
    let d = n_vars + 1;
    let mut r = r0.to_vec();
    let mut terms = Vec::new();

    for _ in 0..d {
        let mut pivot: Option<usize> = None;
        let mut best_score = BigInt::zero();
        for i in 0..d {
            let diag = &r[i][i];
            if diag.is_negative() {
                return None;
            }
            if diag.is_positive() {
                let penalty = if i == n_vars {
                    BigInt::from(1_000_000i64)
                } else {
                    BigInt::zero()
                };
                let score = &(&penalty + &diag.num.abs()) + &diag.den;
                if pivot.is_none() || score < best_score {
                    pivot = Some(i);
                    best_score = score;
                }
            }
        }
        let Some(p) = pivot else {
            for i in 0..d {
                for j in (i + 1)..d {
                    if !r[i][j].is_zero() {
                        return None;
                    }
                }
            }
            return Some(terms);
        };

        let diag = r[p][p].clone();
        let row = r[p].clone();

        for i in 0..d {
            if row[i].is_zero() {
                continue;
            }
            let ri_over_d = row[i].div(&diag);
            for j in i..d {
                if row[j].is_zero() {
                    continue;
                }
                let updated = r[i][j].sub(&ri_over_d.mul(&row[j]));
                r[i][j] = updated.clone();
                r[j][i] = updated;
            }
        }

        let mut den_lcm = BigInt::one();
        for q in &row {
            if !q.is_zero() {
                den_lcm = den_lcm.lcm(&q.den);
            }
        }
        let int_vec: Vec<BigInt> = row
            .iter()
            .map(|q| &q.num * &(&den_lcm / &q.den))
            .collect();
        let mut g = BigInt::zero();
        for v in &int_vec {
            if !v.is_zero() {
                g = if g.is_zero() { v.abs() } else { g.gcd(v) };
            }
        }
        if g.is_zero() {
            continue;
        }
        let mut prim: Vec<BigInt> = int_vec.iter().map(|v| v / &g).collect();
        if let Some(first_nz) = prim.iter().find(|v| !v.is_zero()) {
            if first_nz.is_negative() {
                for v in &mut prim {
                    *v = -&*v;
                }
            }
        }

        let weight = BigRat::new(&g * &g, &den_lcm * &den_lcm).div(&diag);
        let mut coefs = Vec::new();
        for (j, v) in prim.iter().take(n_vars).enumerate() {
            if !v.is_zero() {
                coefs.push((j, v.clone()));
            }
        }
        terms.push(RationalSosTerm {
            weight,
            form: AffineForm {
                coefs,
                constant: prim[n_vars].clone(),
            },
        });
    }

    for i in 0..d {
        for j in 0..d {
            if !r[i][j].is_zero() {
                return None;
            }
        }
    }
    Some(terms)
}

fn finalize_sos_cert(terms: Vec<RationalSosTerm>) -> SosCert {
    let mut den_lcm = BigInt::one();
    for t in &terms {
        den_lcm = den_lcm.lcm(&t.weight.den);
    }
    let mut scale_val = den_lcm.clone();
    let mut weights: Vec<BigInt> = terms
        .iter()
        .map(|t| &t.weight.num * &(&den_lcm / &t.weight.den))
        .collect();
    let mut g = scale_val.clone();
    for w in &weights {
        if !w.is_zero() {
            g = g.gcd(w);
        }
    }
    if g > BigInt::one() {
        scale_val = &scale_val / &g;
        for w in &mut weights {
            *w = &*w / &g;
        }
    }
    SosCert {
        scale: scale_val,
        terms: terms
            .into_iter()
            .zip(weights)
            .map(|(t, w)| SosTerm {
                weight: w,
                form: t.form,
            })
            .collect(),
    }
}

fn finalize_implies_cert(lambdas: &[BigRat], terms: Vec<RationalSosTerm>) -> QuadImpliesCert {
    let mut den_lcm = BigInt::one();
    for lam in lambdas {
        den_lcm = den_lcm.lcm(&lam.den);
    }
    for t in &terms {
        den_lcm = den_lcm.lcm(&t.weight.den);
    }
    let mut scale_val = den_lcm.clone();
    let mut mults: Vec<BigInt> = lambdas
        .iter()
        .map(|lam| &lam.num * &(&den_lcm / &lam.den))
        .collect();
    let mut weights: Vec<BigInt> = terms
        .iter()
        .map(|t| &t.weight.num * &(&den_lcm / &t.weight.den))
        .collect();
    let mut g = scale_val.clone();
    for m in &mults {
        if !m.is_zero() {
            g = g.gcd(m);
        }
    }
    for w in &weights {
        if !w.is_zero() {
            g = g.gcd(w);
        }
    }
    if g > BigInt::one() {
        scale_val = &scale_val / &g;
        for m in &mut mults {
            *m = &*m / &g;
        }
        for w in &mut weights {
            *w = &*w / &g;
        }
    }
    QuadImpliesCert {
        scale: scale_val,
        mults,
        sos: terms
            .into_iter()
            .zip(weights)
            .map(|(t, w)| SosTerm {
                weight: w,
                form: t.form,
            })
            .collect(),
    }
}

// --- Symmetric Jacobi Eigendecomposition ---------------------------------------------------------

fn min_eigenpair(m0: &[Vec<f64>]) -> (f64, Vec<f64>) {
    let n = m0.len();
    if n == 0 {
        return (0.0, Vec::new());
    }
    let mut a = m0.to_vec();
    let mut v = vec![vec![0.0; n]; n];
    for (i, row) in v.iter_mut().enumerate() {
        row[i] = 1.0;
    }

    for _ in 0..60 {
        let mut max_off = 0.0;
        let mut p = 0;
        let mut q = 1;
        for i in 0..n {
            for j in (i + 1)..n {
                let val = a[i][j].abs();
                if val > max_off {
                    max_off = val;
                    p = i;
                    q = j;
                }
            }
        }
        if max_off <= 1e-13 {
            break;
        }
        let app = a[p][p];
        let aqq = a[q][q];
        let apq = a[p][q];
        let tau = (aqq - app) / (2.0 * apq);
        let t = if tau >= 0.0 {
            1.0 / (tau + (1.0 + tau * tau).sqrt())
        } else {
            -1.0 / (-tau + (1.0 + tau * tau).sqrt())
        };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;

        a[p][p] = app - t * apq;
        a[q][q] = aqq + t * apq;
        a[p][q] = 0.0;
        a[q][p] = 0.0;
        for k in 0..n {
            if k == p || k == q {
                continue;
            }
            let akp = a[k][p];
            let akq = a[k][q];
            a[k][p] = c * akp - s * akq;
            a[p][k] = a[k][p];
            a[k][q] = s * akp + c * akq;
            a[q][k] = a[k][q];
        }
        for row in &mut v {
            let vkp = row[p];
            let vkq = row[q];
            row[p] = c * vkp - s * vkq;
            row[q] = s * vkp + c * vkq;
        }
    }

    let mut best_idx = 0;
    let mut best_eig = a[0][0];
    for (i, row) in a.iter().enumerate().skip(1) {
        if row[i] < best_eig {
            best_eig = row[i];
            best_idx = i;
        }
    }
    let vec = v.iter().map(|row| row[best_idx]).collect();
    (best_eig, vec)
}

fn find_counterexample(
    poly: &QuadPoly,
    hyps: &[QuadPoly],
    n_vars: usize,
) -> Option<Vec<BigInt>> {
    let satisfies = |pt: &[BigInt]| -> bool {
        if !eval_quad(poly, pt).is_negative() {
            return false;
        }
        hyps.iter().all(|h| !eval_quad(h, pt).is_negative())
    };

    let zero = vec![BigInt::zero(); n_vars];
    if satisfies(&zero) {
        return Some(zero);
    }
    for i in 0..n_vars {
        for v in [1i64, -1, 2, -2, 5, -5] {
            let mut pt = zero.clone();
            pt[i] = BigInt::from(v);
            if satisfies(&pt) {
                return Some(pt);
            }
        }
    }
    for i in 0..n_vars {
        for j in (i + 1)..n_vars {
            for vi in [1i64, -1, 2] {
                for vj in [1i64, -1, 2] {
                    let mut pt = zero.clone();
                    pt[i] = BigInt::from(vi);
                    pt[j] = BigInt::from(vj);
                    if satisfies(&pt) {
                        return Some(pt);
                    }
                }
            }
        }
    }
    if n_vars > 0 {
        let gf: Vec<Vec<f64>> = poly_to_gram_q(poly, n_vars)
            .iter()
            .map(|r| r.iter().map(rat_to_f64).collect())
            .collect();
        let (eig, vec) = min_eigenpair(&gf);
        if eig < -1e-12 {
            let z_last = vec[n_vars];
            for sf in [1.0, 2.0, 4.0, 10.0, 25.0, 100.0] {
                let mut pt = Vec::with_capacity(n_vars);
                for &vi in vec.iter().take(n_vars) {
                    let coord = if z_last.abs() > 1e-6 {
                        (vi / z_last) * sf
                    } else {
                        vi * sf
                    };
                    pt.push(BigInt::from(coord.round() as i64));
                }
                if satisfies(&pt) {
                    return Some(pt);
                }
            }
        }
    }
    None
}

// --- Exact Rational Linear & Nonnegative Phase-I Simplex -----------------------------------------

fn solve_linear_system_q(
    a0: &[Vec<BigRat>],
    b0: &[BigRat],
) -> Option<(Vec<BigRat>, Vec<Vec<BigRat>>)> {
    let m = a0.len();
    let n = if m > 0 { a0[0].len() } else { 0 };
    let mut mat: Vec<Vec<BigRat>> = a0
        .iter()
        .enumerate()
        .map(|(i, row)| {
            let mut r = row.clone();
            r.push(b0[i].clone());
            r
        })
        .collect();

    let mut pivot_cols = Vec::new();
    let mut r = 0usize;
    for c in 0..n {
        if r >= m {
            break;
        }
        let Some(piv) = (r..m).find(|&i| !mat[i][c].is_zero()) else {
            continue;
        };
        if piv != r {
            mat.swap(r, piv);
        }
        let pv = mat[r][c].clone();
        for j in c..=n {
            mat[r][j] = mat[r][j].div(&pv);
        }
        for i in 0..m {
            if i == r || mat[i][c].is_zero() {
                continue;
            }
            let f = mat[i][c].clone();
            for j in c..=n {
                let sub = f.mul(&mat[r][j]);
                mat[i][j] = mat[i][j].sub(&sub);
            }
        }
        pivot_cols.push(c);
        r += 1;
    }
    for row in mat.iter().skip(r) {
        if !row[n].is_zero() {
            return None;
        }
    }
    let pivot_set: HashSet<usize> = pivot_cols.iter().copied().collect();
    let mut particular = vec![BigRat::zero(); n];
    for (i, &pc) in pivot_cols.iter().enumerate() {
        particular[pc] = mat[i][n].clone();
    }
    let mut null_basis = Vec::new();
    for fc in 0..n {
        if pivot_set.contains(&fc) {
            continue;
        }
        let mut vec = vec![BigRat::zero(); n];
        vec[fc] = BigRat::one();
        for (i, &pc) in pivot_cols.iter().enumerate() {
            vec[pc] = mat[i][fc].neg();
        }
        null_basis.push(vec);
    }
    Some((particular, null_basis))
}

fn solve_nonneg_linear_q(a0: &[Vec<BigRat>], b0: &[BigRat]) -> Option<Vec<BigRat>> {
    let (particular, null_basis) = solve_linear_system_q(a0, b0)?;
    if particular.iter().all(|v| !v.is_negative()) {
        return Some(particular);
    }
    if null_basis.is_empty() {
        return None;
    }

    let n = if !a0.is_empty() { a0[0].len() } else { 0 };
    let mut rows_a = Vec::new();
    let mut rhs_b = Vec::new();
    for (row, bi) in a0.iter().zip(b0.iter()) {
        if row.iter().all(BigRat::is_zero) {
            if !bi.is_zero() {
                return None;
            }
            continue;
        }
        if bi.is_negative() {
            rows_a.push(row.iter().map(BigRat::neg).collect::<Vec<_>>());
            rhs_b.push(bi.neg());
        } else {
            rows_a.push(row.clone());
            rhs_b.push(bi.clone());
        }
    }
    let m = rows_a.len();
    if m == 0 {
        return Some(vec![BigRat::zero(); n]);
    }

    let total_vars = n + m;
    let mut tab = vec![vec![BigRat::zero(); total_vars + 1]; m + 1];
    let mut basis = Vec::with_capacity(m);
    for i in 0..m {
        for j in 0..n {
            tab[i][j] = rows_a[i][j].clone();
        }
        tab[i][n + i] = BigRat::one();
        tab[i][total_vars] = rhs_b[i].clone();
        basis.push(n + i);
    }
    for j in 0..n {
        let mut s = BigRat::zero();
        for row in tab.iter().take(m) {
            s = s.sub(&row[j]);
        }
        tab[m][j] = s;
    }
    {
        let mut s = BigRat::zero();
        for row in tab.iter().take(m) {
            s = s.sub(&row[total_vars]);
        }
        tab[m][total_vars] = s;
    }

    let max_iters = ((m + n + 4) * 30).min(2000);
    for _ in 0..max_iters {
        let Some(enter) = (0..total_vars).find(|&j| tab[m][j].is_negative()) else {
            break;
        };
        let mut leave: Option<usize> = None;
        let mut best_ratio: Option<BigRat> = None;
        for i in 0..m {
            let a = &tab[i][enter];
            if !a.is_positive() {
                continue;
            }
            let ratio = tab[i][total_vars].div(a);
            let better = match (&best_ratio, leave) {
                (None, _) => true,
                (Some(br), Some(lv)) => {
                    ratio < *br || (ratio == *br && basis[i] < basis[lv])
                }
                _ => false,
            };
            if better {
                best_ratio = Some(ratio);
                leave = Some(i);
            }
        }
        let leave = leave?;
        let pv = tab[leave][enter].clone();
        for j in 0..=total_vars {
            tab[leave][j] = tab[leave][j].div(&pv);
        }
        for i in 0..=m {
            if i == leave || tab[i][enter].is_zero() {
                continue;
            }
            let f = tab[i][enter].clone();
            for j in 0..=total_vars {
                let sub = f.mul(&tab[leave][j]);
                tab[i][j] = tab[i][j].sub(&sub);
            }
        }
        basis[leave] = enter;
    }

    if !tab[m][total_vars].is_zero() {
        return None;
    }
    let mut x = vec![BigRat::zero(); n];
    for (i, &col) in basis.iter().enumerate() {
        if col < n {
            x[col] = tab[i][total_vars].clone();
        } else if !tab[i][total_vars].is_zero() {
            return None;
        }
    }
    Some(x)
}

fn try_exact_conic_match(hyps: &[QuadPoly], goal: &QuadPoly) -> Option<Vec<BigRat>> {
    if hyps.is_empty() {
        return None;
    }
    let mut mono_keys = BTreeSet::new();
    let mut collect = |p: &QuadPoly| {
        for &(i, j, _) in &p.quad {
            mono_keys.insert((0u8, i, j));
        }
        for &(i, _) in &p.lin {
            mono_keys.insert((1u8, i, 0));
        }
        if !p.constant.is_zero() {
            mono_keys.insert((2u8, 0, 0));
        }
    };
    collect(goal);
    for h in hyps {
        collect(h);
    }
    let key_index: BTreeMap<(u8, usize, usize), usize> = mono_keys
        .into_iter()
        .enumerate()
        .map(|(idx, k)| (k, idx))
        .collect();
    let rows = key_index.len();
    let cols = hyps.len();
    let mut a = vec![vec![BigRat::zero(); cols]; rows];
    let mut b = vec![BigRat::zero(); rows];

    for (i, j, c) in &goal.quad {
        b[key_index[&(0, *i, *j)]] = BigRat::from_int(c.clone());
    }
    for (i, c) in &goal.lin {
        b[key_index[&(1, *i, 0)]] = BigRat::from_int(c.clone());
    }
    if !goal.constant.is_zero() {
        b[key_index[&(2, 0, 0)]] = BigRat::from_int(goal.constant.clone());
    }

    for (col, h) in hyps.iter().enumerate() {
        for (i, j, c) in &h.quad {
            a[key_index[&(0, *i, *j)]][col] = BigRat::from_int(c.clone());
        }
        for (i, c) in &h.lin {
            a[key_index[&(1, *i, 0)]][col] = BigRat::from_int(c.clone());
        }
        if !h.constant.is_zero() {
            a[key_index[&(2, 0, 0)]][col] = BigRat::from_int(h.constant.clone());
        }
    }

    solve_nonneg_linear_q(&a, &b)
}

fn try_candidate_lambdas(
    goal_g: &[Vec<BigRat>],
    hyp_gs: &[Vec<Vec<BigRat>>],
    n_vars: usize,
    lambdas: &[BigRat],
) -> Option<QuadImpliesCert> {
    if lambdas.iter().any(BigRat::is_negative) {
        return None;
    }
    let r = combine_gram_q(goal_g, hyp_gs, lambdas);
    let terms = ldl_decompose_q(&r, n_vars)?;
    Some(finalize_implies_cert(lambdas, terms))
}

fn try_single_hyp_s_procedure(
    goal_g: &[Vec<BigRat>],
    hyp_g: &[Vec<BigRat>],
    n_vars: usize,
) -> Option<QuadImpliesCert> {
    let d = n_vars + 1;
    let mut candidates = vec![
        BigRat::zero(),
        BigRat::one(),
        BigRat::from_int(2i64),
        BigRat::from_int(4i64),
        rat_half(),
    ];
    let mut lo = 0.0f64;
    let mut hi = f64::INFINITY;

    for i in 0..d {
        let gii = rat_to_f64(&goal_g[i][i]);
        let hii = rat_to_f64(&hyp_g[i][i]);
        if !hyp_g[i][i].is_zero() {
            let ratio = goal_g[i][i].div(&hyp_g[i][i]);
            if !ratio.is_negative() {
                candidates.push(ratio);
            }
            let rf = gii / hii;
            if hii > 0.0 {
                hi = hi.min(rf);
            } else {
                lo = lo.max(rf);
            }
        } else if goal_g[i][i].is_negative() {
            return None;
        }
        for j in (i + 1)..d {
            if !hyp_g[i][j].is_zero() {
                let ratio = goal_g[i][j].div(&hyp_g[i][j]);
                if !ratio.is_negative() {
                    candidates.push(ratio);
                }
            }
            let gjj = rat_to_f64(&goal_g[j][j]);
            let hjj = rat_to_f64(&hyp_g[j][j]);
            let gij = rat_to_f64(&goal_g[i][j]);
            let hij = rat_to_f64(&hyp_g[i][j]);
            let qa = hii * hjj - hij * hij;
            let qb = -(gii * hjj + gjj * hii - 2.0 * gij * hij);
            let qc = gii * gjj - gij * gij;
            if qa.abs() > 1e-12 {
                let disc = qb * qb - 4.0 * qa * qc;
                if disc >= -1e-10 {
                    let sq = disc.max(0.0).sqrt();
                    let r1 = (-qb - sq) / (2.0 * qa);
                    let r2 = (-qb + sq) / (2.0 * qa);
                    let r_min = r1.min(r2);
                    let r_max = r1.max(r2);
                    if r_min >= 0.0 {
                        candidates.push(approx_rational(r_min, 1000));
                    }
                    if r_max >= 0.0 {
                        candidates.push(approx_rational(r_max, 1000));
                    }
                    if qa < 0.0 {
                        lo = lo.max(r_min);
                        hi = hi.min(r_max);
                    } else if r_max >= 0.0 {
                        candidates.push(approx_rational(r_max + 1.0, 100));
                    }
                }
            } else if qb.abs() > 1e-12 {
                let root = -qc / qb;
                if root >= 0.0 {
                    candidates.push(approx_rational(root, 1000));
                }
                if qb > 0.0 {
                    lo = lo.max(root);
                } else {
                    hi = hi.min(root);
                }
            }
        }
    }

    if lo <= hi + 1e-9 && lo.is_finite() {
        let mid = if hi.is_finite() { 0.5 * (lo + hi) } else { lo + 1.0 };
        if mid >= 0.0 {
            candidates.push(approx_rational(lo, 1000));
            candidates.push(approx_rational(mid, 100));
            if hi.is_finite() && hi >= 0.0 {
                candidates.push(approx_rational(hi, 1000));
            }
        }
    }

    let mut seen = HashSet::new();
    let single_slice = [hyp_g.to_vec()];
    for lam in candidates {
        if lam.is_negative() || !seen.insert(lam.clone()) {
            continue;
        }
        if let Some(cert) = try_candidate_lambdas(goal_g, &single_slice, n_vars, &[lam]) {
            return Some(cert);
        }
    }
    None
}

fn try_zero_diag_elimination(
    goal_g: &[Vec<BigRat>],
    hyp_gs: &[Vec<Vec<BigRat>>],
    n_vars: usize,
) -> Option<QuadImpliesCert> {
    let d = n_vars + 1;
    let mut eq_a = Vec::new();
    let mut eq_b = Vec::new();
    for i in 0..d {
        if !goal_g[i][i].is_zero() || hyp_gs.iter().any(|h| !h[i][i].is_zero()) {
            continue;
        }
        for j in 0..d {
            if j == i {
                continue;
            }
            let row: Vec<BigRat> = hyp_gs.iter().map(|h| h[i][j].clone()).collect();
            let rhs = goal_g[i][j].clone();
            if rhs.is_zero() && row.iter().all(BigRat::is_zero) {
                continue;
            }
            eq_a.push(row);
            eq_b.push(rhs);
        }
    }
    if eq_a.is_empty() {
        return None;
    }
    let lam = solve_nonneg_linear_q(&eq_a, &eq_b)?;
    try_candidate_lambdas(goal_g, hyp_gs, n_vars, &lam)
}

fn try_polyak_sdp_feasibility(
    goal_g: &[Vec<BigRat>],
    hyp_gs: &[Vec<Vec<BigRat>>],
    n_vars: usize,
) -> Option<QuadImpliesCert> {
    let d = n_vars + 1;
    let m = hyp_gs.len();
    if m == 0 {
        return None;
    }
    let gf: Vec<Vec<f64>> = goal_g
        .iter()
        .map(|r| r.iter().map(rat_to_f64).collect())
        .collect();
    let hfs: Vec<Vec<Vec<f64>>> = hyp_gs
        .iter()
        .map(|h| {
            h.iter()
                .map(|r| r.iter().map(rat_to_f64).collect())
                .collect()
        })
        .collect();

    let eval_m = |lam: &[f64]| -> Vec<Vec<f64>> {
        let mut mat = gf.clone();
        for (k, &lk) in lam.iter().enumerate() {
            if lk == 0.0 {
                continue;
            }
            for i in 0..d {
                for j in 0..d {
                    mat[i][j] -= lk * hfs[k][i][j];
                }
            }
        }
        mat
    };

    let quad_eval_f = |mat: &[Vec<f64>], v: &[f64]| -> f64 {
        let mut total = 0.0;
        for i in 0..d {
            let mut rs = 0.0;
            for j in 0..d {
                rs += mat[i][j] * v[j];
            }
            total += v[i] * rs;
        }
        total
    };

    let try_snap = |lam: &[f64]| -> Option<QuadImpliesCert> {
        for max_den in [1i64, 4, 12, 60, 1000, 10000] {
            let qlam: Vec<BigRat> = lam.iter().map(|&v| approx_rational(v, max_den)).collect();
            if let Some(cert) = try_candidate_lambdas(goal_g, hyp_gs, n_vars, &qlam) {
                return Some(cert);
            }
        }
        None
    };

    for margin in [0.0f64, 1e-3, 1e-2] {
        let mut lam = vec![0.0f64; m];
        for iter in 0..500 {
            let mat = eval_m(&lam);
            let (eig, vec) = min_eigenpair(&mat);
            if eig >= -1e-9 {
                if let Some(cert) = try_snap(&lam) {
                    return Some(cert);
                }
                if margin == 0.0 && eig >= -1e-12 {
                    break;
                }
            }
            if eig >= margin - 1e-12 {
                if let Some(cert) = try_snap(&lam) {
                    return Some(cert);
                }
                break;
            }
            let mut norm_sq = 0.0;
            let mut g = Vec::with_capacity(m);
            for hf in &hfs {
                let gk = -quad_eval_f(hf, &vec);
                norm_sq += gk * gk;
                g.push(gk);
            }
            if norm_sq <= 1e-18 {
                break;
            }
            let step = (margin - eig) / norm_sq;
            for k in 0..m {
                lam[k] = (lam[k] + step * g[k]).max(0.0);
            }
            if iter % 25 == 24 {
                if let Some(cert) = try_snap(&lam) {
                    return Some(cert);
                }
            }
        }
        if let Some(cert) = try_snap(&lam) {
            return Some(cert);
        }
    }
    None
}

// --- Public Untrusted Prover API (every proven result is kernel-checked!) ------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SosProveResult {
    pub proven: bool,
    pub checked: bool,
    pub cert: Option<SosCert>,
    pub counterexample: Option<Vec<BigInt>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuadImpliesProveResult {
    pub proven: bool,
    pub checked: bool,
    pub cert: Option<QuadImpliesCert>,
    pub counterexample: Option<Vec<BigInt>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SosGoalProveResult {
    pub proven: bool,
    pub checked: bool,
    pub tree: Option<SosTree>,
}

/// Automatically synthesizes a kernel-checked integer SOS certificate proving `0 <= poly(x)`.
pub fn prove_sos(poly: &QuadPoly) -> SosProveResult {
    let c_poly = canon_poly(poly);
    let n_vars = max_var_count(std::slice::from_ref(&c_poly));
    let g = poly_to_gram_q(&c_poly, n_vars);
    if let Some(terms) = ldl_decompose_q(&g, n_vars) {
        let cert = finalize_sos_cert(terms);
        if check_sos(poly, &cert) {
            return SosProveResult {
                proven: true,
                checked: true,
                cert: Some(cert),
                counterexample: None,
            };
        }
    }
    SosProveResult {
        proven: false,
        checked: false,
        cert: None,
        counterexample: find_counterexample(&c_poly, &[], n_vars),
    }
}

/// Automatically synthesizes a kernel-checked S-procedure + SOS certificate proving
/// `(∀ H ∈ hyps, 0 <= H(x)) -> 0 <= goal(x)`.
pub fn prove_quad_implies(hyps: &[QuadPoly], goal: &QuadPoly) -> QuadImpliesProveResult {
    let c_goal = canon_poly(goal);
    let c_hyps: Vec<QuadPoly> = hyps.iter().map(canon_poly).collect();
    let mut all = Vec::with_capacity(c_hyps.len() + 1);
    all.push(c_goal.clone());
    all.extend_from_slice(&c_hyps);
    let n_vars = max_var_count(&all);

    let goal_g = poly_to_gram_q(&c_goal, n_vars);
    let hyp_gs: Vec<Vec<Vec<BigRat>>> = c_hyps
        .iter()
        .map(|h| poly_to_gram_q(h, n_vars))
        .collect();

    let verify = |cert: Option<QuadImpliesCert>| -> Option<QuadImpliesProveResult> {
        let cert = cert?;
        if check_quad_implies(hyps, goal, &cert) {
            Some(QuadImpliesProveResult {
                proven: true,
                checked: true,
                cert: Some(cert),
                counterexample: None,
            })
        } else {
            None
        }
    };

    // Stage 1: direct SOS (`mults = 0`).
    if let Some(terms) = ldl_decompose_q(&goal_g, n_vars) {
        let cert = finalize_implies_cert(&vec![BigRat::zero(); c_hyps.len()], terms);
        if let Some(ok) = verify(Some(cert)) {
            return ok;
        }
    }

    if !c_hyps.is_empty() {
        // Stage 2A: exact nonnegative conic match (`sos = []`).
        if let Some(conic) = try_exact_conic_match(&c_hyps, &c_goal) {
            let cert = finalize_implies_cert(&conic, Vec::new());
            if let Some(ok) = verify(Some(cert)) {
                return ok;
            }
        }

        // Stage 2B: single-hypothesis Yakubovich S-lemma + forced zero-diagonal elimination.
        if c_hyps.len() == 1 {
            if let Some(ok) = verify(try_single_hyp_s_procedure(&goal_g, &hyp_gs[0], n_vars)) {
                return ok;
            }
        } else {
            for (i, hg) in hyp_gs.iter().enumerate() {
                if let Some(single) = try_single_hyp_s_procedure(&goal_g, hg, n_vars) {
                    let mut mults = vec![BigInt::zero(); c_hyps.len()];
                    if let Some(m0) = single.mults.first() {
                        mults[i] = m0.clone();
                    }
                    let lifted = QuadImpliesCert {
                        scale: single.scale,
                        mults,
                        sos: single.sos,
                    };
                    if let Some(ok) = verify(Some(lifted)) {
                        return ok;
                    }
                }
            }
            if let Some(ok) = verify(try_zero_diag_elimination(&goal_g, &hyp_gs, n_vars)) {
                return ok;
            }
        }

        // Stage 3: general multi-hypothesis Polyak SDP projection + exact rational snapping.
        if let Some(ok) = verify(try_polyak_sdp_feasibility(&goal_g, &hyp_gs, n_vars)) {
            return ok;
        }
    }

    QuadImpliesProveResult {
        proven: false,
        checked: false,
        cert: None,
        counterexample: find_counterexample(&c_goal, &c_hyps, n_vars),
    }
}

/// Automatically synthesizes a kernel-checked SOS / S-procedure refutation proving
/// `¬ ∀ H ∈ hyps, 0 <= H(x)`.
pub fn prove_sos_refute(hyps: &[QuadPoly]) -> QuadImpliesProveResult {
    let res = prove_quad_implies(hyps, &QuadPoly::neg_one());
    if res.proven {
        if let Some(cert) = &res.cert {
            if check_sos_refute(hyps, cert) {
                return res;
            }
        }
    }
    QuadImpliesProveResult {
        proven: false,
        checked: false,
        cert: None,
        counterexample: None,
    }
}

// --- `Kern.Goal` Integration (`prove_sos_goal`) --------------------------------------------------

fn collect_var_order(lins: &[&Lin]) -> Vec<String> {
    let mut set = BTreeSet::new();
    for lin in lins {
        for (key, &c) in &lin.terms {
            if key == "1" || c == 0 {
                continue;
            }
            let fs = factors_of(key);
            match fs.len() {
                1 => {
                    set.insert(fs[0].clone());
                }
                2 => {
                    set.insert(fs[0].clone());
                    set.insert(fs[1].clone());
                }
                _ => {
                    set.insert(key.clone());
                }
            }
        }
    }
    set.into_iter().collect()
}

fn lin_to_neg_quad_u(lin: &Lin, var_index: &HashMap<&str, usize>) -> Option<QuadPoly> {
    let mut quad = Vec::new();
    let mut linear = Vec::new();
    let mut constant = BigInt::zero();
    for (key, &c) in &lin.terms {
        if !is_safe_int(c) {
            return None;
        }
        if c == 0 {
            continue;
        }
        let neg_c = -BigInt::from(c);
        if key == "1" {
            constant = &constant + &neg_c;
            continue;
        }
        let fs = factors_of(key);
        match fs.len() {
            1 => linear.push((*var_index.get(fs[0].as_str())?, neg_c)),
            2 => quad.push((
                *var_index.get(fs[0].as_str())?,
                *var_index.get(fs[1].as_str())?,
                neg_c,
            )),
            _ => linear.push((*var_index.get(key.as_str())?, neg_c)),
        }
    }
    Some(canon_poly(&QuadPoly {
        quad,
        lin: linear,
        constant,
    }))
}

fn lin_to_neg_affine_u(lin: &Lin, var_index: &HashMap<&str, usize>) -> Option<AffineForm> {
    let mut coefs = Vec::new();
    let mut constant = BigInt::zero();
    for (key, &c) in &lin.terms {
        if !is_safe_int(c) {
            return None;
        }
        if c == 0 {
            continue;
        }
        let neg_c = -BigInt::from(c);
        if key == "1" {
            constant = &constant + &neg_c;
            continue;
        }
        let fs = factors_of(key);
        if fs.len() != 1 {
            return None;
        }
        coefs.push((*var_index.get(fs[0].as_str())?, neg_c));
    }
    Some(AffineForm { coefs, constant })
}

fn try_close_leaf_sos(goal: &Goal, path: &Path) -> Option<SosTree> {
    let base_rows = try_leaf_constraints(goal, path).ok()?;
    if base_rows.is_empty() {
        return None;
    }
    let lins: Vec<&Lin> = base_rows.iter().map(|r| &r.lin).collect();
    let var_order = collect_var_order(&lins);
    let var_index: HashMap<&str, usize> = var_order
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();

    let mut row_quads = Vec::with_capacity(lins.len());
    let mut row_affines = Vec::with_capacity(lins.len());
    for lin in &lins {
        row_quads.push(lin_to_neg_quad_u(lin, &var_index)?);
        row_affines.push(lin_to_neg_affine_u(lin, &var_index));
    }

    let try_with_prods = |prod_pairs: &[(usize, usize)]| -> Option<SosTree> {
        let mut all_quads = row_quads.clone();
        for &(a, b) in prod_pairs {
            let fa = row_affines[a].as_ref()?;
            let fb = row_affines[b].as_ref()?;
            all_quads.push(canon_poly(&mul_affine(fa, fb)));
        }
        let res = prove_sos_refute(&all_quads);
        let cert = res.cert?;
        if !res.proven {
            return None;
        }

        let mut used_set = BTreeSet::new();
        let mut used_prods = Vec::new();
        for i in 0..row_quads.len() {
            if cert.mults.get(i).is_some_and(BigInt::is_positive) {
                used_set.insert(i);
            }
        }
        for (k, &(a, b)) in prod_pairs.iter().enumerate() {
            if let Some(m) = cert.mults.get(row_quads.len() + k) {
                if m.is_positive() {
                    used_set.insert(a);
                    used_set.insert(b);
                    used_prods.push((a, b, m.clone()));
                }
            }
        }

        let used_rows: Vec<usize> = used_set.into_iter().collect();
        let remap: HashMap<usize, usize> = used_rows
            .iter()
            .enumerate()
            .map(|(new_i, &old_i)| (old_i, new_i))
            .collect();
        let mut compact_mults: Vec<BigInt> = used_rows
            .iter()
            .map(|&old_i| cert.mults.get(old_i).cloned().unwrap_or_else(BigInt::zero))
            .collect();
        let mut compact_prods = Vec::with_capacity(used_prods.len());
        for (a, b, m) in used_prods {
            compact_prods.push((remap[&a], remap[&b]));
            compact_mults.push(m);
        }

        let tree = SosTree::LeafSos {
            leaf_sos: SosLeafData {
                rows: Some(used_rows),
                row_prods: compact_prods,
                var_order: var_order.clone(),
                cert: QuadImpliesCert {
                    scale: cert.scale,
                    mults: compact_mults,
                    sos: cert.sos,
                },
            },
        };
        check_sos_tree_at(goal, &tree, path).then_some(tree)
    };

    if let Some(direct) = try_with_prods(&[]) {
        return Some(direct);
    }

    let affine_indices: Vec<usize> = row_affines
        .iter()
        .enumerate()
        .filter_map(|(i, opt)| opt.as_ref().map(|_| i))
        .collect();
    if affine_indices.len() >= 2 && affine_indices.len() <= 24 {
        let mut prod_pairs = Vec::new();
        for ii in 0..affine_indices.len() {
            for jj in ii..affine_indices.len() {
                let a = affine_indices[ii];
                let b = affine_indices[jj];
                if a == b {
                    if let Some(fa) = &row_affines[a] {
                        if fa.coefs.len() <= 1 && fa.constant.is_zero() {
                            continue;
                        }
                    }
                }
                prod_pairs.push((a, b));
            }
        }
        return try_with_prods(&prod_pairs);
    }

    None
}

fn linear_of_simple_e(e: &E) -> Option<Lin> {
    match e {
        E::Var { name } => Some(Lin::v(name.clone())),
        E::Const { value } => i64::try_from(*value).ok().filter(|&v| is_safe_int(v)).map(Lin::k),
        E::Add { a, b } => Some(linear_of_simple_e(a)?.add(&linear_of_simple_e(b)?)),
        E::Mul { k, a } => {
            let kf = i64::try_from(*k).ok().filter(|&v| is_safe_int(v))?;
            Some(linear_of_simple_e(a)?.scale(kf))
        }
        _ => None,
    }
}

fn is_undecided_split(diff: &Lin, path: &Path) -> bool {
    let has_var = diff.terms.iter().any(|(k, &c)| k != "1" && c != 0);
    has_var && !path.contains_key(&canon(diff)) && !path.contains_key(&canon_flip(diff))
}

fn find_split_atom_in_e(e: &E, path: &Path) -> Option<Lin> {
    match e {
        E::Sub { a, b } => {
            if let (Some(la), Some(lb)) = (linear_of_simple_e(a), linear_of_simple_e(b)) {
                let diff = lb.sub(&la);
                if is_undecided_split(&diff, path) {
                    return Some(diff);
                }
            }
            find_split_atom_in_e(a, path).or_else(|| find_split_atom_in_e(b, path))
        }
        E::Min { a, b } | E::Max { a, b } => {
            if let (Some(la), Some(lb)) = (linear_of_simple_e(a), linear_of_simple_e(b)) {
                let diff = la.sub(&lb);
                if is_undecided_split(&diff, path) {
                    return Some(diff);
                }
            }
            find_split_atom_in_e(a, path).or_else(|| find_split_atom_in_e(b, path))
        }
        E::If { c, then, els } => find_split_atom_in_c(c, path)
            .or_else(|| find_split_atom_in_e(then, path))
            .or_else(|| find_split_atom_in_e(els, path)),
        E::Add { a, b } | E::Prod { a, b } | E::Tup { a, b } => {
            find_split_atom_in_e(a, path).or_else(|| find_split_atom_in_e(b, path))
        }
        E::Mul { a, .. } | E::Proj { a, .. } => find_split_atom_in_e(a, path),
        E::Get { key, .. } => find_split_atom_in_e(key, path),
        E::Var { .. } | E::Const { .. } => None,
    }
}

fn find_split_atom_in_c(c: &C, path: &Path) -> Option<Lin> {
    match c {
        C::Le { a, b } => {
            if let Some(inner) =
                find_split_atom_in_e(a, path).or_else(|| find_split_atom_in_e(b, path))
            {
                return Some(inner);
            }
            let d = linear_of_simple_e(a)?.sub(&linear_of_simple_e(b)?);
            is_undecided_split(&d, path).then_some(d)
        }
        C::Lt { a, b } => {
            if let Some(inner) =
                find_split_atom_in_e(a, path).or_else(|| find_split_atom_in_e(b, path))
            {
                return Some(inner);
            }
            let d = linear_of_simple_e(a)?
                .sub(&linear_of_simple_e(b)?)
                .add(&Lin::k(1));
            is_undecided_split(&d, path).then_some(d)
        }
        C::Eq { a, b } => {
            if let Some(inner) =
                find_split_atom_in_e(a, path).or_else(|| find_split_atom_in_e(b, path))
            {
                return Some(inner);
            }
            let la = linear_of_simple_e(a)?;
            let lb = linear_of_simple_e(b)?;
            let d1 = la.sub(&lb);
            if is_undecided_split(&d1, path) {
                return Some(d1);
            }
            let d2 = lb.sub(&la);
            is_undecided_split(&d2, path).then_some(d2)
        }
        C::And { xs } | C::Or { xs } => xs.iter().find_map(|p| find_split_atom_in_c(p, path)),
        C::Not { x } => find_split_atom_in_c(x, path),
        C::Flag { .. } | C::All { .. } => None,
    }
}

fn grow_sos_tree(goal: &Goal, path: &Path, max_depth: usize) -> Option<SosTree> {
    if let Some(leaf) = try_close_leaf_sos(goal, path) {
        return Some(leaf);
    }
    if max_depth == 0 {
        return None;
    }
    let split = goal.hyps.iter().find_map(|h| find_split_atom_in_c(h, path))?;
    let id = canon(&split);
    if path.contains_key(&id) {
        return None;
    }
    let mut yes_path = path.clone();
    yes_path.insert(
        id.clone(),
        PathAtom {
            lin: split.clone(),
            holds: true,
        },
    );
    let yes = grow_sos_tree(goal, &yes_path, max_depth - 1)?;
    let mut no_path = path.clone();
    no_path.insert(
        id,
        PathAtom {
            lin: split.clone(),
            holds: false,
        },
    );
    let no = grow_sos_tree(goal, &no_path, max_depth - 1)?;
    Some(SosTree::Split {
        split,
        yes: Box::new(yes),
        no: Box::new(no),
    })
}

/// Automatically proves a `Goal` via SOS / S-procedure quadratic leaves (and case splits when
/// needed), always verifying the final `SosTree` through the trusted `check_sos_goal` kernel.
pub fn prove_sos_goal(goal: &Goal, max_split_depth: usize) -> SosGoalProveResult {
    if let Some(tree) = grow_sos_tree(goal, &Path::new(), max_split_depth) {
        if check_sos_goal(goal, &tree) {
            return SosGoalProveResult {
                proven: true,
                checked: true,
                tree: Some(tree),
            };
        }
    }
    SosGoalProveResult {
        proven: false,
        checked: false,
        tree: None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proves_quadratic_lyapunov_descent_and_variance_margin() {
        // 1. Quadratic Lyapunov contraction: V(x,y) = 3x^2 - 2xy + 2y^2 >= 0
        let x = QuadExpr::var(0);
        let y = QuadExpr::var(1);
        let lyap = x
            .sq()
            .unwrap()
            .scale(3i64)
            .sub(&x.mul(&y).unwrap().scale(2i64))
            .add(&y.sq().unwrap().scale(2i64))
            .into_poly();
        let r1 = prove_sos(&lyap);
        assert!(r1.proven && r1.checked);
        assert!(check_sos(&lyap, r1.cert.as_ref().unwrap()));

        // 2. 3-variable empirical variance nonnegativity: 3(x^2 + y^2 + z^2) - (x + y + z)^2 >= 0
        let z = QuadExpr::var(2);
        let sum_sq = x
            .sq()
            .unwrap()
            .add(&y.sq().unwrap())
            .add(&z.sq().unwrap())
            .scale(3i64);
        let sq_sum = x.add(&y).add(&z).sq().unwrap();
        let variance = sum_sq.sub(&sq_sum).into_poly();
        let r2 = prove_sos(&variance);
        assert!(r2.proven && r2.checked);
        assert!(check_sos(&variance, r2.cert.as_ref().unwrap()));

        // 3. Portfolio margin bound: 5(x^2 + y^2) - (2x + y)^2 >= 0 (exact Cauchy-Schwarz)
        let margin = x
            .sq()
            .unwrap()
            .add(&y.sq().unwrap())
            .scale(5i64)
            .sub(&x.scale(2i64).add(&y).sq().unwrap())
            .into_poly();
        let r3 = prove_sos(&margin);
        assert!(r3.proven && r3.checked);
        assert!(check_sos(&margin, r3.cert.as_ref().unwrap()));
    }

    #[test]
    fn proves_amm_constant_product_and_swap_fee_conservation() {
        let x = QuadExpr::var(0);
        let y = QuadExpr::var(1);
        let dx = QuadExpr::var(2);
        let dy = QuadExpr::var(3);

        // Post-swap minus pre-swap: (x + dx)(y - dy) - x*y >= 0
        let goal = x
            .add(&dx)
            .mul(&y.sub(&dy))
            .unwrap()
            .sub(&x.mul(&y).unwrap())
            .into_poly();

        // Hypothesis 0: Uniswap v2 0.3% fee guard 997*dx*y - 1000*x*dy - 997*dx*dy >= 0
        let h_fee = dx
            .mul(&y)
            .unwrap()
            .scale(997i64)
            .sub(&x.mul(&dy).unwrap().scale(1000i64))
            .sub(&dx.mul(&dy).unwrap().scale(997i64))
            .into_poly();
        // Hypothesis 1: dx * (y - dy) >= 0 (from dx >= 0, dy <= y)
        let h_nonneg = dx.mul(&y.sub(&dy)).unwrap().into_poly();

        let res = prove_quad_implies(&[h_fee, h_nonneg], &goal);
        assert!(res.proven && res.checked);
        assert!(check_quad_implies(&[
            QuadPoly::from_i64(&[(1, 2, 997), (0, 3, -1000), (2, 3, -997)], &[], 0),
            QuadPoly::from_i64(&[(1, 2, 1), (2, 3, -1)], &[], 0),
        ], &goal, res.cert.as_ref().unwrap()));

        // AMM AM-GM reserve floor: xy >= k => (x + y)^2 - 4k >= 0 (with k = 100)
        let h_k = x.mul(&y).unwrap().sub(&QuadExpr::konst(100i64)).into_poly();
        let g_sum = x
            .add(&y)
            .sq()
            .unwrap()
            .sub(&QuadExpr::konst(400i64))
            .into_poly();
        let res_amgm = prove_quad_implies(&[h_k], &g_sum);
        assert!(res_amgm.proven && res_amgm.checked);
    }

    #[test]
    fn proves_amm_fee_and_lyapunov_goals_end_to_end() {
        // 1. AMM fee conservation with truncated subtraction (y - dy) in Kern.Goal!
        let x = E::var("x");
        let y = E::var("y");
        let dx = E::var("dx");
        let dy = E::var("dy");
        let amm_goal = Goal {
            name: "amm-fee-swap-goal".into(),
            hyps: vec![
                C::le(dy.clone(), y.clone()),
                C::le(
                    E::add(
                        E::mul(1000, E::prod(x.clone(), dy.clone())),
                        E::mul(997, E::prod(dx.clone(), dy.clone())),
                    ),
                    E::mul(997, E::prod(dx.clone(), y.clone())),
                ),
                C::lt(
                    E::prod(E::add(x.clone(), dx.clone()), E::sub(y.clone(), dy.clone())),
                    E::prod(x.clone(), y.clone()),
                ),
            ],
            word_division: None,
        };
        let r_amm = prove_sos_goal(&amm_goal, 4);
        assert!(r_amm.proven && r_amm.checked);
        assert!(check_sos_goal(&amm_goal, r_amm.tree.as_ref().unwrap()));

        // 2. Integer-gap refutation over Int: x^2 - x >= 0 (refute x - x^2 - 1 >= 0)
        let int_gap = QuadPoly::from_i64(&[(0, 0, -1)], &[(0, 1)], -1);
        let r_gap = prove_sos_refute(&[int_gap.clone()]);
        assert!(r_gap.proven && r_gap.checked);
        assert!(check_sos_refute(&[int_gap], r_gap.cert.as_ref().unwrap()));
    }

    #[test]
    fn rejects_indefinite_polynomial_with_counterexample() {
        let p = QuadPoly::from_i64(&[(0, 0, 1), (1, 1, -1)], &[], 0);
        let res = prove_sos(&p);
        assert!(!res.proven && !res.checked);
        let ce = res.counterexample.expect("counterexample expected");
        assert!(eval_quad(&p, &ce).is_negative());
    }
}
