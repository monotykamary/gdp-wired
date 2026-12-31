//! Trusted SOS / S-procedure quadratic leaf checker (1:1 Rust twin of
//! `lean-kernel/foundations/QuadraticForm.lean`, `lean-kernel/SosLeaf.lean`, and
//! `kernel/sos-leaf.ts`).
//!
//! Zero solver dependencies, panic-free, arbitrary-precision `BigInt` arithmetic matching
//! Lean's `Int` exactly. Every checker entry point fails closed on malformed or tampered inputs.

use crate::check::check_refutation;
use crate::kernel::{Path, PathAtom, canon, factors_of, try_leaf_constraints, with_products};
use gdp_wired_ir::{BigInt, Goal, Lin, Step, is_safe_int, safe_sub};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap};

/// Affine form `Σ c_i * x_i + constant` over arbitrary-precision integers.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct AffineForm {
    pub coefs: Vec<(usize, BigInt)>,
    pub constant: BigInt,
}

impl AffineForm {
    pub fn new(coefs: Vec<(usize, BigInt)>, constant: BigInt) -> Self {
        Self { coefs, constant }
    }

    pub fn from_i64(coefs: &[(usize, i64)], constant: i64) -> Self {
        Self {
            coefs: coefs.iter().map(|&(i, c)| (i, BigInt::from(c))).collect(),
            constant: BigInt::from(constant),
        }
    }
}

/// Sparse degree-2 multivariate polynomial `Σ c_{ij} x_i x_j + Σ c_i x_i + constant`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct QuadPoly {
    pub quad: Vec<(usize, usize, BigInt)>,
    pub lin: Vec<(usize, BigInt)>,
    pub constant: BigInt,
}

impl QuadPoly {
    pub fn zero() -> Self {
        Self {
            quad: Vec::new(),
            lin: Vec::new(),
            constant: BigInt::zero(),
        }
    }

    pub fn neg_one() -> Self {
        Self {
            quad: Vec::new(),
            lin: Vec::new(),
            constant: BigInt::from(-1i64),
        }
    }

    pub fn from_i64(quad: &[(usize, usize, i64)], lin: &[(usize, i64)], constant: i64) -> Self {
        Self {
            quad: quad
                .iter()
                .map(|&(i, j, c)| (i, j, BigInt::from(c)))
                .collect(),
            lin: lin.iter().map(|&(i, c)| (i, BigInt::from(c))).collect(),
            constant: BigInt::from(constant),
        }
    }
}

/// A weighted square `weight * (form(x))^2` with `weight >= 0`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SosTerm {
    pub weight: BigInt,
    pub form: AffineForm,
}

/// Integer Sum-of-Squares certificate proving `scale * P(x) = Σ_k w_k (L_k(x))^2`
/// with `scale >= 1` and `∀ k, w_k >= 0`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SosCert {
    pub scale: BigInt,
    pub terms: Vec<SosTerm>,
}

/// S-procedure certificate proving `(∀ H ∈ hyps, 0 <= H(x)) -> 0 <= goal(x)` via
/// `scale * goal(x) = Σ_i mults[i] * hyps[i](x) + Σ_k w_k (L_k(x))^2`
/// with `scale >= 1`, `mults[i] >= 0`, `w_k >= 0`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct QuadImpliesCert {
    pub scale: BigInt,
    pub mults: Vec<BigInt>,
    pub sos: Vec<SosTerm>,
}

/// Data for a quadratic SOS leaf inside a `SosTree` proof of a `Kern.Goal`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SosLeafData {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rows: Option<Vec<usize>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub row_prods: Vec<(usize, usize)>,
    pub var_order: Vec<String>,
    pub cert: QuadImpliesCert,
}

/// Proof tree supporting linear splits, standard `Cert` leaves, and SOS quadratic leaves.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum SosTree {
    Split {
        split: Lin,
        yes: Box<SosTree>,
        no: Box<SosTree>,
    },
    LeafSos {
        #[serde(rename = "leafSos")]
        leaf_sos: SosLeafData,
    },
    Leaf {
        leaf: Vec<Step>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        products: Option<Vec<(usize, usize)>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        squares: Option<Vec<Lin>>,
    },
}

/// Canonical upper-triangular degree-2 polynomial (sorted `quad` with `i <= j`, sorted `lin`,
/// zero coefficients removed). Exact mirror of `GdpFoundations.QuadraticForm.canonPoly`.
pub fn canon_poly(p: &QuadPoly) -> QuadPoly {
    let mut quad_map: BTreeMap<(usize, usize), BigInt> = BTreeMap::new();
    for (i0, j0, c) in &p.quad {
        if c.is_zero() {
            continue;
        }
        let (u, v) = if i0 <= j0 { (*i0, *j0) } else { (*j0, *i0) };
        quad_map
            .entry((u, v))
            .and_modify(|acc| *acc = &*acc + c)
            .or_insert_with(|| c.clone());
    }
    let quad: Vec<(usize, usize, BigInt)> = quad_map
        .into_iter()
        .filter(|(_, c)| !c.is_zero())
        .map(|((u, v), c)| (u, v, c))
        .collect();

    let mut lin_map: BTreeMap<usize, BigInt> = BTreeMap::new();
    for (i, c) in &p.lin {
        if c.is_zero() {
            continue;
        }
        lin_map
            .entry(*i)
            .and_modify(|acc| *acc = &*acc + c)
            .or_insert_with(|| c.clone());
    }
    let lin: Vec<(usize, BigInt)> = lin_map
        .into_iter()
        .filter(|(_, c)| !c.is_zero())
        .collect();

    QuadPoly {
        quad,
        lin,
        constant: p.constant.clone(),
    }
}

pub fn quad_add(a: &QuadPoly, b: &QuadPoly) -> QuadPoly {
    let mut quad = Vec::with_capacity(a.quad.len().saturating_add(b.quad.len()));
    quad.extend_from_slice(&a.quad);
    quad.extend_from_slice(&b.quad);
    let mut lin = Vec::with_capacity(a.lin.len().saturating_add(b.lin.len()));
    lin.extend_from_slice(&a.lin);
    lin.extend_from_slice(&b.lin);
    QuadPoly {
        quad,
        lin,
        constant: &a.constant + &b.constant,
    }
}

pub fn quad_scale(s: &BigInt, p: &QuadPoly) -> QuadPoly {
    QuadPoly {
        quad: p.quad.iter().map(|(i, j, c)| (*i, *j, s * c)).collect(),
        lin: p.lin.iter().map(|(i, c)| (*i, s * c)).collect(),
        constant: s * &p.constant,
    }
}

pub fn square_affine(weight: &BigInt, f: &AffineForm) -> QuadPoly {
    let mut quad = Vec::with_capacity(f.coefs.len().saturating_mul(f.coefs.len()));
    for (i, ci) in &f.coefs {
        let w_ci = weight * ci;
        for (j, cj) in &f.coefs {
            quad.push((*i, *j, &w_ci * cj));
        }
    }
    let two_w_c = &(BigInt::from(2i64) * weight.clone()) * &f.constant;
    let lin = f
        .coefs
        .iter()
        .map(|(i, ci)| (*i, &two_w_c * ci))
        .collect();
    let constant = &(weight * &f.constant) * &f.constant;
    QuadPoly {
        quad,
        lin,
        constant,
    }
}

pub fn mul_affine(f: &AffineForm, g: &AffineForm) -> QuadPoly {
    let mut quad = Vec::with_capacity(f.coefs.len().saturating_mul(g.coefs.len()));
    for (i, ci) in &f.coefs {
        for (j, cj) in &g.coefs {
            quad.push((*i, *j, ci * cj));
        }
    }
    let mut lin = Vec::with_capacity(f.coefs.len().saturating_add(g.coefs.len()));
    for (i, ci) in &f.coefs {
        lin.push((*i, &g.constant * ci));
    }
    for (j, cj) in &g.coefs {
        lin.push((*j, &f.constant * cj));
    }
    QuadPoly {
        quad,
        lin,
        constant: &f.constant * &g.constant,
    }
}

pub fn expand_sos_terms(terms: &[SosTerm]) -> QuadPoly {
    let mut acc = QuadPoly::zero();
    for t in terms {
        acc = quad_add(&acc, &square_affine(&t.weight, &t.form));
    }
    acc
}

pub fn combine_hyps(mults: &[BigInt], hyps: &[QuadPoly]) -> QuadPoly {
    let mut acc = QuadPoly::zero();
    for (m, h) in mults.iter().zip(hyps.iter()) {
        if !m.is_zero() {
            acc = quad_add(&acc, &quad_scale(m, h));
        }
    }
    acc
}

/// Exact arbitrary-precision evaluation of `AffineForm` at valuation `x` (missing indices default to 0).
pub fn eval_affine(f: &AffineForm, x: &[BigInt]) -> BigInt {
    let mut total = f.constant.clone();
    for (i, c) in &f.coefs {
        if let Some(xi) = x.get(*i) {
            total = &total + &(c * xi);
        }
    }
    total
}

/// Exact arbitrary-precision evaluation of `QuadPoly` at valuation `x` (missing indices default to 0).
pub fn eval_quad(p: &QuadPoly, x: &[BigInt]) -> BigInt {
    let mut total = p.constant.clone();
    for (i, j, c) in &p.quad {
        if let (Some(xi), Some(xj)) = (x.get(*i), x.get(*j)) {
            total = &total + &(&(c * xi) * xj);
        }
    }
    for (i, c) in &p.lin {
        if let Some(xi) = x.get(*i) {
            total = &total + &(c * xi);
        }
    }
    total
}

/// Trusted SOS checker proving `0 <= eval_quad(p, x)` for all `x : Nat -> Int`.
/// Exact 1:1 mirror of `GdpFoundations.QuadraticForm.checkSos` / `Kern.SosLeaf.checkIntSos`.
pub fn check_sos(p: &QuadPoly, cert: &SosCert) -> bool {
    if !cert.scale.is_positive() {
        return false;
    }
    if cert.terms.iter().any(|t| t.weight.is_negative()) {
        return false;
    }
    let lhs = canon_poly(&quad_scale(&cert.scale, p));
    let rhs = canon_poly(&expand_sos_terms(&cert.terms));
    lhs == rhs
}

/// Trusted S-procedure checker proving `(∀ H ∈ hyps, 0 <= H(x)) -> 0 <= goal(x)` for all `x : Nat -> Int`.
/// Exact 1:1 mirror of `GdpFoundations.QuadraticForm.checkQuadImplies` / `Kern.SosLeaf.checkIntQuadImplies`.
pub fn check_quad_implies(hyps: &[QuadPoly], goal: &QuadPoly, cert: &QuadImpliesCert) -> bool {
    if !cert.scale.is_positive() {
        return false;
    }
    if cert.mults.iter().any(|m| m.is_negative()) {
        return false;
    }
    if cert.sos.iter().any(|t| t.weight.is_negative()) {
        return false;
    }
    let lhs = canon_poly(&quad_scale(&cert.scale, goal));
    let rhs = canon_poly(&quad_add(
        &combine_hyps(&cert.mults, hyps),
        &expand_sos_terms(&cert.sos),
    ));
    lhs == rhs
}

/// Trusted SOS / S-procedure refutation checker proving `¬ ∀ H ∈ hyps, 0 <= H(x)`.
/// Exact 1:1 mirror of `Kern.SosLeaf.checkIntSosRefute`.
pub fn check_sos_refute(hyps: &[QuadPoly], cert: &QuadImpliesCert) -> bool {
    check_quad_implies(hyps, &QuadPoly::neg_one(), cert)
}

fn build_var_index(var_order: &[String]) -> Option<HashMap<&str, usize>> {
    let mut index = HashMap::with_capacity(var_order.len());
    for (i, name) in var_order.iter().enumerate() {
        if name.is_empty() || name == "1" {
            return None;
        }
        if factors_of(name).len() == 2 {
            return None;
        }
        if index.insert(name.as_str(), i).is_some() {
            return None;
        }
    }
    Some(index)
}

fn lin_to_neg_quad(lin: &Lin, var_index: &HashMap<&str, usize>) -> Option<QuadPoly> {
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
            1 => {
                let &idx = var_index.get(fs[0].as_str())?;
                linear.push((idx, neg_c));
            }
            2 => {
                let &u = var_index.get(fs[0].as_str())?;
                let &v = var_index.get(fs[1].as_str())?;
                quad.push((u, v, neg_c));
            }
            _ => {
                let &idx = var_index.get(key.as_str())?;
                linear.push((idx, neg_c));
            }
        }
    }
    Some(QuadPoly {
        quad,
        lin: linear,
        constant,
    })
}

fn lin_to_neg_affine(lin: &Lin, var_index: &HashMap<&str, usize>) -> Option<AffineForm> {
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
        let &idx = var_index.get(fs[0].as_str())?;
        coefs.push((idx, neg_c));
    }
    Some(AffineForm { coefs, constant })
}

fn is_valid_split_lin(lin: &Lin) -> bool {
    let mut has_var = false;
    let mut c1: i64 = 0;
    for (key, &c) in &lin.terms {
        if !is_safe_int(c) || !c.checked_neg().is_some_and(is_safe_int) {
            return false;
        }
        if key == "1" {
            c1 = c;
        } else if c != 0 {
            has_var = true;
        }
    }
    has_var && safe_sub(1, c1).is_some()
}

fn is_safe_lin(lin: &Lin) -> bool {
    lin.terms.values().all(|&c| is_safe_int(c))
}

fn check_leaf_sos(goal: &Goal, path: &Path, leaf_sos: &SosLeafData) -> bool {
    let Some(var_index) = build_var_index(&leaf_sos.var_order) else {
        return false;
    };
    let Ok(base_rows) = try_leaf_constraints(goal, path) else {
        return false;
    };

    let selected: Vec<&Lin> = match &leaf_sos.rows {
        Some(indices) => {
            let mut out = Vec::with_capacity(indices.len());
            for &idx in indices {
                let Some(row) = base_rows.get(idx) else {
                    return false;
                };
                out.push(&row.lin);
            }
            out
        }
        None => base_rows.iter().map(|r| &r.lin).collect(),
    };

    let mut quad_hyps =
        Vec::with_capacity(selected.len().saturating_add(leaf_sos.row_prods.len()));
    for lin in &selected {
        let Some(qp) = lin_to_neg_quad(lin, &var_index) else {
            return false;
        };
        quad_hyps.push(qp);
    }

    for &(a, b) in &leaf_sos.row_prods {
        let (Some(la), Some(lb)) = (selected.get(a), selected.get(b)) else {
            return false;
        };
        let (Some(fa), Some(fb)) = (
            lin_to_neg_affine(la, &var_index),
            lin_to_neg_affine(lb, &var_index),
        ) else {
            return false;
        };
        quad_hyps.push(mul_affine(&fa, &fb));
    }

    check_sos_refute(&quad_hyps, &leaf_sos.cert)
}

/// Trusted SOS-enabled proof-tree checker for a `Goal` at an explicit `Path`.
/// Panic-free, zero solver dependencies, 1:1 mirror of `Kern.SosLeaf.checkSosT`.
pub fn check_sos_tree_at(goal: &Goal, tree: &SosTree, path: &Path) -> bool {
    match tree {
        SosTree::LeafSos { leaf_sos } => check_leaf_sos(goal, path, leaf_sos),
        SosTree::Leaf {
            leaf,
            products,
            squares,
        } => {
            if let Some(sqs) = squares {
                if !sqs.iter().all(is_safe_lin) {
                    return false;
                }
            }
            let Ok(base) = try_leaf_constraints(goal, path) else {
                return false;
            };
            let sq_len = squares.as_ref().map_or(0, Vec::len);
            if let Some(prods) = products {
                for (i, &(a, b)) in prods.iter().enumerate() {
                    let limit = base.len().saturating_add(sq_len).saturating_add(i);
                    if a >= limit || b >= limit {
                        return false;
                    }
                }
            }
            let all_rows = with_products(
                &base,
                products.as_deref().unwrap_or(&[]),
                squares.as_deref().unwrap_or(&[]),
            );
            check_refutation(&all_rows, leaf, true)
        }
        SosTree::Split { split, yes, no } => {
            if !is_valid_split_lin(split) {
                return false;
            }
            let id = canon(split);
            if path.contains_key(&id) {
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
            check_sos_tree_at(goal, yes, &yes_path) && check_sos_tree_at(goal, no, &no_path)
        }
    }
}

/// Top-level trusted SOS-enabled goal checker (`path = empty`).
pub fn check_sos_goal(goal: &Goal, tree: &SosTree) -> bool {
    check_sos_tree_at(goal, tree, &Path::new())
}

#[cfg(test)]
mod tests {
    use super::*;
    use gdp_wired_ir::{C, E};

    #[test]
    fn valid_sos_psd_and_lyapunov_accept() {
        // 3x^2 - 2xy + 2y^2 >= 0 via 3*(...) = (3x - y)^2 + 5y^2
        let p = QuadPoly::from_i64(&[(0, 0, 3), (0, 1, -2), (1, 1, 2)], &[], 0);
        let cert = SosCert {
            scale: BigInt::from(3i64),
            terms: vec![
                SosTerm {
                    weight: BigInt::from(1i64),
                    form: AffineForm::from_i64(&[(0, 3), (1, -1)], 0),
                },
                SosTerm {
                    weight: BigInt::from(5i64),
                    form: AffineForm::from_i64(&[(1, 1)], 0),
                },
            ],
        };
        assert!(check_sos(&p, &cert));
    }

    #[test]
    fn tampered_sos_weights_scale_and_residual_rejected() {
        let p = QuadPoly::from_i64(&[(0, 0, 3), (0, 1, -2), (1, 1, 2)], &[], 0);
        // Negative weight
        assert!(!check_sos(
            &p,
            &SosCert {
                scale: BigInt::from(3i64),
                terms: vec![
                    SosTerm {
                        weight: BigInt::from(1i64),
                        form: AffineForm::from_i64(&[(0, 3), (1, -1)], 0),
                    },
                    SosTerm {
                        weight: BigInt::from(-5i64),
                        form: AffineForm::from_i64(&[(1, 1)], 0),
                    },
                ],
            }
        ));
        // Non-positive scale
        assert!(!check_sos(
            &p,
            &SosCert {
                scale: BigInt::zero(),
                terms: vec![],
            }
        ));
        assert!(!check_sos(
            &p,
            &SosCert {
                scale: BigInt::from(-3i64),
                terms: vec![],
            }
        ));
        // Residual mismatch
        assert!(!check_sos(
            &p,
            &SosCert {
                scale: BigInt::from(3i64),
                terms: vec![
                    SosTerm {
                        weight: BigInt::from(1i64),
                        form: AffineForm::from_i64(&[(0, 3), (1, 1)], 0),
                    },
                    SosTerm {
                        weight: BigInt::from(5i64),
                        form: AffineForm::from_i64(&[(1, 1)], 0),
                    },
                ],
            }
        ));
    }

    #[test]
    fn amm_fee_goal_accepts_and_tampers_fail_closed() {
        let x = E::var("x");
        let y = E::var("y");
        let dx = E::var("dx");
        let dy = E::var("dy");
        let goal = Goal {
            name: "amm-fee-swap".into(),
            hyps: vec![
                C::le(dy.clone(), y.clone()),
                C::le(E::konst(0), dx.clone()),
                C::le(
                    E::add(
                        E::mul(1000, E::prod(x.clone(), dy.clone())),
                        E::mul(997, E::prod(dx.clone(), dy.clone())),
                    ),
                    E::mul(997, E::prod(dx.clone(), y.clone())),
                ),
                C::lt(
                    E::prod(dx.clone(), y.clone()),
                    E::add(E::prod(x.clone(), dy.clone()), E::prod(dx.clone(), dy.clone())),
                ),
            ],
            word_division: None,
        };

        let valid_tree = SosTree::LeafSos {
            leaf_sos: SosLeafData {
                rows: Some(vec![0, 1, 2, 3]),
                row_prods: vec![(0, 1)],
                var_order: vec!["dx".into(), "dy".into(), "x".into(), "y".into()],
                cert: QuadImpliesCert {
                    scale: BigInt::from(1000i64),
                    mults: vec![
                        BigInt::zero(),
                        BigInt::zero(),
                        BigInt::from(1i64),
                        BigInt::from(1000i64),
                        BigInt::from(3i64),
                    ],
                    sos: vec![],
                },
            },
        };
        assert!(check_sos_goal(&goal, &valid_tree));

        // Tamper 1: negative multiplier
        let neg_mult = SosTree::LeafSos {
            leaf_sos: SosLeafData {
                rows: Some(vec![0, 1, 2, 3]),
                row_prods: vec![(0, 1)],
                var_order: vec!["dx".into(), "dy".into(), "x".into(), "y".into()],
                cert: QuadImpliesCert {
                    scale: BigInt::from(1000i64),
                    mults: vec![
                        BigInt::zero(),
                        BigInt::zero(),
                        BigInt::from(1i64),
                        BigInt::from(1000i64),
                        BigInt::from(-3i64),
                    ],
                    sos: vec![],
                },
            },
        };
        assert!(!check_sos_goal(&goal, &neg_mult));

        // Tamper 2: degree-2 row in row_prods rejected fail-closed
        let deg2_prod = SosTree::LeafSos {
            leaf_sos: SosLeafData {
                rows: Some(vec![0, 1, 2, 3]),
                row_prods: vec![(2, 3)],
                var_order: vec!["dx".into(), "dy".into(), "x".into(), "y".into()],
                cert: QuadImpliesCert {
                    scale: BigInt::from(1000i64),
                    mults: vec![
                        BigInt::zero(),
                        BigInt::zero(),
                        BigInt::from(1i64),
                        BigInt::from(1000i64),
                        BigInt::from(3i64),
                    ],
                    sos: vec![],
                },
            },
        };
        assert!(!check_sos_goal(&goal, &deg2_prod));

        // Tamper 3: out-of-bounds row index
        let oob_row = SosTree::LeafSos {
            leaf_sos: SosLeafData {
                rows: Some(vec![0, 999]),
                row_prods: vec![],
                var_order: vec!["dx".into(), "dy".into(), "x".into(), "y".into()],
                cert: QuadImpliesCert {
                    scale: BigInt::from(1i64),
                    mults: vec![BigInt::from(1i64)],
                    sos: vec![],
                },
            },
        };
        assert!(!check_sos_goal(&goal, &oob_row));

        // Tamper 4: degree-2 monomial name smuggled into var_order
        let bad_var = SosTree::LeafSos {
            leaf_sos: SosLeafData {
                rows: Some(vec![0, 1, 2, 3]),
                row_prods: vec![(0, 1)],
                var_order: vec!["dx".into(), "dy".into(), "x*y".into(), "x".into(), "y".into()],
                cert: QuadImpliesCert {
                    scale: BigInt::from(1000i64),
                    mults: vec![
                        BigInt::zero(),
                        BigInt::zero(),
                        BigInt::from(1i64),
                        BigInt::from(1000i64),
                        BigInt::from(3i64),
                    ],
                    sos: vec![],
                },
            },
        };
        assert!(!check_sos_goal(&goal, &bad_var));
    }
}
