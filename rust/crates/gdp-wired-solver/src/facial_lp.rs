//! Tier 2 — Exact Facial-Reduction / Homogeneous Self-Dual Sparse Farkas LP Fallback.
//!
//! Untrusted exact `BigRat` / `QDelta` facial-reduction and sparse Farkas infeasibility engine:
//! 1. Primitive integer content normalization & extremal-price pivot scoring (controlled bit-length).
//! 2. Iterative exact facial reduction: explicit opposite-pair detection + strict-interior probe
//!    (homogeneous self-dual exposing face identification) + Gaussian face elimination preserving
//!    exact non-negative provenance multipliers back to the original input constraints.
//! 3. Exact `BigRat` + `QDelta` dual Simplex with Tier-1 deterministic-seeded Random-Facet /
//!    Random-Edge sub-exponential pivoting for stall/cycling resistance.
//! 4. Exact Carathéodory sparsification to minimal linearly-independent Farkas support (`<= n + 1`).
//! 5. Direct emission of kernel-verifiable `Step` (safe-int) and `BigStep` (`decimal(0..38)`)
//!    refutations verified by unmodified `gdp-wired-kernel::check_refutation` / `check_refutation_big`.
//! 6. Exact dual standard-form rational LP optimizer (`optimize_linear_exact`), reused by Tier 3.

use crate::simplex::{FarkasCore, QDelta};
use gdp_wired_ir::{
    BigConstraint, BigInt, BigRat, BigStep, Constraint, SAFE_MAX, SAFE_MIN, Step, WorkBudget,
    cmp_utf16, is_safe_int,
};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Options controlling Tier-2 exact facial-reduction LP solving.
#[derive(Clone, Debug)]
pub struct FacialLpOptions {
    pub max_pivots: usize,
    pub max_face_rounds: usize,
    pub bland_threshold: usize,
}

impl Default for FacialLpOptions {
    fn default() -> Self {
        Self {
            max_pivots: 20_000,
            max_face_rounds: 128,
            bland_threshold: 128,
        }
    }
}

/// Telemetry reported by Tier-2 exact facial-reduction LP runs.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FacialLpStats {
    pub face_rounds: usize,
    pub pivots: usize,
    pub eliminated_vars: usize,
    pub support_size: usize,
    pub max_multiplier_bits: usize,
}

/// Verdict of [`solve_facial_lp`] on safe-integer `Constraint` systems (`integral = false`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FacialLpVerdict {
    Refuted {
        steps: Vec<Step>,
        core: FarkasCore,
        stats: FacialLpStats,
    },
    Sat {
        witness: IndexMap<String, i64>,
        rational: IndexMap<String, BigRat>,
        stats: FacialLpStats,
    },
    Unknown {
        core: Option<FarkasCore>,
        stats: FacialLpStats,
    },
}

/// Verdict of [`solve_facial_lp_big`] on arbitrary-precision `BigConstraint` systems (e.g. `decimal(0..38)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BigFacialLpVerdict {
    Refuted {
        steps: Vec<BigStep>,
        core: FarkasCore,
        stats: FacialLpStats,
    },
    Sat {
        witness: IndexMap<String, BigInt>,
        rational: IndexMap<String, BigRat>,
        stats: FacialLpStats,
    },
    Unknown {
        core: Option<FarkasCore>,
        stats: FacialLpStats,
    },
}

/// Result of [`optimize_linear_exact`]: exact rational max of `objective · x` over `constraints`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExactOptResult {
    Optimal {
        value: BigRat,
        dual: Vec<(usize, BigRat)>,
        primal: IndexMap<String, BigRat>,
        pivots: usize,
    },
    Infeasible {
        core: FarkasCore,
        pivots: usize,
    },
    Unbounded {
        pivots: usize,
    },
    Unknown {
        pivots: usize,
    },
}

fn bigint_bit_len(x: &BigInt) -> usize {
    if x.is_zero() {
        return 0;
    }
    // Base-10 digit count * ~3.322 (exact enough for pivot scoring & bit-length telemetry).
    let s = x.abs().to_string();
    ((s.len() as f64) * std::f64::consts::LOG2_10).ceil() as usize
}

#[inline]
fn mix64(mut h: u64, x: u64) -> u64 {
    h ^= x.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    h = h.rotate_left(27).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    h ^ (h >> 31)
}

#[inline]
fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn shuffle_prefix(order: &mut [usize], rank: &mut [usize], len: usize, rng: &mut u64) {
    let n = len.min(order.len());
    for i in (1..n).rev() {
        let j = (splitmix64(rng) as usize) % (i + 1);
        order.swap(i, j);
    }
    for (pos, &v) in order.iter().take(n).enumerate() {
        rank[v] = pos;
    }
}

// -------------------------------------------------------------------------------------------------
// Exact BigRat + QDelta Dual Simplex over arbitrary BigInt rows (with Tier-1 Random-Facet fallback)
// -------------------------------------------------------------------------------------------------

#[derive(Clone)]
struct BoundInfo {
    b: QDelta,
    id: usize,
    scale: BigRat,
}

struct ExactRow {
    basic: usize,
    coef: BTreeMap<usize, BigRat>,
}

struct ExactBigSimplex {
    pivots: usize,
    bland_threshold: usize,
    lo: Vec<Option<BoundInfo>>,
    hi: Vec<Option<BoundInfo>>,
    val: Vec<QDelta>,
    row_of: Vec<Option<usize>>,
    rows: Vec<ExactRow>,
    col_of: Vec<BTreeSet<usize>>,
    is_slack: Vec<bool>,
    slack_by_key: BTreeMap<Vec<(usize, BigInt)>, usize>,
}

enum ProbeVerdict {
    Sat(Vec<BigRat>),
    Conflict(Vec<(usize, BigRat)>),
    Unknown,
}

impl ExactBigSimplex {
    fn new(n_vars: usize, bland_threshold: usize) -> Self {
        let mut sx = Self {
            pivots: 0,
            bland_threshold,
            lo: Vec::with_capacity(n_vars * 2),
            hi: Vec::with_capacity(n_vars * 2),
            val: Vec::with_capacity(n_vars * 2),
            row_of: Vec::with_capacity(n_vars * 2),
            rows: Vec::new(),
            col_of: Vec::with_capacity(n_vars * 2),
            is_slack: Vec::with_capacity(n_vars * 2),
            slack_by_key: BTreeMap::new(),
        };
        for _ in 0..n_vars {
            sx.alloc_var(false);
        }
        sx
    }

    fn alloc_var(&mut self, slack: bool) -> usize {
        let j = self.val.len();
        self.lo.push(None);
        self.hi.push(None);
        self.val.push(QDelta::zero());
        self.row_of.push(None);
        self.col_of.push(BTreeSet::new());
        self.is_slack.push(slack);
        j
    }

    fn slack_of(&mut self, terms: Vec<(usize, BigInt)>) -> usize {
        if let Some(&had) = self.slack_by_key.get(&terms) {
            return had;
        }
        let mut coef: BTreeMap<usize, BigRat> = BTreeMap::new();
        let add_to = |coef: &mut BTreeMap<usize, BigRat>, j: usize, c: &BigRat| {
            let next = match coef.get(&j) {
                Some(prev) => prev.add(c),
                None => c.clone(),
            };
            if next.is_zero() {
                coef.remove(&j);
            } else {
                coef.insert(j, next);
            }
        };
        for (j, ci) in &terms {
            let cr = BigRat::from_int(ci.clone());
            if let Some(r) = self.row_of[*j] {
                let pairs: Vec<(usize, BigRat)> =
                    self.rows[r].coef.iter().map(|(&k, a)| (k, a.clone())).collect();
                for (k, a) in pairs {
                    add_to(&mut coef, k, &cr.mul(&a));
                }
            } else {
                add_to(&mut coef, *j, &cr);
            }
        }
        let s = self.alloc_var(true);
        let r = self.rows.len();
        let mut value = QDelta::zero();
        for (&j, c) in &coef {
            self.col_of[j].insert(r);
            value = value.add(&self.val[j].scale(c));
        }
        self.rows.push(ExactRow { basic: s, coef });
        self.row_of[s] = Some(r);
        self.val[s] = value;
        self.slack_by_key.insert(terms, s);
        s
    }

    fn add_row(
        &mut self,
        id: usize,
        coef: &BTreeMap<usize, BigInt>,
        konst: &BigInt,
        strict: bool,
    ) -> Option<Vec<(usize, BigRat)>> {
        let entries: Vec<(usize, BigInt)> = coef
            .iter()
            .filter(|(_, c)| !c.is_zero())
            .map(|(&j, c)| (j, c.clone()))
            .collect();
        if entries.is_empty() {
            if konst.is_positive() || (strict && !konst.is_negative()) {
                return Some(vec![(id, BigRat::one())]);
            }
            return None;
        }
        let (j, scale_signed) = if entries.len() == 1 {
            (entries[0].0, entries[0].1.clone())
        } else {
            let mut g = BigInt::zero();
            for (_, c) in &entries {
                g = g.gcd(c);
            }
            if entries[0].1.is_negative() {
                g = -g;
            }
            let norm_terms: Vec<(usize, BigInt)> =
                entries.iter().map(|(v, c)| (*v, c / &g)).collect();
            (self.slack_of(norm_terms), g)
        };
        let upper = scale_signed.is_positive();
        let abs_scale = scale_signed.abs();
        let scale_rat = BigRat::from_int(abs_scale.clone());
        let b_val = if upper {
            BigRat::new(-konst, abs_scale)
        } else {
            BigRat::new(konst.clone(), abs_scale)
        };
        let b_eps = if !strict {
            BigRat::zero()
        } else if upper {
            BigRat::from_int(-1i64)
        } else {
            BigRat::one()
        };
        let bound = BoundInfo {
            b: QDelta::new(b_val, b_eps),
            id,
            scale: scale_rat,
        };
        if upper {
            if self.hi[j].as_ref().is_none_or(|cur| bound.b < cur.b) {
                self.hi[j] = Some(bound);
            }
        } else if self.lo[j].as_ref().is_none_or(|cur| bound.b > cur.b) {
            self.lo[j] = Some(bound);
        }
        if let (Some(lo), Some(hi)) = (&self.lo[j], &self.hi[j]) {
            if lo.b > hi.b {
                let mut m: BTreeMap<usize, BigRat> = BTreeMap::new();
                let q1 = BigRat::one();
                m.entry(lo.id)
                    .and_modify(|v| *v = v.add(&q1.div(&lo.scale)))
                    .or_insert_with(|| q1.div(&lo.scale));
                m.entry(hi.id)
                    .and_modify(|v| *v = v.add(&q1.div(&hi.scale)))
                    .or_insert_with(|| q1.div(&hi.scale));
                return Some(m.into_iter().collect());
            }
        }
        None
    }

    fn shift(&mut self, j: usize, d: &QDelta) {
        self.val[j] = self.val[j].add(d);
        for &r in &self.col_of[j] {
            let row = &self.rows[r];
            let c = &row.coef[&j];
            let delta = d.scale(c);
            self.val[row.basic] = self.val[row.basic].add(&delta);
        }
    }

    fn pivot(&mut self, b: usize, e: usize, target: QDelta) {
        let r = self.row_of[b].unwrap();
        let a = self.rows[r].coef[&e].clone();
        let inv_a = BigRat::one().div(&a);
        let theta = target.sub(&self.val[b]).scale(&inv_a);
        self.shift(e, &theta);
        self.val[b] = target;

        let mut ecoef: BTreeMap<usize, BigRat> = BTreeMap::new();
        let old_keys: Vec<usize> = self.rows[r].coef.keys().copied().collect();
        for (&j, c) in &self.rows[r].coef {
            if j != e {
                ecoef.insert(j, c.neg().div(&a));
            }
        }
        ecoef.insert(b, inv_a);

        for j in old_keys {
            self.col_of[j].remove(&r);
        }
        self.rows[r].basic = e;
        self.rows[r].coef = ecoef.clone();
        self.row_of[e] = Some(r);
        self.row_of[b] = None;
        for &j in ecoef.keys() {
            self.col_of[j].insert(r);
        }

        let others: Vec<usize> = self.col_of[e].iter().copied().filter(|&q| q != r).collect();
        for q in others {
            let Some(c) = self.rows[q].coef.remove(&e) else {
                continue;
            };
            self.col_of[e].remove(&q);
            for (&j, d) in &ecoef {
                let prod = c.mul(d);
                let next = match self.rows[q].coef.get(&j) {
                    Some(prev) => prev.add(&prod),
                    None => prod,
                };
                if next.is_zero() {
                    if self.rows[q].coef.remove(&j).is_some() {
                        self.col_of[j].remove(&q);
                    }
                } else {
                    if !self.rows[q].coef.contains_key(&j) {
                        self.col_of[j].insert(q);
                    }
                    self.rows[q].coef.insert(j, next);
                }
            }
        }
        self.col_of[e].remove(&r);
        for &j in ecoef.keys() {
            self.col_of[j].insert(r);
        }
    }

    fn build_conflict(&self, b: usize, r: usize, below: bool) -> Vec<(usize, BigRat)> {
        let mut m: BTreeMap<usize, BigRat> = BTreeMap::new();
        let add_m = |m: &mut BTreeMap<usize, BigRat>, id: usize, lam: BigRat| {
            m.entry(id)
                .and_modify(|v| *v = v.add(&lam))
                .or_insert(lam);
        };
        let q1 = BigRat::one();
        let b_info = if below {
            self.lo[b].as_ref().unwrap()
        } else {
            self.hi[b].as_ref().unwrap()
        };
        add_m(&mut m, b_info.id, q1.div(&b_info.scale));
        for (&j, a) in &self.rows[r].coef {
            let info = if below == a.is_positive() {
                self.hi[j].as_ref().unwrap()
            } else {
                self.lo[j].as_ref().unwrap()
            };
            add_m(&mut m, info.id, a.abs().div(&info.scale));
        }
        m.into_iter().collect()
    }

    fn seed(&self) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        h = mix64(h, self.rows.len() as u64);
        h = mix64(h, self.val.len() as u64);
        for row in &self.rows {
            h = mix64(h, row.basic as u64);
            h = mix64(h, row.coef.len() as u64);
            for (&j, a) in row.coef.iter().take(4) {
                h = mix64(h, ((j as u64) << 1) | (a.is_positive() as u64));
            }
        }
        if h == 0 { 0x6d2b_79f5_9e37_79b9 } else { h }
    }

    fn extract_model(&self) -> Vec<BigRat> {
        let mut delta = BigRat::one();
        let q2 = BigRat::from_int(2i64);
        for j in 0..self.val.len() {
            let v = &self.val[j];
            if let Some(hi) = &self.hi[j] {
                if v.val < hi.b.val && v.eps.is_positive() {
                    let cand = hi.b.val.sub(&v.val).div(&q2.mul(&v.eps));
                    if cand < delta {
                        delta = cand;
                    }
                }
            }
            if let Some(lo) = &self.lo[j] {
                if v.val > lo.b.val && v.eps.is_negative() {
                    let cand = v.val.sub(&lo.b.val).div(&q2.mul(&v.eps.neg()));
                    if cand < delta {
                        delta = cand;
                    }
                }
            }
        }
        let mut out = Vec::new();
        for j in 0..self.val.len() {
            if self.is_slack[j] {
                continue;
            }
            let v = &self.val[j];
            out.push(v.val.add(&v.eps.mul(&delta)));
        }
        out
    }

    fn solve(&mut self, max_pivots: usize, budget: &mut WorkBudget) -> ProbeVerdict {
        for j in 0..self.val.len() {
            if self.row_of[j].is_some() {
                continue;
            }
            if let Some(lo) = &self.lo[j] {
                if self.val[j] < lo.b {
                    self.val[j] = lo.b.clone();
                    continue;
                }
            }
            if let Some(hi) = &self.hi[j] {
                if self.val[j] > hi.b {
                    self.val[j] = hi.b.clone();
                }
            }
        }
        for row in &self.rows {
            let mut value = QDelta::zero();
            for (&j, c) in &row.coef {
                value = value.add(&self.val[j].scale(c));
            }
            self.val[row.basic] = value;
        }

        let bland_cap = max_pivots.min(self.bland_threshold);
        for _ in 0..bland_cap {
            if !budget.charge(1) {
                return ProbeVerdict::Unknown;
            }
            let mut b: Option<(usize, bool)> = None;
            for row in &self.rows {
                let j = row.basic;
                let below = self.lo[j].as_ref().is_some_and(|l| self.val[j] < l.b);
                let above = !below && self.hi[j].as_ref().is_some_and(|u| self.val[j] > u.b);
                if (below || above) && b.is_none_or(|(prev, _)| j < prev) {
                    b = Some((j, below));
                }
            }
            let Some((b, below)) = b else {
                return ProbeVerdict::Sat(self.extract_model());
            };
            let r = self.row_of[b].unwrap();
            let mut e: Option<usize> = None;
            for (&j, a) in &self.rows[r].coef {
                let up = below == a.is_positive();
                let ok = if up {
                    self.hi[j].as_ref().is_none_or(|u| self.val[j] < u.b)
                } else {
                    self.lo[j].as_ref().is_none_or(|l| self.val[j] > l.b)
                };
                if ok {
                    e = Some(j);
                    break;
                }
            }
            let Some(e) = e else {
                return ProbeVerdict::Conflict(self.build_conflict(b, r, below));
            };
            let target = if below {
                self.lo[b].as_ref().unwrap().b.clone()
            } else {
                self.hi[b].as_ref().unwrap().b.clone()
            };
            self.pivot(b, e, target);
            self.pivots += 1;
        }

        if bland_cap >= max_pivots {
            return ProbeVerdict::Unknown;
        }

        // Tier-1 deterministic-seeded Two-Phase Sub-Exp Random-Facet / Randomized-Edge fallback.
        let remaining = max_pivots - bland_cap;
        let n_vars = self.val.len();
        let mut rng = self.seed();
        let mut order: Vec<usize> = (0..n_vars).collect();
        let mut rank: Vec<usize> = (0..n_vars).collect();
        shuffle_prefix(&mut order, &mut rank, n_vars, &mut rng);

        let burst_len = (self.rows.len() * 4).clamp(128, 512);
        let degen_limit = (self.rows.len() / 2).max(12);
        let mut bland_epoch_len = (self.rows.len() * 2).max(64);
        let mut in_random_edge = true;
        let mut phase_left = burst_len;
        let mut degen_streak = 0usize;
        let mut best_pool: Vec<usize> = Vec::new();

        for _ in 0..remaining {
            if !budget.charge(1) {
                return ProbeVerdict::Unknown;
            }
            if phase_left == 0 {
                in_random_edge = !in_random_edge;
                shuffle_prefix(&mut order, &mut rank, n_vars, &mut rng);
                if in_random_edge {
                    phase_left = burst_len;
                    degen_streak = 0;
                } else {
                    phase_left = bland_epoch_len;
                    bland_epoch_len = bland_epoch_len.saturating_mul(2).min(remaining);
                }
            }
            phase_left -= 1;

            let mut b: Option<(usize, usize, bool)> = None;
            for row in &self.rows {
                let j = row.basic;
                let below = self.lo[j].as_ref().is_some_and(|l| self.val[j] < l.b);
                let above = !below && self.hi[j].as_ref().is_some_and(|u| self.val[j] > u.b);
                if below || above {
                    let rj = rank[j];
                    if b.is_none_or(|(_, br, _)| rj < br) {
                        b = Some((j, rj, below));
                    }
                }
            }
            let Some((b, _, below)) = b else {
                return ProbeVerdict::Sat(self.extract_model());
            };
            let r = self.row_of[b].unwrap();
            let target = if below {
                self.lo[b].as_ref().unwrap().b.clone()
            } else {
                self.hi[b].as_ref().unwrap().b.clone()
            };
            let delta_b = target.sub(&self.val[b]);

            let e = if !in_random_edge {
                let mut min_rank_e: Option<(usize, usize)> = None;
                for (&j, a) in &self.rows[r].coef {
                    let up = below == a.is_positive();
                    let ok = if up {
                        self.hi[j].as_ref().is_none_or(|u| self.val[j] < u.b)
                    } else {
                        self.lo[j].as_ref().is_none_or(|l| self.val[j] > l.b)
                    };
                    if ok {
                        let rj = rank[j];
                        if min_rank_e.is_none_or(|(_, mr)| rj < mr) {
                            min_rank_e = Some((j, rj));
                        }
                    }
                }
                match min_rank_e {
                    Some((j, _)) => j,
                    None => return ProbeVerdict::Conflict(self.build_conflict(b, r, below)),
                }
            } else {
                let mut min_deg = usize::MAX;
                best_pool.clear();
                for (&j, a) in &self.rows[r].coef {
                    let up = below == a.is_positive();
                    let ok = if up {
                        self.hi[j].as_ref().is_none_or(|u| self.val[j] < u.b)
                    } else {
                        self.lo[j].as_ref().is_none_or(|l| self.val[j] > l.b)
                    };
                    if !ok {
                        continue;
                    }
                    let deg = self.col_of[j].len();
                    if deg < min_deg {
                        min_deg = deg;
                        best_pool.clear();
                        best_pool.push(j);
                    } else if deg == min_deg {
                        best_pool.push(j);
                    }
                }
                if best_pool.is_empty() {
                    return ProbeVerdict::Conflict(self.build_conflict(b, r, below));
                }
                if best_pool.len() == 1 {
                    best_pool[0]
                } else {
                    best_pool[(splitmix64(&mut rng) as usize) % best_pool.len()]
                }
            };

            let degen = delta_b.val.is_zero() && delta_b.eps.is_zero();
            self.pivot(b, e, target);
            self.pivots += 1;
            if in_random_edge {
                if degen {
                    degen_streak += 1;
                    if degen_streak >= degen_limit {
                        phase_left = 0;
                    }
                } else {
                    degen_streak = 0;
                }
            }
        }
        ProbeVerdict::Unknown
    }
}

// -------------------------------------------------------------------------------------------------
// Provenance-tracked rows, Facial Reduction, and Carathéodory Sparsification
// -------------------------------------------------------------------------------------------------

struct OrigRow {
    coef: BTreeMap<usize, BigInt>,
    konst: BigInt,
    strict: bool,
}

#[derive(Clone)]
struct ProvRow {
    coef: BTreeMap<usize, BigInt>,
    konst: BigInt,
    strict: bool,
    prov: BTreeMap<usize, BigRat>,
}

struct ElimRec {
    var_id: usize,
    terms: Vec<(usize, BigRat)>,
    konst: BigRat,
}

fn normalize_prov_row(row: &mut ProvRow) {
    row.coef.retain(|_, c| !c.is_zero());
    let mut g = row.konst.abs();
    for c in row.coef.values() {
        g = g.gcd(c);
    }
    if g > BigInt::one() {
        let inv_g = BigRat::new(BigInt::one(), g.clone());
        row.konst = &row.konst / &g;
        for c in row.coef.values_mut() {
            *c = &*c / &g;
        }
        for lam in row.prov.values_mut() {
            *lam = lam.mul(&inv_g);
        }
    }
}

fn add_prov_maps(
    a: &BTreeMap<usize, BigRat>,
    ma: &BigRat,
    b: &BTreeMap<usize, BigRat>,
    mb: &BigRat,
) -> BTreeMap<usize, BigRat> {
    let mut out: BTreeMap<usize, BigRat> = BTreeMap::new();
    for (&id, lam) in a {
        let v = lam.mul(ma);
        if !v.is_zero() {
            out.insert(id, v);
        }
    }
    for (&id, lam) in b {
        let v = lam.mul(mb);
        if v.is_zero() {
            continue;
        }
        match out.get(&id).cloned() {
            Some(prev) => {
                let next = prev.add(&v);
                if next.is_zero() {
                    out.remove(&id);
                } else {
                    out.insert(id, next);
                }
            }
            None => {
                out.insert(id, v);
            }
        }
    }
    out
}

fn combine_prov_rows(a: &ProvRow, ma: &BigInt, b: &ProvRow, mb: &BigInt) -> ProvRow {
    let mut coef: BTreeMap<usize, BigInt> = BTreeMap::new();
    for (&k, c) in &a.coef {
        let v = c * ma;
        if !v.is_zero() {
            coef.insert(k, v);
        }
    }
    for (&k, c) in &b.coef {
        let prod = c * mb;
        let next = match coef.get(&k) {
            Some(prev) => prev + &prod,
            None => prod,
        };
        if next.is_zero() {
            coef.remove(&k);
        } else {
            coef.insert(k, next);
        }
    }
    let mut out = ProvRow {
        coef,
        konst: &(&a.konst * ma) + &(&b.konst * mb),
        strict: a.strict || b.strict,
        prov: add_prov_maps(
            &a.prov,
            &BigRat::from_int(ma.clone()),
            &b.prov,
            &BigRat::from_int(mb.clone()),
        ),
    };
    normalize_prov_row(&mut out);
    out
}

fn sparsify_farkas(orig: &[OrigRow], raw_mults: &BTreeMap<usize, BigRat>) -> FarkasCore {
    let mut active: Vec<(usize, BigRat)> = raw_mults
        .iter()
        .filter(|(_, lam)| lam.is_positive())
        .map(|(&idx, lam)| (idx, lam.clone()))
        .collect();
    if active.len() <= 1 {
        let rows = active.iter().map(|(i, _)| *i).collect();
        return FarkasCore {
            rows,
            multipliers: active,
        };
    }

    let mut const_sum = BigRat::zero();
    for (idx, lam) in &active {
        const_sum = const_sum.add(&lam.mul(&BigRat::from_int(orig[*idx].konst.clone())));
    }
    let strict_zero = const_sum.is_zero();

    let mut var_set: BTreeSet<usize> = BTreeSet::new();
    for (idx, _) in &active {
        for &v in orig[*idx].coef.keys() {
            var_set.insert(v);
        }
    }
    let var_list: Vec<usize> = var_set.into_iter().collect();
    let mut var_row: BTreeMap<usize, usize> = BTreeMap::new();
    for (i, &v) in var_list.iter().enumerate() {
        var_row.insert(v, i);
    }

    let guard_limit = active.len() + 4;
    for _ in 0..guard_limit {
        let k = active.len();
        if k <= 1 {
            break;
        }
        let n_rows = var_list.len() + 1;
        let mut m: Vec<Vec<BigRat>> = vec![vec![BigRat::zero(); k]; n_rows];
        for (col, (idx, _)) in active.iter().enumerate() {
            let row = &orig[*idx];
            for (&v, c) in &row.coef {
                m[var_row[&v]][col] = BigRat::from_int(c.clone());
            }
            m[var_list.len()][col] = BigRat::from_int(row.konst.clone());
        }

        let mut pivot_cols: Vec<usize> = Vec::new();
        let mut is_pivot = vec![false; k];
        let mut r = 0usize;
        for c in 0..k {
            if r >= n_rows {
                break;
            }
            let Some(piv) = (r..n_rows).find(|&i| !m[i][c].is_zero()) else {
                continue;
            };
            if piv != r {
                m.swap(r, piv);
            }
            let pv = m[r][c].clone();
            for cell in m[r].iter_mut().take(k).skip(c) {
                *cell = cell.div(&pv);
            }
            for i in 0..n_rows {
                if i == r {
                    continue;
                }
                let f = m[i][c].clone();
                if f.is_zero() {
                    continue;
                }
                for j in c..k {
                    let sub = f.mul(&m[r][j]);
                    m[i][j] = m[i][j].sub(&sub);
                }
            }
            pivot_cols.push(c);
            is_pivot[c] = true;
            r += 1;
        }

        let free_cols: Vec<usize> = (0..k).filter(|&c| !is_pivot[c]).collect();
        if free_cols.is_empty() || (strict_zero && free_cols.len() <= 1) {
            break;
        }

        let f = free_cols[0];
        let mut d = vec![BigRat::zero(); k];
        d[f] = BigRat::one();
        for (i, &pc) in pivot_cols.iter().enumerate() {
            d[pc] = m[i][f].neg();
        }

        let try_dir = |active: &mut Vec<(usize, BigRat)>, flip: bool| -> bool {
            let mut min_t: Option<BigRat> = None;
            for c in 0..k {
                let dc = if flip { d[c].neg() } else { d[c].clone() };
                if dc.is_positive() {
                    let ratio = active[c].1.div(&dc);
                    if min_t.as_ref().is_none_or(|cur| &ratio < cur) {
                        min_t = Some(ratio);
                    }
                }
            }
            let Some(t) = min_t else {
                return false;
            };
            let mut next_lam: Vec<BigRat> = Vec::with_capacity(k);
            let mut has_strict = false;
            let mut non_zero = 0usize;
            for c in 0..k {
                let dc = if flip { d[c].neg() } else { d[c].clone() };
                let nl = active[c].1.sub(&t.mul(&dc));
                if nl.is_negative() {
                    return false;
                }
                if nl.is_positive() {
                    non_zero += 1;
                    if orig[active[c].0].strict {
                        has_strict = true;
                    }
                }
                next_lam.push(nl);
            }
            if non_zero == 0 || (strict_zero && !has_strict) {
                return false;
            }
            let kept: Vec<(usize, BigRat)> = active
                .iter()
                .zip(next_lam)
                .filter(|(_, nl)| nl.is_positive())
                .map(|((idx, _), nl)| (*idx, nl))
                .collect();
            if kept.len() >= k {
                return false;
            }
            *active = kept;
            true
        };

        if !try_dir(&mut active, false) && !try_dir(&mut active, true) {
            break;
        }
    }

    let rows = active.iter().map(|(i, _)| *i).collect();
    FarkasCore {
        rows,
        multipliers: active,
    }
}

fn clear_core_denominators(core: &FarkasCore) -> (Vec<(usize, BigInt)>, usize) {
    let mut lcm_den = BigInt::one();
    for (_, lam) in &core.multipliers {
        lcm_den = lcm_den.lcm(&lam.den);
    }
    let weights: Vec<(usize, BigInt)> = core
        .multipliers
        .iter()
        .map(|(idx, lam)| (*idx, &lam.num * &(&lcm_den / &lam.den)))
        .collect();
    let mut g = BigInt::zero();
    for (_, w) in &weights {
        g = g.gcd(w);
    }
    let mut max_bits = 0usize;
    let reduced: Vec<(usize, BigInt)> = weights
        .into_iter()
        .map(|(idx, w)| {
            let rw = if g > BigInt::one() { &w / &g } else { w };
            let bl = bigint_bit_len(&rw);
            if bl > max_bits {
                max_bits = bl;
            }
            (idx, rw)
        })
        .collect();
    (reduced, max_bits)
}

/// Converts a rational `FarkasCore` into a sparse, kernel-checkable `Vec<BigStep>` derivation.
pub fn farkas_core_to_big_steps(
    constraints: &[BigConstraint],
    core: &FarkasCore,
) -> Option<Vec<BigStep>> {
    let (pairs, _) = clear_core_denominators(core);
    if pairs.is_empty() {
        return None;
    }
    // Verify exact weighted sum vanishes on variables and produces positive (or >= 0 strict) constant.
    let mut sums: BTreeMap<String, BigInt> = BTreeMap::new();
    let mut konst = BigInt::zero();
    let mut any_strict = false;
    for (idx, w) in &pairs {
        let c = constraints.get(*idx)?;
        if !w.is_positive() {
            return None;
        }
        if c.strict {
            any_strict = true;
        }
        for (k, a) in c.lin.iter_js_order() {
            let term = a * w;
            if k == "1" {
                konst = &konst + &term;
            } else {
                let next = match sums.get(k) {
                    Some(prev) => prev + &term,
                    None => term,
                };
                if next.is_zero() {
                    sums.remove(k);
                } else {
                    sums.insert(k.to_string(), next);
                }
            }
        }
    }
    if !sums.is_empty() || !(konst.is_positive() || (any_strict && !konst.is_negative())) {
        return None;
    }

    if pairs.len() == 1 {
        return Some(vec![BigStep::Input { index: pairs[0].0 }]);
    }
    let one = BigInt::one();
    let mut steps = Vec::with_capacity(pairs.len() * 2);
    steps.push(BigStep::Input { index: pairs[0].0 });
    steps.push(BigStep::Input { index: pairs[1].0 });
    steps.push(BigStep::Combine {
        a: 0,
        b: 1,
        ma: pairs[0].1.clone(),
        mb: pairs[1].1.clone(),
    });
    let mut acc = 2usize;
    for (idx, w) in pairs.iter().skip(2) {
        let inp = steps.len();
        steps.push(BigStep::Input { index: *idx });
        steps.push(BigStep::Combine {
            a: acc,
            b: inp,
            ma: one.clone(),
            mb: w.clone(),
        });
        acc = steps.len() - 1;
    }
    Some(steps)
}

/// Converts a rational `FarkasCore` into a safe-integer `Vec<Step>` derivation using greedy
/// cancellation ordering so every intermediate coefficient stays within `SAFE_MAX`.
pub fn farkas_core_to_steps(constraints: &[Constraint], core: &FarkasCore) -> Option<Vec<Step>> {
    let (pairs, _) = clear_core_denominators(core);
    if pairs.is_empty() {
        return None;
    }
    let safe_max_big = BigInt::from(SAFE_MAX);
    for (idx, w) in &pairs {
        let c = constraints.get(*idx)?;
        if !w.is_positive() || w > &safe_max_big {
            return None;
        }
        for (_, a) in c.lin.iter_js_order() {
            if !is_safe_int(a) {
                return None;
            }
            if (w * &BigInt::from(a)).abs() > safe_max_big {
                return None;
            }
        }
    }
    if pairs.len() == 1 {
        let c = &constraints[pairs[0].0];
        let no_vars = c.lin.terms.iter().all(|(k, &v)| k == "1" || v == 0);
        let k = c.lin.constant();
        if no_vars && (k > 0 || (c.strict && k >= 0)) {
            return Some(vec![Step::Input { index: pairs[0].0 }]);
        }
        return None;
    }

    let weighted: Vec<BTreeMap<String, BigInt>> = pairs
        .iter()
        .map(|(idx, w)| {
            let mut m = BTreeMap::new();
            for (k, a) in constraints[*idx].lin.iter_js_order() {
                let v = &BigInt::from(a) * w;
                if !v.is_zero() {
                    m.insert(k.to_string(), v);
                }
            }
            m
        })
        .collect();

    let peak_of = |m: &BTreeMap<String, BigInt>| -> BigInt {
        let mut best = BigInt::zero();
        for v in m.values() {
            let a = v.abs();
            if a > best {
                best = a;
            }
        }
        best
    };

    let k_len = pairs.len();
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
        let (best_idx, best_peak) = best?;
        if best_peak > safe_max_big {
            return None;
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

    let any_strict = pairs.iter().any(|(idx, _)| constraints[*idx].strict);
    for (k, v) in &acc {
        if k != "1" && !v.is_zero() {
            return None;
        }
    }
    let final_const = acc.get("1").cloned().unwrap_or_else(BigInt::zero);
    if !(final_const.is_positive() || (any_strict && !final_const.is_negative())) {
        return None;
    }

    let mut steps = Vec::with_capacity(k_len * 2);
    let (i0, ref w0) = pairs[order[0]];
    let (i1, ref w1) = pairs[order[1]];
    steps.push(Step::Input { index: i0 });
    steps.push(Step::Input { index: i1 });
    steps.push(Step::Combine {
        a: 0,
        b: 1,
        ma: w0.to_i64()?,
        mb: w1.to_i64()?,
    });
    let mut acc_idx = 2usize;
    for &pos in order.iter().skip(2) {
        let (it, ref wt) = pairs[pos];
        let inp_idx = steps.len();
        steps.push(Step::Input { index: it });
        steps.push(Step::Combine {
            a: acc_idx,
            b: inp_idx,
            ma: 1,
            mb: wt.to_i64()?,
        });
        acc_idx = steps.len() - 1;
    }
    Some(steps)
}

enum CoreFacialResult {
    Refuted {
        core: FarkasCore,
        stats: FacialLpStats,
    },
    Sat {
        rational: IndexMap<String, BigRat>,
        stats: FacialLpStats,
    },
    Unknown {
        stats: FacialLpStats,
    },
}

fn solve_facial_core(
    var_names: &[String],
    orig: &[OrigRow],
    opts: &FacialLpOptions,
    budget: &mut WorkBudget,
) -> CoreFacialResult {
    let mut stats = FacialLpStats::default();

    let finish_refuted = |raw: &BTreeMap<usize, BigRat>, mut st: FacialLpStats| -> CoreFacialResult {
        let core = sparsify_farkas(orig, raw);
        let (_, max_bits) = clear_core_denominators(&core);
        st.support_size = core.rows.len();
        st.max_multiplier_bits = max_bits;
        CoreFacialResult::Refuted { core, stats: st }
    };

    let mut active: Vec<ProvRow> = Vec::with_capacity(orig.len());
    for (i, o) in orig.iter().enumerate() {
        if o.coef.is_empty() {
            if o.konst.is_positive() || (o.strict && !o.konst.is_negative()) {
                let mut m = BTreeMap::new();
                m.insert(i, BigRat::one());
                return finish_refuted(&m, stats);
            }
            continue;
        }
        let mut prov = BTreeMap::new();
        prov.insert(i, BigRat::one());
        let mut row = ProvRow {
            coef: o.coef.clone(),
            konst: o.konst.clone(),
            strict: o.strict,
            prov,
        };
        normalize_prov_row(&mut row);
        active.push(row);
    }

    let mut eliminations: Vec<ElimRec> = Vec::new();
    let mut eliminated_set: BTreeSet<usize> = BTreeSet::new();

    let build_full_rational = |reduced_pt: &BTreeMap<usize, BigRat>,
                               elims: &[ElimRec],
                               elim_set: &BTreeSet<usize>|
     -> IndexMap<String, BigRat> {
        let mut vals = reduced_pt.clone();
        for j in 0..var_names.len() {
            if !elim_set.contains(&j) {
                vals.entry(j).or_insert_with(BigRat::zero);
            }
        }
        for e in elims.iter().rev() {
            let mut v = e.konst.clone();
            for (j, c) in &e.terms {
                let xj = vals.get(j).cloned().unwrap_or_else(BigRat::zero);
                v = v.add(&c.mul(&xj));
            }
            vals.insert(e.var_id, v);
        }
        let mut out = IndexMap::with_capacity(var_names.len());
        for (j, name) in var_names.iter().enumerate() {
            out.insert(name.clone(), vals.get(&j).cloned().unwrap_or_else(BigRat::zero));
        }
        out
    };

    let verify_orig_sat = |at: &IndexMap<String, BigRat>| -> bool {
        for o in orig {
            let mut s = BigRat::from_int(o.konst.clone());
            for (&v, c) in &o.coef {
                let val = at.get(&var_names[v]).cloned().unwrap_or_else(BigRat::zero);
                s = s.add(&BigRat::from_int(c.clone()).mul(&val));
            }
            if o.strict {
                if !s.is_negative() {
                    return false;
                }
            } else if s.is_positive() {
                return false;
            }
        }
        true
    };

    let eliminate_equality = |pos_row: &ProvRow,
                              neg_row: &ProvRow,
                              active: &mut Vec<ProvRow>,
                              eliminations: &mut Vec<ElimRec>,
                              eliminated_set: &mut BTreeSet<usize>,
                              stats: &mut FacialLpStats|
     -> Option<BTreeMap<usize, BigRat>> {
        let mut col_deg: BTreeMap<usize, usize> = BTreeMap::new();
        for r in active.iter() {
            for &v in r.coef.keys() {
                *col_deg.entry(v).or_insert(0) += 1;
            }
        }
        let mut best: Option<(usize, usize)> = None;
        for (&v, c) in &pos_row.coef {
            let bl = bigint_bit_len(c);
            let deg = col_deg.get(&v).copied().unwrap_or(0);
            let score = bl * 4 + deg * 2 + if c.abs() == BigInt::one() { 0 } else { 10 };
            if best.is_none_or(|(bv, bs)| score < bs || (score == bs && v < bv)) {
                best = Some((v, score));
            }
        }
        let (pivot_var, _) = best?;
        let ap = pos_row.coef[&pivot_var].clone();
        let mut terms = Vec::new();
        for (&j, c) in &pos_row.coef {
            if j != pivot_var {
                terms.push((j, BigRat::new(-c, ap.clone())));
            }
        }
        eliminations.push(ElimRec {
            var_id: pivot_var,
            terms,
            konst: BigRat::new(-&pos_row.konst, ap.clone()),
        });
        eliminated_set.insert(pivot_var);
        stats.eliminated_vars += 1;

        let abs_ap = ap.abs();
        let old = std::mem::take(active);
        for row in old {
            let Some(c) = row.coef.get(&pivot_var).cloned() else {
                active.push(row);
                continue;
            };
            if c.is_zero() {
                active.push(row);
                continue;
            }
            let eq_row = if c.is_positive() == ap.is_positive() {
                neg_row
            } else {
                pos_row
            };
            let g = c.gcd(&abs_ap);
            let combined = combine_prov_rows(&row, &(&abs_ap / &g), eq_row, &(&c.abs() / &g));
            if combined.coef.is_empty() {
                if combined.konst.is_positive()
                    || (combined.strict && !combined.konst.is_negative())
                {
                    return Some(combined.prov);
                }
                continue;
            }
            active.push(combined);
        }
        None
    };

    for _round in 0..opts.max_face_rounds {
        if budget.exhausted() {
            return CoreFacialResult::Unknown { stats };
        }

        // Phase 1: Parallel-row deduplication + explicit opposite-pair face elimination.
        loop {
            if budget.exhausted() || active.is_empty() {
                break;
            }
            struct DirEntry {
                row: ProvRow,
                g_var: BigInt,
                norm_k: BigRat,
            }
            type DirGroups = BTreeMap<Vec<(usize, BigInt)>, (Option<DirEntry>, Option<DirEntry>)>;
            let mut groups: DirGroups = BTreeMap::new();
            for row in active.drain(..) {
                if row.coef.is_empty() {
                    if row.konst.is_positive() || (row.strict && !row.konst.is_negative()) {
                        return finish_refuted(&row.prov, stats);
                    }
                    continue;
                }
                let mut g_var = BigInt::zero();
                for c in row.coef.values() {
                    g_var = g_var.gcd(c);
                }
                let is_pos = row.coef.values().next().unwrap().is_positive();
                let key: Vec<(usize, BigInt)> = row
                    .coef
                    .iter()
                    .map(|(&v, c)| {
                        let qv = c / &g_var;
                        (v, if is_pos { qv } else { -qv })
                    })
                    .collect();
                let norm_k = BigRat::new(row.konst.clone(), g_var.clone());
                let slot = groups.entry(key).or_insert((None, None));
                let target = if is_pos { &mut slot.0 } else { &mut slot.1 };
                let replace = match target {
                    None => true,
                    Some(cur) => {
                        norm_k > cur.norm_k
                            || (norm_k == cur.norm_k && row.strict && !cur.row.strict)
                    }
                };
                if replace {
                    *target = Some(DirEntry { row, g_var, norm_k });
                }
            }

            let mut eq_pair: Option<(ProvRow, ProvRow)> = None;
            for (pos_opt, neg_opt) in groups.into_values() {
                if let (Some(p), Some(n)) = (&pos_opt, &neg_opt) {
                    let sum_k = p.norm_k.add(&n.norm_k);
                    let either_strict = p.row.strict || n.row.strict;
                    if sum_k.is_positive() || (sum_k.is_zero() && either_strict) {
                        let prov = add_prov_maps(
                            &p.row.prov,
                            &BigRat::new(BigInt::one(), p.g_var.clone()),
                            &n.row.prov,
                            &BigRat::new(BigInt::one(), n.g_var.clone()),
                        );
                        return finish_refuted(&prov, stats);
                    }
                    if sum_k.is_zero() && !either_strict && eq_pair.is_none() {
                        eq_pair = Some((p.row.clone(), n.row.clone()));
                    }
                }
                if let Some(p) = pos_opt {
                    active.push(p.row);
                }
                if let Some(n) = neg_opt {
                    active.push(n.row);
                }
            }

            if let Some((pos_row, neg_row)) = eq_pair {
                stats.face_rounds += 1;
                if let Some(contra_prov) = eliminate_equality(
                    &pos_row,
                    &neg_row,
                    &mut active,
                    &mut eliminations,
                    &mut eliminated_set,
                    &mut stats,
                ) {
                    return finish_refuted(&contra_prov, stats);
                }
            } else {
                break;
            }
        }

        if active.is_empty() {
            let full = build_full_rational(&BTreeMap::new(), &eliminations, &eliminated_set);
            return if verify_orig_sat(&full) {
                CoreFacialResult::Sat {
                    rational: full,
                    stats,
                }
            } else {
                CoreFacialResult::Unknown { stats }
            };
        }

        // Phase 2: Strict-Interior Probe via ExactBigSimplex.
        let mut rem_vars_set: BTreeSet<usize> = BTreeSet::new();
        for r in &active {
            for &v in r.coef.keys() {
                rem_vars_set.insert(v);
            }
        }
        let rem_vars: Vec<usize> = rem_vars_set.into_iter().collect();
        let mut dense_of: BTreeMap<usize, usize> = BTreeMap::new();
        for (i, &v) in rem_vars.iter().enumerate() {
            dense_of.insert(v, i);
        }

        let mut sx = ExactBigSimplex::new(rem_vars.len(), opts.bland_threshold);
        let mut conflict: Option<Vec<(usize, BigRat)>> = None;
        for (i, r) in active.iter().enumerate() {
            let mut d_coef = BTreeMap::new();
            for (&v, c) in &r.coef {
                d_coef.insert(dense_of[&v], c.clone());
            }
            if let Some(imm) = sx.add_row(i, &d_coef, &r.konst, true) {
                conflict = Some(imm);
                break;
            }
        }

        if conflict.is_none() {
            let rem_pivots = opts.max_pivots.saturating_sub(stats.pivots);
            let res = sx.solve(rem_pivots, budget);
            stats.pivots += sx.pivots;
            match res {
                ProbeVerdict::Unknown => return CoreFacialResult::Unknown { stats },
                ProbeVerdict::Sat(pt) => {
                    let mut reduced_pt = BTreeMap::new();
                    for (i, &v) in rem_vars.iter().enumerate() {
                        reduced_pt.insert(v, pt.get(i).cloned().unwrap_or_else(BigRat::zero));
                    }
                    let full = build_full_rational(&reduced_pt, &eliminations, &eliminated_set);
                    return if verify_orig_sat(&full) {
                        CoreFacialResult::Sat {
                            rational: full,
                            stats,
                        }
                    } else {
                        CoreFacialResult::Unknown { stats }
                    };
                }
                ProbeVerdict::Conflict(c) => conflict = Some(c),
            }
        }

        let conflict = conflict.unwrap();
        let mut k_sum = BigRat::zero();
        let mut any_strict = false;
        for (r_idx, mu) in &conflict {
            let row = &active[*r_idx];
            k_sum = k_sum.add(&mu.mul(&BigRat::from_int(row.konst.clone())));
            if row.strict {
                any_strict = true;
            }
        }

        if k_sum.is_positive() || (k_sum.is_zero() && any_strict) {
            let mut lifted: BTreeMap<usize, BigRat> = BTreeMap::new();
            for (r_idx, mu) in &conflict {
                let row = &active[*r_idx];
                for (&orig_id, p_lam) in &row.prov {
                    let term = mu.mul(p_lam);
                    if term.is_zero() {
                        continue;
                    }
                    match lifted.get(&orig_id).cloned() {
                        Some(prev) => {
                            let next = prev.add(&term);
                            if next.is_zero() {
                                lifted.remove(&orig_id);
                            } else {
                                lifted.insert(orig_id, next);
                            }
                        }
                        None => {
                            lifted.insert(orig_id, term);
                        }
                    }
                }
            }
            return finish_refuted(&lifted, stats);
        }

        // Exposing face: pick sparsest / smallest-bit-length row r*, build -row_{r*} provenance, eliminate.
        let mut best: Option<(usize, usize)> = None;
        for (r_idx, _) in &conflict {
            let row = &active[*r_idx];
            let mut max_b = bigint_bit_len(&row.konst);
            for c in row.coef.values() {
                max_b = max_b.max(bigint_bit_len(c));
            }
            let score = row.coef.len() * 16 + max_b;
            if best.is_none_or(|(_, bs)| score < bs) {
                best = Some((*r_idx, score));
            }
        }
        let Some((best_row_idx, _)) = best else {
            return CoreFacialResult::Unknown { stats };
        };
        let pos_row = active[best_row_idx].clone();
        let mu_star = conflict
            .iter()
            .find(|(idx, _)| *idx == best_row_idx)
            .unwrap()
            .1
            .clone();
        let neg_coef: BTreeMap<usize, BigInt> =
            pos_row.coef.iter().map(|(&v, c)| (v, -c)).collect();
        let mut neg_prov: BTreeMap<usize, BigRat> = BTreeMap::new();
        for (r_idx, mu) in &conflict {
            if *r_idx == best_row_idx {
                continue;
            }
            let factor = mu.div(&mu_star);
            for (&orig_id, p_lam) in &active[*r_idx].prov {
                let term = factor.mul(p_lam);
                if term.is_zero() {
                    continue;
                }
                match neg_prov.get(&orig_id).cloned() {
                    Some(prev) => {
                        let next = prev.add(&term);
                        if next.is_zero() {
                            neg_prov.remove(&orig_id);
                        } else {
                            neg_prov.insert(orig_id, next);
                        }
                    }
                    None => {
                        neg_prov.insert(orig_id, term);
                    }
                }
            }
        }
        let neg_row = ProvRow {
            coef: neg_coef,
            konst: -&pos_row.konst,
            strict: false,
            prov: neg_prov,
        };
        stats.face_rounds += 1;
        if let Some(contra_prov) = eliminate_equality(
            &pos_row,
            &neg_row,
            &mut active,
            &mut eliminations,
            &mut eliminated_set,
            &mut stats,
        ) {
            return finish_refuted(&contra_prov, stats);
        }
    }

    CoreFacialResult::Unknown { stats }
}

// -------------------------------------------------------------------------------------------------
// Public Tier-2 Entry Points
// -------------------------------------------------------------------------------------------------

/// Solves a rational linear constraint system (`integral = false`) via exact facial reduction +
/// Carathéodory-sparsified Farkas certificates, returning kernel-checkable `Step` derivations or
/// an exact `BigRat` witness.
pub fn solve_facial_lp(
    constraints: &[Constraint],
    opts: &FacialLpOptions,
    budget: &mut WorkBudget,
) -> FacialLpVerdict {
    let mut var_set: Vec<String> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    for c in constraints {
        for (k, v) in c.lin.iter_js_order() {
            if !is_safe_int(v) {
                return FacialLpVerdict::Unknown {
                    core: None,
                    stats: FacialLpStats::default(),
                };
            }
            if k != "1" && v != 0 && seen.insert(k.to_string()) {
                var_set.push(k.to_string());
            }
        }
    }
    var_set.sort_by(|a, b| cmp_utf16(a, b));
    let mut var_id: BTreeMap<String, usize> = BTreeMap::new();
    for (i, nm) in var_set.iter().enumerate() {
        var_id.insert(nm.clone(), i);
    }

    let orig: Vec<OrigRow> = constraints
        .iter()
        .map(|c| {
            let mut coef = BTreeMap::new();
            let mut konst = BigInt::zero();
            for (k, v) in c.lin.iter_js_order() {
                if v == 0 {
                    continue;
                }
                if k == "1" {
                    konst = BigInt::from(v);
                } else {
                    coef.insert(var_id[k], BigInt::from(v));
                }
            }
            OrigRow {
                coef,
                konst,
                strict: c.strict,
            }
        })
        .collect();

    match solve_facial_core(&var_set, &orig, opts, budget) {
        CoreFacialResult::Unknown { stats } => FacialLpVerdict::Unknown { core: None, stats },
        CoreFacialResult::Sat { rational, stats } => {
            let mut witness = IndexMap::with_capacity(rational.len());
            for (k, v) in &rational {
                let approx = v
                    .num
                    .floor_div(&v.den)
                    .to_i64()
                    .map(|n| n.clamp(SAFE_MIN, SAFE_MAX))
                    .unwrap_or(0);
                witness.insert(k.clone(), approx);
            }
            FacialLpVerdict::Sat {
                witness,
                rational,
                stats,
            }
        }
        CoreFacialResult::Refuted { core, stats } => match farkas_core_to_steps(constraints, &core)
        {
            Some(steps) => FacialLpVerdict::Refuted { steps, core, stats },
            None => FacialLpVerdict::Unknown {
                core: Some(core),
                stats,
            },
        },
    }
}

/// Arbitrary-precision twin of [`solve_facial_lp`] for `BigConstraint` rational systems
/// (e.g. ill-conditioned `decimal(0..38)` finance/trading systems where `f64` Simplex drifts
/// and Fourier–Motzkin hits `max_rows`).
pub fn solve_facial_lp_big(
    constraints: &[BigConstraint],
    opts: &FacialLpOptions,
    budget: &mut WorkBudget,
) -> BigFacialLpVerdict {
    let mut var_set: Vec<String> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    for c in constraints {
        for (k, v) in c.lin.iter_js_order() {
            if k != "1" && !v.is_zero() && seen.insert(k.to_string()) {
                var_set.push(k.to_string());
            }
        }
    }
    var_set.sort_by(|a, b| cmp_utf16(a, b));
    let mut var_id: BTreeMap<String, usize> = BTreeMap::new();
    for (i, nm) in var_set.iter().enumerate() {
        var_id.insert(nm.clone(), i);
    }

    let orig: Vec<OrigRow> = constraints
        .iter()
        .map(|c| {
            let mut coef = BTreeMap::new();
            let mut konst = BigInt::zero();
            for (k, v) in c.lin.iter_js_order() {
                if v.is_zero() {
                    continue;
                }
                if k == "1" {
                    konst = v.clone();
                } else {
                    coef.insert(var_id[k], v.clone());
                }
            }
            OrigRow {
                coef,
                konst,
                strict: c.strict,
            }
        })
        .collect();

    match solve_facial_core(&var_set, &orig, opts, budget) {
        CoreFacialResult::Unknown { stats } => BigFacialLpVerdict::Unknown { core: None, stats },
        CoreFacialResult::Sat { rational, stats } => {
            let mut witness = IndexMap::with_capacity(rational.len());
            for (k, v) in &rational {
                witness.insert(k.clone(), v.num.floor_div(&v.den));
            }
            BigFacialLpVerdict::Sat {
                witness,
                rational,
                stats,
            }
        }
        CoreFacialResult::Refuted { core, stats } => {
            match farkas_core_to_big_steps(constraints, &core) {
                Some(steps) => BigFacialLpVerdict::Refuted { steps, core, stats },
                None => BigFacialLpVerdict::Unknown {
                    core: Some(core),
                    stats,
                },
            }
        }
    }
}

// -------------------------------------------------------------------------------------------------
// Exact Rational LP Optimizer via Dual Standard-Form Simplex (reused by Tier 3 LLL branching)
// -------------------------------------------------------------------------------------------------

/// Solves `max { objective · x : constraints }` over `ℚ` in exact `BigRat` arithmetic via the
/// `n`-row dual standard-form LP `min Σ (-c_i) λ_i s.t. Σ a_i λ_i = objective, λ_i >= 0`.
pub fn optimize_linear_exact(
    constraints: &[Constraint],
    objective: &BTreeMap<String, BigInt>,
    max_pivots: usize,
    budget: &mut WorkBudget,
) -> ExactOptResult {
    let m = constraints.len();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut var_names: Vec<String> = Vec::new();
    for c in constraints {
        for (k, v) in c.lin.iter_js_order() {
            if k != "1" && v != 0 && seen.insert(k.to_string()) {
                var_names.push(k.to_string());
            }
        }
    }
    for (k, v) in objective {
        if k != "1" && !v.is_zero() && seen.insert(k.clone()) {
            var_names.push(k.clone());
        }
    }
    var_names.sort_by(|a, b| cmp_utf16(a, b));
    let n = var_names.len();
    if n == 0 {
        for (i, c) in constraints.iter().enumerate() {
            if c.lin.constant() > 0 {
                return ExactOptResult::Infeasible {
                    core: FarkasCore {
                        rows: vec![i],
                        multipliers: vec![(i, BigRat::one())],
                    },
                    pivots: 0,
                };
            }
        }
        return ExactOptResult::Optimal {
            value: BigRat::zero(),
            dual: Vec::new(),
            primal: IndexMap::new(),
            pivots: 0,
        };
    }
    if m == 0 {
        if objective.values().any(|v| !v.is_zero()) {
            return ExactOptResult::Unbounded { pivots: 0 };
        }
        let mut primal = IndexMap::new();
        for nm in var_names {
            primal.insert(nm, BigRat::zero());
        }
        return ExactOptResult::Optimal {
            value: BigRat::zero(),
            dual: Vec::new(),
            primal,
            pivots: 0,
        };
    }

    let cols = m + n;
    let mut row_sign = vec![1i8; n];
    let mut t: Vec<Vec<BigRat>> = vec![vec![BigRat::zero(); cols + 1]; n];
    let mut cost: Vec<BigRat> = vec![BigRat::zero(); cols];
    for (i, c) in constraints.iter().enumerate() {
        cost[i] = BigRat::from_int(-c.lin.constant());
    }
    for (r, nm) in var_names.iter().enumerate() {
        let dr = objective.get(nm).cloned().unwrap_or_else(BigInt::zero);
        let sgn: i8 = if dr.is_negative() { -1 } else { 1 };
        row_sign[r] = sgn;
        for (i, c) in constraints.iter().enumerate() {
            let a = c.lin.get(nm);
            if a != 0 {
                t[r][i] = BigRat::from_int(a * (sgn as i64));
            }
        }
        t[r][m + r] = BigRat::one();
        t[r][cols] = BigRat::from_int(dr.abs());
    }

    let mut basis: Vec<usize> = (0..n).map(|r| m + r).collect();
    let mut pivots = 0usize;

    let pivot_at = |t: &mut [Vec<BigRat>],
                    z: &mut [BigRat],
                    basis: &mut [usize],
                    leave: usize,
                    enter: usize,
                    pivots: &mut usize| {
        let pv = t[leave][enter].clone();
        for cell in t[leave].iter_mut().take(cols + 1) {
            *cell = cell.div(&pv);
        }
        let piv_row = t[leave].clone();
        for (r, row) in t.iter_mut().enumerate().take(n) {
            if r == leave {
                continue;
            }
            let f = row[enter].clone();
            if f.is_zero() {
                continue;
            }
            for (cell, piv_val) in row.iter_mut().zip(piv_row.iter()).take(cols + 1) {
                let sub = f.mul(piv_val);
                *cell = cell.sub(&sub);
            }
        }
        let fz = z[enter].clone();
        if !fz.is_zero() {
            for j in 0..=cols {
                let sub = fz.mul(&piv_row[j]);
                z[j] = z[j].sub(&sub);
            }
        }
        basis[leave] = enter;
        *pivots += 1;
    };

    // Phase I: drive artificials to zero.
    let mut z1 = vec![BigRat::zero(); cols + 1];
    for row in t.iter().take(n) {
        for (zj, cell) in z1.iter_mut().zip(row.iter()).take(m) {
            *zj = zj.sub(cell);
        }
        z1[cols] = z1[cols].sub(&row[cols]);
    }
    while pivots < max_pivots {
        if !budget.charge(1) {
            return ExactOptResult::Unknown { pivots };
        }
        let Some(enter) = (0..cols).find(|&j| z1[j].is_negative()) else {
            break;
        };
        let mut leave: Option<(usize, BigRat)> = None;
        for r in 0..n {
            if t[r][enter].is_positive() {
                let ratio = t[r][cols].div(&t[r][enter]);
                let better = match &leave {
                    None => true,
                    Some((lr, br)) => &ratio < br || (&ratio == br && basis[r] < basis[*lr]),
                };
                if better {
                    leave = Some((r, ratio));
                }
            }
        }
        let Some((leave_r, _)) = leave else {
            return ExactOptResult::Unknown { pivots };
        };
        pivot_at(&mut t, &mut z1, &mut basis, leave_r, enter, &mut pivots);
    }
    if pivots >= max_pivots && z1[..cols].iter().any(|v| v.is_negative()) {
        return ExactOptResult::Unknown { pivots };
    }
    if z1[cols].is_negative() {
        return ExactOptResult::Unbounded { pivots };
    }

    let mut active_rows = vec![true; n];
    for r in 0..n {
        if basis[r] >= m {
            if let Some(piv_col) = (0..m).find(|&j| !t[r][j].is_zero()) {
                pivot_at(&mut t, &mut z1, &mut basis, r, piv_col, &mut pivots);
            } else {
                active_rows[r] = false;
            }
        }
    }

    // Phase II: optimize dual objective Σ (-c_i) λ_i.
    let mut z2 = vec![BigRat::zero(); cols + 1];
    z2[..m].clone_from_slice(&cost[..m]);
    for r in 0..n {
        if !active_rows[r] {
            continue;
        }
        let cb = cost[basis[r]].clone();
        if cb.is_zero() {
            continue;
        }
        for j in 0..=cols {
            let sub = cb.mul(&t[r][j]);
            z2[j] = z2[j].sub(&sub);
        }
    }

    while pivots < max_pivots {
        if !budget.charge(1) {
            return ExactOptResult::Unknown { pivots };
        }
        let Some(enter) = (0..m).find(|&j| z2[j].is_negative()) else {
            break;
        };
        let mut leave: Option<(usize, BigRat)> = None;
        for r in 0..n {
            if !active_rows[r] {
                continue;
            }
            if t[r][enter].is_positive() {
                let ratio = t[r][cols].div(&t[r][enter]);
                let better = match &leave {
                    None => true,
                    Some((lr, br)) => &ratio < br || (&ratio == br && basis[r] < basis[*lr]),
                };
                if better {
                    leave = Some((r, ratio));
                }
            }
        }
        let Some((leave_r, _)) = leave else {
            let mut mults: BTreeMap<usize, BigRat> = BTreeMap::new();
            mults.insert(enter, BigRat::one());
            for r in 0..n {
                if !active_rows[r] {
                    continue;
                }
                let v = t[r][enter].neg();
                if v.is_positive() {
                    mults.insert(basis[r], v);
                }
            }
            let rows: Vec<usize> = mults.keys().copied().collect();
            let multipliers: Vec<(usize, BigRat)> = mults.into_iter().collect();
            return ExactOptResult::Infeasible {
                core: FarkasCore { rows, multipliers },
                pivots,
            };
        };
        pivot_at(&mut t, &mut z2, &mut basis, leave_r, enter, &mut pivots);
    }
    if pivots >= max_pivots && z2[..m].iter().any(|v| v.is_negative()) {
        return ExactOptResult::Unknown { pivots };
    }

    let mut dual_map: BTreeMap<usize, BigRat> = BTreeMap::new();
    for r in 0..n {
        if !active_rows[r] {
            continue;
        }
        let b = basis[r];
        if b < m && t[r][cols].is_positive() {
            dual_map.insert(b, t[r][cols].clone());
        }
    }
    let mut primal = IndexMap::with_capacity(n);
    for (r, nm) in var_names.iter().enumerate() {
        let raw = &z2[m + r];
        let val = if row_sign[r] == 1 {
            raw.neg()
        } else {
            raw.clone()
        };
        primal.insert(nm.clone(), val);
    }
    ExactOptResult::Optimal {
        value: z2[cols].neg(),
        dual: dual_map.into_iter().collect(),
        primal,
        pivots,
    }
}
