//! Incremental dual Simplex (`Simplex`, `FloatSimplex`, `ExactSimplex`) in Dutertre–de Moura
//! general form, with fast `f64` pre-screen + exact `BigRat` (`QDelta`) confirmation,
//! push/pop scopes, exact Farkas core extraction, and minimal infeasible-row extraction (`extract_infeasible_rows`).
//!
//! Matches `kernel/simplex.ts` while adding exact rational confirmation and CDCL(T) push/pop support.

use crate::solver::{SolverVerdict, solve};
use gdp_wired_ir::{
    BigInt, BigRat, Constraint, Lin, Step, WorkBudget, cmp_utf16, gcd_i64, is_safe_int,
};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap};

const EPS: f64 = 1e-9;

/// Default pivot threshold before Bland's rule switches to deterministic-seeded
/// Random-Facet / Random-Edge sub-exponential pivoting (Tier 1 fallback).
pub const DEFAULT_BLAND_THRESHOLD: usize = 256;

#[inline]
fn tol(b: f64) -> f64 {
    1e-7 * b.abs().max(1.0)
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

/// Verdict returned by incremental Simplex checks.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SimplexVerdict {
    Sat,
    Conflict { rows: Vec<usize> },
    Unknown,
}

/// Exact Farkas infeasibility certificate extracted from a Simplex conflict.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FarkasCore {
    /// Sorted, deduplicated conflicting row IDs.
    pub rows: Vec<usize>,
    /// Positive rational Farkas multipliers `(row_id, lambda)` with `lambda > 0`.
    /// Over `ℚ` (`integral == false`), `Σ lambda_i * lin_i` has zero variable coefficients
    /// and constant `> 0` (or `== 0` with at least one strict row having `lambda_i > 0`).
    /// Over `ℤ` (`integral == true`), the multipliers apply to the GCD-cut-tightened input rows.
    pub multipliers: Vec<(usize, BigRat)>,
}

// -------------------------------------------------------------------------------------------------
// Exact infinitesimal rational `QDelta = val + eps * δ` (`δ > 0` arbitrarily small)
// -------------------------------------------------------------------------------------------------

/// Exact number `val + eps * δ` in `ℚ[δ]` with `δ > 0` infinitesimal, for exact strict inequalities.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
pub struct QDelta {
    pub val: BigRat,
    pub eps: BigRat,
}

impl QDelta {
    pub fn zero() -> Self {
        Self {
            val: BigRat::zero(),
            eps: BigRat::zero(),
        }
    }

    pub fn from_rat(val: BigRat) -> Self {
        Self {
            val,
            eps: BigRat::zero(),
        }
    }

    pub fn new(val: BigRat, eps: BigRat) -> Self {
        Self { val, eps }
    }

    pub fn add(&self, other: &Self) -> Self {
        Self {
            val: self.val.add(&other.val),
            eps: self.eps.add(&other.eps),
        }
    }

    pub fn sub(&self, other: &Self) -> Self {
        Self {
            val: self.val.sub(&other.val),
            eps: self.eps.sub(&other.eps),
        }
    }

    pub fn scale(&self, factor: &BigRat) -> Self {
        Self {
            val: self.val.mul(factor),
            eps: self.eps.mul(factor),
        }
    }
}

impl Ord for QDelta {
    fn cmp(&self, other: &Self) -> Ordering {
        match self.val.cmp(&other.val) {
            Ordering::Equal => self.eps.cmp(&other.eps),
            ord => ord,
        }
    }
}

impl PartialOrd for QDelta {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

// -------------------------------------------------------------------------------------------------
// Canonical slack-form decomposition (`form_of`)
// -------------------------------------------------------------------------------------------------

enum RowForm {
    Const,
    Single { var: String, c: i64 },
    Slack {
        name: String,
        g: i64,
        terms: Vec<(String, i64)>,
    },
}

fn form_of(lin: &Lin) -> RowForm {
    let mut keys: Vec<&str> = lin
        .terms
        .iter()
        .filter(|(k, &v)| k.as_str() != "1" && v != 0)
        .map(|(k, _)| k.as_str())
        .collect();
    if keys.is_empty() {
        return RowForm::Const;
    }
    keys.sort_by(|a, b| cmp_utf16(a, b));
    if keys.len() == 1 {
        let var = keys[0];
        return RowForm::Single {
            var: var.to_string(),
            c: lin.get(var),
        };
    }
    let mut g: i64 = 0;
    for &k in &keys {
        g = gcd_i64(g, lin.get(k));
    }
    if lin.get(keys[0]) < 0 {
        g = -g;
    }
    let mut terms = Vec::with_capacity(keys.len());
    let mut name = String::from("σ(");
    for (i, &k) in keys.iter().enumerate() {
        let c = lin.get(k) / g;
        if i > 0 {
            name.push(',');
        }
        name.push_str(k);
        name.push(':');
        name.push_str(&c.to_string());
        terms.push((k.to_string(), c));
    }
    name.push(')');
    RowForm::Slack { name, g, terms }
}

// -------------------------------------------------------------------------------------------------
// Fast `f64` incremental Dutertre–de Moura Simplex (`FloatSimplex`, 1:1 port of `kernel/simplex.ts`)
// -------------------------------------------------------------------------------------------------

struct FloatRow {
    basic: usize,
    coef: BTreeMap<usize, f64>,
}

#[derive(Clone, Copy)]
struct FloatAssertion {
    j: usize,
    upper: bool,
}

/// High-speed `f64` incremental Dutertre–de Moura Simplex matching `kernel/simplex.ts`.
pub struct FloatSimplex {
    pub integral: bool,
    pub bounds_only: bool,
    pub greedy: usize,
    pub pivots: usize,
    pub bland_threshold: usize,
    pub fallback_pivots: usize,
    pub changes: usize,

    index: HashMap<String, usize>,
    names: Vec<String>,
    is_slack: Vec<bool>,
    lo: Vec<f64>,
    hi: Vec<f64>,
    lo_why: Vec<Option<usize>>,
    hi_why: Vec<Option<usize>>,
    val: Vec<f64>,
    row_of: Vec<Option<usize>>,
    rows: Vec<FloatRow>,
    col_of: Vec<BTreeSet<usize>>,
    nnz_n: usize,

    // Incremental assertion tracking
    ins: HashMap<usize, Option<FloatAssertion>>,
    in_lo: Vec<Vec<(f64, usize)>>,
    in_hi: Vec<Vec<(f64, usize)>>,
    false_in: BTreeSet<usize>,
    crossing: BTreeSet<usize>,
    moved: Vec<usize>,
    moved_at: Vec<usize>,
    settles: usize,
    vers: Vec<usize>,
}

impl FloatSimplex {
    pub fn new(integral: bool) -> Self {
        Self::with_options(integral, false)
    }

    pub fn new_bounds_only(integral: bool) -> Self {
        Self::with_options(integral, true)
    }

    pub fn with_options(integral: bool, bounds_only: bool) -> Self {
        Self {
            integral,
            bounds_only,
            greedy: 0,
            pivots: 0,
            bland_threshold: DEFAULT_BLAND_THRESHOLD,
            fallback_pivots: 0,
            changes: 0,
            index: HashMap::new(),
            names: Vec::new(),
            is_slack: Vec::new(),
            lo: Vec::new(),
            hi: Vec::new(),
            lo_why: Vec::new(),
            hi_why: Vec::new(),
            val: Vec::new(),
            row_of: Vec::new(),
            rows: Vec::new(),
            col_of: Vec::new(),
            nnz_n: 0,
            ins: HashMap::new(),
            in_lo: Vec::new(),
            in_hi: Vec::new(),
            false_in: BTreeSet::new(),
            crossing: BTreeSet::new(),
            moved: Vec::new(),
            moved_at: Vec::new(),
            settles: 0,
            vers: Vec::new(),
        }
    }

    fn var_of(&mut self, name: &str, slack: bool) -> usize {
        if let Some(&j) = self.index.get(name) {
            return j;
        }
        let j = self.val.len();
        self.index.insert(name.to_string(), j);
        self.names.push(name.to_string());
        self.is_slack.push(slack);
        self.lo.push(f64::NEG_INFINITY);
        self.hi.push(f64::INFINITY);
        self.lo_why.push(None);
        self.hi_why.push(None);
        self.val.push(0.0);
        self.row_of.push(None);
        self.col_of.push(BTreeSet::new());
        self.in_lo.push(Vec::new());
        self.in_hi.push(Vec::new());
        self.moved_at.push(0);
        self.vers.push(0);
        j
    }

    fn slack_of(&mut self, name: &str, terms: &[(String, i64)]) -> usize {
        if let Some(&had) = self.index.get(name) {
            return had;
        }
        let mut coef: BTreeMap<usize, f64> = BTreeMap::new();
        let add_to = |coef: &mut BTreeMap<usize, f64>, j: usize, c: f64| {
            let x = coef.get(&j).copied().unwrap_or(0.0) + c;
            if x.abs() < EPS {
                coef.remove(&j);
            } else {
                coef.insert(j, x);
            }
        };
        for (vname, c) in terms {
            let j = self.var_of(vname, false);
            let cf = *c as f64;
            if let Some(r) = self.row_of[j] {
                let pairs: Vec<(usize, f64)> =
                    self.rows[r].coef.iter().map(|(&k, &a)| (k, a)).collect();
                for (k, a) in pairs {
                    add_to(&mut coef, k, cf * a);
                }
            } else {
                add_to(&mut coef, j, cf);
            }
        }
        let s = self.var_of(name, true);
        let r = self.rows.len();
        let mut value = 0.0;
        for (&j, &c) in &coef {
            self.col_of[j].insert(r);
            value += c * self.val[j];
        }
        self.nnz_n += coef.len();
        self.rows.push(FloatRow { basic: s, coef });
        self.row_of[s] = Some(r);
        self.val[s] = value;
        s
    }

    fn place(&mut self, lin: &Lin) -> Option<(usize, i64)> {
        match form_of(lin) {
            RowForm::Const => None,
            RowForm::Single { var, c } => Some((self.var_of(&var, false), c)),
            RowForm::Slack { name, g, terms } => Some((self.slack_of(&name, &terms), g)),
        }
    }

    /// Loads a node's full set of constraints as bounds, keeping the tableau and basis warm.
    pub fn load(&mut self, rows: &[Constraint]) -> SimplexVerdict {
        for j in 0..self.val.len() {
            self.lo[j] = f64::NEG_INFINITY;
            self.hi[j] = f64::INFINITY;
            self.lo_why[j] = None;
            self.hi_why[j] = None;
            self.in_lo[j].clear();
            self.in_hi[j].clear();
        }
        self.ins.clear();
        self.false_in.clear();
        self.crossing.clear();
        self.moved.clear();

        let integral = self.integral;
        for (i, r) in rows.iter().enumerate() {
            let k = r.lin.constant() as f64;
            let Some((j, c)) = self.place(&r.lin) else {
                if k > 0.0 || (!integral && r.strict && k >= 0.0) {
                    self.false_in.insert(i);
                    return SimplexVerdict::Conflict { rows: vec![i] };
                }
                continue;
            };
            let cf = c as f64;
            let b0 = if cf > 0.0 { -k / cf } else { k / -cf };
            if integral {
                if cf > 0.0 {
                    let b = (b0 + EPS).floor();
                    if b < self.hi[j] {
                        self.hi[j] = b;
                        self.hi_why[j] = Some(i);
                    }
                } else {
                    let b = (b0 - EPS).ceil();
                    if b > self.lo[j] {
                        self.lo[j] = b;
                        self.lo_why[j] = Some(i);
                    }
                }
            } else {
                let d = if r.strict {
                    1e-7 * b0.abs().max(1.0)
                } else {
                    0.0
                };
                if cf > 0.0 {
                    let b = b0 - d;
                    if b < self.hi[j] {
                        self.hi[j] = b;
                        self.hi_why[j] = Some(i);
                    }
                } else {
                    let b = b0 + d;
                    if b > self.lo[j] {
                        self.lo[j] = b;
                        self.lo_why[j] = Some(i);
                    }
                }
            }
        }

        for j in 0..self.val.len() {
            if self.lo[j] > self.hi[j] + EPS {
                self.crossing.insert(j);
                let mut conflict = Vec::new();
                if let Some(w) = self.lo_why[j] {
                    conflict.push(w);
                }
                if let Some(w) = self.hi_why[j] {
                    if !conflict.contains(&w) {
                        conflict.push(w);
                    }
                }
                return SimplexVerdict::Conflict { rows: conflict };
            }
        }

        for j in 0..self.val.len() {
            if self.row_of[j].is_some() {
                continue;
            }
            let x = self.val[j];
            self.val[j] = if x < self.lo[j] {
                self.lo[j]
            } else if x > self.hi[j] {
                self.hi[j]
            } else {
                x
            };
        }
        for row in &self.rows {
            let mut value = 0.0;
            for (&j, &c) in &row.coef {
                value += c * self.val[j];
            }
            self.val[row.basic] = value;
        }
        SimplexVerdict::Sat
    }

    /// Incrementally asserts a constraint (`lin <= 0`, or `< 0` if `!integral && strict`) under `id`.
    pub fn assert_bound(&mut self, id: usize, lin: &Lin, strict: bool) {
        if self.ins.contains_key(&id) {
            self.retract(id);
        }
        let k = lin.constant() as f64;
        let Some((j, c)) = self.place(lin) else {
            self.ins.insert(id, None);
            if k > 0.0 || (!self.integral && strict && k >= 0.0) {
                self.false_in.insert(id);
            }
            return;
        };
        let cf = c as f64;
        let upper = cf > 0.0;
        let b0 = if upper { -k / cf } else { k / -cf };
        let b = if self.integral {
            if upper {
                (b0 + EPS).floor()
            } else {
                (b0 - EPS).ceil()
            }
        } else {
            let d = if strict {
                1e-7 * b0.abs().max(1.0)
            } else {
                0.0
            };
            if upper { b0 - d } else { b0 + d }
        };
        self.ins.insert(id, Some(FloatAssertion { j, upper }));
        if upper {
            self.in_hi[j].push((b, id));
            if b < self.hi[j] {
                self.hi[j] = b;
                self.hi_why[j] = Some(id);
                self.mark_moved(j);
            }
        } else {
            self.in_lo[j].push((b, id));
            if b > self.lo[j] {
                self.lo[j] = b;
                self.lo_why[j] = Some(id);
                self.mark_moved(j);
            }
        }
    }

    /// Retracts a previously asserted constraint `id`.
    pub fn retract(&mut self, id: usize) {
        let Some(entry) = self.ins.remove(&id) else {
            return;
        };
        let Some(FloatAssertion { j, upper }) = entry else {
            self.false_in.remove(&id);
            return;
        };
        let list = if upper {
            &mut self.in_hi[j]
        } else {
            &mut self.in_lo[j]
        };
        if let Some(pos) = list.iter().position(|&(_, i)| i == id) {
            list.remove(pos);
        }
        let was_active = if upper {
            self.hi_why[j] == Some(id)
        } else {
            self.lo_why[j] == Some(id)
        };
        if !was_active {
            return;
        }
        if upper {
            let mut b = f64::INFINITY;
            let mut why = None;
            for &(x, i) in &self.in_hi[j] {
                if x < b {
                    b = x;
                    why = Some(i);
                }
            }
            self.hi[j] = b;
            self.hi_why[j] = why;
        } else {
            let mut b = f64::NEG_INFINITY;
            let mut why = None;
            for &(x, i) in &self.in_lo[j] {
                if x > b {
                    b = x;
                    why = Some(i);
                }
            }
            self.lo[j] = b;
            self.lo_why[j] = why;
        }
        self.mark_moved(j);
    }

    fn mark_moved(&mut self, j: usize) {
        self.vers[j] += 1;
        self.changes += 1;
        let next_settle = self.settles + 1;
        if !self.bounds_only && self.moved_at[j] != next_settle {
            self.moved_at[j] = next_settle;
            self.moved.push(j);
        }
    }

    /// Settles pending incremental assertions/retractions into nonbasic values and detects direct conflicts.
    pub fn settle(&mut self) -> SimplexVerdict {
        if let Some(&id) = self.false_in.iter().next() {
            return SimplexVerdict::Conflict { rows: vec![id] };
        }
        for &j in &self.moved {
            if self.lo[j] > self.hi[j] + EPS {
                self.crossing.insert(j);
            } else {
                self.crossing.remove(&j);
            }
        }
        if let Some(&j) = self.crossing.iter().next() {
            let mut conflict = Vec::new();
            if let Some(w) = self.lo_why[j] {
                conflict.push(w);
            }
            if let Some(w) = self.hi_why[j] {
                if !conflict.contains(&w) {
                    conflict.push(w);
                }
            }
            return SimplexVerdict::Conflict { rows: conflict };
        }
        let moved = std::mem::take(&mut self.moved);
        for j in moved {
            if self.row_of[j].is_some() {
                continue;
            }
            let x = self.val[j];
            let to = if x < self.lo[j] {
                self.lo[j]
            } else if x > self.hi[j] {
                self.hi[j]
            } else {
                x
            };
            if to != x {
                self.shift(j, to - x);
            }
        }
        self.settles += 1;
        if self.settles.is_multiple_of(16) {
            for row in &self.rows {
                let mut value = 0.0;
                for (&j, &c) in &row.coef {
                    value += c * self.val[j];
                }
                self.val[row.basic] = value;
            }
        }
        SimplexVerdict::Sat
    }

    fn shift(&mut self, j: usize, d: f64) {
        self.val[j] += d;
        for &r in &self.col_of[j] {
            let row = &self.rows[r];
            let c = row.coef[&j];
            self.val[row.basic] += c * d;
        }
    }

    /// Runs dual Simplex pivots up to `max_pivots` (Bland's rule, or greedy prefix followed by Bland).
    /// When Bland exceeds `bland_threshold` pivots, switches cleanly to deterministic-seeded
    /// Random-Facet / Random-Edge sub-exponential pivoting (Tier 1 fallback).
    pub fn check(&mut self, max_pivots: usize) -> SimplexVerdict {
        if self.greedy > 0 {
            return self.check_greedy(max_pivots);
        }
        let bland_cap = max_pivots.min(self.bland_threshold);
        for _ in 0..bland_cap {
            let mut b: Option<usize> = None;
            for row in &self.rows {
                let j = row.basic;
                let x = self.val[j];
                if (x < self.lo[j] - tol(self.lo[j]) || x > self.hi[j] + tol(self.hi[j]))
                    && b.is_none_or(|prev| j < prev)
                {
                    b = Some(j);
                }
            }
            let Some(b) = b else {
                return SimplexVerdict::Sat;
            };
            let r = self.row_of[b].unwrap();
            let below = self.val[b] < self.lo[b];
            let mut e: Option<usize> = None;
            for (&j, &a) in &self.rows[r].coef {
                let up = below == (a > 0.0);
                let can_move = if up {
                    self.val[j] < self.hi[j] - EPS
                } else {
                    self.val[j] > self.lo[j] + EPS
                };
                if can_move {
                    e = Some(j);
                    break; // BTreeMap iterates in ascending variable index order!
                }
            }
            let Some(e) = e else {
                return self.conflict(b, r, below);
            };
            let target = if below { self.lo[b] } else { self.hi[b] };
            self.pivot(b, e, target);
            self.pivots += 1;
        }
        if bland_cap < max_pivots {
            return self.check_subexp(max_pivots - bland_cap);
        }
        SimplexVerdict::Unknown
    }

    fn check_greedy(&mut self, max_pivots: usize) -> SimplexVerdict {
        let bland_cap = max_pivots.min(self.greedy.saturating_add(self.bland_threshold));
        for n in 0..bland_cap {
            let g = n < self.greedy;
            let mut b: Option<usize> = None;
            let mut worst = 0.0;
            for row in &self.rows {
                let j = row.basic;
                let x = self.val[j];
                let lo = self.lo[j];
                let hi = self.hi[j];
                if x < lo - tol(lo) || x > hi + tol(hi) {
                    if g {
                        let d = if x < lo { lo - x } else { x - hi };
                        if d > worst {
                            worst = d;
                            b = Some(j);
                        }
                    } else if b.is_none_or(|prev| j < prev) {
                        b = Some(j);
                    }
                }
            }
            let Some(b) = b else {
                return SimplexVerdict::Sat;
            };
            let r = self.row_of[b].unwrap();
            let below = self.val[b] < self.lo[b];
            let mut e: Option<usize> = None;
            for (&j, &a) in &self.rows[r].coef {
                let up = below == (a > 0.0);
                let can_move = if up {
                    self.val[j] < self.hi[j] - EPS
                } else {
                    self.val[j] > self.lo[j] + EPS
                };
                if !can_move {
                    continue;
                }
                if !g {
                    e = Some(j);
                    break;
                }
                let better = match e {
                    None => true,
                    Some(prev) => {
                        let lj = self.col_of[j].len();
                        let lp = self.col_of[prev].len();
                        lj < lp || (lj == lp && j < prev)
                    }
                };
                if better {
                    e = Some(j);
                }
            }
            let Some(e) = e else {
                return self.conflict(b, r, below);
            };
            let target = if below { self.lo[b] } else { self.hi[b] };
            self.pivot(b, e, target);
            self.pivots += 1;
        }
        if bland_cap < max_pivots {
            return self.check_subexp(max_pivots - bland_cap);
        }
        SimplexVerdict::Unknown
    }

    fn seed_from_tableau(&self) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        h = mix64(h, self.rows.len() as u64);
        h = mix64(h, self.val.len() as u64);
        h = mix64(h, self.integral as u64);
        for row in &self.rows {
            let b = row.basic;
            h = mix64(h, b as u64);
            h = mix64(h, row.coef.len() as u64);
            let x = self.val[b];
            let lo = self.lo[b];
            let hi = self.hi[b];
            let flags = (lo.is_finite() as u64)
                | ((hi.is_finite() as u64) << 1)
                | (((x < lo - tol(lo)) as u64) << 2)
                | (((x > hi + tol(hi)) as u64) << 3);
            h = mix64(h, flags);
            for (&j, &a) in row.coef.iter().take(4) {
                h = mix64(h, ((j as u64) << 1) | ((a > 0.0) as u64));
            }
        }
        if h == 0 { 0x6d2b_79f5_9e37_79b9 } else { h }
    }

    fn check_subexp(&mut self, remaining: usize) -> SimplexVerdict {
        let n_vars = self.val.len();
        let mut rng = self.seed_from_tableau();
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

            let mut b: Option<usize> = None;
            if in_random_edge {
                let mut best_score = -1.0f64;
                for row in &self.rows {
                    let j = row.basic;
                    let x = self.val[j];
                    let lo = self.lo[j];
                    let hi = self.hi[j];
                    if x < lo - tol(lo) || x > hi + tol(hi) {
                        let viol = if x < lo { lo - x } else { x - hi };
                        let w = 0.85 + ((rank[j] & 15) as f64) * 0.02;
                        let score = viol * w;
                        if score > best_score {
                            best_score = score;
                            b = Some(j);
                        }
                    }
                }
            } else {
                let mut best_rank = usize::MAX;
                for row in &self.rows {
                    let j = row.basic;
                    let x = self.val[j];
                    if x < self.lo[j] - tol(self.lo[j]) || x > self.hi[j] + tol(self.hi[j]) {
                        let rj = rank[j];
                        if rj < best_rank {
                            best_rank = rj;
                            b = Some(j);
                        }
                    }
                }
            }
            let Some(b) = b else {
                // Refresh basic values directly from nonbasics before returning Sat to catch f64 shift drift.
                for rw in &self.rows {
                    let mut value = 0.0;
                    for (&j, &c) in &rw.coef {
                        value += c * self.val[j];
                    }
                    self.val[rw.basic] = value;
                }
                let drifted = self.rows.iter().any(|rw| {
                    let j = rw.basic;
                    let x = self.val[j];
                    x < self.lo[j] - tol(self.lo[j]) || x > self.hi[j] + tol(self.hi[j])
                });
                if !drifted {
                    return SimplexVerdict::Sat;
                }
                continue;
            };
            let r = self.row_of[b].unwrap();
            let below = self.val[b] < self.lo[b];
            let target = if below { self.lo[b] } else { self.hi[b] };
            let delta_b = target - self.val[b];

            let e = if !in_random_edge {
                let mut min_rank_e: Option<(usize, usize)> = None;
                for (&j, &a) in &self.rows[r].coef {
                    let up = below == (a > 0.0);
                    let can_move = if up {
                        self.val[j] < self.hi[j] - EPS
                    } else {
                        self.val[j] > self.lo[j] + EPS
                    };
                    if can_move {
                        let rj = rank[j];
                        if min_rank_e.is_none_or(|(_, mr)| rj < mr) {
                            min_rank_e = Some((j, rj));
                        }
                    }
                }
                match min_rank_e {
                    Some((j, _)) => j,
                    None => return self.conflict(b, r, below),
                }
            } else {
                let mut min_deg = usize::MAX;
                best_pool.clear();
                for (&j, &a) in &self.rows[r].coef {
                    let up = below == (a > 0.0);
                    let can_move = if up {
                        self.val[j] < self.hi[j] - EPS
                    } else {
                        self.val[j] > self.lo[j] + EPS
                    };
                    if !can_move {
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
                    return self.conflict(b, r, below);
                }
                if best_pool.len() == 1 {
                    best_pool[0]
                } else {
                    best_pool[(splitmix64(&mut rng) as usize) % best_pool.len()]
                }
            };

            let a = self.rows[r].coef[&e];
            let degen = (delta_b / a).abs() <= EPS;
            self.pivot(b, e, target);
            self.pivots += 1;
            self.fallback_pivots += 1;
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
        SimplexVerdict::Unknown
    }

    fn conflict(&self, b: usize, r: usize, below: bool) -> SimplexVerdict {
        let mut set = BTreeSet::new();
        if let Some(w) = if below { self.lo_why[b] } else { self.hi_why[b] } {
            set.insert(w);
        }
        for (&j, &a) in &self.rows[r].coef {
            let w = if below == (a > 0.0) {
                self.hi_why[j]
            } else {
                self.lo_why[j]
            };
            if let Some(id) = w {
                set.insert(id);
            }
        }
        SimplexVerdict::Conflict {
            rows: set.into_iter().collect(),
        }
    }

    fn pivot(&mut self, b: usize, e: usize, target: f64) {
        let r = self.row_of[b].unwrap();
        let a = self.rows[r].coef[&e];
        let theta = (target - self.val[b]) / a;
        self.shift(e, theta);
        self.val[b] = target;

        let mut ecoef: BTreeMap<usize, f64> = BTreeMap::new();
        let old_keys: Vec<usize> = self.rows[r].coef.keys().copied().collect();
        for (&j, &c) in &self.rows[r].coef {
            if j != e {
                ecoef.insert(j, -c / a);
            }
        }
        ecoef.insert(b, 1.0 / a);

        for j in old_keys {
            self.col_of[j].remove(&r);
        }
        self.nnz_n = self.nnz_n + ecoef.len() - self.rows[r].coef.len();
        self.rows[r].basic = e;
        self.rows[r].coef = ecoef.clone();
        self.row_of[e] = Some(r);
        self.row_of[b] = None;
        for &j in ecoef.keys() {
            self.col_of[j].insert(r);
        }

        let others: Vec<usize> = self.col_of[e].iter().copied().filter(|&q| q != r).collect();
        for q in others {
            let c = match self.rows[q].coef.remove(&e) {
                Some(v) => v,
                None => continue,
            };
            self.col_of[e].remove(&q);
            let before = self.rows[q].coef.len() + 1;
            for (&j, &d) in &ecoef {
                let x = self.rows[q].coef.get(&j).copied().unwrap_or(0.0) + c * d;
                if x.abs() < EPS {
                    if self.rows[q].coef.remove(&j).is_some() {
                        self.col_of[j].remove(&q);
                    }
                } else {
                    if !self.rows[q].coef.contains_key(&j) {
                        self.col_of[j].insert(q);
                    }
                    self.rows[q].coef.insert(j, x);
                }
            }
            let after = self.rows[q].coef.len();
            self.nnz_n = self.nnz_n + after - before;
        }
        self.col_of[e].remove(&r);
        for &j in ecoef.keys() {
            self.col_of[j].insert(r);
        }
    }

    pub fn index_of(&self, name: &str) -> Option<usize> {
        self.index.get(name).copied()
    }
    pub fn low(&self, j: usize) -> f64 {
        self.lo[j]
    }
    pub fn high(&self, j: usize) -> f64 {
        self.hi[j]
    }
    pub fn low_why(&self, j: usize) -> Option<usize> {
        self.lo_why[j]
    }
    pub fn high_why(&self, j: usize) -> Option<usize> {
        self.hi_why[j]
    }
    pub fn value(&self, j: usize) -> f64 {
        self.val[j]
    }
    pub fn version(&self, j: usize) -> usize {
        self.vers[j]
    }
    pub fn size(&self) -> usize {
        self.rows.len()
    }
    pub fn nnz(&self) -> usize {
        self.nnz_n
    }
    pub fn vars(&self) -> usize {
        self.val.len()
    }

    /// Evaluates whether `lin <= 0` holds at the current float point (`None` if an unknown variable appears).
    pub fn holds(&self, lin: &Lin) -> Option<bool> {
        let mut x = lin.constant() as f64;
        for (k, c) in lin.iter_js_order() {
            if k == "1" || c == 0 {
                continue;
            }
            let j = *self.index.get(k)?;
            x += (c as f64) * self.val[j];
        }
        Some(x <= tol(x))
    }

    /// Extracts a candidate exact `BigRat` point from the current `f64` values (snapping near-integers).
    pub fn candidate_exact_point(&self) -> IndexMap<String, BigRat> {
        let mut out = IndexMap::new();
        for j in 0..self.val.len() {
            if self.is_slack[j] {
                continue;
            }
            let x = self.val[j];
            if !x.is_finite() {
                continue;
            }
            let rounded = x.round();
            if (x - rounded).abs() < 1e-7 && rounded.abs() <= (gdp_wired_ir::SAFE_MAX as f64) {
                out.insert(self.names[j].clone(), BigRat::from_int(rounded as i64));
            } else {
                // Convert finite f64 to an exact dyadic/decimal approximation if small denominator, else skip.
                let scaled = (x * 1_000_000.0).round();
                if scaled.abs() <= (gdp_wired_ir::SAFE_MAX as f64) {
                    out.insert(
                        self.names[j].clone(),
                        BigRat::new(BigInt::from(scaled as i64), BigInt::from(1_000_000i64)),
                    );
                }
            }
        }
        out
    }
}

// -------------------------------------------------------------------------------------------------
// Exact `BigRat` / `QDelta` incremental Dual Simplex (`ExactSimplex`)
// -------------------------------------------------------------------------------------------------

struct ExactRow {
    basic: usize,
    coef: BTreeMap<usize, BigRat>,
}

#[derive(Clone, Copy)]
struct ExactAssertion {
    j: usize,
    upper: bool,
}

#[derive(Clone)]
enum UndoEntry {
    Remove(usize),
    Restore { id: usize, lin: Lin, strict: bool },
}

/// Exact incremental Dutertre–de Moura dual Simplex over `BigRat` + infinitesimal `QDelta`.
///
/// Supports strict inequalities (`strict = true` when `!integral`), push/pop scopes, exact
/// rational model extraction, and exact positive rational Farkas core certificates.
pub struct ExactSimplex {
    pub integral: bool,
    pub pivots: usize,
    pub bland_threshold: usize,
    pub fallback_pivots: usize,

    index: HashMap<String, usize>,
    names: Vec<String>,
    is_slack: Vec<bool>,
    lo: Vec<Option<(QDelta, usize, BigRat)>>,
    hi: Vec<Option<(QDelta, usize, BigRat)>>,
    val: Vec<QDelta>,
    row_of: Vec<Option<usize>>,
    rows: Vec<ExactRow>,
    col_of: Vec<BTreeSet<usize>>,

    ins: HashMap<usize, Option<ExactAssertion>>,
    in_lo: Vec<Vec<(QDelta, usize, BigRat)>>,
    in_hi: Vec<Vec<(QDelta, usize, BigRat)>>,
    false_in: BTreeSet<usize>,
    crossing: BTreeSet<usize>,
    moved: BTreeSet<usize>,

    active: IndexMap<usize, (Lin, bool)>,
    scopes: Vec<Vec<UndoEntry>>,
    last_core: Option<FarkasCore>,
}

impl ExactSimplex {
    pub fn new(integral: bool) -> Self {
        Self {
            integral,
            pivots: 0,
            bland_threshold: DEFAULT_BLAND_THRESHOLD,
            fallback_pivots: 0,
            index: HashMap::new(),
            names: Vec::new(),
            is_slack: Vec::new(),
            lo: Vec::new(),
            hi: Vec::new(),
            val: Vec::new(),
            row_of: Vec::new(),
            rows: Vec::new(),
            col_of: Vec::new(),
            ins: HashMap::new(),
            in_lo: Vec::new(),
            in_hi: Vec::new(),
            false_in: BTreeSet::new(),
            crossing: BTreeSet::new(),
            moved: BTreeSet::new(),
            active: IndexMap::new(),
            scopes: Vec::new(),
            last_core: None,
        }
    }

    fn var_of(&mut self, name: &str, slack: bool) -> usize {
        if let Some(&j) = self.index.get(name) {
            return j;
        }
        let j = self.val.len();
        self.index.insert(name.to_string(), j);
        self.names.push(name.to_string());
        self.is_slack.push(slack);
        self.lo.push(None);
        self.hi.push(None);
        self.val.push(QDelta::zero());
        self.row_of.push(None);
        self.col_of.push(BTreeSet::new());
        self.in_lo.push(Vec::new());
        self.in_hi.push(Vec::new());
        j
    }

    fn slack_of(&mut self, name: &str, terms: &[(String, i64)]) -> usize {
        if let Some(&had) = self.index.get(name) {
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
        for (vname, c) in terms {
            let j = self.var_of(vname, false);
            let cr = BigRat::from_int(*c);
            if let Some(r) = self.row_of[j] {
                let pairs: Vec<(usize, BigRat)> = self.rows[r]
                    .coef
                    .iter()
                    .map(|(&k, a)| (k, a.clone()))
                    .collect();
                for (k, a) in pairs {
                    add_to(&mut coef, k, &cr.mul(&a));
                }
            } else {
                add_to(&mut coef, j, &cr);
            }
        }
        let s = self.var_of(name, true);
        let r = self.rows.len();
        let mut value = QDelta::zero();
        for (&j, c) in &coef {
            self.col_of[j].insert(r);
            value = value.add(&self.val[j].scale(c));
        }
        self.rows.push(ExactRow { basic: s, coef });
        self.row_of[s] = Some(r);
        self.val[s] = value;
        s
    }

    fn place(&mut self, lin: &Lin) -> Option<(usize, i64)> {
        match form_of(lin) {
            RowForm::Const => None,
            RowForm::Single { var, c } => Some((self.var_of(&var, false), c)),
            RowForm::Slack { name, g, terms } => Some((self.slack_of(&name, &terms), g)),
        }
    }

    fn bound_value(&self, c: i64, k: i64, strict: bool) -> (bool, QDelta, BigRat) {
        let upper = c > 0;
        let abs_c = BigInt::from(c.abs());
        let abs_scale = BigRat::from_int(abs_c.clone());
        let kb = BigInt::from(k);
        if self.integral {
            // c*x + k <= 0:
            //   if c > 0: x <= floor(-k / c)
            //   if c < 0: x >= ceil(k / |c|)
            let b = if upper {
                BigRat::from_int((-&kb).floor_div(&abs_c))
            } else {
                BigRat::from_int(kb.ceil_div(&abs_c))
            };
            (upper, QDelta::from_rat(b), abs_scale)
        } else {
            // c*x + k (<= | <) 0:
            //   if c > 0: x <= -k/c (or -k/c - δ)
            //   if c < 0: x >= k/|c| (or k/|c| + δ)
            let b = if upper {
                BigRat::new(-&kb, abs_c)
            } else {
                BigRat::new(kb, abs_c)
            };
            let eps = if !strict {
                BigRat::zero()
            } else if upper {
                BigRat::from_int(-1i64)
            } else {
                BigRat::one()
            };
            (upper, QDelta::new(b, eps), abs_scale)
        }
    }

    /// Pushes a new incremental backtracking scope.
    pub fn push(&mut self) {
        self.scopes.push(Vec::new());
    }

    /// Pops the most recent scope, retracting/restoring all bounds asserted since `push()`.
    pub fn pop(&mut self) -> bool {
        let Some(frame) = self.scopes.pop() else {
            return false;
        };
        for op in frame.into_iter().rev() {
            match op {
                UndoEntry::Remove(id) => self.retract_inner(id),
                UndoEntry::Restore { id, lin, strict } => {
                    self.retract_inner(id);
                    self.assert_inner(id, &lin, strict);
                }
            }
        }
        self.last_core = None;
        true
    }

    pub fn level(&self) -> usize {
        self.scopes.len()
    }

    /// Replaces all active bounds with `rows` (indices `0..rows.len()`), keeping tableau warm.
    pub fn load(&mut self, rows: &[Constraint]) -> SimplexVerdict {
        self.scopes.clear();
        let old_ids: Vec<usize> = self.active.keys().copied().collect();
        for id in old_ids {
            self.retract_inner(id);
        }
        self.last_core = None;
        for (i, r) in rows.iter().enumerate() {
            self.assert_inner(i, &r.lin, r.strict);
        }
        self.settle()
    }

    /// Asserts a bound under `id`, recording undo state if inside a `push()` scope.
    pub fn assert_bound(&mut self, id: usize, lin: &Lin, strict: bool) {
        if let Some(frame) = self.scopes.last_mut() {
            if let Some((old_lin, old_strict)) = self.active.get(&id).cloned() {
                frame.push(UndoEntry::Restore {
                    id,
                    lin: old_lin,
                    strict: old_strict,
                });
            } else {
                frame.push(UndoEntry::Remove(id));
            }
        }
        self.assert_inner(id, lin, strict);
        self.last_core = None;
    }

    /// Retracts a bound by `id`.
    pub fn retract(&mut self, id: usize) {
        if let Some(frame) = self.scopes.last_mut() {
            if let Some((old_lin, old_strict)) = self.active.get(&id).cloned() {
                frame.push(UndoEntry::Restore {
                    id,
                    lin: old_lin,
                    strict: old_strict,
                });
            }
        }
        self.retract_inner(id);
        self.last_core = None;
    }

    fn assert_inner(&mut self, id: usize, lin: &Lin, strict: bool) {
        if self.ins.contains_key(&id) {
            self.retract_inner(id);
        }
        self.active.insert(id, (lin.clone(), strict));
        let k = lin.constant();
        let Some((j, c)) = self.place(lin) else {
            self.ins.insert(id, None);
            if k > 0 || (!self.integral && strict && k >= 0) {
                self.false_in.insert(id);
            }
            return;
        };
        let (upper, b, abs_scale) = self.bound_value(c, k, !self.integral && strict);
        self.ins.insert(id, Some(ExactAssertion { j, upper }));
        if upper {
            self.in_hi[j].push((b.clone(), id, abs_scale.clone()));
            if self.hi[j].as_ref().is_none_or(|(cur, _, _)| &b < cur) {
                self.hi[j] = Some((b, id, abs_scale));
                self.moved.insert(j);
            }
        } else {
            self.in_lo[j].push((b.clone(), id, abs_scale.clone()));
            if self.lo[j].as_ref().is_none_or(|(cur, _, _)| &b > cur) {
                self.lo[j] = Some((b, id, abs_scale));
                self.moved.insert(j);
            }
        }
    }

    fn retract_inner(&mut self, id: usize) {
        self.active.shift_remove(&id);
        let Some(entry) = self.ins.remove(&id) else {
            return;
        };
        let Some(ExactAssertion { j, upper, .. }) = entry else {
            self.false_in.remove(&id);
            return;
        };
        if upper {
            if let Some(pos) = self.in_hi[j].iter().position(|&(_, i, _)| i == id) {
                self.in_hi[j].remove(pos);
            }
            if self.hi[j].as_ref().is_some_and(|(_, i, _)| *i == id) {
                let mut best: Option<(QDelta, usize, BigRat)> = None;
                for item in &self.in_hi[j] {
                    if best.as_ref().is_none_or(|b| item.0 < b.0) {
                        best = Some(item.clone());
                    }
                }
                self.hi[j] = best;
                self.moved.insert(j);
            }
        } else {
            if let Some(pos) = self.in_lo[j].iter().position(|&(_, i, _)| i == id) {
                self.in_lo[j].remove(pos);
            }
            if self.lo[j].as_ref().is_some_and(|(_, i, _)| *i == id) {
                let mut best: Option<(QDelta, usize, BigRat)> = None;
                for item in &self.in_lo[j] {
                    if best.as_ref().is_none_or(|b| item.0 > b.0) {
                        best = Some(item.clone());
                    }
                }
                self.lo[j] = best;
                self.moved.insert(j);
            }
        }
    }

    /// Settles pending bound changes into nonbasic variables and checks direct bound crossings.
    pub fn settle(&mut self) -> SimplexVerdict {
        self.last_core = None;
        if let Some(&id) = self.false_in.iter().next() {
            self.last_core = Some(FarkasCore {
                rows: vec![id],
                multipliers: vec![(id, BigRat::one())],
            });
            return SimplexVerdict::Conflict { rows: vec![id] };
        }
        for &j in &self.moved {
            let crosses = match (&self.lo[j], &self.hi[j]) {
                (Some((l, _, _)), Some((u, _, _))) => l > u,
                _ => false,
            };
            if crosses {
                self.crossing.insert(j);
            } else {
                self.crossing.remove(&j);
            }
        }
        if let Some(&j) = self.crossing.iter().next() {
            let (_, lo_id, lo_scale) = self.lo[j].as_ref().unwrap().clone();
            let (_, hi_id, hi_scale) = self.hi[j].as_ref().unwrap().clone();
            let mut mults: BTreeMap<usize, BigRat> = BTreeMap::new();
            let q1 = BigRat::one();
            mults
                .entry(lo_id)
                .and_modify(|v| *v = v.add(&q1.div(&lo_scale)))
                .or_insert_with(|| q1.div(&lo_scale));
            mults
                .entry(hi_id)
                .and_modify(|v| *v = v.add(&q1.div(&hi_scale)))
                .or_insert_with(|| q1.div(&hi_scale));
            let rows: Vec<usize> = mults.keys().copied().collect();
            let multipliers: Vec<(usize, BigRat)> = mults.into_iter().collect();
            self.last_core = Some(FarkasCore {
                rows: rows.clone(),
                multipliers,
            });
            return SimplexVerdict::Conflict { rows };
        }
        let moved: Vec<usize> = std::mem::take(&mut self.moved).into_iter().collect();
        for j in moved {
            if self.row_of[j].is_some() {
                continue;
            }
            let target = if let Some((l, _, _)) = &self.lo[j] {
                if &self.val[j] < l {
                    Some(l.clone())
                } else {
                    None
                }
            } else {
                None
            }
            .or_else(|| {
                self.hi[j].as_ref().and_then(|(u, _, _)| {
                    if &self.val[j] > u {
                        Some(u.clone())
                    } else {
                        None
                    }
                })
            });
            if let Some(to) = target {
                let d = to.sub(&self.val[j]);
                self.shift(j, &d);
            }
        }
        SimplexVerdict::Sat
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

    /// Runs exact Bland's-rule dual Simplex (settles first). Guaranteed finite termination.
    pub fn check_sat(&mut self) -> SimplexVerdict {
        self.check(usize::MAX)
    }

    /// Runs exact dual Simplex up to `max_pivots`, switching from Bland's rule to deterministic-seeded
    /// Random-Facet / Random-Edge sub-exponential pivoting past `bland_threshold`, with guaranteed
    /// permuted-Bland finite termination if the randomized phase exceeds its epoch budget.
    pub fn check(&mut self, max_pivots: usize) -> SimplexVerdict {
        let s = self.settle();
        if !matches!(s, SimplexVerdict::Sat) {
            return s;
        }
        let bland_cap = max_pivots.min(self.bland_threshold);
        for _ in 0..bland_cap {
            let mut b: Option<(usize, bool)> = None;
            for row in &self.rows {
                let j = row.basic;
                let below = self.lo[j].as_ref().is_some_and(|(l, _, _)| &self.val[j] < l);
                let above = !below
                    && self.hi[j].as_ref().is_some_and(|(u, _, _)| &self.val[j] > u);
                if (below || above) && b.is_none_or(|(prev, _)| j < prev) {
                    b = Some((j, below));
                }
            }
            let Some((b, below)) = b else {
                self.last_core = None;
                return SimplexVerdict::Sat;
            };
            let r = self.row_of[b].unwrap();
            let mut e: Option<usize> = None;
            for (&j, a) in &self.rows[r].coef {
                let up = below == a.is_positive();
                let can_move = if up {
                    self.hi[j].as_ref().is_none_or(|(u, _, _)| &self.val[j] < u)
                } else {
                    self.lo[j].as_ref().is_none_or(|(l, _, _)| &self.val[j] > l)
                };
                if can_move {
                    e = Some(j);
                    break;
                }
            }
            let Some(e) = e else {
                let core = self.build_farkas_core(b, r, below);
                let rows = core.rows.clone();
                self.last_core = Some(core);
                return SimplexVerdict::Conflict { rows };
            };
            let target = if below {
                self.lo[b].as_ref().unwrap().0.clone()
            } else {
                self.hi[b].as_ref().unwrap().0.clone()
            };
            self.pivot(b, e, target);
            self.pivots += 1;
        }
        if bland_cap < max_pivots {
            return self.check_subexp(max_pivots - bland_cap);
        }
        SimplexVerdict::Unknown
    }

    fn seed_from_tableau(&self) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        h = mix64(h, self.rows.len() as u64);
        h = mix64(h, self.val.len() as u64);
        h = mix64(h, self.integral as u64);
        for row in &self.rows {
            let b = row.basic;
            h = mix64(h, b as u64);
            h = mix64(h, row.coef.len() as u64);
            let below = self.lo[b].as_ref().is_some_and(|(l, _, _)| &self.val[b] < l);
            let above = self.hi[b].as_ref().is_some_and(|(u, _, _)| &self.val[b] > u);
            let flags = (self.lo[b].is_some() as u64)
                | ((self.hi[b].is_some() as u64) << 1)
                | ((below as u64) << 2)
                | ((above as u64) << 3);
            h = mix64(h, flags);
            for (&j, a) in row.coef.iter().take(4) {
                h = mix64(h, ((j as u64) << 1) | (a.is_positive() as u64));
            }
        }
        if h == 0 { 0x6d2b_79f5_9e37_79b9 } else { h }
    }

    fn check_subexp(&mut self, remaining: usize) -> SimplexVerdict {
        let n_vars = self.val.len();
        let mut rng = self.seed_from_tableau();
        let mut order: Vec<usize> = (0..n_vars).collect();
        let mut rank: Vec<usize> = (0..n_vars).collect();
        shuffle_prefix(&mut order, &mut rank, n_vars, &mut rng);

        let burst_len = (self.rows.len() * 4).clamp(128, 512);
        let degen_limit = (self.rows.len() / 2).max(12);
        let subexp_cap = (self.rows.len().saturating_mul(64)).max(2048);
        let mut bland_epoch_len = (self.rows.len() * 2).max(64);
        let mut in_random_edge = true;
        let mut phase_left = burst_len;
        let mut degen_streak = 0usize;
        let mut best_pool: Vec<usize> = Vec::new();

        for step in 0..remaining {
            if step >= subexp_cap {
                // Permanently lock fixed random permutation (Permuted Bland) for guaranteed termination.
                in_random_edge = false;
                phase_left = usize::MAX;
            } else if phase_left == 0 {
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
            phase_left = phase_left.saturating_sub(1);

            let mut b: Option<(usize, usize, bool)> = None;
            for row in &self.rows {
                let j = row.basic;
                let below = self.lo[j].as_ref().is_some_and(|(l, _, _)| &self.val[j] < l);
                let above = !below
                    && self.hi[j].as_ref().is_some_and(|(u, _, _)| &self.val[j] > u);
                if below || above {
                    let rj = rank[j];
                    if b.is_none_or(|(_, br, _)| rj < br) {
                        b = Some((j, rj, below));
                    }
                }
            }
            let Some((b, _, below)) = b else {
                self.last_core = None;
                return SimplexVerdict::Sat;
            };
            let r = self.row_of[b].unwrap();
            let target = if below {
                self.lo[b].as_ref().unwrap().0.clone()
            } else {
                self.hi[b].as_ref().unwrap().0.clone()
            };
            let delta_b = target.sub(&self.val[b]);

            let e = if !in_random_edge {
                let mut min_rank_e: Option<(usize, usize)> = None;
                for (&j, a) in &self.rows[r].coef {
                    let up = below == a.is_positive();
                    let can_move = if up {
                        self.hi[j].as_ref().is_none_or(|(u, _, _)| &self.val[j] < u)
                    } else {
                        self.lo[j].as_ref().is_none_or(|(l, _, _)| &self.val[j] > l)
                    };
                    if can_move {
                        let rj = rank[j];
                        if min_rank_e.is_none_or(|(_, mr)| rj < mr) {
                            min_rank_e = Some((j, rj));
                        }
                    }
                }
                match min_rank_e {
                    Some((j, _)) => j,
                    None => {
                        let core = self.build_farkas_core(b, r, below);
                        let rows = core.rows.clone();
                        self.last_core = Some(core);
                        return SimplexVerdict::Conflict { rows };
                    }
                }
            } else {
                let mut min_deg = usize::MAX;
                best_pool.clear();
                for (&j, a) in &self.rows[r].coef {
                    let up = below == a.is_positive();
                    let can_move = if up {
                        self.hi[j].as_ref().is_none_or(|(u, _, _)| &self.val[j] < u)
                    } else {
                        self.lo[j].as_ref().is_none_or(|(l, _, _)| &self.val[j] > l)
                    };
                    if !can_move {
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
                    let core = self.build_farkas_core(b, r, below);
                    let rows = core.rows.clone();
                    self.last_core = Some(core);
                    return SimplexVerdict::Conflict { rows };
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
            self.fallback_pivots += 1;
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
        SimplexVerdict::Unknown
    }

    fn build_farkas_core(&self, b: usize, r: usize, below: bool) -> FarkasCore {
        let mut mults: BTreeMap<usize, BigRat> = BTreeMap::new();
        let add_mult = |mults: &mut BTreeMap<usize, BigRat>, id: usize, lam: BigRat| {
            mults
                .entry(id)
                .and_modify(|v| *v = v.add(&lam))
                .or_insert(lam);
        };
        let q1 = BigRat::one();
        let (_, b_id, b_scale) = if below {
            self.lo[b].as_ref().unwrap()
        } else {
            self.hi[b].as_ref().unwrap()
        };
        add_mult(&mut mults, *b_id, q1.div(b_scale));

        for (&j, a) in &self.rows[r].coef {
            let (_, id, scale) = if below == a.is_positive() {
                self.hi[j].as_ref().unwrap()
            } else {
                self.lo[j].as_ref().unwrap()
            };
            add_mult(&mut mults, *id, a.abs().div(scale));
        }

        let rows: Vec<usize> = mults.keys().copied().collect();
        let multipliers: Vec<(usize, BigRat)> = mults.into_iter().collect();
        FarkasCore { rows, multipliers }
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
            let c = match self.rows[q].coef.remove(&e) {
                Some(v) => v,
                None => continue,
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

    /// Converts the current feasible `QDelta` assignment into a concrete exact `BigRat` model
    /// satisfying every strict and non-strict active constraint simultaneously.
    pub fn model(&self) -> IndexMap<String, BigRat> {
        let mut delta = BigRat::one();
        let q2 = BigRat::from_int(2i64);
        for j in 0..self.val.len() {
            let v = &self.val[j];
            if let Some((u, _, _)) = &self.hi[j] {
                if v.val < u.val && v.eps.is_positive() {
                    let cand = u.val.sub(&v.val).div(&q2.mul(&v.eps));
                    if cand < delta {
                        delta = cand;
                    }
                }
            }
            if let Some((l, _, _)) = &self.lo[j] {
                if v.val > l.val && v.eps.is_negative() {
                    let cand = v.val.sub(&l.val).div(&q2.mul(&v.eps.neg()));
                    if cand < delta {
                        delta = cand;
                    }
                }
            }
        }

        let mut out = IndexMap::new();
        for j in 0..self.val.len() {
            if self.is_slack[j] {
                continue;
            }
            let v = &self.val[j];
            let concrete = v.val.add(&v.eps.mul(&delta));
            out.insert(self.names[j].clone(), concrete);
        }
        out
    }

    pub fn last_farkas_core(&self) -> Option<&FarkasCore> {
        self.last_core.as_ref()
    }

    pub fn size(&self) -> usize {
        self.rows.len()
    }

    pub fn vars(&self) -> usize {
        self.val.len()
    }
}

// -------------------------------------------------------------------------------------------------
// Unified hybrid incremental `Simplex` (fast `f64` pre-screen + exact `BigRat` confirmation)
// -------------------------------------------------------------------------------------------------

/// Hybrid incremental dual Simplex for CDCL(T) and rational goal proving:
/// - Fast `f64` incremental tableau (`load` / `settle` / `check`) for hot search loops
/// - Exact `BigRat` (`QDelta`) confirmation (`check_sat`, `model`, `extract_farkas_core`)
/// - Scoped `push()` / `pop()` backtracking trail.
pub struct Simplex {
    pub integral: bool,
    float_sx: FloatSimplex,
    exact_sx: Option<ExactSimplex>,
    exact_dirty: bool,
    active: IndexMap<usize, (Lin, bool)>,
    scopes: Vec<Vec<UndoEntry>>,
    last_model: Option<IndexMap<String, BigRat>>,
    last_core: Option<FarkasCore>,
}

impl Simplex {
    pub fn new(integral: bool) -> Self {
        Self {
            integral,
            float_sx: FloatSimplex::new(integral),
            exact_sx: None,
            exact_dirty: false,
            active: IndexMap::new(),
            scopes: Vec::new(),
            last_model: None,
            last_core: None,
        }
    }

    pub fn new_bounds_only(integral: bool) -> Self {
        Self {
            integral,
            float_sx: FloatSimplex::new_bounds_only(integral),
            exact_sx: None,
            exact_dirty: false,
            active: IndexMap::new(),
            scopes: Vec::new(),
            last_model: None,
            last_core: None,
        }
    }

    pub fn set_greedy(&mut self, greedy: usize) {
        self.float_sx.greedy = greedy;
    }

    pub fn set_bland_threshold(&mut self, threshold: usize) {
        self.float_sx.bland_threshold = threshold;
        if let Some(exact) = &mut self.exact_sx {
            exact.bland_threshold = threshold;
        }
    }

    pub fn fallback_pivots(&self) -> usize {
        self.float_sx.fallback_pivots + self.exact_sx.as_ref().map_or(0, |e| e.fallback_pivots)
    }

    /// Pushes a backtracking scope checkpoint.
    pub fn push(&mut self) {
        self.scopes.push(Vec::new());
    }

    /// Pops to the most recent `push()` checkpoint, restoring all bounds and clearing stale results.
    pub fn pop(&mut self) -> bool {
        let Some(frame) = self.scopes.pop() else {
            return false;
        };
        for op in frame.into_iter().rev() {
            match op {
                UndoEntry::Remove(id) => self.retract_inner(id),
                UndoEntry::Restore { id, lin, strict } => {
                    self.retract_inner(id);
                    self.assert_inner(id, &lin, strict);
                }
            }
        }
        self.last_model = None;
        self.last_core = None;
        true
    }

    pub fn level(&self) -> usize {
        self.scopes.len()
    }

    /// Replaces all bounds with `rows` (IDs `0..rows.len()`), keeping the float tableau warm.
    pub fn load(&mut self, rows: &[Constraint]) -> SimplexVerdict {
        self.scopes.clear();
        self.active.clear();
        for (i, r) in rows.iter().enumerate() {
            self.active.insert(i, (r.lin.clone(), r.strict));
        }
        self.exact_dirty = true;
        self.last_model = None;
        self.last_core = None;
        self.float_sx.load(rows)
    }

    /// Asserts constraint `lin <= 0` (or `lin < 0` when `!integral && strict`) under `id`.
    pub fn assert_bound(&mut self, id: usize, lin: &Lin, strict: bool) {
        if let Some(frame) = self.scopes.last_mut() {
            if let Some((old_lin, old_strict)) = self.active.get(&id).cloned() {
                frame.push(UndoEntry::Restore {
                    id,
                    lin: old_lin,
                    strict: old_strict,
                });
            } else {
                frame.push(UndoEntry::Remove(id));
            }
        }
        self.assert_inner(id, lin, strict);
        self.last_model = None;
        self.last_core = None;
    }

    /// Retracts a previously asserted constraint `id`.
    pub fn retract(&mut self, id: usize) {
        if let Some(frame) = self.scopes.last_mut() {
            if let Some((old_lin, old_strict)) = self.active.get(&id).cloned() {
                frame.push(UndoEntry::Restore {
                    id,
                    lin: old_lin,
                    strict: old_strict,
                });
            }
        }
        self.retract_inner(id);
        self.last_model = None;
        self.last_core = None;
    }

    fn assert_inner(&mut self, id: usize, lin: &Lin, strict: bool) {
        self.active.insert(id, (lin.clone(), strict));
        self.float_sx.assert_bound(id, lin, strict);
        if let Some(exact) = &mut self.exact_sx {
            if !self.exact_dirty {
                exact.assert_bound(id, lin, strict);
            }
        }
    }

    fn retract_inner(&mut self, id: usize) {
        self.active.shift_remove(&id);
        self.float_sx.retract(id);
        if let Some(exact) = &mut self.exact_sx {
            if !self.exact_dirty {
                exact.retract(id);
            }
        }
    }

    /// Fast `f64` settle (matches `kernel/simplex.ts`).
    pub fn settle(&mut self) -> SimplexVerdict {
        self.float_sx.settle()
    }

    /// Fast `f64` check up to `max_pivots` (matches `kernel/simplex.ts`, for `qprove` and `cdcl`).
    pub fn check(&mut self, max_pivots: usize) -> SimplexVerdict {
        self.float_sx.check(max_pivots)
    }

    /// Hybrid check: runs fast `f64` pre-screen first, then confirms `Conflict` or `Sat` over exact `BigRat` (`QDelta`).
    /// Never produces a false `Sat` or false `Conflict`.
    pub fn check_sat(&mut self) -> SimplexVerdict {
        self.last_model = None;
        self.last_core = None;

        // Step 1: Fast f64 pre-screen.
        let mut fp = self.float_sx.settle();
        if matches!(fp, SimplexVerdict::Sat) {
            fp = self.float_sx.check(5_000);
        }

        // Step 2a: If float found a small conflict, confirm ONLY that conflict subset in exact BigRat.
        if let SimplexVerdict::Conflict { rows } = fp {
            let mut tiny = ExactSimplex::new(self.integral);
            let mut all_present = !rows.is_empty();
            for &id in &rows {
                if let Some((lin, strict)) = self.active.get(&id) {
                    tiny.assert_bound(id, lin, *strict);
                } else {
                    all_present = false;
                }
            }
            if all_present {
                if let SimplexVerdict::Conflict { rows: exact_rows } = tiny.check_sat() {
                    self.last_core = tiny.last_farkas_core().cloned();
                    return SimplexVerdict::Conflict { rows: exact_rows };
                }
            }
        } else if matches!(fp, SimplexVerdict::Sat) {
            // Step 2b: Fast O(m) exact verification of float's snapped candidate model.
            let cand = self.float_sx.candidate_exact_point();
            if self.verify_point_exact(&cand) {
                self.last_model = Some(cand);
                return SimplexVerdict::Sat;
            }
        }

        // Step 3: Full exact rational confirmation (keeps ExactSimplex warm incrementally).
        self.ensure_exact_synced();
        let exact = self.exact_sx.as_mut().unwrap();
        match exact.check_sat() {
            SimplexVerdict::Sat => {
                self.last_model = Some(exact.model());
                self.last_core = None;
                SimplexVerdict::Sat
            }
            SimplexVerdict::Conflict { rows } => {
                self.last_core = exact.last_farkas_core().cloned();
                self.last_model = None;
                SimplexVerdict::Conflict { rows }
            }
            SimplexVerdict::Unknown => SimplexVerdict::Unknown,
        }
    }

    fn verify_point_exact(&self, point: &IndexMap<String, BigRat>) -> bool {
        for (lin, strict) in self.active.values() {
            let mut sum = BigRat::zero();
            let mut g_var: i64 = 0;
            for (k, c) in lin.iter_js_order() {
                if c == 0 {
                    continue;
                }
                if k == "1" {
                    sum = sum.add(&BigRat::from_int(c));
                } else {
                    g_var = gcd_i64(g_var, c);
                    let Some(val) = point.get(k) else {
                        return false;
                    };
                    sum = sum.add(&BigRat::from_int(c).mul(val));
                }
            }
            if self.integral {
                // In integral mode, ExactSimplex tightens each row by GCD cut on its variable part.
                if g_var > 1 {
                    let c0 = BigInt::from(lin.constant());
                    let g = BigInt::from(g_var);
                    let cut_c0 = c0.ceil_div(&g);
                    // sum_vars / g + cut_c0 <= 0  <=>  sum_vars + g * cut_c0 <= 0
                    let sum_vars = sum.sub(&BigRat::from_int(lin.constant()));
                    let cut_sum = sum_vars.add(&BigRat::from_int(&g * &cut_c0));
                    if cut_sum.is_positive() {
                        return false;
                    }
                } else if sum.is_positive() {
                    return false;
                }
            } else if *strict {
                if !sum.is_negative() {
                    return false;
                }
            } else if sum.is_positive() {
                return false;
            }
        }
        true
    }

    fn ensure_exact_synced(&mut self) {
        if self.exact_sx.is_none() || self.exact_dirty {
            let mut exact = ExactSimplex::new(self.integral);
            exact.bland_threshold = self.float_sx.bland_threshold;
            for (&id, (lin, strict)) in &self.active {
                exact.assert_bound(id, lin, *strict);
            }
            self.exact_sx = Some(exact);
            self.exact_dirty = false;
        }
    }

    /// Returns the exact rational model from the most recent `check_sat() == Sat`.
    pub fn model(&self) -> Option<&IndexMap<String, BigRat>> {
        self.last_model.as_ref()
    }

    /// Extracts an exact Farkas infeasibility core (row IDs + positive `BigRat` multipliers).
    /// Runs `check_sat()` first if no conflict core is currently cached.
    pub fn extract_farkas_core(&mut self) -> Option<FarkasCore> {
        if let Some(core) = &self.last_core {
            return Some(core.clone());
        }
        if matches!(self.check_sat(), SimplexVerdict::Conflict { .. }) {
            return self.last_core.clone();
        }
        None
    }

    // Delegated read-only accessors matching `kernel/simplex.ts`
    pub fn index_of(&self, name: &str) -> Option<usize> {
        self.float_sx.index_of(name)
    }
    pub fn low(&self, j: usize) -> f64 {
        self.float_sx.low(j)
    }
    pub fn high(&self, j: usize) -> f64 {
        self.float_sx.high(j)
    }
    pub fn low_why(&self, j: usize) -> Option<usize> {
        self.float_sx.low_why(j)
    }
    pub fn high_why(&self, j: usize) -> Option<usize> {
        self.float_sx.high_why(j)
    }
    pub fn value(&self, j: usize) -> f64 {
        self.float_sx.value(j)
    }
    pub fn version(&self, j: usize) -> usize {
        self.float_sx.version(j)
    }
    pub fn holds(&self, lin: &Lin) -> Option<bool> {
        self.float_sx.holds(lin)
    }
    pub fn size(&self) -> usize {
        self.float_sx.size()
    }
    pub fn nnz(&self) -> usize {
        self.float_sx.nnz()
    }
    pub fn vars(&self) -> usize {
        self.float_sx.vars()
    }
    pub fn pivots(&self) -> usize {
        self.float_sx.pivots + self.exact_sx.as_ref().map_or(0, |e| e.pivots)
    }
    pub fn changes(&self) -> usize {
        self.float_sx.changes
    }
}

// -------------------------------------------------------------------------------------------------
// Minimal infeasible-row subset extraction (`extract_infeasible_rows`)
// -------------------------------------------------------------------------------------------------

fn used_inputs(steps: &[Step], map: &[usize]) -> Vec<usize> {
    let mut set = BTreeSet::new();
    for s in steps {
        if let Step::Input { index } = *s {
            set.insert(map[index]);
        }
    }
    set.into_iter().collect()
}

/// Extracts an inclusion-minimal subset of conflicting row indices from `constraints`
/// so `solve()` produces compact refutation derivations.
///
/// Uses Simplex pre-screening to isolate an initial conflict support, validates with exact `solve()`,
/// and shrinks to a minimal unsatisfiable subset (MUS) via deletion within `budget`.
pub fn extract_infeasible_rows(
    constraints: &[Constraint],
    integral: bool,
    budget: &mut WorkBudget,
) -> Option<Vec<usize>> {
    if constraints.is_empty() || budget.exhausted() {
        return None;
    }

    // 1. Immediate 1-row contradiction fast path.
    for (i, c) in constraints.iter().enumerate() {
        if !c.lin.is_exact() {
            continue;
        }
        let no_vars = c.lin.terms.iter().all(|(k, &v)| k == "1" || v == 0);
        let c0 = c.lin.constant();
        if no_vars && (c0 > 0 || (!integral && c.strict && c0 >= 0)) {
            return Some(vec![i]);
        }
    }

    // 2. Try Simplex to quickly locate a small conflicting core.
    let mut core: Option<Vec<usize>> = None;
    if constraints.iter().all(|c| c.lin.is_exact()) {
        let mut sx = Simplex::new(integral);
        sx.load(constraints);
        if let SimplexVerdict::Conflict { mut rows } = sx.check_sat() {
            rows.sort_unstable();
            rows.dedup();
            let sub: Vec<Constraint> = rows.iter().map(|&i| constraints[i].clone()).collect();
            if let SolverVerdict::Refuted { steps } = solve(&sub, integral, budget) {
                core = Some(used_inputs(&steps, &rows));
            }
        }
    }

    // 3. Fall back to full exact `solve()` (handles LP-feasible / integer-infeasible cut systems).
    if core.is_none() {
        let all_idx: Vec<usize> = (0..constraints.len()).collect();
        if let SolverVerdict::Refuted { steps } = solve(constraints, integral, budget) {
            core = Some(used_inputs(&steps, &all_idx));
        }
    }

    let mut core = core?;

    // 4. Deletion-based MUS minimization so every returned row is strictly necessary.
    let mut pos = 0;
    while pos < core.len() && core.len() > 1 && !budget.exhausted() {
        let mut trial_idx = Vec::with_capacity(core.len() - 1);
        for (k, &orig) in core.iter().enumerate() {
            if k != pos {
                trial_idx.push(orig);
            }
        }
        let trial_cs: Vec<Constraint> = trial_idx.iter().map(|&i| constraints[i].clone()).collect();
        if let SolverVerdict::Refuted { steps } = solve(&trial_cs, integral, budget) {
            core = used_inputs(&steps, &trial_idx);
            // Keep `pos` clamped since `core` shrank.
            if pos >= core.len() {
                break;
            }
        } else {
            pos += 1;
        }
    }

    // Ensure safe-int compatibility on all returned rows.
    if core
        .iter()
        .all(|&i| constraints[i].lin.terms.values().all(|&v| is_safe_int(v)))
    {
        Some(core)
    } else {
        None
    }
}
