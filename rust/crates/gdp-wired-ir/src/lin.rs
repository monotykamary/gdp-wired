//! Linear forms, constraints, derivation steps, and exact UTF-16 canonicalization matching
//! `core/solver.ts`, `kernel/kernel.ts`, and `docs/interchange.md`.

use crate::bigint::BigInt;
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use std::cmp::Ordering;

/// JavaScript `Number.MAX_SAFE_INTEGER` (2^53 - 1).
pub const SAFE_MAX: i64 = 9_007_199_254_740_991;
pub const SAFE_MIN: i64 = -SAFE_MAX;

#[inline]
pub fn is_safe_int(n: i64) -> bool {
    (SAFE_MIN..=SAFE_MAX).contains(&n)
}

#[inline]
pub fn safe_add(a: i64, b: i64) -> Option<i64> {
    if !is_safe_int(a) || !is_safe_int(b) {
        return None;
    }
    let s = a.checked_add(b)?;
    is_safe_int(s).then_some(s)
}

#[inline]
pub fn safe_sub(a: i64, b: i64) -> Option<i64> {
    if !is_safe_int(a) || !is_safe_int(b) {
        return None;
    }
    let s = a.checked_sub(b)?;
    is_safe_int(s).then_some(s)
}

#[inline]
pub fn safe_mul(a: i64, b: i64) -> Option<i64> {
    if !is_safe_int(a) || !is_safe_int(b) {
        return None;
    }
    let p = (a as i128).checked_mul(b as i128)?;
    if p < SAFE_MIN as i128 || p > SAFE_MAX as i128 {
        return None;
    }
    Some(p as i64)
}

/// Compare two strings by UTF-16 code units (matching JS `Array.prototype.sort()` / `a < b`).
pub fn cmp_utf16(a: &str, b: &str) -> Ordering {
    a.encode_utf16().cmp(b.encode_utf16())
}

/// A linear form `Σ c_i * x_i + c` represented as an insertion-ordered map (`'1'` is the constant).
///
/// Matches JS object iteration order: if `'1'` is present, `iter_js_order()` yields `'1'` first,
/// followed by all other keys in insertion order (since `'1'` is an array-index property in JS).
#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct Lin {
    pub terms: IndexMap<String, i64>,
}

impl Lin {
    pub fn zero() -> Self {
        Self { terms: IndexMap::new() }
    }

    pub fn k(value: i64) -> Self {
        if value == 0 {
            Self::zero()
        } else {
            let mut terms = IndexMap::new();
            terms.insert("1".to_string(), value);
            Self { terms }
        }
    }

    pub fn v(name: impl Into<String>) -> Self {
        let mut terms = IndexMap::new();
        terms.insert(name.into(), 1);
        Self { terms }
    }

    pub fn constant(&self) -> i64 {
        self.terms.get("1").copied().unwrap_or(0)
    }

    pub fn has_constant_key(&self) -> bool {
        self.terms.contains_key("1")
    }

    pub fn get(&self, key: &str) -> i64 {
        self.terms.get(key).copied().unwrap_or(0)
    }

    pub fn is_exact(&self) -> bool {
        self.terms.values().all(|&c| is_safe_int(c))
    }

    /// Iterates entries in exact JS object property order: `'1'` first (if present), then
    /// remaining keys in insertion order.
    pub fn iter_js_order(&self) -> impl Iterator<Item = (&str, i64)> {
        let first = self.terms.get("1").map(|&c| ("1", c));
        let rest = self
            .terms
            .iter()
            .filter(|(k, _)| k.as_str() != "1")
            .map(|(k, &c)| (k.as_str(), c));
        first.into_iter().chain(rest)
    }

    pub fn vars(&self) -> impl Iterator<Item = &str> {
        self.terms
            .keys()
            .map(|s| s.as_str())
            .filter(|&k| k != "1")
    }

    pub fn add(&self, other: &Self) -> Self {
        let mut out = IndexMap::new();
        for (k, v) in self.iter_js_order() {
            out.insert(k.to_string(), v);
        }
        for (k, v) in other.iter_js_order() {
            let entry = out.entry(k.to_string()).or_insert(0);
            *entry = entry.saturating_add(v);
        }
        out.retain(|_, v| *v != 0);
        Self { terms: out }
    }

    pub fn add_many(xs: &[&Self]) -> Self {
        let mut out = IndexMap::new();
        for x in xs {
            for (k, v) in x.iter_js_order() {
                let entry: &mut i64 = out.entry(k.to_string()).or_insert(0);
                *entry = (*entry).saturating_add(v);
            }
        }
        out.retain(|_, v| *v != 0);
        Self { terms: out }
    }

    pub fn sub(&self, other: &Self) -> Self {
        let mut out = IndexMap::new();
        for (k, v) in self.iter_js_order() {
            out.insert(k.to_string(), v);
        }
        for (k, v) in other.iter_js_order() {
            let entry = out.entry(k.to_string()).or_insert(0);
            *entry = entry.saturating_sub(v);
        }
        out.retain(|_, v| *v != 0);
        Self { terms: out }
    }

    pub fn scale(&self, factor: i64) -> Self {
        let mut out = IndexMap::new();
        if factor == 0 {
            return Self { terms: out };
        }
        for (k, v) in self.iter_js_order() {
            let nv = v.saturating_mul(factor);
            if nv != 0 {
                out.insert(k.to_string(), nv);
            }
        }
        Self { terms: out }
    }

    /// Checked add returning `None` if any coefficient overflows JS safe integers.
    pub fn checked_add(&self, other: &Self) -> Option<Self> {
        let mut out = IndexMap::new();
        for (k, v) in self.iter_js_order() {
            if !is_safe_int(v) {
                return None;
            }
            out.insert(k.to_string(), v);
        }
        for (k, v) in other.iter_js_order() {
            if !is_safe_int(v) {
                return None;
            }
            let cur = out.get(k).copied().unwrap_or(0);
            let sum = safe_add(cur, v)?;
            out.insert(k.to_string(), sum);
        }
        out.retain(|_, v| *v != 0);
        Some(Self { terms: out })
    }

    pub fn checked_sub(&self, other: &Self) -> Option<Self> {
        let mut out = IndexMap::new();
        for (k, v) in self.iter_js_order() {
            if !is_safe_int(v) {
                return None;
            }
            out.insert(k.to_string(), v);
        }
        for (k, v) in other.iter_js_order() {
            if !is_safe_int(v) {
                return None;
            }
            let cur = out.get(k).copied().unwrap_or(0);
            let diff = safe_sub(cur, v)?;
            out.insert(k.to_string(), diff);
        }
        out.retain(|_, v| *v != 0);
        Some(Self { terms: out })
    }

    pub fn checked_scale(&self, factor: i64) -> Option<Self> {
        if !is_safe_int(factor) {
            return None;
        }
        let mut out = IndexMap::new();
        if factor == 0 {
            return Some(Self { terms: out });
        }
        for (k, v) in self.iter_js_order() {
            let p = safe_mul(v, factor)?;
            if p != 0 {
                out.insert(k.to_string(), p);
            }
        }
        Some(Self { terms: out })
    }

    /// Canonical text `key:coef,...` sorted by UTF-16 code units (keeps zero entries if present in map, matching JS `kernel.ts`).
    pub fn canon(&self) -> String {
        let mut keys: Vec<&str> = self.terms.keys().map(|s| s.as_str()).collect();
        keys.sort_by(|a, b| cmp_utf16(a, b));
        let mut out = String::new();
        for (i, k) in keys.into_iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let c = self.terms[k];
            out.push_str(k);
            out.push(':');
            out.push_str(&c.to_string());
        }
        out
    }

    /// `canon(1 - lin)` without allocating intermediate `Lin`, matching `kernel.ts`'s `canonFlip`.
    pub fn canon_flip(&self) -> String {
        let mut keys: Vec<&str> = self.terms.keys().map(|s| s.as_str()).collect();
        if !self.terms.contains_key("1") {
            keys.push("1");
        }
        keys.sort_by(|a, b| cmp_utf16(a, b));
        let mut parts = Vec::new();
        for k in keys {
            let c = if k == "1" {
                1i64.saturating_sub(self.terms.get("1").copied().unwrap_or(0))
            } else {
                self.terms[k].saturating_neg()
            };
            if c != 0 {
                parts.push(format!("{k}:{c}"));
            }
        }
        parts.join(",")
    }

    pub fn show(&self) -> String {
        let mut parts: Vec<String> = Vec::new();
        for (k, c) in self.iter_js_order() {
            if k == "1" {
                continue;
            }
            if c == 1 {
                parts.push(k.to_string());
            } else if c == -1 {
                parts.push(format!("-{k}"));
            } else {
                parts.push(format!("{c}{k}"));
            }
        }
        let c0 = self.constant();
        if c0 != 0 || parts.is_empty() {
            parts.push(c0.to_string());
        }
        parts.join(" + ").replace("+ -", "- ")
    }
}

/// Arbitrary-precision twin of `Lin`.
#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct BigLin {
    pub terms: IndexMap<String, BigInt>,
}

impl BigLin {
    pub fn zero() -> Self {
        Self { terms: IndexMap::new() }
    }

    pub fn k(value: BigInt) -> Self {
        if value.is_zero() {
            Self::zero()
        } else {
            let mut terms = IndexMap::new();
            terms.insert("1".to_string(), value);
            Self { terms }
        }
    }

    pub fn v(name: impl Into<String>) -> Self {
        let mut terms = IndexMap::new();
        terms.insert(name.into(), BigInt::one());
        Self { terms }
    }

    pub fn constant(&self) -> BigInt {
        self.terms.get("1").cloned().unwrap_or_else(BigInt::zero)
    }

    pub fn iter_js_order(&self) -> impl Iterator<Item = (&str, &BigInt)> {
        let first = self.terms.get("1").map(|c| ("1", c));
        let rest = self
            .terms
            .iter()
            .filter(|(k, _)| k.as_str() != "1")
            .map(|(k, c)| (k.as_str(), c));
        first.into_iter().chain(rest)
    }

    pub fn vars(&self) -> impl Iterator<Item = &str> {
        self.terms
            .keys()
            .map(|s| s.as_str())
            .filter(|&k| k != "1")
    }

    pub fn add(&self, other: &Self) -> Self {
        let mut out = IndexMap::new();
        for (k, v) in self.iter_js_order() {
            out.insert(k.to_string(), v.clone());
        }
        for (k, v) in other.iter_js_order() {
            let cur = out.get(k).cloned().unwrap_or_else(BigInt::zero);
            out.insert(k.to_string(), &cur + v);
        }
        out.retain(|_, v| !v.is_zero());
        Self { terms: out }
    }

    pub fn sub(&self, other: &Self) -> Self {
        let mut out = IndexMap::new();
        for (k, v) in self.iter_js_order() {
            out.insert(k.to_string(), v.clone());
        }
        for (k, v) in other.iter_js_order() {
            let cur = out.get(k).cloned().unwrap_or_else(BigInt::zero);
            out.insert(k.to_string(), &cur - v);
        }
        out.retain(|_, v| !v.is_zero());
        Self { terms: out }
    }

    pub fn scale(&self, factor: &BigInt) -> Self {
        let mut out = IndexMap::new();
        if factor.is_zero() {
            return Self { terms: out };
        }
        for (k, v) in self.iter_js_order() {
            let nv = v * factor;
            if !nv.is_zero() {
                out.insert(k.to_string(), nv);
            }
        }
        Self { terms: out }
    }

    pub fn canon(&self) -> String {
        let mut keys: Vec<&str> = self.terms.keys().map(|s| s.as_str()).collect();
        keys.sort_by(|a, b| cmp_utf16(a, b));
        let mut out = String::new();
        for (i, k) in keys.into_iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(k);
            out.push(':');
            out.push_str(&self.terms[k].to_string());
        }
        out
    }

    pub fn canon_flip(&self) -> String {
        let mut keys: Vec<&str> = self.terms.keys().map(|s| s.as_str()).collect();
        if !self.terms.contains_key("1") {
            keys.push("1");
        }
        keys.sort_by(|a, b| cmp_utf16(a, b));
        let one = BigInt::one();
        let zero = BigInt::zero();
        let mut parts = Vec::new();
        for k in keys {
            let c = if k == "1" {
                &one - self.terms.get("1").unwrap_or(&zero)
            } else {
                -&self.terms[k]
            };
            if !c.is_zero() {
                parts.push(format!("{k}:{c}"));
            }
        }
        parts.join(",")
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum RowSrc {
    Atom(usize),
    Fact(usize),
    Nat(String),
    Pair(String, String),
    Term(String),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Constraint {
    pub lin: Lin,
    pub label: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub src: Option<RowSrc>,
    #[serde(default)]
    pub strict: bool,
}

impl Constraint {
    pub fn new(lin: Lin, label: impl Into<String>) -> Self {
        Self { lin, label: label.into(), src: None, strict: false }
    }
    pub fn strict(lin: Lin, label: impl Into<String>) -> Self {
        Self { lin, label: label.into(), src: None, strict: true }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct BigConstraint {
    pub lin: BigLin,
    pub label: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub src: Option<RowSrc>,
    #[serde(default)]
    pub strict: bool,
}

impl BigConstraint {
    pub fn new(lin: BigLin, label: impl Into<String>) -> Self {
        Self { lin, label: label.into(), src: None, strict: false }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Step {
    Input { index: usize },
    Combine { a: usize, b: usize, ma: i64, mb: i64 },
    Cut { of: usize, g: i64 },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum BigStep {
    Input { index: usize },
    Combine { a: usize, b: usize, ma: BigInt, mb: BigInt },
    Cut { of: usize, g: BigInt },
}

/// Exact ceiling division `ceil(a / g)` for safe integer `a` and `g > 0`.
pub fn ceil_div_i64(a: i64, g: i64) -> i64 {
    assert!(g > 0);
    let q = a / g;
    let r = a % g;
    if r > 0 { q + 1 } else { q }
}

pub fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}
