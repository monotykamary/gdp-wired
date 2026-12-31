//! Lightweight untrusted split-atom reflex scorer for `gdp-wired-solver::cdcl`.
//!
//! Zero-solver-trust: strictly steers initial VSIDS activities in `[0, split_max_init_act]`
//! (`< 0.5 < inc = 1.0`) before conflicts accumulate. Every certificate produced by CDCL is
//! still independently checked by `gdp-wired-kernel`.

use gdp_wired_ir::Lin;
use gdp_wired_kernel::is_monomial;
use serde::{Deserialize, Serialize};
use std::sync::RwLock;

/// Split-atom structural kind (1:1 twin of `core/proof-reflex.ts`'s `SplitAtomKind`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SplitAtomKind {
    UnaryZero,
    UnaryBound,
    BinaryDiff,
    BinaryKeyDiff,
    BinarySum,
    MultiVar,
    ScaledSplit,
    TermCol,
    MapCell,
    Monomial,
}

pub const ALL_SPLIT_ATOM_KINDS: [SplitAtomKind; 10] = [
    SplitAtomKind::UnaryZero,
    SplitAtomKind::UnaryBound,
    SplitAtomKind::BinaryDiff,
    SplitAtomKind::BinaryKeyDiff,
    SplitAtomKind::BinarySum,
    SplitAtomKind::MultiVar,
    SplitAtomKind::ScaledSplit,
    SplitAtomKind::TermCol,
    SplitAtomKind::MapCell,
    SplitAtomKind::Monomial,
];

/// Extracted structural features of a linear split atom.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct SplitAtomFeatures {
    pub kind: SplitAtomKind,
    pub arity: usize,
    pub max_abs_coef: i64,
    pub const_bucket: u8,
    pub has_term_col: bool,
    pub has_map_cell: bool,
    pub has_monomial: bool,
    pub is_pair: bool,
}

/// Weights per `SplitAtomKind` (exact 1:1 twin of TypeScript `splitKindWeights`).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct SplitKindWeights {
    pub unary_zero: f64,
    pub unary_bound: f64,
    pub binary_diff: f64,
    pub binary_key_diff: f64,
    pub binary_sum: f64,
    pub multi_var: f64,
    pub scaled_split: f64,
    pub term_col: f64,
    pub map_cell: f64,
    pub monomial: f64,
}

impl SplitKindWeights {
    pub fn get(&self, kind: SplitAtomKind) -> f64 {
        match kind {
            SplitAtomKind::UnaryZero => self.unary_zero,
            SplitAtomKind::UnaryBound => self.unary_bound,
            SplitAtomKind::BinaryDiff => self.binary_diff,
            SplitAtomKind::BinaryKeyDiff => self.binary_key_diff,
            SplitAtomKind::BinarySum => self.binary_sum,
            SplitAtomKind::MultiVar => self.multi_var,
            SplitAtomKind::ScaledSplit => self.scaled_split,
            SplitAtomKind::TermCol => self.term_col,
            SplitAtomKind::MapCell => self.map_cell,
            SplitAtomKind::Monomial => self.monomial,
        }
    }

    pub fn zero() -> Self {
        Self {
            unary_zero: 0.0,
            unary_bound: 0.0,
            binary_diff: 0.0,
            binary_key_diff: 0.0,
            binary_sum: 0.0,
            multi_var: 0.0,
            scaled_split: 0.0,
            term_col: 0.0,
            map_cell: 0.0,
            monomial: 0.0,
        }
    }
}

/// Additional CDCL split tuning parameters.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct SplitTuning {
    pub const_zero_bonus: f64,
    pub const_one_bonus: f64,
    pub large_const_penalty: f64,
    pub term_col_penalty: f64,
    pub monomial_penalty: f64,
}

impl SplitTuning {
    pub fn zero() -> Self {
        Self {
            const_zero_bonus: 0.0,
            const_one_bonus: 0.0,
            large_const_penalty: 0.0,
            term_col_penalty: 0.0,
            monomial_penalty: 0.0,
        }
    }
}

/// Compact split-reflex configuration read by `gdp-wired-solver::cdcl`.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct SplitReflexConfig {
    pub enabled: bool,
    pub split_max_init_act: f64,
    pub split_kind_weights: SplitKindWeights,
    pub split_tuning: SplitTuning,
}

impl SplitReflexConfig {
    pub fn baseline() -> Self {
        Self {
            enabled: false,
            split_max_init_act: 0.0,
            split_kind_weights: SplitKindWeights::zero(),
            split_tuning: SplitTuning::zero(),
        }
    }

    pub fn default_prior() -> Self {
        Self {
            enabled: true,
            split_max_init_act: 0.12,
            split_kind_weights: SplitKindWeights {
                unary_zero: 24.0,
                unary_bound: 24.0,
                binary_diff: 24.0,
                binary_key_diff: 24.0,
                binary_sum: 24.0,
                multi_var: 24.0,
                scaled_split: 4.0,
                term_col: 4.0,
                map_cell: 24.0,
                monomial: 0.0,
            },
            split_tuning: SplitTuning {
                const_zero_bonus: 0.0,
                const_one_bonus: 0.0,
                large_const_penalty: 4.0,
                term_col_penalty: 6.0,
                monomial_penalty: 10.0,
            },
        }
    }
}

static ACTIVE_SPLIT_REFLEX: RwLock<Option<SplitReflexConfig>> = RwLock::new(None);

pub fn set_active_split_reflex(cfg: SplitReflexConfig) {
    if let Ok(mut guard) = ACTIVE_SPLIT_REFLEX.write() {
        *guard = Some(cfg);
    }
}

pub fn active_split_reflex() -> SplitReflexConfig {
    if std::env::var("GDP_PROOF_REFLEX").as_deref() == Ok("0") {
        return SplitReflexConfig::baseline();
    }
    if let Ok(guard) = ACTIVE_SPLIT_REFLEX.read() {
        if let Some(ref cfg) = *guard {
            return cfg.clone();
        }
    }
    SplitReflexConfig::default_prior()
}

fn const_bucket_of(abs_const: u64) -> u8 {
    match abs_const {
        0 => 0,
        1 => 1,
        2..=16 => 2,
        _ => 3,
    }
}

fn is_key_like_var(name: &str) -> bool {
    name.starts_with("k$")
        || name.starts_with("key")
        || matches!(name, "k" | "k1" | "k2" | "x" | "y")
}

/// Classifies a linear split atom `lin <= 0` into its structural feature vector.
pub fn classify_split_atom(
    lin: &Lin,
    terms_hint: Option<&[(String, i64)]>,
    has_term_col_hint: Option<bool>,
    is_pair: bool,
) -> SplitAtomFeatures {
    let mut arity = 0usize;
    let mut max_abs_coef = 0i64;
    let mut term_col = has_term_col_hint.unwrap_or(false);
    let mut map_cell = false;
    let mut monomial = false;
    let mut pos_count = 0usize;
    let mut neg_count = 0usize;
    let mut key_vars = 0usize;
    let abs_const = lin.terms.get("1").copied().unwrap_or(0).unsigned_abs();

    let mut inspect = |name: &str, coef: i64| {
        if coef == 0 {
            return;
        }
        arity += 1;
        let ac = coef.saturating_abs();
        if ac > max_abs_coef {
            max_abs_coef = ac;
        }
        if coef > 0 {
            pos_count += 1;
        } else {
            neg_count += 1;
        }
        if has_term_col_hint.is_none() && name.starts_with('⟦') {
            term_col = true;
        }
        if name.contains('[') {
            map_cell = true;
        }
        if is_monomial(name) {
            monomial = true;
        }
        if is_key_like_var(name) {
            key_vars += 1;
        }
    };

    if let Some(terms) = terms_hint {
        for (name, coef) in terms {
            inspect(name, *coef);
        }
    } else {
        for (key, coef) in lin.iter_js_order() {
            if key == "1" {
                continue;
            }
            inspect(key, coef);
        }
    }

    let kind = if monomial {
        SplitAtomKind::Monomial
    } else if term_col {
        SplitAtomKind::TermCol
    } else if is_pair
        || (arity == 2
            && pos_count == 1
            && neg_count == 1
            && max_abs_coef == 1
            && key_vars == 2
            && abs_const <= 1)
    {
        SplitAtomKind::BinaryKeyDiff
    } else if map_cell && arity <= 2 {
        SplitAtomKind::MapCell
    } else if arity <= 1 {
        if max_abs_coef <= 1 && abs_const <= 1 {
            SplitAtomKind::UnaryZero
        } else {
            SplitAtomKind::UnaryBound
        }
    } else if max_abs_coef >= 2 {
        SplitAtomKind::ScaledSplit
    } else if arity == 2 {
        if pos_count == 1 && neg_count == 1 {
            SplitAtomKind::BinaryDiff
        } else {
            SplitAtomKind::BinarySum
        }
    } else {
        SplitAtomKind::MultiVar
    };

    SplitAtomFeatures {
        kind,
        arity,
        max_abs_coef,
        const_bucket: const_bucket_of(abs_const),
        has_term_col: term_col,
        has_map_cell: map_cell,
        has_monomial: monomial,
        is_pair,
    }
}

/// Computes the deterministic initial VSIDS activity in `[0, cfg.split_max_init_act]`.
pub fn score_split_atom_with(
    lin: &Lin,
    terms_hint: Option<&[(String, i64)]>,
    has_term_col_hint: Option<bool>,
    is_pair: bool,
    cfg: &SplitReflexConfig,
) -> f64 {
    if !cfg.enabled || cfg.split_max_init_act <= 0.0 {
        return 0.0;
    }
    let feat = classify_split_atom(lin, terms_hint, has_term_col_hint, is_pair);
    let mut raw = cfg.split_kind_weights.get(feat.kind);
    match feat.const_bucket {
        0 => raw += cfg.split_tuning.const_zero_bonus,
        1 => raw += cfg.split_tuning.const_one_bonus,
        3 => raw -= cfg.split_tuning.large_const_penalty,
        _ => {}
    }
    if feat.has_term_col {
        raw -= cfg.split_tuning.term_col_penalty;
    }
    if feat.has_monomial {
        raw -= cfg.split_tuning.monomial_penalty;
    }
    if raw <= 0.0 {
        return 0.0;
    }
    let norm = (raw / 40.0).min(1.0);
    (norm * cfg.split_max_init_act * 10_000.0).round() / 10_000.0
}
