//! Untrusted Proof-Reflex Priority Table (`rust/crates/gdp-wired-discover/src/proof_reflex.rs`).
//!
//! 1:1 Rust twin of `core/proof-reflex.ts`:
//!   - Extracts structural proof-trace features strictly from kernel-accepted, minimized proofs
//!     (`Tree` verified by `gdp_wired_kernel::check`, `DagCert` verified by `check_dag_goal`).
//!   - Distills survival-vs-waste statistics into a compact, deterministic, zero-token
//!     `ProofReflexTable` with canonical JSON + FIPS 180-4 SHA-256 hashing matching TypeScript
//!     bit-for-bit.
//!   - Scores invariant candidates in `infer.rs` and syncs split weights into `gdp-wired-solver::cdcl`.
//!
//! Zero-solver-trust: nothing here is trusted; every accepted proof must pass `gdp-wired-kernel`.

use gdp_wired_ir::{C, E, Goal, Law, Machine, Step, Tree};
use gdp_wired_kernel::{DagCert, DagCertNode, check, check_dag_goal};
pub use gdp_wired_solver::proof_reflex::{
    ALL_SPLIT_ATOM_KINDS, SplitAtomFeatures, SplitAtomKind, SplitKindWeights, SplitReflexConfig,
    SplitTuning, active_split_reflex, classify_split_atom, score_split_atom_with,
    set_active_split_reflex,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::RwLock;

pub const PROOF_REFLEX_SCHEMA: &str = "gdp-wired/proof-reflex/v1";

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ComparisonShape {
    VarLeConst,
    VarLeParam,
    VarLeVar,
    Sum2LeVar,
    Sum3Plus,
    ScaledLinear,
    CellBound,
    CellRelation,
    RelationalCube,
    ModRemainder,
    UnreachableMode,
}

pub const ALL_COMPARISON_SHAPES: [ComparisonShape; 11] = [
    ComparisonShape::VarLeConst,
    ComparisonShape::VarLeParam,
    ComparisonShape::VarLeVar,
    ComparisonShape::Sum2LeVar,
    ComparisonShape::Sum3Plus,
    ComparisonShape::ScaledLinear,
    ComparisonShape::CellBound,
    ComparisonShape::CellRelation,
    ComparisonShape::RelationalCube,
    ComparisonShape::ModRemainder,
    ComparisonShape::UnreachableMode,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum KeyArityBucket {
    K0,
    K1,
    K2,
    K3p,
}

pub const ALL_KEY_ARITY_BUCKETS: [KeyArityBucket; 4] = [
    KeyArityBucket::K0,
    KeyArityBucket::K1,
    KeyArityBucket::K2,
    KeyArityBucket::K3p,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GuardTemplate {
    None,
    ModeEq,
    KeyNeq,
    WrittenCell,
    LinearWhen,
    Compound,
}

pub const ALL_GUARD_TEMPLATES: [GuardTemplate; 6] = [
    GuardTemplate::None,
    GuardTemplate::ModeEq,
    GuardTemplate::KeyNeq,
    GuardTemplate::WrittenCell,
    GuardTemplate::LinearWhen,
    GuardTemplate::Compound,
];

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CandidateFeatures {
    pub shape: ComparisonShape,
    pub key_arity: KeyArityBucket,
    pub guard: GuardTemplate,
    pub term_count: usize,
    pub max_abs_coef: i64,
    pub has_param: bool,
    pub has_const_offset: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cut_divisor: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cube_len: Option<usize>,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ShapeWeights {
    pub var_le_const: f64,
    pub var_le_param: f64,
    pub var_le_var: f64,
    pub sum2_le_var: f64,
    pub sum3_plus: f64,
    pub scaled_linear: f64,
    pub cell_bound: f64,
    pub cell_relation: f64,
    pub relational_cube: f64,
    pub mod_remainder: f64,
    pub unreachable_mode: f64,
}

impl ShapeWeights {
    pub fn get(&self, s: ComparisonShape) -> f64 {
        match s {
            ComparisonShape::VarLeConst => self.var_le_const,
            ComparisonShape::VarLeParam => self.var_le_param,
            ComparisonShape::VarLeVar => self.var_le_var,
            ComparisonShape::Sum2LeVar => self.sum2_le_var,
            ComparisonShape::Sum3Plus => self.sum3_plus,
            ComparisonShape::ScaledLinear => self.scaled_linear,
            ComparisonShape::CellBound => self.cell_bound,
            ComparisonShape::CellRelation => self.cell_relation,
            ComparisonShape::RelationalCube => self.relational_cube,
            ComparisonShape::ModRemainder => self.mod_remainder,
            ComparisonShape::UnreachableMode => self.unreachable_mode,
        }
    }

    pub fn zero() -> Self {
        Self {
            var_le_const: 0.0,
            var_le_param: 0.0,
            var_le_var: 0.0,
            sum2_le_var: 0.0,
            sum3_plus: 0.0,
            scaled_linear: 0.0,
            cell_bound: 0.0,
            cell_relation: 0.0,
            relational_cube: 0.0,
            mod_remainder: 0.0,
            unreachable_mode: 0.0,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct KeyArityWeights {
    pub k0: f64,
    pub k1: f64,
    pub k2: f64,
    pub k3p: f64,
}

impl KeyArityWeights {
    pub fn get(&self, b: KeyArityBucket) -> f64 {
        match b {
            KeyArityBucket::K0 => self.k0,
            KeyArityBucket::K1 => self.k1,
            KeyArityBucket::K2 => self.k2,
            KeyArityBucket::K3p => self.k3p,
        }
    }

    pub fn zero() -> Self {
        Self {
            k0: 0.0,
            k1: 0.0,
            k2: 0.0,
            k3p: 0.0,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct GuardWeights {
    pub none: f64,
    pub mode_eq: f64,
    pub key_neq: f64,
    pub written_cell: f64,
    pub linear_when: f64,
    pub compound: f64,
}

impl GuardWeights {
    pub fn get(&self, g: GuardTemplate) -> f64 {
        match g {
            GuardTemplate::None => self.none,
            GuardTemplate::ModeEq => self.mode_eq,
            GuardTemplate::KeyNeq => self.key_neq,
            GuardTemplate::WrittenCell => self.written_cell,
            GuardTemplate::LinearWhen => self.linear_when,
            GuardTemplate::Compound => self.compound,
        }
    }

    pub fn zero() -> Self {
        Self {
            none: 0.0,
            mode_eq: 0.0,
            key_neq: 0.0,
            written_cell: 0.0,
            linear_when: 0.0,
            compound: 0.0,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CandidateTuning {
    pub unit_coef_bonus: f64,
    pub param_bound_bonus: f64,
    pub mirror_pair_bonus: f64,
    pub term_penalty_per_extra: f64,
    pub cube_len2_bonus: f64,
    pub cube_len3_penalty: f64,
}

impl CandidateTuning {
    pub fn zero() -> Self {
        Self {
            unit_coef_bonus: 0.0,
            param_bound_bonus: 0.0,
            mirror_pair_bonus: 0.0,
            term_penalty_per_extra: 0.0,
            cube_len2_bonus: 0.0,
            cube_len3_penalty: 0.0,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ProtocolTuning {
    pub houdini_multi_key_share: f64,
    pub engine_join_share: f64,
    pub join_max_vacuous_drops: f64,
    pub td_query_ratio: f64,
    pub td_max_pool: f64,
    pub cdcl_tier_margin: f64,
    pub cube_near_caller_bonus: f64,
    pub cube_map_read_bonus: f64,
}

impl ProtocolTuning {
    pub fn default_neutral() -> Self {
        Self {
            houdini_multi_key_share: 0.25,
            engine_join_share: 0.6,
            join_max_vacuous_drops: 0.0,
            td_query_ratio: 0.125,
            td_max_pool: 64.0,
            cdcl_tier_margin: 0.25,
            cube_near_caller_bonus: 4.0,
            cube_map_read_bonus: 2.0,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct ProofReflexProvenance {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fit_split_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub traces_used: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub surviving_helpers: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub wasted_candidates: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub surviving_splits: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pruned_splits: Option<usize>,
}

/// Static zero-token priority table (1:1 JSON schema twin of `core/proof-reflex.ts`).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ProofReflexTable {
    pub schema: String,
    pub version: String,
    pub enabled: bool,
    pub candidate_scale: f64,
    pub candidate_cap: f64,
    pub split_max_init_act: f64,
    pub shape_weights: ShapeWeights,
    pub key_arity_weights: KeyArityWeights,
    pub guard_weights: GuardWeights,
    pub cut_divisor_weights: BTreeMap<String, f64>,
    pub candidate_tuning: CandidateTuning,
    pub split_kind_weights: SplitKindWeights,
    pub split_tuning: SplitTuning,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub protocol_tuning: Option<ProtocolTuning>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub provenance: Option<ProofReflexProvenance>,
}

impl ProofReflexTable {
    pub fn baseline() -> Self {
        Self {
            schema: PROOF_REFLEX_SCHEMA.to_string(),
            version: "baseline-0".to_string(),
            enabled: false,
            candidate_scale: 0.0,
            candidate_cap: 0.0,
            split_max_init_act: 0.0,
            shape_weights: ShapeWeights::zero(),
            key_arity_weights: KeyArityWeights::zero(),
            guard_weights: GuardWeights::zero(),
            cut_divisor_weights: BTreeMap::new(),
            candidate_tuning: CandidateTuning::zero(),
            split_kind_weights: SplitKindWeights::zero(),
            split_tuning: SplitTuning::zero(),
            protocol_tuning: None,
            provenance: None,
        }
    }

    /// Empirically distilled zero-token champion (synchronized bit-for-bit with `DEFAULT_PROOF_REFLEX_TABLE` in `core/proof-reflex.ts`).
    pub fn default_table() -> Self {
        let mut cuts = BTreeMap::new();
        cuts.insert("2".to_string(), 6.0);
        cuts.insert("4".to_string(), 4.0);
        let split_prior = SplitReflexConfig::default_prior();
        Self {
            schema: PROOF_REFLEX_SCHEMA.to_string(),
            version: "reflex-v2-champion".to_string(),
            enabled: true,
            candidate_scale: 1.0,
            candidate_cap: 40.0,
            split_max_init_act: split_prior.split_max_init_act,
            shape_weights: ShapeWeights {
                var_le_const: 8.0,
                var_le_param: 8.0,
                var_le_var: 18.0,
                sum2_le_var: 22.0,
                sum3_plus: 22.0,
                scaled_linear: -20.0,
                cell_bound: 12.0,
                cell_relation: 10.0,
                relational_cube: 6.0,
                mod_remainder: 4.0,
                unreachable_mode: 4.0,
            },
            key_arity_weights: KeyArityWeights {
                k0: 0.0,
                k1: 0.0,
                k2: 2.0,
                k3p: 0.0,
            },
            guard_weights: GuardWeights {
                none: 8.0,
                mode_eq: 4.0,
                key_neq: 6.0,
                written_cell: 2.0,
                linear_when: -6.0,
                compound: -10.0,
            },
            cut_divisor_weights: cuts,
            candidate_tuning: CandidateTuning {
                unit_coef_bonus: 6.0,
                param_bound_bonus: 2.0,
                mirror_pair_bonus: 4.0,
                term_penalty_per_extra: 2.0,
                cube_len2_bonus: 4.0,
                cube_len3_penalty: 2.0,
            },
            split_kind_weights: split_prior.split_kind_weights,
            split_tuning: split_prior.split_tuning,
            protocol_tuning: Some(ProtocolTuning {
                houdini_multi_key_share: 0.12,
                engine_join_share: 0.48,
                join_max_vacuous_drops: 3.0,
                td_query_ratio: 0.125,
                td_max_pool: 64.0,
                cdcl_tier_margin: 0.18,
                cube_near_caller_bonus: 4.0,
                cube_map_read_bonus: 2.0,
            }),
            provenance: None,
        }
    }

    pub fn to_split_config(&self) -> SplitReflexConfig {
        SplitReflexConfig {
            enabled: self.enabled,
            split_max_init_act: self.split_max_init_act,
            split_kind_weights: self.split_kind_weights.clone(),
            split_tuning: self.split_tuning.clone(),
        }
    }
}

// --- Self-contained FIPS 180-4 SHA-256 (zero external crate deps, bit-exact with TS) --------------------------------

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

pub fn sha256_hex(input: &[u8]) -> String {
    let bit_len = (input.len() as u64) * 8;
    let padded_len = ((input.len() + 9 + 63) / 64) * 64;
    let mut buf = vec![0u8; padded_len];
    buf[..input.len()].copy_from_slice(input);
    buf[input.len()] = 0x80;
    buf[padded_len - 8..].copy_from_slice(&bit_len.to_be_bytes());

    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let mut w = [0u32; 64];

    for chunk in buf.chunks_exact(64) {
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[i * 4],
                chunk[i * 4 + 1],
                chunk[i * 4 + 2],
                chunk[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(SHA256_K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = String::with_capacity(64);
    for word in h {
        out.push_str(&format!("{word:08x}"));
    }
    out
}

fn fmt_js_num(v: f64) -> String {
    if v == 0.0 {
        return "0".to_string();
    }
    if v.fract() == 0.0 && v.abs() < 1e15 {
        format!("{}", v as i64)
    } else {
        format!("{v}")
    }
}

/// Canonical compact JSON matching `core/proof-reflex.ts::canonicalTableJson` byte-for-byte.
pub fn canonical_table_json(t: &ProofReflexTable) -> String {
    let mut cuts: Vec<(&String, &f64)> = t.cut_divisor_weights.iter().collect();
    cuts.sort_by(|(a, _), (b, _)| {
        let an = a.parse::<i64>().unwrap_or(i64::MAX);
        let bn = b.parse::<i64>().unwrap_or(i64::MAX);
        an.cmp(&bn).then_with(|| a.cmp(b))
    });
    let cuts_str: Vec<String> = cuts
        .into_iter()
        .map(|(k, v)| format!("{}:{}", serde_json::to_string(k).unwrap(), fmt_js_num(*v)))
        .collect();

    let proto_suffix = match &t.protocol_tuning {
        Some(pt) => format!(
            ",\"protocolTuning\":{{\"houdiniMultiKeyShare\":{},\"engineJoinShare\":{},\"joinMaxVacuousDrops\":{},\"tdQueryRatio\":{},\"tdMaxPool\":{},\"cdclTierMargin\":{},\"cubeNearCallerBonus\":{},\"cubeMapReadBonus\":{}}}",
            fmt_js_num(pt.houdini_multi_key_share),
            fmt_js_num(pt.engine_join_share),
            fmt_js_num(pt.join_max_vacuous_drops),
            fmt_js_num(pt.td_query_ratio),
            fmt_js_num(pt.td_max_pool),
            fmt_js_num(pt.cdcl_tier_margin),
            fmt_js_num(pt.cube_near_caller_bonus),
            fmt_js_num(pt.cube_map_read_bonus),
        ),
        None => String::new(),
    };

    format!(
        concat!(
            "{{\"schema\":{},\"version\":{},\"enabled\":{},\"candidateScale\":{},\"candidateCap\":{},\"splitMaxInitAct\":{},",
            "\"shapeWeights\":{{\"var_le_const\":{},\"var_le_param\":{},\"var_le_var\":{},\"sum2_le_var\":{},\"sum3_plus\":{},\"scaled_linear\":{},\"cell_bound\":{},\"cell_relation\":{},\"relational_cube\":{},\"mod_remainder\":{},\"unreachable_mode\":{}}},",
            "\"keyArityWeights\":{{\"k0\":{},\"k1\":{},\"k2\":{},\"k3p\":{}}},",
            "\"guardWeights\":{{\"none\":{},\"mode_eq\":{},\"key_neq\":{},\"written_cell\":{},\"linear_when\":{},\"compound\":{}}},",
            "\"cutDivisorWeights\":{{{}}},",
            "\"candidateTuning\":{{\"unitCoefBonus\":{},\"paramBoundBonus\":{},\"mirrorPairBonus\":{},\"termPenaltyPerExtra\":{},\"cubeLen2Bonus\":{},\"cubeLen3Penalty\":{}}},",
            "\"splitKindWeights\":{{\"unary_zero\":{},\"unary_bound\":{},\"binary_diff\":{},\"binary_key_diff\":{},\"binary_sum\":{},\"multi_var\":{},\"scaled_split\":{},\"term_col\":{},\"map_cell\":{},\"monomial\":{}}},",
            "\"splitTuning\":{{\"constZeroBonus\":{},\"constOneBonus\":{},\"largeConstPenalty\":{},\"termColPenalty\":{},\"monomialPenalty\":{}}}{}}}"
        ),
        serde_json::to_string(&t.schema).unwrap(),
        serde_json::to_string(&t.version).unwrap(),
        t.enabled,
        fmt_js_num(t.candidate_scale),
        fmt_js_num(t.candidate_cap),
        fmt_js_num(t.split_max_init_act),
        fmt_js_num(t.shape_weights.var_le_const),
        fmt_js_num(t.shape_weights.var_le_param),
        fmt_js_num(t.shape_weights.var_le_var),
        fmt_js_num(t.shape_weights.sum2_le_var),
        fmt_js_num(t.shape_weights.sum3_plus),
        fmt_js_num(t.shape_weights.scaled_linear),
        fmt_js_num(t.shape_weights.cell_bound),
        fmt_js_num(t.shape_weights.cell_relation),
        fmt_js_num(t.shape_weights.relational_cube),
        fmt_js_num(t.shape_weights.mod_remainder),
        fmt_js_num(t.shape_weights.unreachable_mode),
        fmt_js_num(t.key_arity_weights.k0),
        fmt_js_num(t.key_arity_weights.k1),
        fmt_js_num(t.key_arity_weights.k2),
        fmt_js_num(t.key_arity_weights.k3p),
        fmt_js_num(t.guard_weights.none),
        fmt_js_num(t.guard_weights.mode_eq),
        fmt_js_num(t.guard_weights.key_neq),
        fmt_js_num(t.guard_weights.written_cell),
        fmt_js_num(t.guard_weights.linear_when),
        fmt_js_num(t.guard_weights.compound),
        cuts_str.join(","),
        fmt_js_num(t.candidate_tuning.unit_coef_bonus),
        fmt_js_num(t.candidate_tuning.param_bound_bonus),
        fmt_js_num(t.candidate_tuning.mirror_pair_bonus),
        fmt_js_num(t.candidate_tuning.term_penalty_per_extra),
        fmt_js_num(t.candidate_tuning.cube_len2_bonus),
        fmt_js_num(t.candidate_tuning.cube_len3_penalty),
        fmt_js_num(t.split_kind_weights.unary_zero),
        fmt_js_num(t.split_kind_weights.unary_bound),
        fmt_js_num(t.split_kind_weights.binary_diff),
        fmt_js_num(t.split_kind_weights.binary_key_diff),
        fmt_js_num(t.split_kind_weights.binary_sum),
        fmt_js_num(t.split_kind_weights.multi_var),
        fmt_js_num(t.split_kind_weights.scaled_split),
        fmt_js_num(t.split_kind_weights.term_col),
        fmt_js_num(t.split_kind_weights.map_cell),
        fmt_js_num(t.split_kind_weights.monomial),
        fmt_js_num(t.split_tuning.const_zero_bonus),
        fmt_js_num(t.split_tuning.const_one_bonus),
        fmt_js_num(t.split_tuning.large_const_penalty),
        fmt_js_num(t.split_tuning.term_col_penalty),
        fmt_js_num(t.split_tuning.monomial_penalty),
        proto_suffix,
    )
}

pub fn proof_reflex_table_hash(t: &ProofReflexTable) -> String {
    sha256_hex(canonical_table_json(t).as_bytes())
}

// --- Active Table State ---------------------------------------------------------------------------------------------

static ACTIVE_TABLE: RwLock<Option<ProofReflexTable>> = RwLock::new(None);

pub fn parse_proof_reflex_table(json_text: &str) -> Result<ProofReflexTable, String> {
    let mut table: ProofReflexTable =
        serde_json::from_str(json_text).map_err(|e| format!("invalid ProofReflexTable JSON: {e}"))?;
    if table.schema != PROOF_REFLEX_SCHEMA {
        return Err(format!("unsupported ProofReflexTable schema: {}", table.schema));
    }
    table.candidate_scale = table.candidate_scale.clamp(0.0, 5.0);
    table.candidate_cap = table.candidate_cap.clamp(0.0, 200.0);
    table.split_max_init_act = table.split_max_init_act.clamp(0.0, 0.49);
    if let Some(ref mut pt) = table.protocol_tuning {
        let round3 = |v: f64| (v * 1000.0).round() / 1000.0;
        pt.houdini_multi_key_share = round3(pt.houdini_multi_key_share.clamp(0.01, 0.35));
        pt.engine_join_share = round3(pt.engine_join_share.clamp(0.05, 0.75));
        pt.join_max_vacuous_drops = pt.join_max_vacuous_drops.clamp(0.0, 32.0).round();
        pt.td_query_ratio = round3(pt.td_query_ratio.clamp(0.04, 0.5));
        pt.td_max_pool = pt.td_max_pool.clamp(24.0, 160.0).round();
        pt.cdcl_tier_margin = round3(pt.cdcl_tier_margin.clamp(0.05, 0.9));
        pt.cube_near_caller_bonus = pt.cube_near_caller_bonus.clamp(0.0, 20.0).round();
        pt.cube_map_read_bonus = pt.cube_map_read_bonus.clamp(0.0, 20.0).round();
    }
    Ok(table)
}

pub fn set_active_proof_reflex_table(table: ProofReflexTable) {
    set_active_split_reflex(table.to_split_config());
    if let Ok(mut guard) = ACTIVE_TABLE.write() {
        *guard = Some(table);
    }
}

pub fn active_proof_reflex_table() -> ProofReflexTable {
    if std::env::var("GDP_PROOF_REFLEX").as_deref() == Ok("0") {
        return ProofReflexTable::baseline();
    }
    if let Ok(guard) = ACTIVE_TABLE.read() {
        if let Some(ref t) = *guard {
            return t.clone();
        }
    }
    if let Ok(raw) = std::env::var("GDP_PROOF_REFLEX_TABLE") {
        if raw.trim().starts_with('{') {
            if let Ok(parsed) = parse_proof_reflex_table(&raw) {
                set_active_split_reflex(parsed.to_split_config());
                return parsed;
            }
        }
    }
    ProofReflexTable::default_table()
}

// --- Proof-Tree Compression & Feature Extraction (Kernel-Gated!) ----------------------------------------------------

#[derive(Clone, Debug)]
pub struct TreeTraceFeatures {
    pub goal_name: String,
    pub kernel_checked: bool,
    pub surviving_splits: Vec<SplitAtomFeatures>,
    pub pruned_splits: Vec<SplitAtomFeatures>,
    pub surviving_cut_divisors: Vec<u64>,
    pub pruned_cut_divisors: Vec<u64>,
    pub original_nodes: usize,
    pub compressed_nodes: usize,
}

fn count_tree_nodes(tree: &Tree) -> usize {
    match tree {
        Tree::Leaf { .. } => 1,
        Tree::Split { yes, no, .. } => 1 + count_tree_nodes(yes) + count_tree_nodes(no),
    }
}

/// Untrusted dead-step elimination on a leaf derivation; always re-checked by `check(goal, ...)`.
fn prune_dead_steps(steps: &[Step]) -> Vec<Step> {
    if steps.is_empty() {
        return Vec::new();
    }
    let mut used = vec![false; steps.len()];
    let mut stack = vec![steps.len() - 1];
    while let Some(i) = stack.pop() {
        if i >= steps.len() || used[i] {
            continue;
        }
        used[i] = true;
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
    let mut out = Vec::new();
    for (i, st) in steps.iter().enumerate() {
        if !used[i] {
            continue;
        }
        remap[i] = out.len();
        let mapped = match *st {
            Step::Input { index } => Step::Input { index },
            Step::Combine { a, b, ma, mb } => Step::Combine {
                a: remap[a],
                b: remap[b],
                ma,
                mb,
            },
            Step::Cut { of, g } => Step::Cut { of: remap[of], g },
        };
        out.push(mapped);
    }
    out
}

/// Bottom-up untrusted tree compression (dead steps + redundant split hoisting),
/// strictly re-verified by `gdp_wired_kernel::check` before returning.
fn compress_tree_for_trace(goal: &Goal, tree: &Tree) -> Option<Tree> {
    if !check(goal, tree) {
        return None;
    }
    fn shrink(node: &Tree) -> Tree {
        match node {
            Tree::Leaf {
                leaf,
                squares,
                products,
            } => Tree::Leaf {
                leaf: prune_dead_steps(leaf),
                squares: squares.clone(),
                products: products.clone(),
            },
            Tree::Split { split, yes, no } => Tree::Split {
                split: split.clone(),
                yes: Box::new(shrink(yes)),
                no: Box::new(shrink(no)),
            },
        }
    }
    let mut cur = shrink(tree);
    if !check(goal, &cur) {
        return Some(tree.clone());
    }
    // Try hoisting top-level redundant splits when either child already proves the goal alone.
    loop {
        match &cur {
            Tree::Split { yes, no, .. } => {
                if check(goal, yes) {
                    cur = (**yes).clone();
                    continue;
                }
                if check(goal, no) {
                    cur = (**no).clone();
                    continue;
                }
                break;
            }
            Tree::Leaf { .. } => break,
        }
    }
    if check(goal, &cur) {
        Some(cur)
    } else {
        Some(tree.clone())
    }
}

fn collect_tree_splits_and_cuts(tree: &Tree) -> (Vec<SplitAtomFeatures>, Vec<u64>) {
    let mut splits = Vec::new();
    let mut cuts = Vec::new();
    fn visit(node: &Tree, splits: &mut Vec<SplitAtomFeatures>, cuts: &mut Vec<u64>) {
        match node {
            Tree::Leaf { leaf, .. } => {
                for st in leaf {
                    if let Step::Cut { g, .. } = *st {
                        if g > 1 {
                            cuts.push(g as u64);
                        }
                    }
                }
            }
            Tree::Split { split, yes, no } => {
                splits.push(classify_split_atom(split, None, None, false));
                visit(yes, splits, cuts);
                visit(no, splits, cuts);
            }
        }
    }
    visit(tree, &mut splits, &mut cuts);
    (splits, cuts)
}

fn multiset_diff_splits(
    orig: &[SplitAtomFeatures],
    surv: &[SplitAtomFeatures],
) -> Vec<SplitAtomFeatures> {
    let mut counts: HashMap<SplitAtomFeatures, usize> = HashMap::new();
    for s in surv {
        *counts.entry(s.clone()).or_insert(0) += 1;
    }
    let mut pruned = Vec::new();
    for s in orig {
        if let Some(c) = counts.get_mut(s) {
            if *c > 0 {
                *c -= 1;
                continue;
            }
        }
        pruned.push(s.clone());
    }
    pruned
}

fn multiset_diff_cuts(orig: &[u64], surv: &[u64]) -> Vec<u64> {
    let mut counts: HashMap<u64, usize> = HashMap::new();
    for &g in surv {
        *counts.entry(g).or_insert(0) += 1;
    }
    let mut pruned = Vec::new();
    for &g in orig {
        if let Some(c) = counts.get_mut(&g) {
            if *c > 0 {
                *c -= 1;
                continue;
            }
        }
        pruned.push(g);
    }
    pruned
}

/// Extracts surviving vs pruned split-atom and cut-divisor features strictly from a kernel-checked `Tree`.
pub fn extract_tree_features(goal: &Goal, tree: &Tree) -> TreeTraceFeatures {
    let orig_nodes = count_tree_nodes(tree);
    let Some(comp) = compress_tree_for_trace(goal, tree) else {
        return TreeTraceFeatures {
            goal_name: goal.name.clone(),
            kernel_checked: false,
            surviving_splits: Vec::new(),
            pruned_splits: Vec::new(),
            surviving_cut_divisors: Vec::new(),
            pruned_cut_divisors: Vec::new(),
            original_nodes: orig_nodes,
            compressed_nodes: 0,
        };
    };
    let (orig_splits, orig_cuts) = collect_tree_splits_and_cuts(tree);
    let (surv_splits, surv_cuts) = collect_tree_splits_and_cuts(&comp);
    let pruned_splits = multiset_diff_splits(&orig_splits, &surv_splits);
    let pruned_cuts = multiset_diff_cuts(&orig_cuts, &surv_cuts);
    TreeTraceFeatures {
        goal_name: goal.name.clone(),
        kernel_checked: true,
        surviving_splits: surv_splits,
        pruned_splits,
        surviving_cut_divisors: surv_cuts,
        pruned_cut_divisors: pruned_cuts,
        original_nodes: orig_nodes,
        compressed_nodes: count_tree_nodes(&comp),
    }
}

/// Extracts split-atom and cut-divisor features strictly from a kernel-verified `DagCert`.
pub fn extract_dag_cert_features(goal: &Goal, cert: &DagCert) -> TreeTraceFeatures {
    if !check_dag_goal(goal, cert) {
        return TreeTraceFeatures {
            goal_name: goal.name.clone(),
            kernel_checked: false,
            surviving_splits: Vec::new(),
            pruned_splits: Vec::new(),
            surviving_cut_divisors: Vec::new(),
            pruned_cut_divisors: Vec::new(),
            original_nodes: cert.nodes.len(),
            compressed_nodes: 0,
        };
    }
    let mut reachable = HashSet::new();
    let mut stack = if cert.nodes.is_empty() {
        Vec::new()
    } else {
        vec![cert.nodes.len() - 1]
    };
    while let Some(idx) = stack.pop() {
        if !reachable.insert(idx) {
            continue;
        }
        if let Some(DagCertNode::Res { yes, no, .. }) = cert.nodes.get(idx) {
            stack.push(*yes);
            stack.push(*no);
        }
    }
    let mut surviving_splits = Vec::new();
    let mut pruned_splits = Vec::new();
    let mut surviving_cuts = Vec::new();
    let mut pruned_cuts = Vec::new();
    for (i, node) in cert.nodes.iter().enumerate() {
        let live = reachable.contains(&i);
        match node {
            DagCertNode::Res { pivot, .. } => {
                let f = classify_split_atom(pivot, None, None, false);
                if live {
                    surviving_splits.push(f);
                } else {
                    pruned_splits.push(f);
                }
            }
            DagCertNode::Leaf { leaf, .. } => {
                for st in leaf {
                    if let Step::Cut { g, .. } = *st {
                        if g > 1 {
                            if live {
                                surviving_cuts.push(g as u64);
                            } else {
                                pruned_cuts.push(g as u64);
                            }
                        }
                    }
                }
            }
        }
    }
    TreeTraceFeatures {
        goal_name: goal.name.clone(),
        kernel_checked: true,
        surviving_splits,
        pruned_splits,
        surviving_cut_divisors: surviving_cuts,
        pruned_cut_divisors: pruned_cuts,
        original_nodes: cert.nodes.len(),
        compressed_nodes: reachable.len(),
    }
}

// --- Candidate Feature Extraction from `Law` AST --------------------------------------------------------------------

pub fn key_arity_bucket_of(n: usize) -> KeyArityBucket {
    match n {
        0 => KeyArityBucket::K0,
        1 => KeyArityBucket::K1,
        2 => KeyArityBucket::K2,
        _ => KeyArityBucket::K3p,
    }
}

#[derive(Default)]
struct ExprStats {
    vars: HashSet<String>,
    maps: HashSet<String>,
    mod_divisor: Option<u64>,
    max_coef: i64,
    has_const: bool,
}

fn collect_expr_stats(e: &E, out: &mut ExprStats, scale: i64) {
    match e {
        E::Var { name } => {
            out.vars.insert(name.clone());
            if scale > out.max_coef {
                out.max_coef = scale;
            }
        }
        E::Const { value } => {
            if *value != 0 {
                out.has_const = true;
            }
        }
        E::Mul { k, a } => collect_expr_stats(a, out, scale.saturating_mul(*k as i64)),
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            collect_expr_stats(a, out, scale);
            collect_expr_stats(b, out, scale);
        }
        E::Proj { a, .. } => collect_expr_stats(a, out, scale),
        E::If { then, els, .. } => {
            collect_expr_stats(then, out, scale);
            collect_expr_stats(els, out, scale);
        }
        E::Get { map, key } => {
            if let Some(rest) = map.strip_prefix("mod$") {
                if let Ok(d) = rest.parse::<u64>() {
                    if d >= 2 {
                        out.mod_divisor = Some(d);
                    }
                }
            } else {
                out.maps.insert(map.clone());
                if scale > out.max_coef {
                    out.max_coef = scale;
                }
            }
            collect_expr_stats(key, out, 1);
        }
    }
}

fn collect_cond_stats(c: &C, out: &mut ExprStats) {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            collect_expr_stats(a, out, 1);
            collect_expr_stats(b, out, 1);
        }
        C::And { xs } | C::Or { xs } => {
            for ch in xs {
                collect_cond_stats(ch, out);
            }
        }
        C::Not { x } => collect_cond_stats(x, out),
        C::All { c, .. } => collect_cond_stats(c, out),
        C::Flag { .. } => {}
    }
}

fn is_simple_mode_cond(c: &C) -> bool {
    match c {
        C::Flag { .. } => true,
        C::Not { x } => is_simple_mode_cond(x),
        C::Eq { a, b } | C::Le { a, b } | C::Lt { a, b } => {
            let a_simple = matches!(**a, E::Var { .. } | E::Const { .. });
            let b_simple = matches!(**b, E::Var { .. } | E::Const { .. });
            a_simple && b_simple && (matches!(**a, E::Const { .. }) || matches!(**b, E::Const { .. }))
        }
        _ => false,
    }
}

fn unwrap_guard<'a>(c: &'a C, bound_keys: &HashSet<String>) -> (GuardTemplate, &'a C, Option<usize>) {
    if let C::Not { x } = c {
        if let C::And { xs } = &**x {
            if xs.len() >= 2 {
                return (GuardTemplate::None, c, Some(xs.len()));
            }
        }
    }
    if let C::Or { xs } = c {
        if xs.len() >= 2 {
            let premises = &xs[..xs.len() - 1];
            let body = &xs[xs.len() - 1];
            if premises.len() > 1 {
                return (GuardTemplate::Compound, body, None);
            }
            let p = &premises[0];
            if let C::Eq { a, b } = p {
                let a_key = matches!(&**a, E::Var { name } if bound_keys.contains(name));
                let b_key = matches!(&**b, E::Var { name } if bound_keys.contains(name));
                if a_key || b_key {
                    return (GuardTemplate::KeyNeq, body, None);
                }
            }
            if let C::Le { a, b } = p {
                if matches!(**a, E::Get { .. }) && matches!(**b, E::Const { value: 0 }) {
                    return (GuardTemplate::WrittenCell, body, None);
                }
            }
            if is_simple_mode_cond(p) {
                return (GuardTemplate::ModeEq, body, None);
            }
            return (GuardTemplate::LinearWhen, body, None);
        }
    }
    (GuardTemplate::None, c, None)
}

/// Extracts structural candidate features from a `Law` AST.
pub fn extract_law_candidate_features(law: &Law, machine: Option<&Machine>) -> CandidateFeatures {
    let mut bound_keys = HashSet::new();
    if let Some(ref k) = law.forall {
        bound_keys.insert(k.clone());
    }
    if let Some(ref ks) = law.keys {
        for k in ks {
            bound_keys.insert(k.clone());
        }
    }
    let key_arity = key_arity_bucket_of(bound_keys.len());
    let param_set: HashSet<&str> = machine
        .map(|m| m.params.iter().map(String::as_str).collect())
        .unwrap_or_default();

    let (guard, body, cube_len) = unwrap_guard(&law.holds, &bound_keys);

    if let Some(clen) = cube_len {
        if !bound_keys.is_empty() {
            return CandidateFeatures {
                shape: ComparisonShape::RelationalCube,
                key_arity,
                guard,
                term_count: clen,
                max_abs_coef: 1,
                has_param: false,
                has_const_offset: false,
                cut_divisor: None,
                cube_len: Some(clen),
            };
        }
    }

    if let C::Not { x } = body {
        if matches!(**x, C::Eq { .. } | C::And { .. }) {
            let mut stats = ExprStats {
                max_coef: 1,
                ..Default::default()
            };
            collect_cond_stats(x, &mut stats);
            if stats.maps.is_empty() && stats.has_const {
                return CandidateFeatures {
                    shape: ComparisonShape::UnreachableMode,
                    key_arity,
                    guard,
                    term_count: stats.vars.len().max(1),
                    max_abs_coef: stats.max_coef,
                    has_param: stats.vars.iter().any(|v| param_set.contains(v.as_str())),
                    has_const_offset: true,
                    cut_divisor: None,
                    cube_len: None,
                };
            }
        }
    }

    let mut stats = ExprStats {
        max_coef: 1,
        ..Default::default()
    };
    collect_cond_stats(body, &mut stats);
    let free_vars: Vec<&String> = stats
        .vars
        .iter()
        .filter(|v| !bound_keys.contains(*v))
        .collect();
    let has_param = free_vars.iter().any(|v| param_set.contains(v.as_str()));
    let non_param_vars = free_vars
        .iter()
        .filter(|v| !param_set.contains(v.as_str()))
        .count();

    let mut cut_divisor = stats.mod_divisor;
    let shape = if cut_divisor.is_some()
        || (law.some.as_ref().is_some_and(|s| !s.is_empty()) && stats.max_coef >= 2)
    {
        if cut_divisor.is_none() {
            cut_divisor = Some(stats.max_coef as u64);
        }
        ComparisonShape::ModRemainder
    } else if stats.maps.len() >= 2 {
        ComparisonShape::CellRelation
    } else if stats.maps.len() == 1 {
        ComparisonShape::CellBound
    } else if stats.max_coef >= 2 {
        ComparisonShape::ScaledLinear
    } else if free_vars.len() >= 3 {
        if free_vars.len() >= 4 {
            ComparisonShape::Sum3Plus
        } else {
            ComparisonShape::Sum2LeVar
        }
    } else if free_vars.len() == 2 {
        if has_param && non_param_vars == 1 {
            ComparisonShape::VarLeParam
        } else {
            ComparisonShape::VarLeVar
        }
    } else if free_vars.len() == 1 {
        if has_param {
            ComparisonShape::VarLeParam
        } else {
            ComparisonShape::VarLeConst
        }
    } else {
        ComparisonShape::UnreachableMode
    };

    CandidateFeatures {
        shape,
        key_arity,
        guard,
        term_count: (free_vars.len() + stats.maps.len()).max(1),
        max_abs_coef: stats.max_coef,
        has_param,
        has_const_offset: stats.has_const,
        cut_divisor,
        cube_len: None,
    }
}

// --- Proof-Trace Summary & Empirical-Bayes Distillation -------------------------------------------------------------

#[derive(Clone, Debug, Default)]
pub struct ProofTraceSummary {
    pub id: String,
    pub verified_goals: usize,
    pub rejected_goals: usize,
    pub surviving_candidates: Vec<CandidateFeatures>,
    pub wasted_candidates: Vec<CandidateFeatures>,
    pub surviving_splits: Vec<SplitAtomFeatures>,
    pub pruned_splits: Vec<SplitAtomFeatures>,
    pub surviving_cut_divisors: Vec<u64>,
    pub pruned_cut_divisors: Vec<u64>,
}

#[derive(Clone, Debug)]
pub struct DistillOptions {
    pub version: String,
    pub alpha: f64,
    pub candidate_scale: f64,
    pub candidate_cap: f64,
    pub split_max_init_act: f64,
    pub fit_split_sha256: Option<String>,
}

impl Default for DistillOptions {
    fn default() -> Self {
        Self {
            version: "reflex-distilled".to_string(),
            alpha: 2.0,
            candidate_scale: 1.0,
            candidate_cap: 45.0,
            split_max_init_act: 0.15,
            fit_split_sha256: None,
        }
    }
}

fn smoothed_log_odds(surv: usize, total_surv: usize, waste: usize, total_waste: usize, alpha: f64) -> f64 {
    if total_surv == 0 || total_waste == 0 {
        return 0.0;
    }
    let n = (surv + waste) as f64;
    if n <= 0.0 {
        return 0.0;
    }
    let q0 = ((total_surv as f64) / ((total_surv + total_waste) as f64)).clamp(1e-6, 1.0 - 1e-6);
    let q_hat = (((surv as f64) + alpha * q0) / (n + alpha)).clamp(1e-6, 1.0 - 1e-6);
    ((q_hat / (1.0 - q_hat)) / (q0 / (1.0 - q0))).ln()
}

fn clamp_int(x: f64, lo: f64, hi: f64) -> f64 {
    x.round().clamp(lo, hi)
}

/// Distills kernel-verified proof-trace summaries into a compact static `ProofReflexTable`.
pub fn distill_proof_reflex_table(
    traces: &[ProofTraceSummary],
    opts: &DistillOptions,
) -> ProofReflexTable {
    let alpha = opts.alpha.max(0.5);
    let base = ProofReflexTable::default_table();
    let mut surv_shape: HashMap<ComparisonShape, usize> = HashMap::new();
    let mut waste_shape: HashMap<ComparisonShape, usize> = HashMap::new();
    let mut surv_arity: HashMap<KeyArityBucket, usize> = HashMap::new();
    let mut waste_arity: HashMap<KeyArityBucket, usize> = HashMap::new();
    let mut surv_guard: HashMap<GuardTemplate, usize> = HashMap::new();
    let mut waste_guard: HashMap<GuardTemplate, usize> = HashMap::new();
    let mut surv_split: HashMap<SplitAtomKind, usize> = HashMap::new();
    let mut waste_split: HashMap<SplitAtomKind, usize> = HashMap::new();
    let mut surv_cuts: BTreeMap<u64, usize> = BTreeMap::new();
    let mut waste_cuts: BTreeMap<u64, usize> = BTreeMap::new();

    let (mut total_sc, mut total_wc) = (0usize, 0usize);
    let (mut surv_unit, mut waste_unit) = (0usize, 0usize);
    let (mut surv_param, mut waste_param) = (0usize, 0usize);
    let (mut surv_c2, mut waste_c2) = (0usize, 0usize);
    let (mut surv_c3, mut waste_c3) = (0usize, 0usize);
    let (mut total_ss, mut total_ws) = (0usize, 0usize);
    let (mut s_c0, mut w_c0, mut s_c1, mut w_c1, mut s_cl, mut w_cl) = (0, 0, 0, 0, 0, 0);
    let (mut s_tc, mut w_tc, mut s_mo, mut w_mo) = (0, 0, 0, 0);

    for tr in traces {
        for c in &tr.surviving_candidates {
            total_sc += 1;
            *surv_shape.entry(c.shape).or_insert(0) += 1;
            *surv_arity.entry(c.key_arity).or_insert(0) += 1;
            *surv_guard.entry(c.guard).or_insert(0) += 1;
            if c.max_abs_coef <= 1 {
                surv_unit += 1;
            }
            if c.has_param {
                surv_param += 1;
            }
            if c.cube_len == Some(2) {
                surv_c2 += 1;
            }
            if c.cube_len.is_some_and(|n| n >= 3) {
                surv_c3 += 1;
            }
            if let Some(d) = c.cut_divisor {
                if d >= 2 {
                    *surv_cuts.entry(d).or_insert(0) += 1;
                }
            }
        }
        for c in &tr.wasted_candidates {
            total_wc += 1;
            *waste_shape.entry(c.shape).or_insert(0) += 1;
            *waste_arity.entry(c.key_arity).or_insert(0) += 1;
            *waste_guard.entry(c.guard).or_insert(0) += 1;
            if c.max_abs_coef <= 1 {
                waste_unit += 1;
            }
            if c.has_param {
                waste_param += 1;
            }
            if c.cube_len == Some(2) {
                waste_c2 += 1;
            }
            if c.cube_len.is_some_and(|n| n >= 3) {
                waste_c3 += 1;
            }
            if let Some(d) = c.cut_divisor {
                if d >= 2 {
                    *waste_cuts.entry(d).or_insert(0) += 1;
                }
            }
        }
        for s in &tr.surviving_splits {
            total_ss += 1;
            *surv_split.entry(s.kind).or_insert(0) += 1;
            match s.const_bucket {
                0 => s_c0 += 1,
                1 => s_c1 += 1,
                3 => s_cl += 1,
                _ => {}
            }
            if s.has_term_col {
                s_tc += 1;
            }
            if s.has_monomial {
                s_mo += 1;
            }
        }
        for s in &tr.pruned_splits {
            total_ws += 1;
            *waste_split.entry(s.kind).or_insert(0) += 1;
            match s.const_bucket {
                0 => w_c0 += 1,
                1 => w_c1 += 1,
                3 => w_cl += 1,
                _ => {}
            }
            if s.has_term_col {
                w_tc += 1;
            }
            if s.has_monomial {
                w_mo += 1;
            }
        }
        for &g in &tr.surviving_cut_divisors {
            *surv_cuts.entry(g).or_insert(0) += 1;
        }
        for &g in &tr.pruned_cut_divisors {
            *waste_cuts.entry(g).or_insert(0) += 1;
        }
    }

    let sw = |k: ComparisonShape| {
        clamp_int(
            base.shape_weights.get(k) * 0.35
                + smoothed_log_odds(
                    *surv_shape.get(&k).unwrap_or(&0),
                    total_sc,
                    *waste_shape.get(&k).unwrap_or(&0),
                    total_wc,
                    alpha,
                ) * 12.0,
            -24.0,
            24.0,
        )
    };
    let aw = |k: KeyArityBucket| {
        clamp_int(
            base.key_arity_weights.get(k) * 0.35
                + smoothed_log_odds(
                    *surv_arity.get(&k).unwrap_or(&0),
                    total_sc,
                    *waste_arity.get(&k).unwrap_or(&0),
                    total_wc,
                    alpha,
                ) * 8.0,
            -14.0,
            14.0,
        )
    };
    let gw = |k: GuardTemplate| {
        clamp_int(
            base.guard_weights.get(k) * 0.35
                + smoothed_log_odds(
                    *surv_guard.get(&k).unwrap_or(&0),
                    total_sc,
                    *waste_guard.get(&k).unwrap_or(&0),
                    total_wc,
                    alpha,
                ) * 10.0,
            -16.0,
            16.0,
        )
    };
    let spw = |k: SplitAtomKind| {
        let s = *surv_split.get(&k).unwrap_or(&0);
        let w = *waste_split.get(&k).unwrap_or(&0);
        let freq = if total_ss > 0 {
            (s as f64 + 0.5) / (total_ss as f64 + 5.0)
        } else {
            0.1
        };
        let contrast = if total_ws > 0 {
            smoothed_log_odds(s, total_ss, w, total_ws, alpha)
        } else {
            0.0
        };
        clamp_int(
            base.split_kind_weights.get(k) * 0.4 + (freq * 60.0).min(18.0) + contrast * 6.0,
            0.0,
            32.0,
        )
    };

    let mut cut_divisor_weights = BTreeMap::new();
    let total_surv_cuts: usize = surv_cuts.values().sum();
    let total_waste_cuts: usize = waste_cuts.values().sum();
    let mut divs: Vec<u64> = surv_cuts
        .keys()
        .chain(waste_cuts.keys())
        .copied()
        .collect();
    divs.sort_unstable();
    divs.dedup();
    for g in divs.into_iter().take(8) {
        let s = *surv_cuts.get(&g).unwrap_or(&0);
        let w = *waste_cuts.get(&g).unwrap_or(&0);
        let lo = smoothed_log_odds(s, total_surv_cuts, w, total_waste_cuts, alpha);
        let weight = clamp_int(lo * 8.0 + if s > 0 { 4.0 } else { 0.0 }, -12.0, 16.0);
        if weight != 0.0 {
            cut_divisor_weights.insert(g.to_string(), weight);
        }
    }
    if cut_divisor_weights.is_empty() {
        cut_divisor_weights.insert("2".to_string(), 8.0);
        cut_divisor_weights.insert("4".to_string(), 4.0);
    }

    ProofReflexTable {
        schema: PROOF_REFLEX_SCHEMA.to_string(),
        version: opts.version.clone(),
        enabled: true,
        candidate_scale: opts.candidate_scale,
        candidate_cap: opts.candidate_cap,
        split_max_init_act: opts.split_max_init_act.clamp(0.0, 0.45),
        shape_weights: ShapeWeights {
            var_le_const: sw(ComparisonShape::VarLeConst),
            var_le_param: sw(ComparisonShape::VarLeParam),
            var_le_var: sw(ComparisonShape::VarLeVar),
            sum2_le_var: sw(ComparisonShape::Sum2LeVar),
            sum3_plus: sw(ComparisonShape::Sum3Plus),
            scaled_linear: sw(ComparisonShape::ScaledLinear),
            cell_bound: sw(ComparisonShape::CellBound),
            cell_relation: sw(ComparisonShape::CellRelation),
            relational_cube: sw(ComparisonShape::RelationalCube),
            mod_remainder: sw(ComparisonShape::ModRemainder),
            unreachable_mode: sw(ComparisonShape::UnreachableMode),
        },
        key_arity_weights: KeyArityWeights {
            k0: aw(KeyArityBucket::K0),
            k1: aw(KeyArityBucket::K1),
            k2: aw(KeyArityBucket::K2),
            k3p: aw(KeyArityBucket::K3p),
        },
        guard_weights: GuardWeights {
            none: gw(GuardTemplate::None),
            mode_eq: gw(GuardTemplate::ModeEq),
            key_neq: gw(GuardTemplate::KeyNeq),
            written_cell: gw(GuardTemplate::WrittenCell),
            linear_when: gw(GuardTemplate::LinearWhen),
            compound: gw(GuardTemplate::Compound),
        },
        cut_divisor_weights,
        candidate_tuning: CandidateTuning {
            unit_coef_bonus: clamp_int(
                4.0 + smoothed_log_odds(surv_unit, total_sc, waste_unit, total_wc, alpha) * 4.0,
                0.0,
                12.0,
            ),
            param_bound_bonus: clamp_int(
                3.0 + smoothed_log_odds(surv_param, total_sc, waste_param, total_wc, alpha) * 4.0,
                0.0,
                10.0,
            ),
            mirror_pair_bonus: base.candidate_tuning.mirror_pair_bonus,
            term_penalty_per_extra: base.candidate_tuning.term_penalty_per_extra,
            cube_len2_bonus: clamp_int(
                6.0 + smoothed_log_odds(surv_c2, total_sc, waste_c2, total_wc, alpha) * 4.0,
                0.0,
                14.0,
            ),
            cube_len3_penalty: clamp_int(
                3.0 - smoothed_log_odds(surv_c3, total_sc, waste_c3, total_wc, alpha) * 4.0,
                0.0,
                12.0,
            ),
        },
        split_kind_weights: SplitKindWeights {
            unary_zero: spw(SplitAtomKind::UnaryZero),
            unary_bound: spw(SplitAtomKind::UnaryBound),
            binary_diff: spw(SplitAtomKind::BinaryDiff),
            binary_key_diff: spw(SplitAtomKind::BinaryKeyDiff),
            binary_sum: spw(SplitAtomKind::BinarySum),
            multi_var: spw(SplitAtomKind::MultiVar),
            scaled_split: spw(SplitAtomKind::ScaledSplit),
            term_col: spw(SplitAtomKind::TermCol),
            map_cell: spw(SplitAtomKind::MapCell),
            monomial: spw(SplitAtomKind::Monomial),
        },
        split_tuning: SplitTuning {
            const_zero_bonus: clamp_int(
                4.0 + smoothed_log_odds(s_c0, total_ss, w_c0, total_ws, alpha) * 4.0,
                0.0,
                10.0,
            ),
            const_one_bonus: clamp_int(
                3.0 + smoothed_log_odds(s_c1, total_ss, w_c1, total_ws, alpha) * 4.0,
                0.0,
                8.0,
            ),
            large_const_penalty: clamp_int(
                4.0 - smoothed_log_odds(s_cl, total_ss, w_cl, total_ws, alpha) * 4.0,
                0.0,
                10.0,
            ),
            term_col_penalty: clamp_int(
                4.0 - smoothed_log_odds(s_tc, total_ss, w_tc, total_ws, alpha) * 4.0,
                0.0,
                10.0,
            ),
            monomial_penalty: clamp_int(
                8.0 - smoothed_log_odds(s_mo, total_ss, w_mo, total_ws, alpha) * 4.0,
                0.0,
                14.0,
            ),
        },
        protocol_tuning: None,
        provenance: Some(ProofReflexProvenance {
            fit_split_sha256: opts.fit_split_sha256.clone(),
            traces_used: Some(traces.len()),
            surviving_helpers: Some(total_sc),
            wasted_candidates: Some(total_wc),
            surviving_splits: Some(total_ss),
            pruned_splits: Some(total_ws),
        }),
    }
}

// --- Scoring Functions ----------------------------------------------------------------------------------------------

/// Scores structural candidate features into `[-table.candidate_cap, +table.candidate_cap]`.
pub fn score_candidate_features(feat: &CandidateFeatures, table: &ProofReflexTable) -> i64 {
    if !table.enabled || table.candidate_scale <= 0.0 || table.candidate_cap <= 0.0 {
        return 0;
    }
    let mut s = table.shape_weights.get(feat.shape)
        + table.key_arity_weights.get(feat.key_arity)
        + table.guard_weights.get(feat.guard);
    if feat.max_abs_coef <= 1 {
        s += table.candidate_tuning.unit_coef_bonus;
    }
    if feat.has_param {
        s += table.candidate_tuning.param_bound_bonus;
    }
    if feat.term_count > 2 {
        s -= ((feat.term_count - 2) as f64) * table.candidate_tuning.term_penalty_per_extra;
    }
    if feat.cube_len == Some(2) {
        s += table.candidate_tuning.cube_len2_bonus;
    } else if feat.cube_len.is_some_and(|n| n >= 3) {
        s -= table.candidate_tuning.cube_len3_penalty;
    }
    if let Some(d) = feat.cut_divisor {
        if let Some(&w) = table.cut_divisor_weights.get(&d.to_string()) {
            s += w;
        }
    }
    let scaled = (s * table.candidate_scale).round();
    scaled.clamp(-table.candidate_cap, table.candidate_cap) as i64
}

/// Scores a `Law` candidate directly using the supplied or active `ProofReflexTable`.
pub fn score_law_candidate(law: &Law, machine: Option<&Machine>, table: &ProofReflexTable) -> i64 {
    if !table.enabled || table.candidate_scale <= 0.0 || table.candidate_cap <= 0.0 {
        return 0;
    }
    score_candidate_features(&extract_law_candidate_features(law, machine), table)
}

#[cfg(test)]
mod tests {
    use super::*;
    use gdp_wired_ir::{Lin, RuleBuilder, when};
    use gdp_wired_kernel::obligations;
    use gdp_wired_solver::{ProveOptions, ProveOutcome, grow};

    #[test]
    fn sha256_matches_fips_180_4_vectors() {
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn table_json_round_trip_and_hash_stability() {
        let t = ProofReflexTable::default_table();
        let canon = canonical_table_json(&t);
        let parsed = parse_proof_reflex_table(&canon).expect("canonical JSON must parse");
        assert_eq!(proof_reflex_table_hash(&t), proof_reflex_table_hash(&parsed));
        // Pinned 1:1 cross-language SHA-256 matching core/proof-reflex.ts::DEFAULT_PROOF_REFLEX_TABLE
        assert_eq!(
            proof_reflex_table_hash(&t),
            "bde05878c66277801e0390e3d0efdf380e1a1fd8f5e3ab2633497352357c303f"
        );
        // Baseline SHA-256 stays immutable for continuous lineage.csv compatibility
        assert_eq!(
            proof_reflex_table_hash(&ProofReflexTable::baseline()),
            "fc3d1def353226b02f461866b77ce96e8997d5030f9e044ba9cd9c832e953065"
        );
        assert_eq!(score_candidate_features(&CandidateFeatures {
            shape: ComparisonShape::Sum2LeVar,
            key_arity: KeyArityBucket::K0,
            guard: GuardTemplate::None,
            term_count: 3,
            max_abs_coef: 1,
            has_param: false,
            has_const_offset: false,
            cut_divisor: None,
            cube_len: None,
        }, &ProofReflexTable::baseline()), 0);
    }

    #[test]
    fn extracts_kernel_checked_tree_features_and_refuses_bogus_proof() {
        let mut r = RuleBuilder::new("reflex_pool");
        let cap = r.param("cap");
        let op = r.input("op");
        let in_use = r.state("in_use", 0);
        let acq = r.state("acq", 0);
        let rel = r.state("rel", 0);
        let got = op.eq_to(0).and(in_use.lt(&cap));
        let back = op.eq_to(1).and(in_use.gt(0));
        r.set_state(&in_use, when(got.clone(), in_use.clone() + 1, when(back.clone(), in_use.clone() - 1, in_use.clone())));
        r.set_state(&acq, when(got, acq.clone() + 1, acq.clone()));
        r.set_state(&rel, when(back, rel.clone() + 1, rel.clone()));
        let l1 = r.law("rel_le_acq", rel.at_most(&acq));
        let l2 = r.law("sum_le_acq", (in_use + rel).at_most(&acq));
        let m = r.build();
        let goals = obligations(&m, &[l1.clone(), l2.clone()], &Default::default(), None).unwrap();
        let mut popts = ProveOptions::default();
        let mut verified = 0;
        let mut splits = Vec::new();
        for g in &goals {
            let ProveOutcome::Proved { tree } = grow(g, &mut popts) else {
                panic!("goal {} must prove", g.name);
            };
            let tf = extract_tree_features(g, &tree);
            assert!(tf.kernel_checked);
            verified += 1;
            splits.extend(tf.surviving_splits);
        }
        assert!(verified >= 2);
        assert!(!splits.is_empty());

        // Bogus empty leaf must be rejected by the kernel gate!
        let bogus = Tree::Leaf {
            leaf: Vec::new(),
            squares: None,
            products: None,
        };
        let bad_tf = extract_tree_features(&goals[0], &bogus);
        assert!(!bad_tf.kernel_checked);
        assert!(bad_tf.surviving_splits.is_empty());

        // Distill from the trace and verify scores favor conservation laws over scaled guarded ones
        let trace = ProofTraceSummary {
            id: "pool".to_string(),
            verified_goals: verified,
            rejected_goals: 0,
            surviving_candidates: vec![extract_law_candidate_features(&l2, Some(&m))],
            wasted_candidates: vec![extract_law_candidate_features(
                &Law::new("wasted", C::implies(C::le(E::var("acq"), E::konst(99)), C::le(E::mul(5, E::var("rel")), E::konst(50)))),
                Some(&m),
            )],
            surviving_splits: splits,
            pruned_splits: Vec::new(),
            surviving_cut_divisors: vec![2],
            pruned_cut_divisors: Vec::new(),
        };
        let distilled = distill_proof_reflex_table(&[trace], &DistillOptions::default());
        assert!(distilled.enabled);
        let good_score = score_law_candidate(&l2, Some(&m), &distilled);
        let bad_law = Law::new("bad_scaled", C::implies(C::le(E::var("acq"), E::konst(99)), C::le(E::mul(5, E::var("rel")), E::konst(50))));
        let bad_score = score_law_candidate(&bad_law, Some(&m), &distilled);
        assert!(good_score > bad_score, "expected {good_score} > {bad_score}");

        // Split scorer stays strictly in [0, split_max_init_act] (< 1.0)
        let lin_zero = Lin::v("x");
        let s = score_split_atom_with(&lin_zero, None, None, false, &distilled.to_split_config());
        assert!(s >= 0.0 && s <= distilled.split_max_init_act);
    }
}
