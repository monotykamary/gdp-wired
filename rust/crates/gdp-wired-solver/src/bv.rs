//! Fixed-width Bit-Vector (`1..=64` bits) Tseitin Bit-Blaster & RUP-Certifying CDCL SAT Prover.
//!
//! SOUNDNESS INVARIANT (zero solver trust):
//! - Nothing in the CDCL solver is trusted.
//! - `prove_bv_law` NEVER returns `BvVerdict::Proven` unless
//!   `gdp_wired_kernel::rup::check_rup(&cnf, &proof)` independently verifies the RUP/DRAT
//!   refutation proof!
//! - On SAT, every counterexample is checked BOTH against the CNF via
//!   `gdp_wired_kernel::rup::check_sat_model(&cnf, &model)` AND independently evaluated on the
//!   original `BvExpr`/`BvCond` via `eval_bv_cond` to confirm whether it violated the claim or
//!   triggered a runtime trap (overflow or division by zero).

use gdp_wired_ir::WorkBudget;
use gdp_wired_kernel::rup::{Clause, Lit as RupLit, RupProof, RupStep, check_rup, check_sat_model};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap};

// =================================================================================================
// Public AST: BvExpr, BvCond, Concrete Values, CNF Bundle, Verdicts
// =================================================================================================

/// Fixed-width bit-vector expression (`width` in `1..=64`).
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum BvExpr {
    Var {
        name: String,
        width: u8,
    },
    Const {
        value: u64,
        width: u8,
    },
    Add(Box<BvExpr>, Box<BvExpr>),
    Sub(Box<BvExpr>, Box<BvExpr>),
    Mul(Box<BvExpr>, Box<BvExpr>),
    UDiv(Box<BvExpr>, Box<BvExpr>),
    URem(Box<BvExpr>, Box<BvExpr>),
    CheckedAdd(Box<BvExpr>, Box<BvExpr>),
    CheckedSub(Box<BvExpr>, Box<BvExpr>),
    CheckedMul(Box<BvExpr>, Box<BvExpr>),
    BitAnd(Box<BvExpr>, Box<BvExpr>),
    BitOr(Box<BvExpr>, Box<BvExpr>),
    BitXor(Box<BvExpr>, Box<BvExpr>),
    BitNot(Box<BvExpr>),
    Shl(Box<BvExpr>, Box<BvExpr>),
    LShr(Box<BvExpr>, Box<BvExpr>),
    AShr(Box<BvExpr>, Box<BvExpr>),
    /// Zero-extend `expr` to target `width` (`expr.width() <= width <= 64`).
    ZeroExt {
        expr: Box<BvExpr>,
        width: u8,
    },
    /// Sign-extend `expr` to target `width` (`expr.width() <= width <= 64`).
    SignExt {
        expr: Box<BvExpr>,
        width: u8,
    },
    /// Inclusive bit slice `expr[hi:lo]` (`lo <= hi < expr.width()`); width = `hi - lo + 1`.
    Extract {
        expr: Box<BvExpr>,
        hi: u8,
        lo: u8,
    },
    Ite {
        cond: Box<BvCond>,
        then: Box<BvExpr>,
        els: Box<BvExpr>,
    },
}

/// Boolean bit-vector condition with explicit trapping semantics.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum BvCond {
    True,
    False,
    Eq(Box<BvExpr>, Box<BvExpr>),
    Ne(Box<BvExpr>, Box<BvExpr>),
    ULt(Box<BvExpr>, Box<BvExpr>),
    ULe(Box<BvExpr>, Box<BvExpr>),
    UGt(Box<BvExpr>, Box<BvExpr>),
    UGe(Box<BvExpr>, Box<BvExpr>),
    SLt(Box<BvExpr>, Box<BvExpr>),
    SLe(Box<BvExpr>, Box<BvExpr>),
    SGt(Box<BvExpr>, Box<BvExpr>),
    SGe(Box<BvExpr>, Box<BvExpr>),
    And(Box<BvCond>, Box<BvCond>),
    Or(Box<BvCond>, Box<BvCond>),
    Not(Box<BvCond>),
    Implies(Box<BvCond>, Box<BvCond>),
    /// Asserts that evaluating `expr` does not trap (overflow / underflow / div-by-zero).
    NoOverflow(Box<BvExpr>),
}

impl BvExpr {
    pub fn var(name: impl Into<String>, width: u8) -> Self {
        Self::Var {
            name: name.into(),
            width,
        }
    }
    pub fn konst(value: u64, width: u8) -> Self {
        Self::Const { value, width }
    }
    pub fn u8_var(name: impl Into<String>) -> Self {
        Self::var(name, 8)
    }
    pub fn u16_var(name: impl Into<String>) -> Self {
        Self::var(name, 16)
    }
    pub fn u32_var(name: impl Into<String>) -> Self {
        Self::var(name, 32)
    }
    pub fn u64_var(name: impl Into<String>) -> Self {
        Self::var(name, 64)
    }
    #[allow(clippy::should_implement_trait)]
    pub fn add(a: BvExpr, b: BvExpr) -> Self {
        Self::Add(Box::new(a), Box::new(b))
    }
    #[allow(clippy::should_implement_trait)]
    pub fn sub(a: BvExpr, b: BvExpr) -> Self {
        Self::Sub(Box::new(a), Box::new(b))
    }
    #[allow(clippy::should_implement_trait)]
    pub fn mul(a: BvExpr, b: BvExpr) -> Self {
        Self::Mul(Box::new(a), Box::new(b))
    }
    pub fn udiv(a: BvExpr, b: BvExpr) -> Self {
        Self::UDiv(Box::new(a), Box::new(b))
    }
    pub fn urem(a: BvExpr, b: BvExpr) -> Self {
        Self::URem(Box::new(a), Box::new(b))
    }
    pub fn checked_add(a: BvExpr, b: BvExpr) -> Self {
        Self::CheckedAdd(Box::new(a), Box::new(b))
    }
    pub fn checked_sub(a: BvExpr, b: BvExpr) -> Self {
        Self::CheckedSub(Box::new(a), Box::new(b))
    }
    pub fn checked_mul(a: BvExpr, b: BvExpr) -> Self {
        Self::CheckedMul(Box::new(a), Box::new(b))
    }
    pub fn bit_and(a: BvExpr, b: BvExpr) -> Self {
        Self::BitAnd(Box::new(a), Box::new(b))
    }
    pub fn bit_or(a: BvExpr, b: BvExpr) -> Self {
        Self::BitOr(Box::new(a), Box::new(b))
    }
    pub fn bit_xor(a: BvExpr, b: BvExpr) -> Self {
        Self::BitXor(Box::new(a), Box::new(b))
    }
    pub fn bit_not(a: BvExpr) -> Self {
        Self::BitNot(Box::new(a))
    }
    #[allow(clippy::should_implement_trait)]
    pub fn shl(a: BvExpr, b: BvExpr) -> Self {
        Self::Shl(Box::new(a), Box::new(b))
    }
    pub fn lshr(a: BvExpr, b: BvExpr) -> Self {
        Self::LShr(Box::new(a), Box::new(b))
    }
    pub fn ashr(a: BvExpr, b: BvExpr) -> Self {
        Self::AShr(Box::new(a), Box::new(b))
    }
    pub fn zero_ext(expr: BvExpr, width: u8) -> Self {
        Self::ZeroExt {
            expr: Box::new(expr),
            width,
        }
    }
    pub fn sign_ext(expr: BvExpr, width: u8) -> Self {
        Self::SignExt {
            expr: Box::new(expr),
            width,
        }
    }
    pub fn extract(expr: BvExpr, hi: u8, lo: u8) -> Self {
        Self::Extract {
            expr: Box::new(expr),
            hi,
            lo,
        }
    }
    pub fn ite(cond: BvCond, then: BvExpr, els: BvExpr) -> Self {
        Self::Ite {
            cond: Box::new(cond),
            then: Box::new(then),
            els: Box::new(els),
        }
    }
}

impl BvCond {
    pub fn eq(a: BvExpr, b: BvExpr) -> Self {
        Self::Eq(Box::new(a), Box::new(b))
    }
    pub fn ne(a: BvExpr, b: BvExpr) -> Self {
        Self::Ne(Box::new(a), Box::new(b))
    }
    pub fn ult(a: BvExpr, b: BvExpr) -> Self {
        Self::ULt(Box::new(a), Box::new(b))
    }
    pub fn ule(a: BvExpr, b: BvExpr) -> Self {
        Self::ULe(Box::new(a), Box::new(b))
    }
    pub fn ugt(a: BvExpr, b: BvExpr) -> Self {
        Self::UGt(Box::new(a), Box::new(b))
    }
    pub fn uge(a: BvExpr, b: BvExpr) -> Self {
        Self::UGe(Box::new(a), Box::new(b))
    }
    pub fn slt(a: BvExpr, b: BvExpr) -> Self {
        Self::SLt(Box::new(a), Box::new(b))
    }
    pub fn sle(a: BvExpr, b: BvExpr) -> Self {
        Self::SLe(Box::new(a), Box::new(b))
    }
    pub fn sgt(a: BvExpr, b: BvExpr) -> Self {
        Self::SGt(Box::new(a), Box::new(b))
    }
    pub fn sge(a: BvExpr, b: BvExpr) -> Self {
        Self::SGe(Box::new(a), Box::new(b))
    }
    pub fn and(a: BvCond, b: BvCond) -> Self {
        Self::And(Box::new(a), Box::new(b))
    }
    pub fn or(a: BvCond, b: BvCond) -> Self {
        Self::Or(Box::new(a), Box::new(b))
    }
    #[allow(clippy::should_implement_trait)]
    pub fn not(a: BvCond) -> Self {
        Self::Not(Box::new(a))
    }
    pub fn implies(a: BvCond, b: BvCond) -> Self {
        Self::Implies(Box::new(a), Box::new(b))
    }
    pub fn no_overflow(expr: BvExpr) -> Self {
        Self::NoOverflow(Box::new(expr))
    }
}

/// Concrete evaluation result for a `BvExpr`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BvVal {
    pub value: u64,
    pub width: u8,
    pub trapped: bool,
}

/// Concrete evaluation result for a `BvCond`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BvBoolVal {
    pub value: bool,
    pub trapped: bool,
}

/// Bit-blasted CNF encoding of the negated claim obligation, with variable-to-DIMACS-bit map.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BvCnf {
    pub cnf: Vec<Clause>,
    pub num_vars: usize,
    /// Maps each BV variable name to `(width, dimacs_var_ids_lsb_first)`.
    pub var_bits: BTreeMap<String, (u8, Vec<usize>)>,
}

/// Verdict returned by [`prove_bv_law`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum BvVerdict {
    /// Claim proven valid for all bit-vector inputs, and its RUP proof was independently
    /// verified by `gdp_wired_kernel::rup::check_rup` (`checked == true`).
    Proven {
        checked: bool,
        clauses: usize,
        rup_steps: usize,
        proof: RupProof,
    },
    /// Concrete counterexample verified against both the CNF (`check_sat_model`) and the
    /// reference concrete bit-vector evaluator (`eval_bv_cond`).
    Counterexample {
        inputs: BTreeMap<String, u64>,
        trapped: bool,
        reason: String,
    },
    /// Solver could not conclude (budget exhausted or invalid widths/types).
    Unknown { why: String },
}

/// Result of the internal CDCL SAT solver.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SatResult {
    Sat(Vec<bool>),
    Unsat(RupProof),
    Unknown(String),
}

// =================================================================================================
// Width Validation & Concrete Bit-Vector Evaluator
// =================================================================================================

#[inline]
pub fn bv_mask(width: u8) -> u64 {
    debug_assert!((1..=64).contains(&width));
    if width == 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    }
}

#[inline]
fn to_signed(val: u64, width: u8) -> i64 {
    let shift = 64 - width;
    ((val << shift) as i64) >> shift
}

fn validate_width(width: u8, ctx: &str) -> Result<u8, String> {
    if (1..=64).contains(&width) {
        Ok(width)
    } else {
        Err(format!("{ctx}: invalid bit-vector width {width} (expected 1..=64)"))
    }
}

fn validate_expr_widths(
    expr: &BvExpr,
    vars: &mut BTreeMap<String, u8>,
) -> Result<u8, String> {
    match expr {
        BvExpr::Var { name, width } => {
            let w = validate_width(*width, &format!("Var({name})"))?;
            if let Some(&prev) = vars.get(name) {
                if prev != w {
                    return Err(format!(
                        "variable `{name}` used with conflicting widths {prev} and {w}"
                    ));
                }
            } else {
                vars.insert(name.clone(), w);
            }
            Ok(w)
        }
        BvExpr::Const { width, .. } => validate_width(*width, "Const"),
        BvExpr::Add(a, b)
        | BvExpr::Sub(a, b)
        | BvExpr::Mul(a, b)
        | BvExpr::UDiv(a, b)
        | BvExpr::URem(a, b)
        | BvExpr::CheckedAdd(a, b)
        | BvExpr::CheckedSub(a, b)
        | BvExpr::CheckedMul(a, b)
        | BvExpr::BitAnd(a, b)
        | BvExpr::BitOr(a, b)
        | BvExpr::BitXor(a, b)
        | BvExpr::Shl(a, b)
        | BvExpr::LShr(a, b)
        | BvExpr::AShr(a, b) => {
            let wa = validate_expr_widths(a, vars)?;
            let wb = validate_expr_widths(b, vars)?;
            if wa != wb {
                return Err(format!("binary BV op width mismatch: {wa} vs {wb}"));
            }
            Ok(wa)
        }
        BvExpr::BitNot(a) => validate_expr_widths(a, vars),
        BvExpr::ZeroExt { expr, width } => {
            let src = validate_expr_widths(expr, vars)?;
            let dst = validate_width(*width, "ZeroExt")?;
            if dst < src {
                return Err(format!("ZeroExt target width {dst} < source width {src}"));
            }
            Ok(dst)
        }
        BvExpr::SignExt { expr, width } => {
            let src = validate_expr_widths(expr, vars)?;
            let dst = validate_width(*width, "SignExt")?;
            if dst < src {
                return Err(format!("SignExt target width {dst} < source width {src}"));
            }
            Ok(dst)
        }
        BvExpr::Extract { expr, hi, lo } => {
            let src = validate_expr_widths(expr, vars)?;
            if lo > hi || *hi >= src {
                return Err(format!(
                    "Extract [{hi}:{lo}] out of bounds for width {src}"
                ));
            }
            Ok(hi - lo + 1)
        }
        BvExpr::Ite { cond, then, els } => {
            validate_cond_widths(cond, vars)?;
            let wt = validate_expr_widths(then, vars)?;
            let we = validate_expr_widths(els, vars)?;
            if wt != we {
                return Err(format!("Ite branch width mismatch: {wt} vs {we}"));
            }
            Ok(wt)
        }
    }
}

fn validate_cond_widths(
    cond: &BvCond,
    vars: &mut BTreeMap<String, u8>,
) -> Result<(), String> {
    match cond {
        BvCond::True | BvCond::False => Ok(()),
        BvCond::Eq(a, b)
        | BvCond::Ne(a, b)
        | BvCond::ULt(a, b)
        | BvCond::ULe(a, b)
        | BvCond::UGt(a, b)
        | BvCond::UGe(a, b)
        | BvCond::SLt(a, b)
        | BvCond::SLe(a, b)
        | BvCond::SGt(a, b)
        | BvCond::SGe(a, b) => {
            let wa = validate_expr_widths(a, vars)?;
            let wb = validate_expr_widths(b, vars)?;
            if wa != wb {
                return Err(format!("BV comparison width mismatch: {wa} vs {wb}"));
            }
            Ok(())
        }
        BvCond::And(a, b) | BvCond::Or(a, b) | BvCond::Implies(a, b) => {
            validate_cond_widths(a, vars)?;
            validate_cond_widths(b, vars)
        }
        BvCond::Not(a) => validate_cond_widths(a, vars),
        BvCond::NoOverflow(e) => {
            validate_expr_widths(e, vars)?;
            Ok(())
        }
    }
}

/// Independently evaluate a `BvExpr` under concrete input values `env`.
pub fn eval_bv_expr(expr: &BvExpr, env: &BTreeMap<String, u64>) -> Result<BvVal, String> {
    let mut vars = BTreeMap::new();
    validate_expr_widths(expr, &mut vars)?;
    eval_expr_inner(expr, env)
}

fn eval_expr_inner(expr: &BvExpr, env: &BTreeMap<String, u64>) -> Result<BvVal, String> {
    match expr {
        BvExpr::Var { name, width } => Ok(BvVal {
            value: env.get(name).copied().unwrap_or(0) & bv_mask(*width),
            width: *width,
            trapped: false,
        }),
        BvExpr::Const { value, width } => Ok(BvVal {
            value: *value & bv_mask(*width),
            width: *width,
            trapped: false,
        }),
        BvExpr::Add(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            let w = av.width;
            Ok(BvVal {
                value: av.value.wrapping_add(bv.value) & bv_mask(w),
                width: w,
                trapped: av.trapped || bv.trapped,
            })
        }
        BvExpr::Sub(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            let w = av.width;
            Ok(BvVal {
                value: av.value.wrapping_sub(bv.value) & bv_mask(w),
                width: w,
                trapped: av.trapped || bv.trapped,
            })
        }
        BvExpr::Mul(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            let w = av.width;
            Ok(BvVal {
                value: av.value.wrapping_mul(bv.value) & bv_mask(w),
                width: w,
                trapped: av.trapped || bv.trapped,
            })
        }
        BvExpr::CheckedAdd(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            let w = av.width;
            let sum = (av.value as u128) + (bv.value as u128);
            let m = bv_mask(w);
            let ovf = sum > (m as u128);
            Ok(BvVal {
                value: (sum as u64) & m,
                width: w,
                trapped: av.trapped || bv.trapped || ovf,
            })
        }
        BvExpr::CheckedSub(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            let w = av.width;
            let ovf = av.value < bv.value;
            Ok(BvVal {
                value: av.value.wrapping_sub(bv.value) & bv_mask(w),
                width: w,
                trapped: av.trapped || bv.trapped || ovf,
            })
        }
        BvExpr::CheckedMul(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            let w = av.width;
            let prod = (av.value as u128) * (bv.value as u128);
            let m = bv_mask(w);
            let ovf = prod > (m as u128);
            Ok(BvVal {
                value: (prod as u64) & m,
                width: w,
                trapped: av.trapped || bv.trapped || ovf,
            })
        }
        BvExpr::UDiv(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            let w = av.width;
            match av.value.checked_div(bv.value) {
                None => Ok(BvVal {
                    value: bv_mask(w),
                    width: w,
                    trapped: true,
                }),
                Some(q) => Ok(BvVal {
                    value: q,
                    width: w,
                    trapped: av.trapped || bv.trapped,
                }),
            }
        }
        BvExpr::URem(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            let w = av.width;
            if bv.value == 0 {
                Ok(BvVal {
                    value: av.value,
                    width: w,
                    trapped: true,
                })
            } else {
                Ok(BvVal {
                    value: av.value % bv.value,
                    width: w,
                    trapped: av.trapped || bv.trapped,
                })
            }
        }
        BvExpr::BitAnd(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            Ok(BvVal {
                value: av.value & bv.value,
                width: av.width,
                trapped: av.trapped || bv.trapped,
            })
        }
        BvExpr::BitOr(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            Ok(BvVal {
                value: av.value | bv.value,
                width: av.width,
                trapped: av.trapped || bv.trapped,
            })
        }
        BvExpr::BitXor(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            Ok(BvVal {
                value: av.value ^ bv.value,
                width: av.width,
                trapped: av.trapped || bv.trapped,
            })
        }
        BvExpr::BitNot(a) => {
            let av = eval_expr_inner(a, env)?;
            Ok(BvVal {
                value: (!av.value) & bv_mask(av.width),
                width: av.width,
                trapped: av.trapped,
            })
        }
        BvExpr::Shl(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            let w = av.width;
            let value = if bv.value >= w as u64 {
                0
            } else {
                (av.value << (bv.value as u32)) & bv_mask(w)
            };
            Ok(BvVal {
                value,
                width: w,
                trapped: av.trapped || bv.trapped,
            })
        }
        BvExpr::LShr(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            let w = av.width;
            let value = if bv.value >= w as u64 {
                0
            } else {
                av.value >> (bv.value as u32)
            };
            Ok(BvVal {
                value,
                width: w,
                trapped: av.trapped || bv.trapped,
            })
        }
        BvExpr::AShr(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            let w = av.width;
            let m = bv_mask(w);
            let s = to_signed(av.value, w);
            let value = if bv.value >= w as u64 {
                if s < 0 { m } else { 0 }
            } else {
                ((s >> (bv.value as u32)) as u64) & m
            };
            Ok(BvVal {
                value,
                width: w,
                trapped: av.trapped || bv.trapped,
            })
        }
        BvExpr::ZeroExt { expr, width } => {
            let av = eval_expr_inner(expr, env)?;
            Ok(BvVal {
                value: av.value,
                width: *width,
                trapped: av.trapped,
            })
        }
        BvExpr::SignExt { expr, width } => {
            let av = eval_expr_inner(expr, env)?;
            let sign = (av.value >> (av.width - 1)) & 1;
            let value = if sign == 1 && *width > av.width {
                av.value | (bv_mask(*width) & !bv_mask(av.width))
            } else {
                av.value
            };
            Ok(BvVal {
                value,
                width: *width,
                trapped: av.trapped,
            })
        }
        BvExpr::Extract { expr, hi, lo } => {
            let av = eval_expr_inner(expr, env)?;
            let out_w = hi - lo + 1;
            Ok(BvVal {
                value: (av.value >> lo) & bv_mask(out_w),
                width: out_w,
                trapped: av.trapped,
            })
        }
        BvExpr::Ite { cond, then, els } => {
            let cv = eval_cond_inner(cond, env)?;
            let branch = if cv.value {
                eval_expr_inner(then, env)?
            } else {
                eval_expr_inner(els, env)?
            };
            Ok(BvVal {
                value: branch.value,
                width: branch.width,
                trapped: cv.trapped || branch.trapped,
            })
        }
    }
}

/// Independently evaluate a `BvCond` under concrete input values `env`.
///
/// Boolean connectives (`And`, `Or`, `Implies`) use short-circuit trap semantics matching Rust
/// and CleverLang: e.g. in `a <= b => f(a, b)`, traps in `f(a, b)` do not fire when `a <= b` is
/// false. `NoOverflow(expr)` observes `!expr.trapped` without propagating `expr`'s trap.
pub fn eval_bv_cond(cond: &BvCond, env: &BTreeMap<String, u64>) -> Result<BvBoolVal, String> {
    let mut vars = BTreeMap::new();
    validate_cond_widths(cond, &mut vars)?;
    eval_cond_inner(cond, env)
}

fn eval_cond_inner(cond: &BvCond, env: &BTreeMap<String, u64>) -> Result<BvBoolVal, String> {
    match cond {
        BvCond::True => Ok(BvBoolVal {
            value: true,
            trapped: false,
        }),
        BvCond::False => Ok(BvBoolVal {
            value: false,
            trapped: false,
        }),
        BvCond::Eq(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            Ok(BvBoolVal {
                value: av.value == bv.value,
                trapped: av.trapped || bv.trapped,
            })
        }
        BvCond::Ne(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            Ok(BvBoolVal {
                value: av.value != bv.value,
                trapped: av.trapped || bv.trapped,
            })
        }
        BvCond::ULt(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            Ok(BvBoolVal {
                value: av.value < bv.value,
                trapped: av.trapped || bv.trapped,
            })
        }
        BvCond::ULe(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            Ok(BvBoolVal {
                value: av.value <= bv.value,
                trapped: av.trapped || bv.trapped,
            })
        }
        BvCond::UGt(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            Ok(BvBoolVal {
                value: av.value > bv.value,
                trapped: av.trapped || bv.trapped,
            })
        }
        BvCond::UGe(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            Ok(BvBoolVal {
                value: av.value >= bv.value,
                trapped: av.trapped || bv.trapped,
            })
        }
        BvCond::SLt(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            Ok(BvBoolVal {
                value: to_signed(av.value, av.width) < to_signed(bv.value, bv.width),
                trapped: av.trapped || bv.trapped,
            })
        }
        BvCond::SLe(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            Ok(BvBoolVal {
                value: to_signed(av.value, av.width) <= to_signed(bv.value, bv.width),
                trapped: av.trapped || bv.trapped,
            })
        }
        BvCond::SGt(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            Ok(BvBoolVal {
                value: to_signed(av.value, av.width) > to_signed(bv.value, bv.width),
                trapped: av.trapped || bv.trapped,
            })
        }
        BvCond::SGe(a, b) => {
            let av = eval_expr_inner(a, env)?;
            let bv = eval_expr_inner(b, env)?;
            Ok(BvBoolVal {
                value: to_signed(av.value, av.width) >= to_signed(bv.value, bv.width),
                trapped: av.trapped || bv.trapped,
            })
        }
        BvCond::And(a, b) => {
            let av = eval_cond_inner(a, env)?;
            if !av.value {
                Ok(BvBoolVal {
                    value: false,
                    trapped: av.trapped,
                })
            } else {
                let bv = eval_cond_inner(b, env)?;
                Ok(BvBoolVal {
                    value: bv.value,
                    trapped: av.trapped || bv.trapped,
                })
            }
        }
        BvCond::Or(a, b) => {
            let av = eval_cond_inner(a, env)?;
            if av.value {
                Ok(BvBoolVal {
                    value: true,
                    trapped: av.trapped,
                })
            } else {
                let bv = eval_cond_inner(b, env)?;
                Ok(BvBoolVal {
                    value: bv.value,
                    trapped: av.trapped || bv.trapped,
                })
            }
        }
        BvCond::Not(a) => {
            let av = eval_cond_inner(a, env)?;
            Ok(BvBoolVal {
                value: !av.value,
                trapped: av.trapped,
            })
        }
        BvCond::Implies(a, b) => {
            let av = eval_cond_inner(a, env)?;
            if !av.value {
                Ok(BvBoolVal {
                    value: true,
                    trapped: av.trapped,
                })
            } else {
                let bv = eval_cond_inner(b, env)?;
                Ok(BvBoolVal {
                    value: bv.value,
                    trapped: av.trapped || bv.trapped,
                })
            }
        }
        BvCond::NoOverflow(e) => {
            let ev = eval_expr_inner(e, env)?;
            Ok(BvBoolVal {
                value: !ev.trapped,
                trapped: false,
            })
        }
    }
}

// =================================================================================================
// Tseitin Bit-Blaster with Constant Folding & Gate-Level / AST-Level Structural Sharing (CSE)
// =================================================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Wire {
    Const(bool),
    Lit(RupLit),
}

impl Wire {
    #[inline]
    fn neg(self) -> Self {
        match self {
            Wire::Const(b) => Wire::Const(!b),
            Wire::Lit(l) => Wire::Lit(RupLit(-l.0)),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum GateKey {
    And(Wire, Wire),
    Xor(Wire, Wire),
    Maj(Wire, Wire, Wire),
    Xor3(Wire, Wire, Wire),
    Ite(Wire, Wire, Wire),
}

#[derive(Clone, Debug)]
struct BlastedVec {
    bits: Vec<Wire>,
    trap: Wire,
}

#[derive(Clone, Copy, Debug)]
struct BlastedCond {
    val: Wire,
    trap: Wire,
}

type DivCacheKey = (Vec<Wire>, Vec<Wire>);
type DivCacheVal = (Vec<Wire>, Vec<Wire>, Wire);

struct Blaster {
    next_var: usize,
    cnf: Vec<Clause>,
    var_bits: BTreeMap<String, (u8, Vec<usize>)>,
    gates: HashMap<GateKey, Wire>,
    expr_cache: HashMap<BvExpr, BlastedVec>,
    cond_cache: HashMap<BvCond, BlastedCond>,
    div_cache: HashMap<DivCacheKey, DivCacheVal>,
}

impl Blaster {
    fn new(declared_vars: &BTreeMap<String, u8>) -> Self {
        let mut b = Self {
            next_var: 1,
            cnf: Vec::new(),
            var_bits: BTreeMap::new(),
            gates: HashMap::new(),
            expr_cache: HashMap::new(),
            cond_cache: HashMap::new(),
            div_cache: HashMap::new(),
        };
        for (name, &width) in declared_vars {
            let mut ids = Vec::with_capacity(width as usize);
            for _ in 0..width {
                ids.push(b.fresh_var());
            }
            b.var_bits.insert(name.clone(), (width, ids));
        }
        b
    }

    #[inline]
    fn fresh_var(&mut self) -> usize {
        let v = self.next_var;
        self.next_var += 1;
        v
    }

    #[inline]
    fn fresh_wire(&mut self) -> Wire {
        let v = self.fresh_var();
        Wire::Lit(RupLit(v as i32))
    }

    /// Emit a clause over `Wire`s, automatically dropping `Const(false)` and skipping clauses
    /// satisfied by `Const(true)`.
    fn emit_wires(&mut self, wires: &[Wire]) {
        let mut clause = Vec::with_capacity(wires.len());
        for &w in wires {
            match w {
                Wire::Const(true) => return,
                Wire::Const(false) => continue,
                Wire::Lit(l) => clause.push(l),
            }
        }
        self.cnf.push(clause);
    }

    fn mk_and(&mut self, a: Wire, b: Wire) -> Wire {
        if a == Wire::Const(false) || b == Wire::Const(false) || a == b.neg() {
            return Wire::Const(false);
        }
        if a == Wire::Const(true) {
            return b;
        }
        if b == Wire::Const(true) || a == b {
            return a;
        }
        let (x, y) = if a <= b { (a, b) } else { (b, a) };
        let key = GateKey::And(x, y);
        if let Some(&w) = self.gates.get(&key) {
            return w;
        }
        let z = self.fresh_wire();
        // z <-> (x & y)
        self.emit_wires(&[x, z.neg()]);
        self.emit_wires(&[y, z.neg()]);
        self.emit_wires(&[x.neg(), y.neg(), z]);
        self.gates.insert(key, z);
        z
    }

    #[inline]
    fn mk_or(&mut self, a: Wire, b: Wire) -> Wire {
        self.mk_and(a.neg(), b.neg()).neg()
    }

    fn mk_xor(&mut self, a: Wire, b: Wire) -> Wire {
        if a == Wire::Const(false) {
            return b;
        }
        if b == Wire::Const(false) {
            return a;
        }
        if a == Wire::Const(true) {
            return b.neg();
        }
        if b == Wire::Const(true) {
            return a.neg();
        }
        if a == b {
            return Wire::Const(false);
        }
        if a == b.neg() {
            return Wire::Const(true);
        }
        // Normalize polarity so xor(-x, y) shares with !xor(x, y)
        let (x, y) = if a <= b { (a, b) } else { (b, a) };
        let key = GateKey::Xor(x, y);
        if let Some(&w) = self.gates.get(&key) {
            return w;
        }
        let z = self.fresh_wire();
        self.emit_wires(&[x.neg(), y.neg(), z.neg()]);
        self.emit_wires(&[x, y, z.neg()]);
        self.emit_wires(&[x.neg(), y, z]);
        self.emit_wires(&[x, y.neg(), z]);
        self.gates.insert(key, z);
        z
    }

    fn mk_maj(&mut self, a: Wire, b: Wire, c: Wire) -> Wire {
        if a == Wire::Const(false) {
            return self.mk_and(b, c);
        }
        if b == Wire::Const(false) {
            return self.mk_and(a, c);
        }
        if c == Wire::Const(false) {
            return self.mk_and(a, b);
        }
        if a == Wire::Const(true) {
            return self.mk_or(b, c);
        }
        if b == Wire::Const(true) {
            return self.mk_or(a, c);
        }
        if c == Wire::Const(true) {
            return self.mk_or(a, b);
        }
        if a == b || a == c {
            return a;
        }
        if b == c {
            return b;
        }
        if a == b.neg() {
            return c;
        }
        if a == c.neg() {
            return b;
        }
        if b == c.neg() {
            return a;
        }
        let mut arr = [a, b, c];
        arr.sort();
        let key = GateKey::Maj(arr[0], arr[1], arr[2]);
        if let Some(&w) = self.gates.get(&key) {
            return w;
        }
        let [x, y, u] = arr;
        let z = self.fresh_wire();
        self.emit_wires(&[x.neg(), y.neg(), z]);
        self.emit_wires(&[x.neg(), u.neg(), z]);
        self.emit_wires(&[y.neg(), u.neg(), z]);
        self.emit_wires(&[x, y, z.neg()]);
        self.emit_wires(&[x, u, z.neg()]);
        self.emit_wires(&[y, u, z.neg()]);
        self.gates.insert(key, z);
        z
    }

    fn mk_xor3(&mut self, a: Wire, b: Wire, c: Wire) -> Wire {
        if a == Wire::Const(false) {
            return self.mk_xor(b, c);
        }
        if b == Wire::Const(false) {
            return self.mk_xor(a, c);
        }
        if c == Wire::Const(false) {
            return self.mk_xor(a, b);
        }
        if a == Wire::Const(true) {
            return self.mk_xor(b, c).neg();
        }
        if b == Wire::Const(true) {
            return self.mk_xor(a, c).neg();
        }
        if c == Wire::Const(true) {
            return self.mk_xor(a, b).neg();
        }
        if a == b {
            return c;
        }
        if a == c {
            return b;
        }
        if b == c {
            return a;
        }
        if a == b.neg() {
            return c.neg();
        }
        if a == c.neg() {
            return b.neg();
        }
        if b == c.neg() {
            return a.neg();
        }
        let mut arr = [a, b, c];
        arr.sort();
        let key = GateKey::Xor3(arr[0], arr[1], arr[2]);
        if let Some(&w) = self.gates.get(&key) {
            return w;
        }
        let [x, y, u] = arr;
        let z = self.fresh_wire();
        self.emit_wires(&[x, y, u, z.neg()]);
        self.emit_wires(&[x, y.neg(), u.neg(), z.neg()]);
        self.emit_wires(&[x.neg(), y, u.neg(), z.neg()]);
        self.emit_wires(&[x.neg(), y.neg(), u, z.neg()]);
        self.emit_wires(&[x.neg(), y.neg(), u.neg(), z]);
        self.emit_wires(&[x.neg(), y, u, z]);
        self.emit_wires(&[x, y.neg(), u, z]);
        self.emit_wires(&[x, y, u.neg(), z]);
        self.gates.insert(key, z);
        z
    }

    fn mk_ite(&mut self, c: Wire, t: Wire, e: Wire) -> Wire {
        if c == Wire::Const(true) {
            return t;
        }
        if c == Wire::Const(false) {
            return e;
        }
        if t == e {
            return t;
        }
        if t == Wire::Const(true) {
            return self.mk_or(c, e);
        }
        if t == Wire::Const(false) {
            return self.mk_and(c.neg(), e);
        }
        if e == Wire::Const(true) {
            return self.mk_or(c.neg(), t);
        }
        if e == Wire::Const(false) {
            return self.mk_and(c, t);
        }
        if t == e.neg() {
            return self.mk_xor(c.neg(), t);
        }
        let key = GateKey::Ite(c, t, e);
        if let Some(&w) = self.gates.get(&key) {
            return w;
        }
        let z = self.fresh_wire();
        self.emit_wires(&[c.neg(), t.neg(), z]);
        self.emit_wires(&[c.neg(), t, z.neg()]);
        self.emit_wires(&[c, e.neg(), z]);
        self.emit_wires(&[c, e, z.neg()]);
        // Redundant consensus clauses strengthen unit propagation across mux chains.
        self.emit_wires(&[t.neg(), e.neg(), z]);
        self.emit_wires(&[t, e, z.neg()]);
        self.gates.insert(key, z);
        z
    }

    fn const_bits(val: u64, width: usize) -> Vec<Wire> {
        (0..width)
            .map(|i| Wire::Const(((val >> i) & 1) == 1))
            .collect()
    }

    fn try_const_u64(bits: &[Wire]) -> Option<u64> {
        let mut out = 0u64;
        for (i, &w) in bits.iter().enumerate() {
            match w {
                Wire::Const(b) => {
                    if b {
                        out |= 1u64 << i;
                    }
                }
                Wire::Lit(_) => return None,
            }
        }
        Some(out)
    }

    fn or_all(&mut self, bits: &[Wire]) -> Wire {
        let mut acc = Wire::Const(false);
        for &w in bits {
            acc = self.mk_or(acc, w);
        }
        acc
    }

    fn and_all(&mut self, bits: &[Wire]) -> Wire {
        let mut acc = Wire::Const(true);
        for &w in bits {
            acc = self.mk_and(acc, w);
        }
        acc
    }

    /// Ripple-carry adder `a + b + cin -> (sum, cout)`.
    fn add_bits(&mut self, a: &[Wire], b: &[Wire], mut carry: Wire) -> (Vec<Wire>, Wire) {
        let w = a.len();
        let mut sum = Vec::with_capacity(w);
        for i in 0..w {
            let s = self.mk_xor3(a[i], b[i], carry);
            carry = self.mk_maj(a[i], b[i], carry);
            sum.push(s);
        }
        (sum, carry)
    }

    /// Unsigned `<` via majority carry chain (0 sum bits needed).
    fn ult_bits(&mut self, a: &[Wire], b: &[Wire]) -> Wire {
        let mut lt = Wire::Const(false);
        for i in 0..a.len() {
            lt = self.mk_maj(a[i].neg(), b[i], lt);
        }
        lt
    }

    /// Unsigned `<=` via majority carry chain (shares gates identically with `CheckedSub(b, a)`!).
    fn ule_bits(&mut self, a: &[Wire], b: &[Wire]) -> Wire {
        let mut le = Wire::Const(true);
        for i in 0..a.len() {
            le = self.mk_maj(a[i].neg(), b[i], le);
        }
        le
    }

    /// Signed `<` by flipping MSB of both operands and running `ult_bits`.
    fn slt_bits(&mut self, a: &[Wire], b: &[Wire]) -> Wire {
        let mut fa = a.to_vec();
        let mut fb = b.to_vec();
        if let (Some(la), Some(lb)) = (fa.last_mut(), fb.last_mut()) {
            *la = la.neg();
            *lb = lb.neg();
        }
        self.ult_bits(&fa, &fb)
    }

    /// Signed `<=` by flipping MSB of both operands and running `ule_bits`.
    fn sle_bits(&mut self, a: &[Wire], b: &[Wire]) -> Wire {
        let mut fa = a.to_vec();
        let mut fb = b.to_vec();
        if let (Some(la), Some(lb)) = (fa.last_mut(), fb.last_mut()) {
            *la = la.neg();
            *lb = lb.neg();
        }
        self.ule_bits(&fa, &fb)
    }

    fn eq_bits(&mut self, a: &[Wire], b: &[Wire]) -> Wire {
        let mut xeq = Vec::with_capacity(a.len());
        for i in 0..a.len() {
            xeq.push(self.mk_xor(a[i], b[i]).neg());
        }
        self.and_all(&xeq)
    }

    /// Multiply `a * b` (width `w`). If `track_ovf`, also computes unsigned overflow bit.
    fn mul_bits(&mut self, a: &[Wire], b: &[Wire], track_ovf: bool) -> (Vec<Wire>, Wire) {
        let w = a.len();
        let mut acc = vec![Wire::Const(false); w];
        let mut ovf = Wire::Const(false);
        for i in 0..w {
            if b[i] == Wire::Const(false) {
                continue;
            }
            if track_ovf {
                for &aj in &a[(w - i)..w] {
                    let hi = self.mk_and(aj, b[i]);
                    ovf = self.mk_or(ovf, hi);
                }
            }
            let mut partial = vec![Wire::Const(false); w];
            for k in i..w {
                partial[k] = self.mk_and(a[k - i], b[i]);
            }
            let (sum, cout) = self.add_bits(&acc, &partial, Wire::Const(false));
            acc = sum;
            if track_ovf {
                ovf = self.mk_or(ovf, cout);
            }
        }
        (acc, ovf)
    }

    /// Unsigned division & remainder `(q, r, div_by_zero)`:
    /// - Fast path for constant `0` and constant power-of-two `2^k` (zero extra clauses!).
    /// - General restoring binary division circuit matching `eval_bv_expr` bit-for-bit
    ///   (including `b == 0 => q = all_ones, r = a, div_by_zero = true`).
    fn udiv_urem_bits(&mut self, a: &[Wire], b: &[Wire]) -> (Vec<Wire>, Vec<Wire>, Wire) {
        let w = a.len();
        if let Some(bv) = Self::try_const_u64(b) {
            if bv == 0 {
                return (vec![Wire::Const(true); w], a.to_vec(), Wire::Const(true));
            }
            if bv.is_power_of_two() {
                let k = bv.trailing_zeros() as usize;
                let mut q = vec![Wire::Const(false); w];
                let q_len = w.saturating_sub(k);
                q[..q_len].copy_from_slice(&a[k..k + q_len]);
                let mut r = vec![Wire::Const(false); w];
                let r_len = k.min(w);
                r[..r_len].copy_from_slice(&a[..r_len]);
                return (q, r, Wire::Const(false));
            }
        }
        let cache_key = (a.to_vec(), b.to_vec());
        if let Some(hit) = self.div_cache.get(&cache_key) {
            return hit.clone();
        }
        let b_nonzero = self.or_all(b);
        let div_by_zero = b_nonzero.neg();
        let neg_b: Vec<Wire> = b.iter().map(|&bit| bit.neg()).collect();

        let mut rem = vec![Wire::Const(false); w];
        let mut q = vec![Wire::Const(false); w];
        for i in (0..w).rev() {
            // rem_shift = (rem << 1) | a[i] (width w; bit w-1 of prior rem is always 0)
            let mut rem_shift = Vec::with_capacity(w);
            rem_shift.push(a[i]);
            rem_shift.extend_from_slice(&rem[..w - 1]);

            let (diff, ge) = self.add_bits(&rem_shift, &neg_b, Wire::Const(true));
            q[i] = ge;
            for j in 0..w {
                rem[j] = self.mk_ite(ge, diff[j], rem_shift[j]);
            }
        }
        let res = (q, rem, div_by_zero);
        self.div_cache.insert(cache_key, res.clone());
        res
    }

    /// Logical left shift, logical right shift, or arithmetic right shift via barrel shifter.
    fn shift_bits(&mut self, a: &[Wire], b: &[Wire], right: bool, arith: bool) -> Vec<Wire> {
        let w = a.len();
        let fill = if right && arith {
            a[w - 1]
        } else {
            Wire::Const(false)
        };
        if let Some(amt) = Self::try_const_u64(b) {
            if amt >= w as u64 {
                return vec![fill; w];
            }
            let s = amt as usize;
            let mut out = vec![fill; w];
            if right {
                out[..(w - s)].copy_from_slice(&a[s..w]);
            } else {
                out[s..w].copy_from_slice(&a[..(w - s)]);
            }
            return out;
        }
        let mut cur = a.to_vec();
        let mut stage = 0usize;
        while (1usize << stage) < w {
            let step = 1usize << stage;
            let sel = b[stage];
            if sel != Wire::Const(false) {
                let mut next = Vec::with_capacity(w);
                for i in 0..w {
                    let shifted = if right {
                        if i + step < w { cur[i + step] } else { fill }
                    } else if i >= step {
                        cur[i - step]
                    } else {
                        Wire::Const(false)
                    };
                    next.push(self.mk_ite(sel, shifted, cur[i]));
                }
                cur = next;
            }
            stage += 1;
        }
        // Out-of-range check: b >= w (exact for arbitrary widths 1..=64).
        let w_const = Self::const_bits(w as u64, w);
        let in_range = if w == 64 {
            // Any bit >= 6 set means b >= 64
            self.or_all(&b[6..]).neg()
        } else {
            self.ult_bits(b, &w_const)
        };
        let mut out = Vec::with_capacity(w);
        for &ci in &cur {
            out.push(self.mk_ite(in_range, ci, fill));
        }
        out
    }

    fn blast_expr(&mut self, expr: &BvExpr) -> BlastedVec {
        if let Some(hit) = self.expr_cache.get(expr) {
            return hit.clone();
        }
        let res = match expr {
            BvExpr::Var { name, .. } => {
                let (_, ids) = &self.var_bits[name];
                let bits = ids.iter().map(|&v| Wire::Lit(RupLit(v as i32))).collect();
                BlastedVec {
                    bits,
                    trap: Wire::Const(false),
                }
            }
            BvExpr::Const { value, width } => BlastedVec {
                bits: Self::const_bits(*value & bv_mask(*width), *width as usize),
                trap: Wire::Const(false),
            },
            BvExpr::Add(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                let (bits, _) = self.add_bits(&av.bits, &bv.bits, Wire::Const(false));
                let trap = self.mk_or(av.trap, bv.trap);
                BlastedVec { bits, trap }
            }
            BvExpr::Sub(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                let neg_b: Vec<Wire> = bv.bits.iter().map(|&w| w.neg()).collect();
                let (bits, _) = self.add_bits(&av.bits, &neg_b, Wire::Const(true));
                let trap = self.mk_or(av.trap, bv.trap);
                BlastedVec { bits, trap }
            }
            BvExpr::Mul(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                let (bits, _) = self.mul_bits(&av.bits, &bv.bits, false);
                let trap = self.mk_or(av.trap, bv.trap);
                BlastedVec { bits, trap }
            }
            BvExpr::CheckedAdd(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                let (bits, cout) = self.add_bits(&av.bits, &bv.bits, Wire::Const(false));
                let t1 = self.mk_or(av.trap, bv.trap);
                let trap = self.mk_or(t1, cout);
                BlastedVec { bits, trap }
            }
            BvExpr::CheckedSub(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                let neg_b: Vec<Wire> = bv.bits.iter().map(|&w| w.neg()).collect();
                let (bits, cout) = self.add_bits(&av.bits, &neg_b, Wire::Const(true));
                let underflow = cout.neg();
                let t1 = self.mk_or(av.trap, bv.trap);
                let trap = self.mk_or(t1, underflow);
                BlastedVec { bits, trap }
            }
            BvExpr::CheckedMul(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                let (bits, ovf) = self.mul_bits(&av.bits, &bv.bits, true);
                let t1 = self.mk_or(av.trap, bv.trap);
                let trap = self.mk_or(t1, ovf);
                BlastedVec { bits, trap }
            }
            BvExpr::UDiv(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                let (q, _, dbz) = self.udiv_urem_bits(&av.bits, &bv.bits);
                let t1 = self.mk_or(av.trap, bv.trap);
                let trap = self.mk_or(t1, dbz);
                BlastedVec { bits: q, trap }
            }
            BvExpr::URem(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                let (_, r, dbz) = self.udiv_urem_bits(&av.bits, &bv.bits);
                let t1 = self.mk_or(av.trap, bv.trap);
                let trap = self.mk_or(t1, dbz);
                BlastedVec { bits: r, trap }
            }
            BvExpr::BitAnd(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                let bits = av
                    .bits
                    .iter()
                    .zip(&bv.bits)
                    .map(|(&x, &y)| self.mk_and(x, y))
                    .collect();
                let trap = self.mk_or(av.trap, bv.trap);
                BlastedVec { bits, trap }
            }
            BvExpr::BitOr(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                let bits = av
                    .bits
                    .iter()
                    .zip(&bv.bits)
                    .map(|(&x, &y)| self.mk_or(x, y))
                    .collect();
                let trap = self.mk_or(av.trap, bv.trap);
                BlastedVec { bits, trap }
            }
            BvExpr::BitXor(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                let bits = av
                    .bits
                    .iter()
                    .zip(&bv.bits)
                    .map(|(&x, &y)| self.mk_xor(x, y))
                    .collect();
                let trap = self.mk_or(av.trap, bv.trap);
                BlastedVec { bits, trap }
            }
            BvExpr::BitNot(a) => {
                let av = self.blast_expr(a);
                let bits = av.bits.into_iter().map(Wire::neg).collect();
                BlastedVec {
                    bits,
                    trap: av.trap,
                }
            }
            BvExpr::Shl(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                let bits = self.shift_bits(&av.bits, &bv.bits, false, false);
                let trap = self.mk_or(av.trap, bv.trap);
                BlastedVec { bits, trap }
            }
            BvExpr::LShr(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                let bits = self.shift_bits(&av.bits, &bv.bits, true, false);
                let trap = self.mk_or(av.trap, bv.trap);
                BlastedVec { bits, trap }
            }
            BvExpr::AShr(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                let bits = self.shift_bits(&av.bits, &bv.bits, true, true);
                let trap = self.mk_or(av.trap, bv.trap);
                BlastedVec { bits, trap }
            }
            BvExpr::ZeroExt { expr, width } => {
                let mut av = self.blast_expr(expr);
                av.bits.resize(*width as usize, Wire::Const(false));
                av
            }
            BvExpr::SignExt { expr, width } => {
                let mut av = self.blast_expr(expr);
                let sign = *av.bits.last().expect("width >= 1");
                av.bits.resize(*width as usize, sign);
                av
            }
            BvExpr::Extract { expr, hi, lo } => {
                let av = self.blast_expr(expr);
                let bits = av.bits[(*lo as usize)..=(*hi as usize)].to_vec();
                BlastedVec {
                    bits,
                    trap: av.trap,
                }
            }
            BvExpr::Ite { cond, then, els } => {
                let cv = self.blast_cond(cond);
                let tv = self.blast_expr(then);
                let ev = self.blast_expr(els);
                let bits = tv
                    .bits
                    .iter()
                    .zip(&ev.bits)
                    .map(|(&t, &e)| self.mk_ite(cv.val, t, e))
                    .collect();
                let branch_trap = self.mk_ite(cv.val, tv.trap, ev.trap);
                let trap = self.mk_or(cv.trap, branch_trap);
                BlastedVec { bits, trap }
            }
        };
        self.expr_cache.insert(expr.clone(), res.clone());
        res
    }

    fn blast_cond(&mut self, cond: &BvCond) -> BlastedCond {
        if let Some(&hit) = self.cond_cache.get(cond) {
            return hit;
        }
        let res = match cond {
            BvCond::True => BlastedCond {
                val: Wire::Const(true),
                trap: Wire::Const(false),
            },
            BvCond::False => BlastedCond {
                val: Wire::Const(false),
                trap: Wire::Const(false),
            },
            BvCond::Eq(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                BlastedCond {
                    val: self.eq_bits(&av.bits, &bv.bits),
                    trap: self.mk_or(av.trap, bv.trap),
                }
            }
            BvCond::Ne(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                BlastedCond {
                    val: self.eq_bits(&av.bits, &bv.bits).neg(),
                    trap: self.mk_or(av.trap, bv.trap),
                }
            }
            BvCond::ULt(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                BlastedCond {
                    val: self.ult_bits(&av.bits, &bv.bits),
                    trap: self.mk_or(av.trap, bv.trap),
                }
            }
            BvCond::ULe(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                BlastedCond {
                    val: self.ule_bits(&av.bits, &bv.bits),
                    trap: self.mk_or(av.trap, bv.trap),
                }
            }
            BvCond::UGt(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                BlastedCond {
                    val: self.ult_bits(&bv.bits, &av.bits),
                    trap: self.mk_or(av.trap, bv.trap),
                }
            }
            BvCond::UGe(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                BlastedCond {
                    val: self.ule_bits(&bv.bits, &av.bits),
                    trap: self.mk_or(av.trap, bv.trap),
                }
            }
            BvCond::SLt(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                BlastedCond {
                    val: self.slt_bits(&av.bits, &bv.bits),
                    trap: self.mk_or(av.trap, bv.trap),
                }
            }
            BvCond::SLe(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                BlastedCond {
                    val: self.sle_bits(&av.bits, &bv.bits),
                    trap: self.mk_or(av.trap, bv.trap),
                }
            }
            BvCond::SGt(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                BlastedCond {
                    val: self.slt_bits(&bv.bits, &av.bits),
                    trap: self.mk_or(av.trap, bv.trap),
                }
            }
            BvCond::SGe(a, b) => {
                let av = self.blast_expr(a);
                let bv = self.blast_expr(b);
                BlastedCond {
                    val: self.sle_bits(&bv.bits, &av.bits),
                    trap: self.mk_or(av.trap, bv.trap),
                }
            }
            BvCond::And(a, b) => {
                let av = self.blast_cond(a);
                let bv = self.blast_cond(b);
                let val = self.mk_and(av.val, bv.val);
                let b_active_trap = self.mk_and(av.val, bv.trap);
                let trap = self.mk_or(av.trap, b_active_trap);
                BlastedCond { val, trap }
            }
            BvCond::Or(a, b) => {
                let av = self.blast_cond(a);
                let bv = self.blast_cond(b);
                let val = self.mk_or(av.val, bv.val);
                let b_active_trap = self.mk_and(av.val.neg(), bv.trap);
                let trap = self.mk_or(av.trap, b_active_trap);
                BlastedCond { val, trap }
            }
            BvCond::Not(a) => {
                let av = self.blast_cond(a);
                BlastedCond {
                    val: av.val.neg(),
                    trap: av.trap,
                }
            }
            BvCond::Implies(a, b) => {
                let av = self.blast_cond(a);
                let bv = self.blast_cond(b);
                let val = self.mk_or(av.val.neg(), bv.val);
                let b_active_trap = self.mk_and(av.val, bv.trap);
                let trap = self.mk_or(av.trap, b_active_trap);
                BlastedCond { val, trap }
            }
            BvCond::NoOverflow(e) => {
                let ev = self.blast_expr(e);
                BlastedCond {
                    val: ev.trap.neg(),
                    trap: Wire::Const(false),
                }
            }
        };
        self.cond_cache.insert(cond.clone(), res);
        res
    }
}

/// Bit-blast the **negation** of `claim` (plus trap obligation if `check_traps == true`) into CNF.
///
/// The resulting CNF is **UNSAT** iff `claim` holds (and never traps when `check_traps` is set)
/// for all bit-vector assignments, and **SAT** iff a counterexample exists.
pub fn blast_bv_claim(claim: &BvCond, check_traps: bool) -> Result<BvCnf, String> {
    let mut vars = BTreeMap::new();
    validate_cond_widths(claim, &mut vars)?;

    let mut blaster = Blaster::new(&vars);
    let bc = blaster.blast_cond(claim);

    // Assert negation of the obligation:
    // - check_traps == true:  not(val && !trap)  <=>  (!val || trap)
    // - check_traps == false: !val
    if check_traps {
        blaster.emit_wires(&[bc.val.neg(), bc.trap]);
    } else {
        blaster.emit_wires(&[bc.val.neg()]);
    }

    Ok(BvCnf {
        cnf: blaster.cnf,
        num_vars: blaster.next_var - 1,
        var_bits: blaster.var_bits,
    })
}

// =================================================================================================
// RUP-Certifying CDCL SAT Solver (2-WL, VSIDS Max-Heap, 1-UIP + Minimization, Phase Saving, Luby)
// =================================================================================================

#[inline]
fn cdcl_lit_index(lit: RupLit) -> usize {
    ((lit.0.unsigned_abs() as usize) << 1) | usize::from(lit.0 < 0)
}

fn luby(mut i: u64) -> u64 {
    let mut k = 1u32;
    loop {
        let p = (1u64 << k) - 1;
        if i == p {
            return 1u64 << (k - 1);
        }
        if i < p {
            i -= (1u64 << (k - 1)) - 1;
            k = 1;
        } else {
            k += 1;
        }
    }
}

struct VsidsHeap {
    heap: Vec<usize>,
    pos: Vec<usize>,
    activity: Vec<f64>,
    var_inc: f64,
    var_decay: f64,
}

impl VsidsHeap {
    fn new(num_vars: usize) -> Self {
        let mut h = Self {
            heap: Vec::with_capacity(num_vars),
            pos: vec![usize::MAX; num_vars + 1],
            activity: vec![0.0; num_vars + 1],
            var_inc: 1.0,
            var_decay: 0.95,
        };
        for v in 1..=num_vars {
            h.push(v);
        }
        h
    }

    #[inline]
    fn gt(&self, a: usize, b: usize) -> bool {
        let aa = self.activity[a];
        let ab = self.activity[b];
        aa > ab || (aa == ab && a < b)
    }

    fn sift_up(&mut self, mut i: usize) {
        let v = self.heap[i];
        while i > 0 {
            let p = (i - 1) >> 1;
            let pv = self.heap[p];
            if !self.gt(v, pv) {
                break;
            }
            self.heap[i] = pv;
            self.pos[pv] = i;
            i = p;
        }
        self.heap[i] = v;
        self.pos[v] = i;
    }

    fn sift_down(&mut self, mut i: usize) {
        let n = self.heap.len();
        let v = self.heap[i];
        loop {
            let l = (i << 1) + 1;
            if l >= n {
                break;
            }
            let r = l + 1;
            let best = if r < n && self.gt(self.heap[r], self.heap[l]) {
                r
            } else {
                l
            };
            let bv = self.heap[best];
            if !self.gt(bv, v) {
                break;
            }
            self.heap[i] = bv;
            self.pos[bv] = i;
            i = best;
        }
        self.heap[i] = v;
        self.pos[v] = i;
    }

    #[inline]
    fn push(&mut self, v: usize) {
        if self.pos[v] != usize::MAX {
            return;
        }
        let i = self.heap.len();
        self.heap.push(v);
        self.pos[v] = i;
        self.sift_up(i);
    }

    #[inline]
    fn pop(&mut self) -> Option<usize> {
        let top = *self.heap.first()?;
        self.pos[top] = usize::MAX;
        let last = self.heap.pop().expect("non-empty");
        if !self.heap.is_empty() {
            self.heap[0] = last;
            self.pos[last] = 0;
            self.sift_down(0);
        }
        Some(top)
    }

    fn bump(&mut self, v: usize) {
        self.activity[v] += self.var_inc;
        if self.activity[v] > 1e100 {
            for a in &mut self.activity {
                *a *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
        let p = self.pos[v];
        if p != usize::MAX {
            self.sift_up(p);
        }
    }

    #[inline]
    fn decay(&mut self) {
        self.var_inc /= self.var_decay;
    }
}

#[inline]
fn assign_lit_val(assign: &[i8], lit: RupLit) -> i8 {
    let v = assign[lit.0.unsigned_abs() as usize];
    if lit.0 > 0 { v } else { -v }
}

struct CdclSolver {
    num_vars: usize,
    clauses: Vec<Vec<RupLit>>,
    alive: Vec<bool>,
    lbd: Vec<u32>,
    clause_act: Vec<f64>,
    clause_inc: f64,
    orig_clauses: usize,
    active_learnts: usize,
    max_learnts: usize,
    watches: Vec<Vec<usize>>,
    assign: Vec<i8>,
    saved_phase: Vec<bool>,
    level: Vec<u32>,
    reason: Vec<Option<usize>>,
    trail: Vec<RupLit>,
    trail_lim: Vec<usize>,
    qhead: usize,
    seen: Vec<bool>,
    lbd_mark: Vec<u32>,
    lbd_epoch: u32,
    vsids: VsidsHeap,
    proof: RupProof,
    unsat: bool,
    prop_count: u64,
}

impl CdclSolver {
    fn new(cnf: &[Clause], num_vars: usize) -> Self {
        let mut s = Self {
            num_vars,
            clauses: Vec::with_capacity(cnf.len() + 256),
            alive: Vec::with_capacity(cnf.len() + 256),
            lbd: Vec::with_capacity(cnf.len() + 256),
            clause_act: Vec::with_capacity(cnf.len() + 256),
            clause_inc: 1.0,
            orig_clauses: 0,
            active_learnts: 0,
            max_learnts: 2_000,
            watches: vec![Vec::new(); (num_vars + 1) * 2],
            assign: vec![0; num_vars + 1],
            saved_phase: vec![false; num_vars + 1],
            level: vec![0; num_vars + 1],
            reason: vec![None; num_vars + 1],
            trail: Vec::with_capacity(num_vars),
            trail_lim: Vec::new(),
            qhead: 0,
            seen: vec![false; num_vars + 1],
            lbd_mark: vec![0; num_vars + 1],
            lbd_epoch: 0,
            vsids: VsidsHeap::new(num_vars),
            proof: RupProof::default(),
            unsat: false,
            prop_count: 0,
        };

        for raw in cnf {
            if s.unsat {
                break;
            }
            let mut cl = raw.clone();
            cl.sort_unstable_by_key(|l| (l.0.unsigned_abs(), l.0 < 0));
            cl.dedup();
            if cl.windows(2).any(|w| w[0].0 == -w[1].0) {
                continue; // tautology
            }
            match cl.len() {
                0 => {
                    s.unsat = true;
                }
                1 => {
                    if !s.enqueue(cl[0], None) {
                        s.unsat = true;
                    }
                }
                _ => {
                    s.attach_clause(cl, 0);
                }
            }
        }
        s.orig_clauses = s.clauses.len();
        s
    }

    #[inline]
    fn decision_level(&self) -> u32 {
        self.trail_lim.len() as u32
    }

    fn attach_clause(&mut self, cl: Vec<RupLit>, lbd: u32) -> usize {
        let cid = self.clauses.len();
        self.watches[cdcl_lit_index(cl[0])].push(cid);
        self.watches[cdcl_lit_index(cl[1])].push(cid);
        self.clauses.push(cl);
        self.alive.push(true);
        self.lbd.push(lbd);
        self.clause_act.push(0.0);
        cid
    }

    #[inline]
    fn enqueue(&mut self, lit: RupLit, reason: Option<usize>) -> bool {
        let v = lit.0.unsigned_abs() as usize;
        let want: i8 = if lit.0 > 0 { 1 } else { -1 };
        let cur = self.assign[v];
        if cur == want {
            true
        } else if cur == -want {
            false
        } else {
            self.assign[v] = want;
            self.saved_phase[v] = lit.0 > 0;
            self.level[v] = self.decision_level();
            self.reason[v] = reason;
            self.trail.push(lit);
            true
        }
    }

    fn backtrack(&mut self, target_level: u32) {
        if self.decision_level() <= target_level {
            return;
        }
        let cut = self.trail_lim[target_level as usize];
        while self.trail.len() > cut {
            let lit = self.trail.pop().expect("trail non-empty");
            let v = lit.0.unsigned_abs() as usize;
            self.assign[v] = 0;
            self.reason[v] = None;
            self.vsids.push(v);
        }
        self.trail_lim.truncate(target_level as usize);
        self.qhead = self.trail.len();
    }

    fn propagate(&mut self, budget: &mut WorkBudget) -> Option<usize> {
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            self.prop_count += 1;
            if (self.prop_count & 255) == 0 && !budget.charge(1) {
                return None;
            }
            let false_lit = RupLit(-p.0);
            let widx = cdcl_lit_index(false_lit);
            let mut list = std::mem::take(&mut self.watches[widx]);
            let mut i = 0;
            let mut j = 0;
            let mut confl = None;
            while i < list.len() {
                let cid = list[i];
                i += 1;
                if !self.alive[cid] {
                    continue;
                }
                let c = &mut self.clauses[cid];
                if c[0] == false_lit {
                    c.swap(0, 1);
                }
                let first = c[0];
                let fv = assign_lit_val(&self.assign, first);
                if fv == 1 {
                    list[j] = cid;
                    j += 1;
                    continue;
                }
                let mut moved = false;
                for k in 2..c.len() {
                    if assign_lit_val(&self.assign, c[k]) != -1 {
                        c.swap(1, k);
                        self.watches[cdcl_lit_index(c[1])].push(cid);
                        moved = true;
                        break;
                    }
                }
                if moved {
                    continue;
                }
                list[j] = cid;
                j += 1;
                if fv == -1 {
                    confl = Some(cid);
                    break;
                } else {
                    let ok = self.enqueue(first, Some(cid));
                    debug_assert!(ok);
                }
            }
            while i < list.len() {
                list[j] = list[i];
                i += 1;
                j += 1;
            }
            list.truncate(j);
            self.watches[widx] = list;
            if confl.is_some() {
                self.qhead = self.trail.len();
                return confl;
            }
        }
        None
    }

    fn bump_clause(&mut self, cid: usize) {
        if cid < self.orig_clauses {
            return;
        }
        self.clause_act[cid] += self.clause_inc;
        if self.clause_act[cid] > 1e20 {
            for a in &mut self.clause_act[self.orig_clauses..] {
                *a *= 1e-20;
            }
            self.clause_inc *= 1e-20;
        }
    }

    fn compute_lbd(&mut self, cl: &[RupLit]) -> u32 {
        self.lbd_epoch = self.lbd_epoch.wrapping_add(1);
        if self.lbd_epoch == 0 {
            self.lbd_mark.fill(0);
            self.lbd_epoch = 1;
        }
        let mut count = 0u32;
        for &lit in cl {
            let lvl = self.level[lit.0.unsigned_abs() as usize] as usize;
            if lvl < self.lbd_mark.len() && self.lbd_mark[lvl] != self.lbd_epoch {
                self.lbd_mark[lvl] = self.lbd_epoch;
                count += 1;
            }
        }
        count
    }

    /// 1-UIP conflict analysis with RUP-preserving local clause minimization.
    /// Returns `(learned_clause, backjump_level, lbd)`.
    fn analyze(&mut self, mut confl: usize) -> (Vec<RupLit>, u32, u32) {
        let cur_level = self.decision_level();
        let mut learnt: Vec<RupLit> = vec![RupLit(1)]; // placeholder for 1-UIP
        let mut counter: usize = 0;
        let mut idx = self.trail.len();
        let mut p: Option<RupLit> = None;
        let mut to_clear: Vec<usize> = Vec::new();

        loop {
            self.bump_clause(confl);
            let start = if p.is_some() { 1 } else { 0 };
            let cl_len = self.clauses[confl].len();
            for i in start..cl_len {
                let q = self.clauses[confl][i];
                let v = q.0.unsigned_abs() as usize;
                if !self.seen[v] && self.level[v] > 0 {
                    self.seen[v] = true;
                    to_clear.push(v);
                    self.vsids.bump(v);
                    if self.level[v] == cur_level {
                        counter += 1;
                    } else {
                        learnt.push(q);
                    }
                }
            }
            loop {
                idx -= 1;
                let lit = self.trail[idx];
                let v = lit.0.unsigned_abs() as usize;
                if self.seen[v] {
                    p = Some(lit);
                    self.seen[v] = false;
                    counter -= 1;
                    break;
                }
            }
            if counter == 0 {
                break;
            }
            let pv = p.expect("uip step").0.unsigned_abs() as usize;
            confl = self.reason[pv].expect("non-decision at cur_level must have reason");
        }

        let uip = p.expect("1-UIP must exist");
        learnt[0] = RupLit(-uip.0);

        // Local self-subsuming minimization (keeps `self.seen` intact for DAG soundness & RUP).
        let mut write = 1;
        for read in 1..learnt.len() {
            let q = learnt[read];
            let v = q.0.unsigned_abs() as usize;
            let redundant = if let Some(rcid) = self.reason[v] {
                self.clauses[rcid][1..].iter().all(|&r| {
                    let rv = r.0.unsigned_abs() as usize;
                    self.level[rv] == 0 || self.seen[rv]
                })
            } else {
                false
            };
            if !redundant {
                learnt[write] = q;
                write += 1;
            }
        }
        learnt.truncate(write);

        for v in to_clear {
            self.seen[v] = false;
        }

        let bt_level = if learnt.len() == 1 {
            0
        } else {
            let mut max_idx = 1;
            let mut max_lvl = self.level[learnt[1].0.unsigned_abs() as usize];
            for (i, &lit) in learnt.iter().enumerate().skip(2) {
                let l = self.level[lit.0.unsigned_abs() as usize];
                if l > max_lvl {
                    max_lvl = l;
                    max_idx = i;
                }
            }
            learnt.swap(1, max_idx);
            max_lvl
        };

        let lbd = self.compute_lbd(&learnt);
        self.vsids.decay();
        self.clause_inc /= 0.999;
        (learnt, bt_level, lbd)
    }

    /// Reduce learned clause database at decision level 0, emitting `RupStep::Delete` for every
    /// deleted clause so `check_rup` benefits from deletion too.
    fn reduce_db(&mut self) {
        debug_assert_eq!(self.decision_level(), 0);
        let mut locked = vec![false; self.clauses.len()];
        for &lit in &self.trail {
            let v = lit.0.unsigned_abs() as usize;
            if let Some(rcid) = self.reason[v] {
                locked[rcid] = true;
            }
        }
        let mut candidates: Vec<usize> = (self.orig_clauses..self.clauses.len())
            .filter(|&cid| {
                self.alive[cid]
                    && !locked[cid]
                    && self.clauses[cid].len() > 2
                    && self.lbd[cid] > 2
            })
            .collect();
        candidates.sort_by(|&a, &b| {
            self.lbd[b]
                .cmp(&self.lbd[a])
                .then_with(|| {
                    self.clause_act[a]
                        .partial_cmp(&self.clause_act[b])
                        .unwrap_or(std::cmp::Ordering::Equal)
                })
        });
        let kill_n = candidates.len() / 2;
        for &cid in &candidates[..kill_n] {
            self.alive[cid] = false;
            self.active_learnts = self.active_learnts.saturating_sub(1);
            self.proof.steps.push(RupStep::Delete(self.clauses[cid].clone()));
        }
        self.max_learnts = (self.max_learnts * 11 / 10).max(self.active_learnts + 500);
    }

    fn pick_decision(&mut self) -> Option<RupLit> {
        while let Some(v) = self.vsids.pop() {
            if self.assign[v] == 0 {
                let lit = if self.saved_phase[v] {
                    RupLit(v as i32)
                } else {
                    RupLit(-(v as i32))
                };
                return Some(lit);
            }
        }
        None
    }

    fn solve(mut self, budget: &mut WorkBudget) -> SatResult {
        if self.unsat {
            self.proof.steps.push(RupStep::Add(vec![]));
            return SatResult::Unsat(self.proof);
        }
        let mut restart_num: u64 = 1;
        let mut conflicts_until_restart: u64 = 100 * luby(restart_num);

        loop {
            if budget.exhausted() {
                return SatResult::Unknown("work budget exhausted during BV SAT search".into());
            }
            if let Some(confl) = self.propagate(budget) {
                if !budget.charge(1) {
                    return SatResult::Unknown("work budget exhausted during BV SAT search".into());
                }
                if self.decision_level() == 0 {
                    self.proof.steps.push(RupStep::Add(vec![]));
                    return SatResult::Unsat(self.proof);
                }
                let (learnt, bt_level, lbd) = self.analyze(confl);
                self.backtrack(bt_level);
                self.proof.steps.push(RupStep::Add(learnt.clone()));
                if learnt.len() == 1 {
                    if !self.enqueue(learnt[0], None) {
                        self.proof.steps.push(RupStep::Add(vec![]));
                        return SatResult::Unsat(self.proof);
                    }
                } else {
                    let uip = learnt[0];
                    let cid = self.attach_clause(learnt, lbd);
                    self.active_learnts += 1;
                    let ok = self.enqueue(uip, Some(cid));
                    debug_assert!(ok);
                }
                conflicts_until_restart = conflicts_until_restart.saturating_sub(1);
                if conflicts_until_restart == 0 {
                    self.backtrack(0);
                    if self.active_learnts > self.max_learnts {
                        self.reduce_db();
                    }
                    restart_num += 1;
                    conflicts_until_restart = 100 * luby(restart_num);
                }
            } else {
                if budget.exhausted() {
                    return SatResult::Unknown("work budget exhausted during BV SAT search".into());
                }
                match self.pick_decision() {
                    Some(lit) => {
                        self.trail_lim.push(self.trail.len());
                        let ok = self.enqueue(lit, None);
                        debug_assert!(ok);
                    }
                    None => {
                        // All variables assigned without conflict -> SAT!
                        let mut model = vec![false; self.num_vars + 1];
                        for (v, slot) in model.iter_mut().enumerate().skip(1) {
                            *slot = self.assign[v] == 1;
                        }
                        return SatResult::Sat(model);
                    }
                }
            }
        }
    }
}

/// Run the RUP-certifying CDCL SAT solver directly on a DIMACS CNF.
pub fn solve_cnf_with_rup(cnf: &[Clause], budget: &mut WorkBudget) -> SatResult {
    let mut max_var: usize = 0;
    for clause in cnf {
        for &lit in clause {
            let Some(v) = lit.var() else {
                return SatResult::Unknown("invalid literal in CNF".into());
            };
            if v > max_var {
                max_var = v;
            }
        }
    }
    if max_var == 0 {
        return if cnf.is_empty() {
            SatResult::Sat(vec![false])
        } else {
            SatResult::Unsat(RupProof {
                steps: vec![RupStep::Add(vec![])],
            })
        };
    }
    CdclSolver::new(cnf, max_var).solve(budget)
}

// =================================================================================================
// Top-Level Bit-Vector Law Prover (Mandatory Kernel RUP & Concrete Counterexample Verification)
// =================================================================================================

/// Prove or refute a fixed-width bit-vector law `claim`.
///
/// - When `check_traps == true`, any reachable overflow, underflow, or division-by-zero inside an
///   evaluated expression causes the law to **fail** with `BvVerdict::Counterexample { trapped: true, .. }`.
/// - **Zero solver trust**: `BvVerdict::Proven` is ONLY returned after
///   `gdp_wired_kernel::rup::check_rup(&cnf, &proof)` returns `true`.
/// - **Verified counterexamples**: `BvVerdict::Counterexample` is ONLY returned after BOTH
///   `gdp_wired_kernel::rup::check_sat_model(&cnf, &model)` AND `eval_bv_cond(claim, &inputs)`
///   independently confirm the violation or trap.
pub fn prove_bv_law(
    name: &str,
    claim: &BvCond,
    check_traps: bool,
    budget: &mut WorkBudget,
) -> BvVerdict {
    let blasted = match blast_bv_claim(claim, check_traps) {
        Ok(b) => b,
        Err(why) => return BvVerdict::Unknown { why },
    };

    let solver = CdclSolver::new(&blasted.cnf, blasted.num_vars);
    match solver.solve(budget) {
        SatResult::Unsat(proof) => {
            // MANDATORY TRUSTED KERNEL VERIFICATION!
            if check_rup(&blasted.cnf, &proof) {
                BvVerdict::Proven {
                    checked: true,
                    clauses: blasted.cnf.len(),
                    rup_steps: proof.steps.len(),
                    proof,
                }
            } else {
                BvVerdict::Unknown {
                    why: format!(
                        "law `{name}`: RUP proof rejected by gdp-wired-kernel::rup::check_rup"
                    ),
                }
            }
        }
        SatResult::Sat(model) => {
            if !check_sat_model(&blasted.cnf, &model) {
                return BvVerdict::Unknown {
                    why: format!(
                        "law `{name}`: SAT assignment failed kernel check_sat_model"
                    ),
                };
            }
            let mut inputs = BTreeMap::new();
            for (var_name, (_, bit_ids)) in &blasted.var_bits {
                let mut val = 0u64;
                for (i, &dimacs_var) in bit_ids.iter().enumerate() {
                    if model.get(dimacs_var).copied().unwrap_or(false) {
                        val |= 1u64 << i;
                    }
                }
                inputs.insert(var_name.clone(), val);
            }
            match eval_bv_cond(claim, &inputs) {
                Ok(eval) => {
                    if check_traps && eval.trapped {
                        BvVerdict::Counterexample {
                            inputs,
                            trapped: true,
                            reason: format!(
                                "law `{name}` trapped (checked overflow/underflow or division by zero)"
                            ),
                        }
                    } else if !eval.value {
                        BvVerdict::Counterexample {
                            inputs,
                            trapped: eval.trapped,
                            reason: format!("law `{name}` evaluated to false"),
                        }
                    } else {
                        BvVerdict::Unknown {
                            why: format!(
                                "law `{name}`: SAT counterexample did not violate claim under concrete evaluator"
                            ),
                        }
                    }
                }
                Err(why) => BvVerdict::Unknown {
                    why: format!("law `{name}`: concrete evaluator error: {why}"),
                },
            }
        }
        SatResult::Unknown(why) => BvVerdict::Unknown {
            why: format!("law `{name}`: {why}"),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cleverlang_signature_safe_average_u32_proven_and_kernel_checked() {
        // Safe average: a + (b - a) / 2 with CheckedAdd & CheckedSub under precondition a <= b
        // Claim: a <= b => (a <= avg && avg <= b) with check_traps = true
        let a = BvExpr::u32_var("a");
        let b = BvExpr::u32_var("b");
        let diff = BvExpr::checked_sub(b.clone(), a.clone());
        let half = BvExpr::udiv(diff, BvExpr::konst(2, 32));
        let avg = BvExpr::checked_add(a.clone(), half);

        let claim = BvCond::implies(
            BvCond::ule(a.clone(), b.clone()),
            BvCond::and(BvCond::ule(a, avg.clone()), BvCond::ule(avg, b)),
        );

        let mut budget = WorkBudget::unlimited();
        let verdict = prove_bv_law("safe_average_u32", &claim, true, &mut budget);
        match verdict {
            BvVerdict::Proven {
                checked,
                clauses,
                rup_steps,
                proof,
            } => {
                assert!(checked);
                assert!(clauses > 0);
                assert!(rup_steps > 0);
                // Re-verify independently via kernel checker
                let blasted = blast_bv_claim(&claim, true).unwrap();
                assert!(check_rup(&blasted.cnf, &proof));
            }
            other => panic!("expected Proven for safe u32 average, got {other:?}"),
        }
    }

    #[test]
    fn cleverlang_signature_broken_average_u32_finds_overflow_trap_counterexample() {
        // Broken average: (a + b) / 2 with CheckedAdd under precondition a <= b
        let a = BvExpr::u32_var("a");
        let b = BvExpr::u32_var("b");
        let sum = BvExpr::checked_add(a.clone(), b.clone());
        let avg = BvExpr::udiv(sum, BvExpr::konst(2, 32));

        let claim = BvCond::implies(
            BvCond::ule(a.clone(), b.clone()),
            BvCond::and(BvCond::ule(a, avg.clone()), BvCond::ule(avg, b)),
        );

        let mut budget = WorkBudget::unlimited();
        let verdict = prove_bv_law("broken_average_u32", &claim, true, &mut budget);
        match verdict {
            BvVerdict::Counterexample {
                inputs,
                trapped,
                reason,
            } => {
                assert!(trapped, "expected overflow trap, got reason: {reason}");
                let av = inputs["a"];
                let bv = inputs["b"];
                assert!(av <= bv, "counterexample must satisfy precondition a <= b");
                assert!(
                    av + bv > (u32::MAX as u64),
                    "counterexample ({av}, {bv}) must overflow u32::MAX"
                );
                let ev = eval_bv_cond(&claim, &inputs).unwrap();
                assert!(ev.trapped);
            }
            other => panic!("expected Counterexample(trapped=true), got {other:?}"),
        }
    }

    #[test]
    fn bitwise_identity_x_and_y_plus_x_or_y_equals_x_plus_y_u16_and_u32() {
        for width in [16u8, 32u8] {
            let x = BvExpr::var("x", width);
            let y = BvExpr::var("y", width);
            let lhs = BvExpr::add(
                BvExpr::bit_and(x.clone(), y.clone()),
                BvExpr::bit_or(x.clone(), y.clone()),
            );
            let rhs = BvExpr::add(x, y);
            let claim = BvCond::eq(lhs, rhs);

            let mut budget = WorkBudget::unlimited();
            let verdict = prove_bv_law(
                &format!("bitwise_sum_identity_u{width}"),
                &claim,
                true,
                &mut budget,
            );
            match verdict {
                BvVerdict::Proven {
                    checked,
                    rup_steps,
                    proof,
                    ..
                } => {
                    assert!(checked);
                    assert!(rup_steps > 0);
                    let blasted = blast_bv_claim(&claim, true).unwrap();
                    assert!(check_rup(&blasted.cnf, &proof));
                }
                other => panic!("expected Proven for u{width} bitwise identity, got {other:?}"),
            }
        }
    }

    #[test]
    fn tampered_rup_proof_literal_is_rejected_by_kernel() {
        let x = BvExpr::u16_var("x");
        let y = BvExpr::u16_var("y");
        let lhs = BvExpr::add(
            BvExpr::bit_and(x.clone(), y.clone()),
            BvExpr::bit_or(x.clone(), y.clone()),
        );
        let rhs = BvExpr::add(x, y);
        let claim = BvCond::eq(lhs, rhs);

        let mut budget = WorkBudget::unlimited();
        let BvVerdict::Proven {
            checked: true,
            mut proof,
            ..
        } = prove_bv_law("tamper_target", &claim, true, &mut budget)
        else {
            panic!("expected Proven");
        };

        let blasted = blast_bv_claim(&claim, true).unwrap();
        assert!(check_rup(&blasted.cnf, &proof));

        // Tamper with a literal in the first non-empty Add step (flip its sign or set out of bounds)
        let mut mutated = false;
        for step_idx in 0..proof.steps.len() {
            let orig = match &proof.steps[step_idx] {
                RupStep::Add(cl) if !cl.is_empty() => cl[0],
                _ => continue,
            };
            if let RupStep::Add(cl) = &mut proof.steps[step_idx] {
                cl[0] = RupLit(-orig.0);
            }
            if !check_rup(&blasted.cnf, &proof) {
                mutated = true;
                break;
            }
            if let RupStep::Add(cl) = &mut proof.steps[step_idx] {
                cl[0] = RupLit((blasted.num_vars as i32) + 10);
            }
            if !check_rup(&blasted.cnf, &proof) {
                mutated = true;
                break;
            }
            if let RupStep::Add(cl) = &mut proof.steps[step_idx] {
                cl[0] = orig;
            }
        }
        assert!(mutated, "tampered proof must be rejected by check_rup");
        assert!(!check_rup(&blasted.cnf, &proof));
    }

    #[test]
    fn restoring_division_remainder_and_div_by_zero_trap() {
        // General restoring divider: for u8, b != 0 => (a / b) * b + (a % b) == a && (a % b) < b
        let a = BvExpr::u8_var("a");
        let b = BvExpr::u8_var("b");
        let zero = BvExpr::konst(0, 8);
        let q = BvExpr::udiv(a.clone(), b.clone());
        let r = BvExpr::urem(a.clone(), b.clone());
        let recon = BvExpr::add(BvExpr::mul(q, b.clone()), r.clone());
        let claim = BvCond::implies(
            BvCond::ne(b.clone(), zero),
            BvCond::and(BvCond::eq(recon, a.clone()), BvCond::ult(r, b.clone())),
        );
        let mut budget = WorkBudget::unlimited();
        match prove_bv_law("u8_div_rem_spec", &claim, true, &mut budget) {
            BvVerdict::Proven { checked, .. } => assert!(checked),
            other => panic!("expected Proven for u8 restoring division spec, got {other:?}"),
        }

        // Without b != 0 guard, UDiv traps on b == 0!
        let unguarded = BvCond::ule(BvExpr::udiv(a.clone(), b.clone()), a);
        match prove_bv_law("u8_div_unguarded", &unguarded, true, &mut budget) {
            BvVerdict::Counterexample {
                inputs, trapped, ..
            } => {
                assert!(trapped);
                assert_eq!(inputs["b"], 0);
            }
            other => panic!("expected div-by-zero Counterexample, got {other:?}"),
        }
    }

    #[test]
    fn signed_comparisons_shifts_extract_ext_ite_and_no_overflow() {
        let mut budget = WorkBudget::unlimited();

        // 1. Odd width (5-bit) signed/unsigned, ZeroExt, SignExt, Extract
        let x5 = BvExpr::var("x", 5);
        let zext = BvExpr::zero_ext(x5.clone(), 12);
        let ext_back = BvExpr::extract(zext, 4, 0);
        let claim1 = BvCond::eq(ext_back, x5.clone());
        assert!(matches!(
            prove_bv_law("extract_zero_ext_roundtrip_w5", &claim1, true, &mut budget),
            BvVerdict::Proven { checked: true, .. }
        ));

        // 2. SignExt preserves signed order: SLt(x, y) <=> SLt(SignExt(x, 16), SignExt(y, 16))
        let a8 = BvExpr::u8_var("a");
        let b8 = BvExpr::u8_var("b");
        let s_lt8 = BvCond::slt(a8.clone(), b8.clone());
        let s_lt16 = BvCond::slt(BvExpr::sign_ext(a8.clone(), 16), BvExpr::sign_ext(b8.clone(), 16));
        let claim2 = BvCond::and(
            BvCond::implies(s_lt8.clone(), s_lt16.clone()),
            BvCond::implies(s_lt16, s_lt8),
        );
        assert!(matches!(
            prove_bv_law("sign_ext_preserves_slt", &claim2, true, &mut budget),
            BvVerdict::Proven { checked: true, .. }
        ));

        // 3. AShr by 1 preserves sign bit on u8, and LShr/Shl variable shift works
        let shift1 = BvExpr::konst(1, 8);
        let shifted = BvExpr::ashr(a8.clone(), shift1);
        let claim3 = BvCond::eq(
            BvExpr::extract(shifted, 7, 7),
            BvExpr::extract(a8.clone(), 7, 7),
        );
        assert!(matches!(
            prove_bv_law("ashr_preserves_sign", &claim3, true, &mut budget),
            BvVerdict::Proven { checked: true, .. }
        ));

        // 4. NoOverflow(CheckedMul(a, b)) when a < 16 && b < 16 on u8
        let claim4 = BvCond::implies(
            BvCond::and(
                BvCond::ult(a8.clone(), BvExpr::konst(16, 8)),
                BvCond::ult(b8.clone(), BvExpr::konst(16, 8)),
            ),
            BvCond::no_overflow(BvExpr::checked_mul(a8.clone(), b8.clone())),
        );
        assert!(matches!(
            prove_bv_law("u8_checked_mul_no_overflow", &claim4, true, &mut budget),
            BvVerdict::Proven { checked: true, .. }
        ));

        // 5. Ite max(a, b) >= a && max(a, b) >= b on u64!
        let a64 = BvExpr::u64_var("a");
        let b64 = BvExpr::u64_var("b");
        let max_ab = BvExpr::ite(
            BvCond::uge(a64.clone(), b64.clone()),
            a64.clone(),
            b64.clone(),
        );
        let claim5 = BvCond::and(
            BvCond::uge(max_ab.clone(), a64),
            BvCond::uge(max_ab, b64),
        );
        assert!(matches!(
            prove_bv_law("u64_ite_max", &claim5, true, &mut budget),
            BvVerdict::Proven { checked: true, .. }
        ));
    }

    #[test]
    fn bit_blaster_matches_concrete_evaluator_across_all_ops_and_widths() {
        let mut budget = WorkBudget::unlimited();

        // Check symbolic-input agreement for every binary op on odd width 5 (including shifts >= 5,
        // non-power-of-two div/rem, div-by-zero, checked overflow/underflow, and signed comparisons).
        let x = BvExpr::var("x", 5);
        let y = BvExpr::var("y", 5);
        let pairs: &[(u64, u64)] = &[
            (0, 0),
            (0, 1),
            (13, 3),
            (13, 4),
            (29, 7),
            (31, 31),
            (16, 2),
            (19, 5),
            (27, 6),
        ];

        for &(xv, yv) in pairs {
            let mut env = BTreeMap::new();
            env.insert("x".to_string(), xv);
            env.insert("y".to_string(), yv);

            let pin = BvCond::and(
                BvCond::eq(x.clone(), BvExpr::konst(xv, 5)),
                BvCond::eq(y.clone(), BvExpr::konst(yv, 5)),
            );

            let ops: Vec<(&str, BvExpr)> = vec![
                ("add", BvExpr::add(x.clone(), y.clone())),
                ("sub", BvExpr::sub(x.clone(), y.clone())),
                ("mul", BvExpr::mul(x.clone(), y.clone())),
                ("udiv", BvExpr::udiv(x.clone(), y.clone())),
                ("urem", BvExpr::urem(x.clone(), y.clone())),
                ("cadd", BvExpr::checked_add(x.clone(), y.clone())),
                ("csub", BvExpr::checked_sub(x.clone(), y.clone())),
                ("cmul", BvExpr::checked_mul(x.clone(), y.clone())),
                ("and", BvExpr::bit_and(x.clone(), y.clone())),
                ("or", BvExpr::bit_or(x.clone(), y.clone())),
                ("xor", BvExpr::bit_xor(x.clone(), y.clone())),
                ("not", BvExpr::bit_not(x.clone())),
                ("shl", BvExpr::shl(x.clone(), y.clone())),
                ("lshr", BvExpr::lshr(x.clone(), y.clone())),
                ("ashr", BvExpr::ashr(x.clone(), y.clone())),
                ("zext", BvExpr::zero_ext(x.clone(), 9)),
                ("sext", BvExpr::sign_ext(x.clone(), 9)),
                ("ext", BvExpr::extract(x.clone(), 3, 1)),
            ];

            for (label, expr) in ops {
                let ev = eval_bv_expr(&expr, &env).unwrap();
                let val_eq = BvCond::eq(expr.clone(), BvExpr::konst(ev.value, ev.width));
                let trap_eq = if ev.trapped {
                    BvCond::not(BvCond::no_overflow(expr))
                } else {
                    BvCond::no_overflow(expr)
                };
                // Value equality with check_traps = false (so div-by-zero/overflow values are checked too!)
                let v_claim = BvCond::implies(pin.clone(), val_eq);
                assert!(
                    matches!(
                        prove_bv_law(&format!("{label}_val_{xv}_{yv}"), &v_claim, false, &mut budget),
                        BvVerdict::Proven { checked: true, .. }
                    ),
                    "value mismatch for {label}({xv}, {yv}) -> {ev:?}"
                );
                // Trap bit equality with check_traps = true
                let t_claim = BvCond::implies(pin.clone(), trap_eq);
                assert!(
                    matches!(
                        prove_bv_law(&format!("{label}_trap_{xv}_{yv}"), &t_claim, true, &mut budget),
                        BvVerdict::Proven { checked: true, .. }
                    ),
                    "trap mismatch for {label}({xv}, {yv}) -> {ev:?}"
                );
            }

            // Check all comparison predicates
            let conds: Vec<(&str, BvCond)> = vec![
                ("eq", BvCond::eq(x.clone(), y.clone())),
                ("ne", BvCond::ne(x.clone(), y.clone())),
                ("ult", BvCond::ult(x.clone(), y.clone())),
                ("ule", BvCond::ule(x.clone(), y.clone())),
                ("ugt", BvCond::ugt(x.clone(), y.clone())),
                ("uge", BvCond::uge(x.clone(), y.clone())),
                ("slt", BvCond::slt(x.clone(), y.clone())),
                ("sle", BvCond::sle(x.clone(), y.clone())),
                ("sgt", BvCond::sgt(x.clone(), y.clone())),
                ("sge", BvCond::sge(x.clone(), y.clone())),
            ];
            for (label, cond) in conds {
                let ev = eval_bv_cond(&cond, &env).unwrap();
                let target = if ev.value { cond } else { BvCond::not(cond) };
                let claim = BvCond::implies(pin.clone(), target);
                assert!(
                    matches!(
                        prove_bv_law(&format!("{label}_{xv}_{yv}"), &claim, true, &mut budget),
                        BvVerdict::Proven { checked: true, .. }
                    ),
                    "cond mismatch for {label}({xv}, {yv}) -> {ev:?}"
                );
            }
        }

        // Width-1 edge cases (0 and 1; signed: 1 == -1 < 0)
        let b1 = BvExpr::var("b1", 1);
        let z1 = BvExpr::konst(0, 1);
        let o1 = BvExpr::konst(1, 1);
        let w1_signed = BvCond::slt(o1.clone(), z1.clone());
        assert!(matches!(
            prove_bv_law("w1_signed_neg1_lt_0", &w1_signed, true, &mut budget),
            BvVerdict::Proven { checked: true, .. }
        ));
        let w1_div1 = BvCond::eq(BvExpr::udiv(b1.clone(), o1), b1);
        assert!(matches!(
            prove_bv_law("w1_div_by_1", &w1_div1, true, &mut budget),
            BvVerdict::Proven { checked: true, .. }
        ));
    }

    #[test]
    fn check_traps_flag_validation_errors_and_budget_exhaustion() {
        let mut budget = WorkBudget::unlimited();

        // CheckedAdd vs Add: identical modulo 2^8 when check_traps == false, traps when true!
        let a = BvExpr::u8_var("a");
        let b = BvExpr::u8_var("b");
        let eq_mod = BvCond::eq(
            BvExpr::checked_add(a.clone(), b.clone()),
            BvExpr::add(a.clone(), b.clone()),
        );
        assert!(matches!(
            prove_bv_law("cadd_eq_add_no_traps", &eq_mod, false, &mut budget),
            BvVerdict::Proven { checked: true, .. }
        ));
        assert!(matches!(
            prove_bv_law("cadd_eq_add_with_traps", &eq_mod, true, &mut budget),
            BvVerdict::Counterexample { trapped: true, .. }
        ));

        // Invalid width 0 / 65 / mismatched widths / invalid Extract -> Unknown (no panic)
        assert!(matches!(
            prove_bv_law("w0", &BvCond::eq(BvExpr::var("x", 0), BvExpr::konst(0, 0)), true, &mut budget),
            BvVerdict::Unknown { .. }
        ));
        assert!(matches!(
            prove_bv_law("w65", &BvCond::eq(BvExpr::var("x", 65), BvExpr::konst(0, 65)), true, &mut budget),
            BvVerdict::Unknown { .. }
        ));
        assert!(matches!(
            prove_bv_law("mismatch", &BvCond::eq(BvExpr::u8_var("x"), BvExpr::u16_var("x")), true, &mut budget),
            BvVerdict::Unknown { .. }
        ));
        assert!(matches!(
            prove_bv_law(
                "bad_extract",
                &BvCond::eq(BvExpr::extract(BvExpr::u8_var("x"), 8, 0), BvExpr::u8_var("x")),
                true,
                &mut budget
            ),
            BvVerdict::Unknown { .. }
        ));

        // Exhausted WorkBudget returns Unknown cleanly
        let mut zero_budget = WorkBudget::new(0);
        let x32 = BvExpr::u32_var("x");
        let y32 = BvExpr::u32_var("y");
        let hard = BvCond::eq(
            BvExpr::add(
                BvExpr::bit_and(x32.clone(), y32.clone()),
                BvExpr::bit_or(x32.clone(), y32.clone()),
            ),
            BvExpr::add(x32, y32),
        );
        assert!(matches!(
            prove_bv_law("exhausted_budget", &hard, true, &mut zero_budget),
            BvVerdict::Unknown { .. }
        ));
    }
}
