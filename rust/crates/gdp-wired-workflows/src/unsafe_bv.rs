//! Exact Fixed-Width (`1..=64` bit) Bit-Vector SAT + RUP/DRAT Rust `unsafe` Safety
//! Obligation Extractor & Zero-Trust Verifier.
//!
//! ## Zero-Solver-Trust Guarantee
//! Every [`BvSiteStatus::Proven`] result is backed by [`gdp_wired_solver::bv::prove_bv_law`],
//! which **never** returns `BvVerdict::Proven` unless `gdp_wired_kernel::rup::check_rup`
//! independently verifies the RUP/DRAT unsatisfiability proof of the bit-blasted negation of the
//! safety claim. Every [`BvSiteStatus::Broken`] result carries a concrete bit-vector
//! counterexample verified against BOTH the CNF (`check_sat_model`) and the reference concrete
//! evaluator (`eval_bv_cond`).
//!
//! ## Scope Beyond Stage-1 QF_LIA (`unsafe_safety.rs`)
//! - Exact two's-complement `8`/`16`/`32`/`64`-bit unchecked arithmetic (`unchecked_add`,
//!   `unchecked_sub`, `unchecked_mul`, `unchecked_shl`, `unchecked_shr`) and signed overflow
//!   (`+`, `-`, `*`, `+=`, `-=`, `*=`) with no conservative `2^50` cap.
//! - Bitwise & power-of-two slice/array bounds (`&`, `|`, `^`, `!`, `<<`, `>>`,
//!   `is_power_of_two()`, narrowing/widening `as` casts).
//! - Alignment bit-twiddling (`(x + (align - 1)) & !(align - 1)`).
//! - Rust validity-invariant `unsafe` constructors:
//!   - `NonZero*::new_unchecked(x)` / `NonZero::new_unchecked(x)`
//!   - `char::from_u32_unchecked(x)` (including exact surrogate hole `0xD800..=0xDFFF`)
//!   - `Layout::from_size_align_unchecked(size, align)` (exact 64-bit `Layout` invariant)
//!   - `#[repr(u8|u16|u32|u64|usize|i8|i16|i32|i64|isize)]` unit enum discriminant `transmute`
//! - Fail-closed refusals for raw pointers, arbitrary `transmute`, `asm!`/`global_asm!`,
//!   `extern` FFI, `union`, `static mut`, and `while`/`loop` containing `unsafe`.

use gdp_wired_ir::WorkBudget;
use gdp_wired_solver::bv::{BvCond, BvExpr, BvVerdict, bv_mask, prove_bv_law};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use syn::parse::Parser;
use syn::punctuated::Punctuated;
use syn::{
    BinOp, Block, Expr, ExprAssign, ExprBinary, ExprCall, ExprCast, ExprForLoop, ExprIf,
    ExprIndex, ExprLit, ExprMacro, ExprMatch, ExprMethodCall, ExprPath, ExprRange, ExprUnary,
    Fields, FnArg, GenericArgument, ImplItem, Item, ItemEnum, Lit, Meta, Pat, PathArguments,
    RangeLimits, ReturnType, Stmt, Token, Type, UnOp,
};

// =================================================================================================
// Public Types
// =================================================================================================

/// Category of an exact fixed-width bit-vector Rust safety obligation site.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum BvSafetyKind {
    ExactUncheckedArithmetic {
        op: String,
        width: u8,
        signed: bool,
    },
    ExactSignedOverflow {
        op: String,
        width: u8,
    },
    BitwiseSliceBounds,
    NonZeroUnchecked {
        width: u8,
        signed: bool,
    },
    CharFromU32Unchecked,
    LayoutFromSizeAlignUnchecked,
    EnumDiscriminantTransmute {
        enum_name: String,
        width: u8,
    },
    AlignmentMath {
        width: u8,
    },
}

/// A single extracted exact bit-vector safety obligation site.
///
/// `claim` is valid iff the safety invariant holds under all tracked domain/SSA/path assumptions.
/// [`prove_bv_law`] proves `claim` valid by bit-blasting `!claim` into CNF and verifying the
/// resulting RUP/DRAT refutation proof in `gdp_wired_kernel::rup::check_rup`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BvSafetySite {
    pub id: String,
    pub kind: BvSafetyKind,
    pub function: String,
    pub span_line: usize,
    pub claim: BvCond,
    pub check_traps: bool,
    pub description: String,
}

/// Verification status of a single [`BvSafetySite`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum BvSiteStatus {
    Proven,
    Broken,
    Unproven,
    Refused,
}

/// Per-site verification result in a [`BvSafetyReport`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BvSiteCheckResult {
    pub site: BvSafetySite,
    pub status: BvSiteStatus,
    pub verdict: BvVerdict,
    /// `true` ONLY when `matches!(verdict, BvVerdict::Proven { checked: true, .. })`
    /// (independently verified by `gdp_wired_kernel::rup::check_rup`).
    pub kernel_checked: bool,
    pub rup_steps: usize,
    pub counterexample: Option<BTreeMap<String, u64>>,
}

/// Extraction result returned by [`extract_rust_bv_obligations`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BvSafetyExtraction {
    pub functions_analyzed: Vec<String>,
    pub sites: Vec<BvSafetySite>,
    pub refusals: Vec<String>,
    pub assumptions: Vec<String>,
}

/// Complete verification report returned by [`check_rust_bv_safety`] and
/// [`check_rust_bv_safety_with_budget`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BvSafetyReport {
    pub functions_analyzed: Vec<String>,
    pub results: Vec<BvSiteCheckResult>,
    pub refusals: Vec<String>,
    pub assumptions: Vec<String>,
    /// `true` iff `refusals.is_empty()` AND every site is `BvSiteStatus::Proven` with
    /// `kernel_checked == true`.
    pub all_proven: bool,
}

/// Default work budget used by [`check_rust_bv_safety`].
const DEFAULT_BV_WORK_BUDGET: u64 = 2_000_000;

/// Maximum inline AST node count before introducing an auxiliary SSA bit-vector variable to keep
/// DAG expressions compact.
const MAX_INLINE_BV_AST_NODES: usize = 96;

/// Explicit scope assumptions attached verbatim to every [`BvSafetyExtraction`] and
/// [`BvSafetyReport`].
pub fn bv_safety_assumptions() -> Vec<String> {
    vec![
        "Exact fixed-width integer model (assumption): Analyzed functions target 64-bit pointer width (`usize` = 64-bit unsigned, `isize` = 64-bit signed two's complement) alongside exact `u8`/`u16`/`u32`/`u64` and `i8`/`i16`/`i32`/`i64` bit-vectors (`1..=64` bits) with full two's-complement wraparound, bitwise, shift, zero/sign-extension, and truncation semantics.".into(),
        "Zero-solver-trust RUP verification (checked): Every `BvSiteStatus::Proven` verdict requires `gdp_wired_solver::bv::prove_bv_law` to produce a RUP/DRAT refutation of `!claim` independently accepted by `gdp_wired_kernel::rup::check_rup` (`kernel_checked == true`). Every `BvSiteStatus::Broken` verdict is independently checked against both the CNF (`check_sat_model`) and the concrete bit-vector evaluator (`eval_bv_cond`).".into(),
        "Borrowing, aliasing & sequentiality (assumption): Safe slice and fixed-array references (`&[T]`, `&mut [T]`, `[T; N]`) satisfy Rust's borrow-checker validity, alignment, and non-aliasing guarantees, executing sequentially without concurrent or interior-mutable modification of tracked scalars or lengths.".into(),
        "Closed-world AST scope & fail-closed refusals (checked): Extraction operates on parsed `syn 2` AST items in the supplied source without cross-crate type inference or macro expansion. Raw pointer parameters/casts/derefs/methods, arbitrary `transmute` (anything other than a statically collected `#[repr(int)]` unit enum with matching source integer width), `asm!`/`global_asm!`, `extern` FFI, `union`, `static mut`, and `while`/`loop` containing `unsafe` are explicitly refused in `refusals` and force `all_proven == false`.".into(),
    ]
}

// =================================================================================================
// Internal Types & Enum Collection
// =================================================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct BvIntType {
    width: u8,
    signed: bool,
}

impl BvIntType {
    const USIZE: Self = Self {
        width: 64,
        signed: false,
    };
    const ISIZE: Self = Self {
        width: 64,
        signed: true,
    };
    const U32: Self = Self {
        width: 32,
        signed: false,
    };

    fn from_ident(name: &str) -> Option<Self> {
        match name {
            "u8" => Some(Self {
                width: 8,
                signed: false,
            }),
            "u16" => Some(Self {
                width: 16,
                signed: false,
            }),
            "u32" => Some(Self {
                width: 32,
                signed: false,
            }),
            "u64" | "usize" => Some(Self::USIZE),
            "i8" => Some(Self {
                width: 8,
                signed: true,
            }),
            "i16" => Some(Self {
                width: 16,
                signed: true,
            }),
            "i32" => Some(Self {
                width: 32,
                signed: true,
            }),
            "i64" | "isize" => Some(Self::ISIZE),
            _ => None,
        }
    }

    fn from_nonzero_ident(name: &str) -> Option<Self> {
        match name {
            "NonZeroU8" => Some(Self {
                width: 8,
                signed: false,
            }),
            "NonZeroU16" => Some(Self {
                width: 16,
                signed: false,
            }),
            "NonZeroU32" => Some(Self {
                width: 32,
                signed: false,
            }),
            "NonZeroU64" | "NonZeroUsize" => Some(Self::USIZE),
            "NonZeroI8" => Some(Self {
                width: 8,
                signed: true,
            }),
            "NonZeroI16" => Some(Self {
                width: 16,
                signed: true,
            }),
            "NonZeroI32" => Some(Self {
                width: 32,
                signed: true,
            }),
            "NonZeroI64" | "NonZeroIsize" => Some(Self::ISIZE),
            _ => None,
        }
    }

    fn min_bits(self) -> u64 {
        if self.signed {
            1u64 << (self.width - 1)
        } else {
            0
        }
    }

    fn max_bits(self) -> u64 {
        if self.signed {
            (1u64 << (self.width - 1)) - 1
        } else {
            bv_mask(self.width)
        }
    }

    fn fits_i128(self, v: i128) -> bool {
        if self.signed {
            let min = -(1i128 << (self.width - 1));
            let max = (1i128 << (self.width - 1)) - 1;
            v >= min && v <= max
        } else {
            let max = if self.width == 64 {
                u64::MAX as i128
            } else {
                ((1u128 << self.width) - 1) as i128
            };
            v >= 0 && v <= max
        }
    }
}

#[derive(Clone, Debug)]
struct BvSymVal {
    expr: BvExpr,
    ty: BvIntType,
}

#[derive(Clone, Debug)]
enum BvVarKind {
    Int {
        expr: BvExpr,
        ty: BvIntType,
        has_bitwise: bool,
    },
    Slice {
        len_expr: BvExpr,
    },
    Bool {
        cond: BvCond,
    },
    RawPtr,
}

#[derive(Clone, Debug)]
struct UnitEnumInfo {
    name: String,
    repr_ty: BvIntType,
    discriminants: Vec<u64>,
}

/// Registry of statically collected `#[repr(int)]` unit enums.
/// `None` entry marks an ambiguous unqualified name defined in multiple modules (fail-closed).
#[derive(Default)]
struct EnumRegistry {
    by_name: BTreeMap<String, Option<UnitEnumInfo>>,
}

impl EnumRegistry {
    fn insert(&mut self, key: String, info: UnitEnumInfo) {
        match self.by_name.get_mut(&key) {
            None => {
                self.by_name.insert(key, Some(info));
            }
            Some(slot) => {
                *slot = None; // Ambiguous unqualified name -> fail closed
            }
        }
    }

    fn lookup(&self, key: &str) -> Option<&UnitEnumInfo> {
        self.by_name.get(key).and_then(|opt| opt.as_ref())
    }
}

fn collect_unit_enums(items: &[Item], prefix: &str, reg: &mut EnumRegistry) {
    for item in items {
        match item {
            Item::Enum(e) => {
                if let Some(info) = try_parse_unit_enum(e) {
                    let short = info.name.clone();
                    if !prefix.is_empty() {
                        let qualified = format!("{prefix}::{short}");
                        reg.insert(qualified, info.clone());
                    }
                    reg.insert(short, info);
                }
            }
            Item::Mod(m) => {
                if let Some((_, content)) = &m.content {
                    let mod_prefix = if prefix.is_empty() {
                        m.ident.to_string()
                    } else {
                        format!("{prefix}::{}", m.ident)
                    };
                    collect_unit_enums(content, &mod_prefix, reg);
                }
            }
            _ => {}
        }
    }
}

fn try_parse_unit_enum(e: &ItemEnum) -> Option<UnitEnumInfo> {
    if e.variants.is_empty() {
        return None;
    }
    // Every variant must be a unit variant (no fields).
    if !e.variants.iter().all(|v| matches!(v.fields, Fields::Unit)) {
        return None;
    }

    // Must have an explicit integer `#[repr(u8|u16|u32|u64|usize|i8|i16|i32|i64|isize)]`.
    let mut repr_ty: Option<BvIntType> = None;
    for attr in &e.attrs {
        if !attr.path().is_ident("repr") {
            continue;
        }
        let Ok(metas) =
            attr.parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)
        else {
            continue;
        };
        for meta in metas {
            if let Meta::Path(p) = meta {
                if let Some(ident) = p.get_ident() {
                    if let Some(it) = BvIntType::from_ident(&ident.to_string()) {
                        repr_ty = Some(it);
                    }
                }
            }
        }
    }
    let repr_ty = repr_ty?;

    let mut discriminants = Vec::with_capacity(e.variants.len());
    let mut next_val: i128 = 0;
    for v in &e.variants {
        let val = if let Some((_, expr)) = &v.discriminant {
            eval_const_i128(expr)?
        } else {
            next_val
        };
        if !repr_ty.fits_i128(val) {
            return None;
        }
        let masked = (val as u64) & bv_mask(repr_ty.width);
        discriminants.push(masked);
        next_val = val.checked_add(1)?;
    }

    Some(UnitEnumInfo {
        name: e.ident.to_string(),
        repr_ty,
        discriminants,
    })
}

fn eval_const_i128(expr: &Expr) -> Option<i128> {
    match strip_parens(expr) {
        Expr::Lit(ExprLit {
            lit: Lit::Int(li), ..
        }) => li.base10_parse::<i128>().ok(),
        Expr::Unary(ExprUnary {
            op: UnOp::Neg(_),
            expr: inner,
            ..
        }) => eval_const_i128(inner)?.checked_neg(),
        Expr::Binary(b) => {
            let l = eval_const_i128(&b.left)?;
            let r = eval_const_i128(&b.right)?;
            match b.op {
                BinOp::Add(_) => l.checked_add(r),
                BinOp::Sub(_) => l.checked_sub(r),
                BinOp::Mul(_) => l.checked_mul(r),
                BinOp::BitOr(_) => Some(l | r),
                BinOp::BitAnd(_) => Some(l & r),
                BinOp::BitXor(_) => Some(l ^ r),
                BinOp::Shl(_) if (0..128).contains(&r) => Some(l << (r as u32)),
                BinOp::Shr(_) if (0..128).contains(&r) => Some(l >> (r as u32)),
                _ => None,
            }
        }
        _ => None,
    }
}

// =================================================================================================
// Bit-Vector Helper Constructors (Exact Overflow, Alignment, Shifts, Coercion)
// =================================================================================================

fn bv_sign_bit(expr: BvExpr, width: u8) -> BvExpr {
    BvExpr::extract(expr, width - 1, width - 1)
}

fn bv_is_power_of_two(x: BvExpr, width: u8) -> BvCond {
    let zero = BvExpr::konst(0, width);
    let one = BvExpr::konst(1, width);
    BvCond::and(
        BvCond::ne(x.clone(), zero.clone()),
        BvCond::eq(BvExpr::bit_and(x.clone(), BvExpr::sub(x, one)), zero),
    )
}

fn bv_cast(val: BvSymVal, dst: BvIntType) -> BvSymVal {
    let expr = if dst.width == val.ty.width {
        val.expr
    } else if dst.width > val.ty.width {
        if val.ty.signed {
            BvExpr::sign_ext(val.expr, dst.width)
        } else {
            BvExpr::zero_ext(val.expr, dst.width)
        }
    } else {
        BvExpr::extract(val.expr, dst.width - 1, 0)
    };
    BvSymVal { expr, ty: dst }
}

fn bv_coerce_shift_amt(amt: BvSymVal, target_width: u8) -> BvExpr {
    let aw = amt.ty.width;
    if aw == target_width {
        amt.expr
    } else if aw < target_width {
        BvExpr::zero_ext(amt.expr, target_width)
    } else {
        // target_width is in {8, 16, 32, 64}, so `target_width` fits in `target_width` bits
        // and triggers the `>= width` out-of-range shift rule in `BvExpr::Shl`/`LShr`/`AShr`.
        let in_range = BvCond::ult(amt.expr.clone(), BvExpr::konst(target_width as u64, aw));
        BvExpr::ite(
            in_range,
            BvExpr::extract(amt.expr, target_width - 1, 0),
            BvExpr::konst(target_width as u64, target_width),
        )
    }
}

/// Smart modular multiplication: places constant on RHS so `Blaster::mul_bits` skips zero bits,
/// and replaces power-of-two constant multiplication with zero-gate constant shift.
fn bv_smart_mul(a: BvExpr, b: BvExpr, width: u8) -> BvExpr {
    match (&a, &b) {
        (BvExpr::Const { value: 0, .. }, _) | (_, BvExpr::Const { value: 0, .. }) => {
            BvExpr::konst(0, width)
        }
        (BvExpr::Const { value: 1, .. }, _) => b,
        (_, BvExpr::Const { value: 1, .. }) => a,
        (BvExpr::Const { value, .. }, _) if value.is_power_of_two() => {
            let k = value.trailing_zeros() as u64;
            BvExpr::shl(b, BvExpr::konst(k, width))
        }
        (_, BvExpr::Const { value, .. }) if value.is_power_of_two() => {
            let k = value.trailing_zeros() as u64;
            BvExpr::shl(a, BvExpr::konst(k, width))
        }
        (BvExpr::Const { .. }, _) => BvExpr::mul(b, a),
        _ => BvExpr::mul(a, b),
    }
}

/// Exact unsigned no-overflow condition for `op` (`add`, `sub`, `mul`) at any width `1..=64`.
fn exact_unsigned_no_overflow(op: &str, a: BvExpr, b: BvExpr, width: u8) -> Option<BvCond> {
    match op {
        // Exact at all widths 1..=64 (including 64): CheckedAdd carry-out == 0.
        "add" => Some(BvCond::no_overflow(BvExpr::checked_add(a, b))),
        // Exact at all widths 1..=64: a >= b.
        "sub" => Some(BvCond::uge(a, b)),
        // Exact at all widths 1..=64 with fast path for power-of-two constants.
        "mul" => match (&a, &b) {
            (BvExpr::Const { value: 0, .. }, _) | (_, BvExpr::Const { value: 0, .. }) => {
                Some(BvCond::True)
            }
            (BvExpr::Const { value: 1, .. }, _) | (_, BvExpr::Const { value: 1, .. }) => {
                Some(BvCond::True)
            }
            (BvExpr::Const { value, .. }, _) if value.is_power_of_two() => {
                let k = value.trailing_zeros() as u8;
                if k >= width {
                    Some(BvCond::eq(b, BvExpr::konst(0, width)))
                } else {
                    Some(BvCond::eq(
                        BvExpr::lshr(b, BvExpr::konst((width - k) as u64, width)),
                        BvExpr::konst(0, width),
                    ))
                }
            }
            (_, BvExpr::Const { value, .. }) if value.is_power_of_two() => {
                let k = value.trailing_zeros() as u8;
                if k >= width {
                    Some(BvCond::eq(a, BvExpr::konst(0, width)))
                } else {
                    Some(BvCond::eq(
                        BvExpr::lshr(a, BvExpr::konst((width - k) as u64, width)),
                        BvExpr::konst(0, width),
                    ))
                }
            }
            (BvExpr::Const { .. }, _) => Some(BvCond::no_overflow(BvExpr::checked_mul(b, a))),
            _ => Some(BvCond::no_overflow(BvExpr::checked_mul(a, b))),
        },
        _ => None,
    }
}

/// Exact two's-complement signed no-overflow condition for `op` (`add`, `sub`, `mul`) at any
/// width `8`/`16`/`32`/`64`.
fn exact_signed_no_overflow(op: &str, a: BvExpr, b: BvExpr, width: u8) -> Option<BvCond> {
    match op {
        // Signed add overflows iff sign(a) == sign(b) && sign(a + b) != sign(a).
        "add" => {
            let sa = bv_sign_bit(a.clone(), width);
            let sb = bv_sign_bit(b.clone(), width);
            let ss = bv_sign_bit(BvExpr::add(a, b), width);
            Some(BvCond::implies(
                BvCond::eq(sa.clone(), sb),
                BvCond::eq(ss, sa),
            ))
        }
        // Signed sub overflows iff sign(a) != sign(b) && sign(a - b) != sign(a).
        "sub" => {
            let sa = bv_sign_bit(a.clone(), width);
            let sb = bv_sign_bit(b.clone(), width);
            let sd = bv_sign_bit(BvExpr::sub(a, b), width);
            Some(BvCond::implies(
                BvCond::ne(sa.clone(), sb),
                BvCond::eq(sd, sa),
            ))
        }
        "mul" => {
            if width <= 32 {
                let wide = width * 2;
                let prod = bv_smart_mul(
                    BvExpr::sign_ext(a, wide),
                    BvExpr::sign_ext(b, wide),
                    wide,
                );
                let trunc_sext =
                    BvExpr::sign_ext(BvExpr::extract(prod.clone(), width - 1, 0), wide);
                Some(BvCond::eq(prod, trunc_sext))
            } else {
                // Exact 64-bit signed multiplication overflow without needing 128-bit BV:
                // Let |x| = ite(x <s 0, 0 - x, x) (exact unsigned 64-bit magnitude, even for i64::MIN = 2^63).
                // Fits in i64 iff CheckedMul(|a|, |b|) does not overflow 64 unsigned bits AND:
                //   - same sign => |a|*|b| <= i64::MAX (2^63 - 1)
                //   - diff sign => |a|*|b| <= 2^63
                // (When either operand is 0, |a|*|b| == 0 <= 2^63 - 1 so both branches hold.)
                let zero = BvExpr::konst(0, width);
                let neg_a = BvCond::slt(a.clone(), zero.clone());
                let neg_b = BvCond::slt(b.clone(), zero.clone());
                let abs_a = BvExpr::ite(neg_a.clone(), BvExpr::sub(zero.clone(), a.clone()), a);
                let abs_b = BvExpr::ite(neg_b.clone(), BvExpr::sub(zero, b.clone()), b);
                let same_sign = BvCond::or(
                    BvCond::and(neg_a.clone(), neg_b.clone()),
                    BvCond::and(BvCond::not(neg_a), BvCond::not(neg_b)),
                );
                let cmul = match (&abs_a, &abs_b) {
                    (BvExpr::Const { .. }, _) => BvExpr::checked_mul(abs_b.clone(), abs_a.clone()),
                    _ => BvExpr::checked_mul(abs_a.clone(), abs_b.clone()),
                };
                let prod = bv_smart_mul(abs_a, abs_b, width);
                let max_pos = BvExpr::konst(i64::MAX as u64, width);
                let max_neg_mag = BvExpr::konst(1u64 << 63, width);
                let limit = BvExpr::ite(same_sign, max_pos, max_neg_mag);
                Some(BvCond::and(
                    BvCond::no_overflow(cmul),
                    BvCond::ule(prod, limit),
                ))
            }
        }
        _ => None,
    }
}

fn bv_expr_node_count(expr: &BvExpr) -> usize {
    match expr {
        BvExpr::Var { .. } | BvExpr::Const { .. } => 1,
        BvExpr::BitNot(a)
        | BvExpr::ZeroExt { expr: a, .. }
        | BvExpr::SignExt { expr: a, .. }
        | BvExpr::Extract { expr: a, .. } => 1 + bv_expr_node_count(a),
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
        | BvExpr::AShr(a, b) => 1 + bv_expr_node_count(a) + bv_expr_node_count(b),
        BvExpr::Ite { cond, then, els } => {
            1 + bv_cond_node_count(cond) + bv_expr_node_count(then) + bv_expr_node_count(els)
        }
    }
}

fn bv_cond_node_count(cond: &BvCond) -> usize {
    match cond {
        BvCond::True | BvCond::False => 1,
        BvCond::Not(c) => 1 + bv_cond_node_count(c),
        BvCond::NoOverflow(e) => 1 + bv_expr_node_count(e),
        BvCond::And(a, b) | BvCond::Or(a, b) | BvCond::Implies(a, b) => {
            1 + bv_cond_node_count(a) + bv_cond_node_count(b)
        }
        BvCond::Eq(a, b)
        | BvCond::Ne(a, b)
        | BvCond::ULt(a, b)
        | BvCond::ULe(a, b)
        | BvCond::UGt(a, b)
        | BvCond::UGe(a, b)
        | BvCond::SLt(a, b)
        | BvCond::SLe(a, b)
        | BvCond::SGt(a, b)
        | BvCond::SGe(a, b) => 1 + bv_expr_node_count(a) + bv_expr_node_count(b),
    }
}

fn bv_expr_may_trap(expr: &BvExpr) -> bool {
    match expr {
        BvExpr::Var { .. } | BvExpr::Const { .. } => false,
        BvExpr::UDiv(_, _)
        | BvExpr::URem(_, _)
        | BvExpr::CheckedAdd(_, _)
        | BvExpr::CheckedSub(_, _)
        | BvExpr::CheckedMul(_, _) => true,
        BvExpr::BitNot(a)
        | BvExpr::ZeroExt { expr: a, .. }
        | BvExpr::SignExt { expr: a, .. }
        | BvExpr::Extract { expr: a, .. } => bv_expr_may_trap(a),
        BvExpr::Add(a, b)
        | BvExpr::Sub(a, b)
        | BvExpr::Mul(a, b)
        | BvExpr::BitAnd(a, b)
        | BvExpr::BitOr(a, b)
        | BvExpr::BitXor(a, b)
        | BvExpr::Shl(a, b)
        | BvExpr::LShr(a, b)
        | BvExpr::AShr(a, b) => bv_expr_may_trap(a) || bv_expr_may_trap(b),
        BvExpr::Ite { cond, then, els } => {
            bv_cond_may_trap(cond) || bv_expr_may_trap(then) || bv_expr_may_trap(els)
        }
    }
}

fn bv_cond_may_trap(cond: &BvCond) -> bool {
    match cond {
        BvCond::True | BvCond::False | BvCond::NoOverflow(_) => false,
        BvCond::Not(c) => bv_cond_may_trap(c),
        BvCond::And(a, b) | BvCond::Or(a, b) | BvCond::Implies(a, b) => {
            bv_cond_may_trap(a) || bv_cond_may_trap(b)
        }
        BvCond::Eq(a, b)
        | BvCond::Ne(a, b)
        | BvCond::ULt(a, b)
        | BvCond::ULe(a, b)
        | BvCond::UGt(a, b)
        | BvCond::UGe(a, b)
        | BvCond::SLt(a, b)
        | BvCond::SLe(a, b)
        | BvCond::SGt(a, b)
        | BvCond::SGe(a, b) => bv_expr_may_trap(a) || bv_expr_may_trap(b),
    }
}

fn bv_expr_has_bitwise(expr: &BvExpr) -> bool {
    match expr {
        BvExpr::BitAnd(_, _)
        | BvExpr::BitOr(_, _)
        | BvExpr::BitXor(_, _)
        | BvExpr::BitNot(_)
        | BvExpr::Shl(_, _)
        | BvExpr::LShr(_, _)
        | BvExpr::AShr(_, _)
        | BvExpr::Extract { .. } => true,
        BvExpr::Var { .. } | BvExpr::Const { .. } => false,
        BvExpr::ZeroExt { expr: a, .. } | BvExpr::SignExt { expr: a, .. } => {
            bv_expr_has_bitwise(a)
        }
        BvExpr::Add(a, b)
        | BvExpr::Sub(a, b)
        | BvExpr::Mul(a, b)
        | BvExpr::UDiv(a, b)
        | BvExpr::URem(a, b)
        | BvExpr::CheckedAdd(a, b)
        | BvExpr::CheckedSub(a, b)
        | BvExpr::CheckedMul(a, b) => bv_expr_has_bitwise(a) || bv_expr_has_bitwise(b),
        BvExpr::Ite { cond, then, els } => {
            bv_cond_has_bitwise(cond) || bv_expr_has_bitwise(then) || bv_expr_has_bitwise(els)
        }
    }
}

fn bv_cond_has_bitwise(cond: &BvCond) -> bool {
    match cond {
        BvCond::True | BvCond::False => false,
        BvCond::Not(c) => bv_cond_has_bitwise(c),
        BvCond::NoOverflow(e) => bv_expr_has_bitwise(e),
        BvCond::And(a, b) | BvCond::Or(a, b) | BvCond::Implies(a, b) => {
            bv_cond_has_bitwise(a) || bv_cond_has_bitwise(b)
        }
        BvCond::Eq(a, b)
        | BvCond::Ne(a, b)
        | BvCond::ULt(a, b)
        | BvCond::ULe(a, b)
        | BvCond::UGt(a, b)
        | BvCond::UGe(a, b)
        | BvCond::SLt(a, b)
        | BvCond::SLe(a, b)
        | BvCond::SGt(a, b)
        | BvCond::SGe(a, b) => bv_expr_has_bitwise(a) || bv_expr_has_bitwise(b),
    }
}

/// Recognize alignment-up bit-twiddling `(x + (a - 1)) & !(a - 1)` or `(x + (C - 1)) & !(C - 1)`
/// (with `C >= 2` a power of two), returning `(x, align, mask, result)` on match.
fn match_align_up_pattern(
    lhs: &BvExpr,
    rhs: &BvExpr,
    width: u8,
) -> Option<(BvExpr, BvExpr, BvExpr, BvExpr)> {
    let (sum_side, mask_expr) = match (lhs, rhs) {
        (other, BvExpr::BitNot(m)) => (other, m.as_ref()),
        (BvExpr::BitNot(m), other) => (other, m.as_ref()),
        _ => return None,
    };

    let (add_l, add_r) = match sum_side {
        BvExpr::Add(a, b) => (a.as_ref(), b.as_ref()),
        _ => return None,
    };

    // Match `add_l + mask` or `mask + add_r`
    let base_x = if add_r == mask_expr {
        add_l.clone()
    } else if add_l == mask_expr {
        add_r.clone()
    } else {
        return None;
    };

    // Extract `align` from `mask == align - 1` or constant `mask == (2^k - 1)` with `k >= 1`.
    let align_expr = match mask_expr {
        BvExpr::Sub(a, b) if matches!(b.as_ref(), BvExpr::Const { value: 1, .. }) => {
            a.as_ref().clone()
        }
        BvExpr::Const { value, width: w } => {
            let v = *value & bv_mask(*w);
            if v > 0 && v < bv_mask(*w) && (v + 1).is_power_of_two() {
                BvExpr::konst(v + 1, *w)
            } else {
                return None;
            }
        }
        _ => return None,
    };

    let res = BvExpr::bit_and(sum_side.clone(), BvExpr::bit_not(mask_expr.clone()));
    let _ = width;
    Some((base_x, align_expr, mask_expr.clone(), res))
}

// =================================================================================================
// Source Line Locator
// =================================================================================================

struct LineLocator<'a> {
    lines: Vec<&'a str>,
    cursor: usize,
}

impl<'a> LineLocator<'a> {
    fn new(source: &'a str) -> Self {
        Self {
            lines: source.lines().collect(),
            cursor: 0,
        }
    }

    fn find_fn_line(&mut self, fn_ident: &str) -> usize {
        let needle = format!("fn {fn_ident}");
        for (idx, line) in self.lines.iter().enumerate().skip(self.cursor) {
            if line.contains(&needle) {
                self.cursor = idx;
                return idx + 1;
            }
        }
        for (idx, line) in self.lines.iter().enumerate() {
            if line.contains(&needle) {
                self.cursor = idx;
                return idx + 1;
            }
        }
        1
    }

    fn find_next(&mut self, needle: &str, fallback_line: usize) -> usize {
        for (idx, line) in self.lines.iter().enumerate().skip(self.cursor) {
            if line.contains(needle) {
                self.cursor = idx;
                return idx + 1;
            }
        }
        fallback_line
    }
}

// =================================================================================================
// AST Function Analyzer
// =================================================================================================

struct BvFnAnalyzer<'a, 'b> {
    fn_name: String,
    fn_line: usize,
    fn_ret_type: Option<Type>,
    expected_result_ty: Option<Type>,
    locator: &'a mut LineLocator<'b>,
    unit_enums: &'a EnumRegistry,
    vars: BTreeMap<String, BvVarKind>,
    ssa_counters: BTreeMap<String, usize>,
    /// Global non-trapping domain / SSA definitions (e.g., `NonZero` params, compact SSA defs).
    domain_hyps: Vec<BvCond>,
    /// Active scoped path conditions (`if`, early-return, `assert!`, `for`, `match`, `&&`/`||`).
    path_hyps: Vec<BvCond>,
    sites: &'a mut Vec<BvSafetySite>,
    refusals: &'a mut Vec<String>,
    site_counter: &'a mut usize,
    in_unsafe_block: bool,
}

impl<'a, 'b> BvFnAnalyzer<'a, 'b> {
    fn fresh_ssa(&mut self, base: &str) -> String {
        let c = self.ssa_counters.entry(base.to_string()).or_insert(0);
        *c += 1;
        format!("{base}${}", *c)
    }

    fn add_refusal(&mut self, msg: impl Into<String>) {
        let m = msg.into();
        if !self.refusals.contains(&m) {
            self.refusals.push(m);
        }
    }

    fn bind_int_value(&mut self, name: String, sv: BvSymVal, has_bitwise: bool) {
        let expr = if bv_expr_node_count(&sv.expr) > MAX_INLINE_BV_AST_NODES
            && !bv_expr_may_trap(&sv.expr)
        {
            let ssa = self.fresh_ssa(&name);
            let var_e = BvExpr::var(&ssa, sv.ty.width);
            self.domain_hyps.push(BvCond::eq(var_e.clone(), sv.expr));
            var_e
        } else {
            sv.expr
        };
        self.vars.insert(
            name,
            BvVarKind::Int {
                expr,
                ty: sv.ty,
                has_bitwise,
            },
        );
    }

    fn bind_unconstrained_int(&mut self, name: String, ty: BvIntType) {
        let ssa = self.fresh_ssa(&name);
        self.vars.insert(
            name,
            BvVarKind::Int {
                expr: BvExpr::var(ssa, ty.width),
                ty,
                has_bitwise: false,
            },
        );
    }

    fn emit_site(
        &mut self,
        kind: BvSafetyKind,
        needle: &str,
        safety_prop: BvCond,
        check_traps: bool,
        description: String,
    ) {
        *self.site_counter += 1;
        let id = format!(
            "bv_site_{}_{}",
            self.fn_name.replace("::", "_"),
            *self.site_counter
        );
        let span_line = self.locator.find_next(needle, self.fn_line);

        let mut hyps = self.domain_hyps.clone();
        hyps.extend(self.path_hyps.clone());
        let claim = match hyps.into_iter().reduce(BvCond::and) {
            None => safety_prop,
            Some(ante) => BvCond::implies(ante, safety_prop),
        };

        self.sites.push(BvSafetySite {
            id,
            kind,
            function: self.fn_name.clone(),
            span_line,
            claim,
            check_traps,
            description,
        });
    }

    fn bind_param(&mut self, name: String, ty: &Type) {
        match classify_type(ty) {
            ClassifiedType::Int(it) => {
                self.vars.insert(
                    name.clone(),
                    BvVarKind::Int {
                        expr: BvExpr::var(name, it.width),
                        ty: it,
                        has_bitwise: false,
                    },
                );
            }
            ClassifiedType::NonZeroInt(it) => {
                let var = BvExpr::var(name.clone(), it.width);
                self.domain_hyps
                    .push(BvCond::ne(var.clone(), BvExpr::konst(0, it.width)));
                self.vars.insert(
                    name,
                    BvVarKind::Int {
                        expr: var,
                        ty: it,
                        has_bitwise: false,
                    },
                );
            }
            ClassifiedType::Slice { fixed_len } => {
                let len_expr = match fixed_len {
                    Some(n) => BvExpr::konst(n, 64),
                    None => BvExpr::var(format!("{name}_len"), 64),
                };
                self.vars.insert(name, BvVarKind::Slice { len_expr });
            }
            ClassifiedType::Bool => {
                let var = BvExpr::var(name.clone(), 1);
                self.vars.insert(
                    name,
                    BvVarKind::Bool {
                        cond: BvCond::eq(var, BvExpr::konst(1, 1)),
                    },
                );
            }
            ClassifiedType::RawPtr => {
                self.vars.insert(name.clone(), BvVarKind::RawPtr);
                self.add_refusal(format!(
                    "function `{}` takes raw pointer parameter `{name}` (pointer aliasing/provenance is outside BV safety scope)",
                    self.fn_name
                ));
            }
            ClassifiedType::Unsupported => {}
        }
    }

    fn walk_block(&mut self, block: &Block, propagate_expected_ty: bool) {
        let saved_path_len = self.path_hyps.len();
        let saved_vars = self.vars.clone();
        let saved_expected = self.expected_result_ty.clone();
        let last_idx = block.stmts.len().saturating_sub(1);

        for (i, stmt) in block.stmts.iter().enumerate() {
            let is_tail = propagate_expected_ty && i == last_idx && matches!(stmt, Stmt::Expr(_, None));
            if !is_tail {
                self.expected_result_ty = None;
            } else {
                self.expected_result_ty = saved_expected.clone();
            }
            self.walk_stmt(stmt);
        }

        self.expected_result_ty = saved_expected;
        self.path_hyps.truncate(saved_path_len);
        self.vars = saved_vars;
    }

    fn walk_block_retaining_vars(&mut self, block: &Block, propagate_expected_ty: bool) {
        let saved_expected = self.expected_result_ty.clone();
        let last_idx = block.stmts.len().saturating_sub(1);

        for (i, stmt) in block.stmts.iter().enumerate() {
            let is_tail = propagate_expected_ty && i == last_idx && matches!(stmt, Stmt::Expr(_, None));
            if !is_tail {
                self.expected_result_ty = None;
            } else {
                self.expected_result_ty = saved_expected.clone();
            }
            self.walk_stmt(stmt);
        }

        self.expected_result_ty = saved_expected;
    }

    fn walk_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Local(local) => {
                let declared_ty = match &local.pat {
                    Pat::Type(pt) => Some(pt.ty.as_ref()),
                    _ => None,
                };
                if let Some(ty) = declared_ty {
                    if matches!(classify_type(ty), ClassifiedType::RawPtr) {
                        self.add_refusal(format!(
                            "function `{}` declares a raw pointer local (outside BV safety scope)",
                            self.fn_name
                        ));
                    }
                }
                let ident = pat_ident(&local.pat);
                if let Some(init) = &local.init {
                    let prev_expected = self.expected_result_ty.clone();
                    self.expected_result_ty = declared_ty.cloned();
                    self.walk_expr(&init.expr);
                    self.expected_result_ty = prev_expected;

                    if let Some(name) = ident {
                        let hint_ty = declared_ty.and_then(|t| match classify_type(t) {
                            ClassifiedType::Int(it) | ClassifiedType::NonZeroInt(it) => Some(it),
                            _ => None,
                        });
                        if matches!(declared_ty.map(classify_type), Some(ClassifiedType::Bool)) {
                            if let Some(c) = self.eval_sym_cond(&init.expr) {
                                self.vars.insert(name, BvVarKind::Bool { cond: c });
                            } else {
                                let ssa = self.fresh_ssa(&name);
                                self.vars.insert(
                                    name,
                                    BvVarKind::Bool {
                                        cond: BvCond::eq(BvExpr::var(ssa, 1), BvExpr::konst(1, 1)),
                                    },
                                );
                            }
                        } else if let Some(sv) = self.eval_sym_expr(&init.expr, hint_ty) {
                            let bw = bv_expr_has_bitwise(&sv.expr)
                                || self.expr_has_bitwise_ast(&init.expr);
                            self.bind_int_value(name, sv, bw);
                        } else if let Some(c) = self.eval_sym_cond(&init.expr) {
                            self.vars.insert(name, BvVarKind::Bool { cond: c });
                        } else if let Some(ty) = declared_ty {
                            match classify_type(ty) {
                                ClassifiedType::Int(it) => self.bind_unconstrained_int(name, it),
                                ClassifiedType::NonZeroInt(it) => {
                                    let ssa = self.fresh_ssa(&name);
                                    let var = BvExpr::var(ssa, it.width);
                                    self.domain_hyps
                                        .push(BvCond::ne(var.clone(), BvExpr::konst(0, it.width)));
                                    self.vars.insert(
                                        name,
                                        BvVarKind::Int {
                                            expr: var,
                                            ty: it,
                                            has_bitwise: false,
                                        },
                                    );
                                }
                                ClassifiedType::Slice { fixed_len } => {
                                    let len_expr = match fixed_len {
                                        Some(n) => BvExpr::konst(n, 64),
                                        None => BvExpr::var(self.fresh_ssa(&format!("{name}_len")), 64),
                                    };
                                    self.vars.insert(name, BvVarKind::Slice { len_expr });
                                }
                                ClassifiedType::Bool => {
                                    let ssa = self.fresh_ssa(&name);
                                    self.vars.insert(
                                        name,
                                        BvVarKind::Bool {
                                            cond: BvCond::eq(
                                                BvExpr::var(ssa, 1),
                                                BvExpr::konst(1, 1),
                                            ),
                                        },
                                    );
                                }
                                ClassifiedType::RawPtr => {
                                    self.vars.insert(name, BvVarKind::RawPtr);
                                }
                                ClassifiedType::Unsupported => {}
                            }
                        } else if let Some(it) = self.infer_int_type(&init.expr) {
                            self.bind_unconstrained_int(name, it);
                        }
                    }

                    if let Some((_, div_expr)) = &init.diverge {
                        let prev = self.expected_result_ty.take();
                        self.walk_expr(div_expr);
                        self.expected_result_ty = prev;
                    }
                }
            }
            Stmt::Expr(expr, semi) => {
                if let Expr::If(eif) = expr {
                    self.walk_if(eif, true, semi.is_none());
                } else {
                    self.walk_expr(expr);
                }
            }
            Stmt::Macro(sm) => {
                self.walk_macro(&sm.mac, true);
            }
            Stmt::Item(item) => {
                self.check_nested_item(item);
            }
        }
    }

    fn check_nested_item(&mut self, item: &Item) {
        match item {
            Item::ForeignMod(_) => self.add_refusal(format!(
                "function `{}` contains an extern FFI block (outside BV safety scope)",
                self.fn_name
            )),
            Item::Union(u) => self.add_refusal(format!(
                "function `{}` declares union `{}` (outside BV safety scope)",
                self.fn_name, u.ident
            )),
            Item::Static(s) if !matches!(s.mutability, syn::StaticMutability::None) => {
                self.add_refusal(format!(
                    "function `{}` declares mutable static `{}` (outside BV safety scope)",
                    self.fn_name, s.ident
                ));
            }
            _ => {}
        }
    }

    fn walk_if(
        &mut self,
        eif: &ExprIf,
        allow_early_return_refinement: bool,
        propagate_expected_ty: bool,
    ) {
        let saved_expected = self.expected_result_ty.clone();
        self.expected_result_ty = None;
        self.walk_expr(&eif.cond);
        let cond_c = self.eval_sym_cond(&eif.cond);

        let before_path = self.path_hyps.len();
        let vars_before = self.vars.clone();

        // Then branch
        if let Some(c) = &cond_c {
            self.path_hyps.push(c.clone());
        }
        self.expected_result_ty = if propagate_expected_ty {
            saved_expected.clone()
        } else {
            None
        };
        self.walk_block_retaining_vars(&eif.then_branch, propagate_expected_ty);
        let then_vars = self.vars.clone();
        let then_diverges = block_unconditionally_diverges(&eif.then_branch);

        self.path_hyps.truncate(before_path);
        self.vars = vars_before.clone();

        // Else branch
        if let Some((_, else_expr)) = &eif.else_branch {
            if let Some(c) = &cond_c {
                self.path_hyps.push(BvCond::not(c.clone()));
            }
            self.expected_result_ty = if propagate_expected_ty {
                saved_expected.clone()
            } else {
                None
            };
            match strip_parens(else_expr) {
                Expr::Block(b) => self.walk_block_retaining_vars(&b.block, propagate_expected_ty),
                Expr::If(nested_if) => self.walk_if(nested_if, false, propagate_expected_ty),
                other => self.walk_expr(other),
            }
            let else_vars = self.vars.clone();
            let else_diverges = expr_diverges(else_expr);

            self.path_hyps.truncate(before_path);
            self.expected_result_ty = saved_expected;

            if allow_early_return_refinement && then_diverges && !else_diverges {
                self.vars = else_vars;
                if let Some(c) = cond_c {
                    self.path_hyps.push(BvCond::not(c));
                }
            } else if allow_early_return_refinement && else_diverges && !then_diverges {
                self.vars = then_vars;
                if let Some(c) = cond_c {
                    self.path_hyps.push(c);
                }
            } else {
                // Sound phi-merge of any variables mutated in either branch.
                self.vars = vars_before;
                self.merge_branch_vars(cond_c.as_ref(), &then_vars, &else_vars);
            }
        } else {
            self.expected_result_ty = saved_expected;
            if allow_early_return_refinement && then_diverges {
                self.vars = vars_before;
                if let Some(c) = cond_c {
                    self.path_hyps.push(BvCond::not(c));
                }
            } else {
                let else_vars = vars_before.clone();
                self.vars = vars_before;
                self.merge_branch_vars(cond_c.as_ref(), &then_vars, &else_vars);
            }
        }
    }

    fn merge_branch_vars(
        &mut self,
        cond: Option<&BvCond>,
        then_vars: &BTreeMap<String, BvVarKind>,
        else_vars: &BTreeMap<String, BvVarKind>,
    ) {
        let existing_keys: Vec<String> = self.vars.keys().cloned().collect();
        for name in existing_keys {
            let Some(BvVarKind::Int {
                expr: orig_e,
                ty: orig_ty,
                has_bitwise: orig_bw,
            }) = self.vars.get(&name).cloned()
            else {
                continue;
            };
            let then_int = match then_vars.get(&name) {
                Some(BvVarKind::Int {
                    expr,
                    ty,
                    has_bitwise,
                }) => Some((expr.clone(), *ty, *has_bitwise)),
                _ => None,
            };
            let else_int = match else_vars.get(&name) {
                Some(BvVarKind::Int {
                    expr,
                    ty,
                    has_bitwise,
                }) => Some((expr.clone(), *ty, *has_bitwise)),
                _ => None,
            };
            let (Some((te, tt, tbw)), Some((ee, et, ebw))) = (then_int, else_int) else {
                continue;
            };
            if te == orig_e && ee == orig_e {
                continue;
            }
            if tt == orig_ty && et == orig_ty {
                if te == ee {
                    self.bind_int_value(
                        name,
                        BvSymVal { expr: te, ty: orig_ty },
                        tbw || ebw || orig_bw,
                    );
                } else if let Some(c) = cond {
                    let merged = BvExpr::ite(c.clone(), te, ee);
                    self.bind_int_value(
                        name,
                        BvSymVal {
                            expr: merged,
                            ty: orig_ty,
                        },
                        tbw || ebw || orig_bw,
                    );
                } else {
                    self.bind_unconstrained_int(name, orig_ty);
                }
            }
        }
    }

    fn walk_expr(&mut self, expr: &Expr) {
        match expr {
            Expr::Unsafe(u) => {
                let prev = self.in_unsafe_block;
                self.in_unsafe_block = true;
                self.walk_block(&u.block, true);
                self.in_unsafe_block = prev;
            }
            Expr::Block(b) => self.walk_block(&b.block, true),
            Expr::If(eif) => self.walk_if(eif, false, true),
            Expr::Paren(p) => self.walk_expr(&p.expr),
            Expr::Group(g) => self.walk_expr(&g.expr),
            Expr::Reference(r) => {
                let prev = self.expected_result_ty.take();
                self.walk_expr(&r.expr);
                self.expected_result_ty = prev;
            }
            Expr::Return(r) => {
                if let Some(e) = &r.expr {
                    let prev = self.expected_result_ty.clone();
                    self.expected_result_ty = self.fn_ret_type.clone();
                    self.walk_expr(e);
                    self.expected_result_ty = prev;
                }
            }
            Expr::Unary(u) => self.walk_unary(u),
            Expr::Cast(c) => self.walk_cast(c),
            Expr::Binary(b) => self.walk_binary(b),
            Expr::Assign(a) => self.walk_assign(a),
            Expr::MethodCall(mc) => self.walk_method_call(mc),
            Expr::Call(call) => self.walk_call(call),
            Expr::Index(idx) => self.walk_index(idx),
            Expr::Macro(em) => self.walk_macro(&em.mac, false),
            Expr::ForLoop(fl) => self.walk_for_loop(fl),
            Expr::While(wl) => {
                let prev = self.expected_result_ty.take();
                self.walk_expr(&wl.cond);
                self.expected_result_ty = prev;
                if block_contains_unsafe_or_checked_op(&wl.body) {
                    self.add_refusal(format!(
                        "function `{}` contains a `while` loop with unsafe/unchecked operations (requires an explicit loop invariant; outside BV safety scope)",
                        self.fn_name
                    ));
                }
            }
            Expr::Loop(lp) => {
                if block_contains_unsafe_or_checked_op(&lp.body) {
                    self.add_refusal(format!(
                        "function `{}` contains an unbounded `loop` with unsafe/unchecked operations (outside BV safety scope)",
                        self.fn_name
                    ));
                }
            }
            Expr::Match(m) => self.walk_match(m),
            Expr::Tuple(t) => {
                let prev = self.expected_result_ty.take();
                for e in &t.elems {
                    self.walk_expr(e);
                }
                self.expected_result_ty = prev;
            }
            Expr::Array(a) => {
                let prev = self.expected_result_ty.take();
                for e in &a.elems {
                    self.walk_expr(e);
                }
                self.expected_result_ty = prev;
            }
            Expr::Field(f) => {
                let prev = self.expected_result_ty.take();
                self.walk_expr(&f.base);
                self.expected_result_ty = prev;
            }
            Expr::Let(l) => {
                let prev = self.expected_result_ty.take();
                self.walk_expr(&l.expr);
                self.expected_result_ty = prev;
            }
            Expr::Try(t) => {
                let prev = self.expected_result_ty.take();
                self.walk_expr(&t.expr);
                self.expected_result_ty = prev;
            }
            Expr::Range(r) => {
                let prev = self.expected_result_ty.take();
                if let Some(s) = &r.start {
                    self.walk_expr(s);
                }
                if let Some(e) = &r.end {
                    self.walk_expr(e);
                }
                self.expected_result_ty = prev;
            }
            _ => {}
        }
    }

    fn walk_match(&mut self, m: &ExprMatch) {
        let saved_expected = self.expected_result_ty.clone();
        self.expected_result_ty = None;
        self.walk_expr(&m.expr);

        let scrut_ty = self.infer_int_type(&m.expr);
        let scrut_val = self.eval_sym_expr(&m.expr, scrut_ty);
        let mut prior_arm_conds: Vec<BvCond> = Vec::new();

        for arm in &m.arms {
            let before_path = self.path_hyps.len();
            let vars_before = self.vars.clone();

            // Prior unguarded arm patterns did NOT match.
            for prev in &prior_arm_conds {
                self.path_hyps.push(BvCond::not(prev.clone()));
            }

            let pat_cond = scrut_val
                .as_ref()
                .and_then(|sv| self.eval_match_pat_cond(&arm.pat, sv));
            if let Some(pc) = &pat_cond {
                self.path_hyps.push(pc.clone());
            }

            if let Some((_, guard)) = &arm.guard {
                self.expected_result_ty = None;
                self.walk_expr(guard);
                if let Some(gc) = self.eval_sym_cond(guard) {
                    self.path_hyps.push(gc);
                }
            }

            self.expected_result_ty = saved_expected.clone();
            self.walk_expr(&arm.body);

            self.path_hyps.truncate(before_path);
            self.vars = vars_before;

            if arm.guard.is_none() {
                if let Some(pc) = pat_cond {
                    prior_arm_conds.push(pc);
                }
            }
        }
        self.expected_result_ty = saved_expected;
    }

    fn eval_match_pat_cond(&self, pat: &Pat, scrut: &BvSymVal) -> Option<BvCond> {
        match pat {
            Pat::Wild(_) => None,
            Pat::Lit(el) => {
                let sv = self.eval_lit_expr(el, Some(scrut.ty))?;
                let sv = bv_cast(sv, scrut.ty);
                Some(BvCond::eq(scrut.expr.clone(), sv.expr))
            }
            Pat::Range(er) => self.eval_range_contains_cond(er, scrut),
            Pat::Or(po) => {
                let mut acc: Option<BvCond> = None;
                for case in &po.cases {
                    let c = self.eval_match_pat_cond(case, scrut)?;
                    acc = Some(match acc {
                        None => c,
                        Some(prev) => BvCond::or(prev, c),
                    });
                }
                acc
            }
            Pat::Paren(pp) => self.eval_match_pat_cond(&pp.pat, scrut),
            _ => None,
        }
    }

    fn walk_unary(&mut self, u: &ExprUnary) {
        if matches!(u.op, UnOp::Deref(_)) {
            let is_safe_slice_ref_deref = match strip_parens(&u.expr) {
                Expr::MethodCall(mc) => {
                    let mname = mc.method.to_string();
                    mname == "get_unchecked" || mname == "get_unchecked_mut"
                }
                Expr::Path(p) => {
                    let ident = path_last_ident(p);
                    ident.is_some_and(|n| !matches!(self.vars.get(&n), Some(BvVarKind::RawPtr)))
                        && !self.in_unsafe_block
                }
                _ => false,
            };
            let is_raw_ptr_expr = self.is_raw_pointer_expr(&u.expr);
            if is_raw_ptr_expr || (self.in_unsafe_block && !is_safe_slice_ref_deref) {
                self.add_refusal(format!(
                    "function `{}` performs a raw pointer dereference (outside BV safety scope)",
                    self.fn_name
                ));
            }
        }
        let prev = self.expected_result_ty.take();
        self.walk_expr(&u.expr);
        self.expected_result_ty = prev;
    }

    fn is_raw_pointer_expr(&self, expr: &Expr) -> bool {
        match strip_parens(expr) {
            Expr::Path(p) => path_last_ident(p)
                .is_some_and(|n| matches!(self.vars.get(&n), Some(BvVarKind::RawPtr))),
            Expr::Cast(c) => matches!(classify_type(&c.ty), ClassifiedType::RawPtr),
            Expr::MethodCall(mc) => {
                let m = mc.method.to_string();
                matches!(
                    m.as_str(),
                    "as_ptr"
                        | "as_mut_ptr"
                        | "add"
                        | "sub"
                        | "offset"
                        | "wrapping_add"
                        | "wrapping_sub"
                        | "wrapping_offset"
                        | "cast"
                ) && (m == "as_ptr"
                    || m == "as_mut_ptr"
                    || self.is_raw_pointer_expr(&mc.receiver))
            }
            _ => false,
        }
    }

    fn walk_cast(&mut self, c: &ExprCast) {
        if matches!(classify_type(&c.ty), ClassifiedType::RawPtr) {
            self.add_refusal(format!(
                "function `{}` casts to a raw pointer (outside BV safety scope)",
                self.fn_name
            ));
        }
        let prev = self.expected_result_ty.take();
        self.walk_expr(&c.expr);
        self.expected_result_ty = prev;
    }

    fn walk_assign(&mut self, a: &ExprAssign) {
        let prev = self.expected_result_ty.take();
        self.walk_expr(&a.right);
        self.expected_result_ty = prev;

        if let Expr::Path(p) = strip_parens(&a.left) {
            if let Some(name) = path_last_ident(p) {
                let old_ty = match self.vars.get(&name) {
                    Some(BvVarKind::Int { ty, .. }) => Some(*ty),
                    _ => None,
                };
                if let Some(sv) = self.eval_sym_expr(&a.right, old_ty) {
                    let target_ty = old_ty.unwrap_or(sv.ty);
                    let coerced = bv_cast(sv, target_ty);
                    let bw = bv_expr_has_bitwise(&coerced.expr)
                        || self.expr_has_bitwise_ast(&a.right);
                    self.bind_int_value(name, coerced, bw);
                } else if let Some(ty) = old_ty {
                    self.bind_unconstrained_int(name, ty);
                }
            }
        }
    }

    fn walk_binary(&mut self, b: &ExprBinary) {
        let prev_expected = self.expected_result_ty.take();

        // Short-circuit `&&` and `||`: left condition holds (or fails) while checking right!
        if matches!(b.op, BinOp::And(_)) {
            self.walk_expr(&b.left);
            let saved_len = self.path_hyps.len();
            if let Some(lc) = self.eval_sym_cond(&b.left) {
                self.path_hyps.push(lc);
            }
            self.walk_expr(&b.right);
            self.path_hyps.truncate(saved_len);
            self.expected_result_ty = prev_expected;
            return;
        }
        if matches!(b.op, BinOp::Or(_)) {
            self.walk_expr(&b.left);
            let saved_len = self.path_hyps.len();
            if let Some(lc) = self.eval_sym_cond(&b.left) {
                self.path_hyps.push(BvCond::not(lc));
            }
            self.walk_expr(&b.right);
            self.path_hyps.truncate(saved_len);
            self.expected_result_ty = prev_expected;
            return;
        }

        // Compound assignments: `+=`, `-=`, `*=`, `&=`, `|=`, `^=`, `<<=`, `>>=`.
        if matches!(
            b.op,
            BinOp::AddAssign(_)
                | BinOp::SubAssign(_)
                | BinOp::MulAssign(_)
                | BinOp::BitAndAssign(_)
                | BinOp::BitOrAssign(_)
                | BinOp::BitXorAssign(_)
                | BinOp::ShlAssign(_)
                | BinOp::ShrAssign(_)
        ) {
            self.walk_expr(&b.right);
            if let Expr::Path(p) = strip_parens(&b.left) {
                if let Some(name) = path_last_ident(p) {
                    if let Some(BvVarKind::Int {
                        expr: old_expr,
                        ty,
                        has_bitwise: old_bw,
                    }) = self.vars.get(&name).cloned()
                    {
                        let rhs_hint = if matches!(b.op, BinOp::ShlAssign(_) | BinOp::ShrAssign(_))
                        {
                            None
                        } else {
                            Some(ty)
                        };
                        if let Some(rv) = self.eval_sym_expr(&b.right, rhs_hint) {
                            // Check signed overflow on `+=`, `-=`, `*=`.
                            if ty.signed
                                && matches!(
                                    b.op,
                                    BinOp::AddAssign(_)
                                        | BinOp::SubAssign(_)
                                        | BinOp::MulAssign(_)
                                )
                            {
                                let (op_name, needle) = match b.op {
                                    BinOp::AddAssign(_) => ("add", "+="),
                                    BinOp::SubAssign(_) => ("sub", "-="),
                                    BinOp::MulAssign(_) => ("mul", "*="),
                                    _ => unreachable!(),
                                };
                                let rhs_coerced = bv_cast(rv.clone(), ty);
                                if let Some(prop) = exact_signed_no_overflow(
                                    op_name,
                                    old_expr.clone(),
                                    rhs_coerced.expr,
                                    ty.width,
                                ) {
                                    self.emit_site(
                                        BvSafetyKind::ExactSignedOverflow {
                                            op: op_name.to_string(),
                                            width: ty.width,
                                        },
                                        needle,
                                        prop,
                                        true,
                                        format!(
                                            "exact signed i{} compound `{needle}` must not overflow",
                                            ty.width
                                        ),
                                    );
                                }
                            }

                            let (new_expr, new_bw) = match b.op {
                                BinOp::AddAssign(_) => {
                                    let r = bv_cast(rv, ty);
                                    (BvExpr::add(old_expr, r.expr), old_bw)
                                }
                                BinOp::SubAssign(_) => {
                                    let r = bv_cast(rv, ty);
                                    (BvExpr::sub(old_expr, r.expr), old_bw)
                                }
                                BinOp::MulAssign(_) => {
                                    let r = bv_cast(rv, ty);
                                    (bv_smart_mul(old_expr, r.expr, ty.width), old_bw)
                                }
                                BinOp::BitAndAssign(_) => {
                                    let r = bv_cast(rv, ty);
                                    (BvExpr::bit_and(old_expr, r.expr), true)
                                }
                                BinOp::BitOrAssign(_) => {
                                    let r = bv_cast(rv, ty);
                                    (BvExpr::bit_or(old_expr, r.expr), true)
                                }
                                BinOp::BitXorAssign(_) => {
                                    let r = bv_cast(rv, ty);
                                    (BvExpr::bit_xor(old_expr, r.expr), true)
                                }
                                BinOp::ShlAssign(_) => {
                                    let amt = bv_coerce_shift_amt(rv, ty.width);
                                    (BvExpr::shl(old_expr, amt), true)
                                }
                                BinOp::ShrAssign(_) => {
                                    let amt = bv_coerce_shift_amt(rv, ty.width);
                                    let shifted = if ty.signed {
                                        BvExpr::ashr(old_expr, amt)
                                    } else {
                                        BvExpr::lshr(old_expr, amt)
                                    };
                                    (shifted, true)
                                }
                                _ => unreachable!(),
                            };
                            self.bind_int_value(
                                name,
                                BvSymVal {
                                    expr: new_expr,
                                    ty,
                                },
                                new_bw,
                            );
                        } else {
                            self.bind_unconstrained_int(name, ty);
                        }
                    }
                }
            }
            self.expected_result_ty = prev_expected;
            return;
        }

        self.walk_expr(&b.left);
        self.walk_expr(&b.right);

        match b.op {
            BinOp::Add(_) | BinOp::Sub(_) | BinOp::Mul(_) => {
                let lhs_ty = self.infer_int_type(&b.left);
                let rhs_ty = self.infer_int_type(&b.right);
                if let Some(it) = lhs_ty.or(rhs_ty).filter(|t| t.signed) {
                    let (op_name, needle) = match b.op {
                        BinOp::Add(_) => ("add", "+"),
                        BinOp::Sub(_) => ("sub", "-"),
                        BinOp::Mul(_) => ("mul", "*"),
                        _ => unreachable!(),
                    };
                    if let (Some(lv), Some(rv)) = (
                        self.eval_sym_expr(&b.left, Some(it)),
                        self.eval_sym_expr(&b.right, Some(it)),
                    ) {
                        let lv = bv_cast(lv, it);
                        let rv = bv_cast(rv, it);
                        if let Some(prop) =
                            exact_signed_no_overflow(op_name, lv.expr, rv.expr, it.width)
                        {
                            self.emit_site(
                                BvSafetyKind::ExactSignedOverflow {
                                    op: op_name.to_string(),
                                    width: it.width,
                                },
                                needle,
                                prop,
                                true,
                                format!("exact signed i{} `{op_name}` must not overflow", it.width),
                            );
                        }
                    }
                }
            }
            BinOp::BitAnd(_) => {
                // Recognize alignment-up bit-twiddling: `(x + (align - 1)) & !(align - 1)`
                let ty = self
                    .infer_int_type(&b.left)
                    .or_else(|| self.infer_int_type(&b.right));
                if let Some(it) = ty.filter(|t| !t.signed) {
                    if let (Some(lv), Some(rv)) = (
                        self.eval_sym_expr(&b.left, Some(it)),
                        self.eval_sym_expr(&b.right, Some(it)),
                    ) {
                        let lv = bv_cast(lv, it);
                        let rv = bv_cast(rv, it);
                        if let Some((base_x, align, mask, res)) =
                            match_align_up_pattern(&lv.expr, &rv.expr, it.width)
                        {
                            let w = it.width;
                            let prop = BvCond::and(
                                bv_is_power_of_two(align.clone(), w),
                                BvCond::and(
                                    BvCond::uge(res.clone(), base_x.clone()),
                                    BvCond::and(
                                        BvCond::eq(
                                            BvExpr::bit_and(res.clone(), mask),
                                            BvExpr::konst(0, w),
                                        ),
                                        BvCond::ult(BvExpr::sub(res, base_x), align),
                                    ),
                                ),
                            );
                            self.emit_site(
                                BvSafetyKind::AlignmentMath { width: w },
                                "&",
                                prop,
                                true,
                                format!(
                                    "alignment-up bitmask `(x + (align - 1)) & !(align - 1)` on u{w} requires power-of-two `align`, no wraparound, exact alignment, and `< align` padding"
                                ),
                            );
                        }
                    }
                }
            }
            _ => {}
        }

        self.expected_result_ty = prev_expected;
    }

    fn walk_index(&mut self, idx: &ExprIndex) {
        let prev = self.expected_result_ty.take();
        self.walk_expr(&idx.expr);
        self.walk_expr(&idx.index);
        self.expected_result_ty = prev;

        if let Some(len_e) = self.slice_len_expr(&idx.expr) {
            if let Some(i_sv) = self.eval_sym_expr(&idx.index, Some(BvIntType::USIZE)) {
                let is_bitwise_relevant = bv_expr_has_bitwise(&i_sv.expr)
                    || self.expr_has_bitwise_ast(&idx.index)
                    || self.path_hyps.iter().any(bv_cond_has_bitwise);
                if is_bitwise_relevant {
                    let i_64 = bv_cast(i_sv, BvIntType::USIZE).expr;
                    self.emit_site(
                        BvSafetyKind::BitwiseSliceBounds,
                        "[",
                        BvCond::ult(i_64, len_e),
                        true,
                        "bitwise slice/array indexing `arr[idx]` requires `idx < arr.len()`".into(),
                    );
                }
            }
        }
    }

    fn walk_method_call(&mut self, mc: &ExprMethodCall) {
        let prev = self.expected_result_ty.take();
        let mname = mc.method.to_string();
        self.walk_expr(&mc.receiver);
        for arg in &mc.args {
            self.walk_expr(arg);
        }
        self.expected_result_ty = prev;

        // Refuse low-level raw pointer / uninit methods fail-closed.
        if matches!(
            mname.as_str(),
            "as_ptr"
                | "as_mut_ptr"
                | "from_raw_parts"
                | "from_raw_parts_mut"
                | "set_len"
                | "assume_init"
                | "assume_init_read"
                | "assume_init_ref"
                | "assume_init_mut"
                | "assume_init_drop"
                | "read"
                | "write"
                | "offset"
                | "copy_to"
                | "copy_from"
                | "copy_to_nonoverlapping"
                | "copy_from_nonoverlapping"
        ) {
            self.add_refusal(format!(
                "function `{}` calls unsupported low-level method `.{mname}(...)` (outside BV safety scope)",
                self.fn_name
            ));
            return;
        }
        if matches!(mname.as_str(), "add" | "sub") && self.is_raw_pointer_expr(&mc.receiver) {
            self.add_refusal(format!(
                "function `{}` performs raw pointer arithmetic `.{mname}(...)` (outside BV safety scope)",
                self.fn_name
            ));
            return;
        }

        match mname.as_str() {
            "get_unchecked" | "get_unchecked_mut" => {
                if let Some(len_e) = self.slice_len_expr(&mc.receiver) {
                    if let Some(arg) = mc.args.first() {
                        if let Expr::Range(r) = strip_parens(arg) {
                            if let Some(prop) = self.range_in_bounds_cond(r, len_e) {
                                self.emit_site(
                                    BvSafetyKind::BitwiseSliceBounds,
                                    &mname,
                                    prop,
                                    true,
                                    format!("`{mname}(range)` requires exact `start <= end <= len`"),
                                );
                            }
                        } else if let Some(idx_sv) =
                            self.eval_sym_expr(arg, Some(BvIntType::USIZE))
                        {
                            let idx_64 = bv_cast(idx_sv, BvIntType::USIZE).expr;
                            self.emit_site(
                                BvSafetyKind::BitwiseSliceBounds,
                                &mname,
                                BvCond::ult(idx_64, len_e),
                                true,
                                format!("`{mname}(idx)` requires exact 64-bit `idx < slice.len()`"),
                            );
                        } else {
                            // Unmodeled index expression -> bind unconstrained fresh u64 so it cannot silently pass.
                            let unk = BvExpr::var(self.fresh_ssa("unmodeled_idx"), 64);
                            self.emit_site(
                                BvSafetyKind::BitwiseSliceBounds,
                                &mname,
                                BvCond::ult(unk, len_e),
                                true,
                                format!("`{mname}(idx)` with unmodeled index expression"),
                            );
                        }
                    }
                }
            }
            "unchecked_add" | "unchecked_sub" | "unchecked_mul" | "unchecked_shl"
            | "unchecked_shr" => {
                let op = mname.trim_start_matches("unchecked_").to_string();
                let ty = self
                    .infer_int_type(&mc.receiver)
                    .or_else(|| {
                        if op == "shl" || op == "shr" {
                            None
                        } else {
                            mc.args.first().and_then(|a| self.infer_int_type(a))
                        }
                    })
                    .unwrap_or(BvIntType::USIZE);
                self.emit_unchecked_arith_site(
                    &op,
                    &mname,
                    ty,
                    &mc.receiver,
                    mc.args.first(),
                );
            }
            _ => {}
        }
    }

    fn emit_unchecked_arith_site(
        &mut self,
        op: &str,
        needle: &str,
        ty: BvIntType,
        lhs_expr: &Expr,
        rhs_expr: Option<&Expr>,
    ) {
        let Some(rhs_expr) = rhs_expr else {
            return;
        };
        if op == "shl" || op == "shr" {
            let rhs_hint = self.infer_int_type(rhs_expr).unwrap_or(BvIntType::U32);
            let rhs_bv = self
                .eval_sym_expr(rhs_expr, Some(rhs_hint))
                .unwrap_or_else(|| BvSymVal {
                    expr: BvExpr::var(self.fresh_ssa("unmodeled_shift"), rhs_hint.width),
                    ty: rhs_hint,
                });
            // In two's complement, `ult(rhs, width)` where `width <= 64 < 2^(rhs.width - 1)`
            // holds iff `0 <= rhs < width` for BOTH unsigned and signed `rhs`!
            let prop = BvCond::ult(rhs_bv.expr, BvExpr::konst(ty.width as u64, rhs_bv.ty.width));
            self.emit_site(
                BvSafetyKind::ExactUncheckedArithmetic {
                    op: op.to_string(),
                    width: ty.width,
                    signed: ty.signed,
                },
                needle,
                prop,
                true,
                format!(
                    "`{needle}` on {}{} requires shift amount < {}",
                    if ty.signed { "i" } else { "u" },
                    ty.width,
                    ty.width
                ),
            );
            return;
        }

        let lv = self
            .eval_sym_expr(lhs_expr, Some(ty))
            .map(|v| bv_cast(v, ty))
            .unwrap_or_else(|| BvSymVal {
                expr: BvExpr::var(self.fresh_ssa("unmodeled_lhs"), ty.width),
                ty,
            });
        let rv = self
            .eval_sym_expr(rhs_expr, Some(ty))
            .map(|v| bv_cast(v, ty))
            .unwrap_or_else(|| BvSymVal {
                expr: BvExpr::var(self.fresh_ssa("unmodeled_rhs"), ty.width),
                ty,
            });

        let prop = if ty.signed {
            exact_signed_no_overflow(op, lv.expr, rv.expr, ty.width)
        } else {
            exact_unsigned_no_overflow(op, lv.expr, rv.expr, ty.width)
        };
        if let Some(prop) = prop {
            self.emit_site(
                BvSafetyKind::ExactUncheckedArithmetic {
                    op: op.to_string(),
                    width: ty.width,
                    signed: ty.signed,
                },
                needle,
                prop,
                true,
                format!(
                    "exact {}{}-bit `{needle}` must not overflow/underflow",
                    if ty.signed { "i" } else { "u" },
                    ty.width
                ),
            );
        }
    }

    fn walk_call(&mut self, call: &ExprCall) {
        let saved_expected = self.expected_result_ty.clone();

        // Preserve inner expected type through `Some(expr)` / `Ok(expr)` for return-position transmute.
        let inner_arg_expected = if let Expr::Path(ep) = strip_parens(&call.func) {
            let last = path_last_ident(ep).unwrap_or_default();
            if (last == "Some" || last == "Ok") && call.args.len() == 1 {
                saved_expected
                    .as_ref()
                    .and_then(unwrap_option_or_result_inner)
            } else {
                None
            }
        } else {
            None
        };

        self.expected_result_ty = None;
        self.walk_expr(&call.func);
        for (i, arg) in call.args.iter().enumerate() {
            self.expected_result_ty = if i == 0 {
                inner_arg_expected.clone()
            } else {
                None
            };
            self.walk_expr(arg);
        }
        self.expected_result_ty = saved_expected.clone();

        let Expr::Path(ep) = strip_parens(&call.func) else {
            return;
        };
        let full = path_to_string(ep);
        let segs: Vec<&syn::PathSegment> = ep.path.segments.iter().collect();
        let last_seg = match segs.last() {
            Some(s) => *s,
            None => return,
        };
        let last = last_seg.ident.to_string();
        let prev_seg = if segs.len() >= 2 {
            Some(segs[segs.len() - 2])
        } else {
            None
        };
        let prev_name = prev_seg.map(|s| s.ident.to_string());

        // 1. `transmute` & `transmute_copy`
        if last == "transmute_copy" {
            self.add_refusal(format!(
                "function `{}` calls `{full}` (transmute_copy is outside BV safety scope)",
                self.fn_name
            ));
            return;
        }
        if last == "transmute" {
            self.handle_transmute_call(last_seg, &full, call, saved_expected.as_ref());
            return;
        }

        // 2. Low-level memory intrinsics -> fail-closed refusal
        if matches!(
            last.as_str(),
            "from_raw_parts"
                | "from_raw_parts_mut"
                | "read"
                | "write"
                | "copy"
                | "copy_nonoverlapping"
                | "drop_in_place"
                | "zeroed"
                | "uninitialized"
        ) {
            self.add_refusal(format!(
                "function `{}` calls low-level memory intrinsic `{full}` (outside BV safety scope)",
                self.fn_name
            ));
            return;
        }

        // 3. `NonZero*::new_unchecked(x)` and `NonZero::<T>::new_unchecked(x)`
        if last == "new_unchecked" {
            if let Some(pseg) = prev_seg {
                let pname = pseg.ident.to_string();
                let nz_ty = BvIntType::from_nonzero_ident(&pname).or_else(|| {
                    if pname == "NonZero" {
                        extract_first_type_arg(&pseg.arguments)
                            .and_then(type_as_int)
                            .or_else(|| call.args.first().and_then(|a| self.infer_int_type(a)))
                            .or_else(|| {
                                saved_expected
                                    .as_ref()
                                    .and_then(|t| match classify_type(t) {
                                        ClassifiedType::NonZeroInt(it) => Some(it),
                                        _ => None,
                                    })
                            })
                    } else {
                        None
                    }
                });
                if let Some(it) = nz_ty {
                    if let Some(arg) = call.args.first() {
                        let xv = self
                            .eval_sym_expr(arg, Some(it))
                            .map(|v| bv_cast(v, it))
                            .unwrap_or_else(|| BvSymVal {
                                expr: BvExpr::var(self.fresh_ssa("unmodeled_nz"), it.width),
                                ty: it,
                            });
                        self.emit_site(
                            BvSafetyKind::NonZeroUnchecked {
                                width: it.width,
                                signed: it.signed,
                            },
                            "new_unchecked",
                            BvCond::ne(xv.expr, BvExpr::konst(0, it.width)),
                            true,
                            format!(
                                "`{pname}::new_unchecked(x)` requires exact {}{}-bit `x != 0`",
                                if it.signed { "i" } else { "u" },
                                it.width
                            ),
                        );
                    }
                    return;
                }
            }
        }

        // 4. `char::from_u32_unchecked(x)`
        if last == "from_u32_unchecked" {
            if let Some(arg) = call.args.first() {
                let xv = self
                    .eval_sym_expr(arg, Some(BvIntType::U32))
                    .map(|v| bv_cast(v, BvIntType::U32))
                    .unwrap_or_else(|| BvSymVal {
                        expr: BvExpr::var(self.fresh_ssa("unmodeled_char"), 32),
                        ty: BvIntType::U32,
                    });
                let x = xv.expr;
                let valid_unicode = BvCond::and(
                    BvCond::ule(x.clone(), BvExpr::konst(0x10_FFFF, 32)),
                    BvCond::or(
                        BvCond::ult(x.clone(), BvExpr::konst(0xD800, 32)),
                        BvCond::ugt(x, BvExpr::konst(0xDFFF, 32)),
                    ),
                );
                self.emit_site(
                    BvSafetyKind::CharFromU32Unchecked,
                    "from_u32_unchecked",
                    valid_unicode,
                    true,
                    "`char::from_u32_unchecked(x)` requires `x <= 0x10FFFF && (x < 0xD800 || x > 0xDFFF)`".into(),
                );
            }
            return;
        }

        // 5. `Layout::from_size_align_unchecked(size, align)`
        if last == "from_size_align_unchecked" {
            if let (Some(size_arg), Some(align_arg)) = (call.args.first(), call.args.get(1)) {
                let size = self
                    .eval_sym_expr(size_arg, Some(BvIntType::USIZE))
                    .map(|v| bv_cast(v, BvIntType::USIZE).expr)
                    .unwrap_or_else(|| BvExpr::var(self.fresh_ssa("unmodeled_size"), 64));
                let align = self
                    .eval_sym_expr(align_arg, Some(BvIntType::USIZE))
                    .map(|v| bv_cast(v, BvIntType::USIZE).expr)
                    .unwrap_or_else(|| BvExpr::var(self.fresh_ssa("unmodeled_align"), 64));
                // Exact 64-bit Rust std `Layout` validity invariant:
                // align != 0 && (align & (align - 1)) == 0 && size <= (i64::MAX as u64) - (align - 1)
                let max_size = BvExpr::sub(
                    BvExpr::konst(i64::MAX as u64, 64),
                    BvExpr::sub(align.clone(), BvExpr::konst(1, 64)),
                );
                let prop = BvCond::and(
                    bv_is_power_of_two(align, 64),
                    BvCond::ule(size, max_size),
                );
                self.emit_site(
                    BvSafetyKind::LayoutFromSizeAlignUnchecked,
                    "from_size_align_unchecked",
                    prop,
                    true,
                    "`Layout::from_size_align_unchecked(size, align)` requires power-of-two `align` and `size <= (i64::MAX as u64) - (align - 1)`".into(),
                );
            }
            return;
        }

        // 6. Intrinsic-form `unchecked_add/sub/mul/shl/shr(a, b)`
        if matches!(
            last.as_str(),
            "unchecked_add"
                | "unchecked_sub"
                | "unchecked_mul"
                | "unchecked_shl"
                | "unchecked_shr"
        ) && call.args.len() == 2
        {
            let op = last.trim_start_matches("unchecked_");
            let ty = prev_name
                .as_deref()
                .and_then(BvIntType::from_ident)
                .or_else(|| self.infer_int_type(&call.args[0]))
                .or_else(|| {
                    if op == "shl" || op == "shr" {
                        None
                    } else {
                        self.infer_int_type(&call.args[1])
                    }
                })
                .unwrap_or(BvIntType::USIZE);
            self.emit_unchecked_arith_site(op, &last, ty, &call.args[0], call.args.get(1));
        }
    }

    fn handle_transmute_call(
        &mut self,
        transmute_seg: &syn::PathSegment,
        full_path: &str,
        call: &ExprCall,
        expected_dst: Option<&Type>,
    ) {
        let mut turbo_src: Option<&Type> = None;
        let mut turbo_dst: Option<&Type> = None;
        if let PathArguments::AngleBracketed(ab) = &transmute_seg.arguments {
            let tys: Vec<&Type> = ab
                .args
                .iter()
                .filter_map(|ga| match ga {
                    GenericArgument::Type(t) => Some(t),
                    _ => None,
                })
                .collect();
            if tys.len() == 2 {
                turbo_src = Some(tys[0]);
                turbo_dst = Some(tys[1]);
            }
        }

        let dst_ty = turbo_dst.or(expected_dst);
        let Some(dst_ty) = dst_ty else {
            self.add_refusal(format!(
                "function `{}` calls `{full_path}` without a resolvable #[repr(int)] unit-enum target type (refused fail-closed)",
                self.fn_name
            ));
            return;
        };

        // Target type must be a statically collected `#[repr(int)]` unit enum (reject floats,
        // pointers, non-unit enums, unknown structs/types!).
        let Some(dst_name) = type_path_name(dst_ty) else {
            self.add_refusal(format!(
                "function `{}` calls `{full_path}` targeting a non-enum type (refused fail-closed)",
                self.fn_name
            ));
            return;
        };
        let Some(enum_info) = self.unit_enums.lookup(&dst_name).or_else(|| {
            dst_name
                .rsplit("::")
                .next()
                .and_then(|short| self.unit_enums.lookup(short))
        }) else {
            self.add_refusal(format!(
                "function `{}` calls `{full_path}` targeting `{dst_name}`, which is not a known #[repr(int)] unit enum (refused fail-closed)",
                self.fn_name
            ));
            return;
        };

        let Some(arg) = call.args.first() else {
            self.add_refusal(format!(
                "function `{}` calls `{full_path}` with missing argument (refused fail-closed)",
                self.fn_name
            ));
            return;
        };

        // If turbofish source type is given (and not `_`), it MUST be a primitive integer with
        // matching width! (Rejects e.g. `transmute::<f32, MyU32Enum>` or width mismatch.)
        let src_ty_from_turbo = match turbo_src {
            Some(Type::Infer(_)) | None => None,
            Some(t) => match classify_type(t) {
                ClassifiedType::Int(it) | ClassifiedType::NonZeroInt(it) => Some(it),
                _ => {
                    self.add_refusal(format!(
                        "function `{}` calls `{full_path}` from a non-integer source type (refused fail-closed)",
                        self.fn_name
                    ));
                    return;
                }
            },
        };

        let inferred_src_ty = src_ty_from_turbo.or_else(|| self.infer_int_type(arg));
        let Some(src_ty) = inferred_src_ty else {
            self.add_refusal(format!(
                "function `{}` calls `{full_path}` with an unmodeled source expression (refused fail-closed)",
                self.fn_name
            ));
            return;
        };

        if src_ty.width != enum_info.repr_ty.width {
            self.add_refusal(format!(
                "function `{}` calls `{full_path}` with width mismatch ({}-bit source vs {}-bit enum `{}`)",
                self.fn_name, src_ty.width, enum_info.repr_ty.width, enum_info.name
            ));
            return;
        }

        let Some(arg_sv) = self.eval_sym_expr(arg, Some(src_ty)) else {
            self.add_refusal(format!(
                "function `{}` calls `{full_path}` on an unmodeled argument expression (refused fail-closed)",
                self.fn_name
            ));
            return;
        };
        if arg_sv.ty.width != enum_info.repr_ty.width {
            self.add_refusal(format!(
                "function `{}` calls `{full_path}` with width mismatch ({}-bit argument vs {}-bit enum `{}`)",
                self.fn_name, arg_sv.ty.width, enum_info.repr_ty.width, enum_info.name
            ));
            return;
        }

        let w = enum_info.repr_ty.width;
        let x = arg_sv.expr;
        let valid_disc = enum_info
            .discriminants
            .iter()
            .map(|&d| BvCond::eq(x.clone(), BvExpr::konst(d, w)))
            .reduce(BvCond::or)
            .unwrap_or(BvCond::False);

        self.emit_site(
            BvSafetyKind::EnumDiscriminantTransmute {
                enum_name: enum_info.name.clone(),
                width: w,
            },
            "transmute",
            valid_disc,
            true,
            format!(
                "`transmute` to `#[repr({}{w})]` unit enum `{}` requires discriminant in {:?}",
                if enum_info.repr_ty.signed { "i" } else { "u" },
                enum_info.name,
                enum_info.discriminants
            ),
        );
    }

    fn walk_macro(&mut self, mac: &syn::Macro, is_stmt: bool) {
        let name = mac
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        if matches!(name.as_str(), "asm" | "global_asm" | "naked_asm") {
            self.add_refusal(format!(
                "function `{}` uses inline assembly macro `{name}!` (outside BV safety scope)",
                self.fn_name
            ));
            return;
        }
        // Statement-level `assert!`, `assert_eq!`, `assert_ne!` refine subsequent path conditions.
        // (`debug_assert*!` is deliberately NOT assumed because it is stripped in release builds.)
        if !is_stmt {
            return;
        }
        let Ok(args) =
            Punctuated::<Expr, Token![,]>::parse_terminated.parse2(mac.tokens.clone())
        else {
            return;
        };
        match name.as_str() {
            "assert" => {
                if let Some(cond_expr) = args.first() {
                    if let Some(c) = self.eval_sym_cond(cond_expr) {
                        self.path_hyps.push(c);
                    }
                }
            }
            "assert_eq" => {
                if let (Some(a), Some(b)) = (args.first(), args.get(1)) {
                    let ty = self
                        .infer_int_type(a)
                        .or_else(|| self.infer_int_type(b))
                        .unwrap_or(BvIntType::USIZE);
                    if let (Some(av), Some(bv)) = (
                        self.eval_sym_expr(a, Some(ty)),
                        self.eval_sym_expr(b, Some(ty)),
                    ) {
                        let av = bv_cast(av, ty);
                        let bv = bv_cast(bv, ty);
                        self.path_hyps.push(BvCond::eq(av.expr, bv.expr));
                    }
                }
            }
            "assert_ne" => {
                if let (Some(a), Some(b)) = (args.first(), args.get(1)) {
                    let ty = self
                        .infer_int_type(a)
                        .or_else(|| self.infer_int_type(b))
                        .unwrap_or(BvIntType::USIZE);
                    if let (Some(av), Some(bv)) = (
                        self.eval_sym_expr(a, Some(ty)),
                        self.eval_sym_expr(b, Some(ty)),
                    ) {
                        let av = bv_cast(av, ty);
                        let bv = bv_cast(bv, ty);
                        self.path_hyps.push(BvCond::ne(av.expr, bv.expr));
                    }
                }
            }
            _ => {}
        }
    }

    fn walk_for_loop(&mut self, fl: &ExprForLoop) {
        let prev = self.expected_result_ty.take();
        self.walk_expr(&fl.expr);
        self.expected_result_ty = prev;

        if let (Some(var_name), Expr::Range(r)) = (pat_ident(&fl.pat), strip_parens(&fl.expr)) {
            if let (Some(start_e), Some(end_e)) = (&r.start, &r.end) {
                let ty = self
                    .infer_int_type(start_e)
                    .or_else(|| self.infer_int_type(end_e))
                    .unwrap_or(BvIntType::USIZE);
                if let (Some(sv), Some(ev)) = (
                    self.eval_sym_expr(start_e, Some(ty)),
                    self.eval_sym_expr(end_e, Some(ty)),
                ) {
                    let sv = bv_cast(sv, ty);
                    let ev = bv_cast(ev, ty);
                    let saved_path = self.path_hyps.len();
                    let saved_vars = self.vars.clone();
                    let ssa = self.fresh_ssa(&var_name);
                    let loop_var = BvExpr::var(ssa, ty.width);
                    self.vars.insert(
                        var_name,
                        BvVarKind::Int {
                            expr: loop_var.clone(),
                            ty,
                            has_bitwise: false,
                        },
                    );
                    let lower_c = if ty.signed {
                        BvCond::sle(sv.expr, loop_var.clone())
                    } else {
                        BvCond::ule(sv.expr, loop_var.clone())
                    };
                    let upper_c = match (ty.signed, r.limits) {
                        (false, RangeLimits::HalfOpen(_)) => BvCond::ult(loop_var, ev.expr),
                        (false, RangeLimits::Closed(_)) => BvCond::ule(loop_var, ev.expr),
                        (true, RangeLimits::HalfOpen(_)) => BvCond::slt(loop_var, ev.expr),
                        (true, RangeLimits::Closed(_)) => BvCond::sle(loop_var, ev.expr),
                    };
                    self.path_hyps.push(lower_c);
                    self.path_hyps.push(upper_c);
                    self.walk_block(&fl.body, false);
                    self.path_hyps.truncate(saved_path);
                    self.vars = saved_vars;
                    return;
                }
            }
        }
        if block_contains_unsafe_or_checked_op(&fl.body) {
            self.add_refusal(format!(
                "function `{}` contains an unmodeled `for` loop with unsafe/unchecked operations (outside BV safety scope)",
                self.fn_name
            ));
        }
    }

    fn range_in_bounds_cond(&self, r: &ExprRange, len_e: BvExpr) -> Option<BvCond> {
        let start = match &r.start {
            Some(s) => bv_cast(self.eval_sym_expr(s, Some(BvIntType::USIZE))?, BvIntType::USIZE).expr,
            None => BvExpr::konst(0, 64),
        };
        match (&r.end, r.limits) {
            (Some(e), RangeLimits::HalfOpen(_)) => {
                let end =
                    bv_cast(self.eval_sym_expr(e, Some(BvIntType::USIZE))?, BvIntType::USIZE).expr;
                Some(BvCond::and(
                    BvCond::ule(start, end.clone()),
                    BvCond::ule(end, len_e),
                ))
            }
            (Some(e), RangeLimits::Closed(_)) => {
                let end =
                    bv_cast(self.eval_sym_expr(e, Some(BvIntType::USIZE))?, BvIntType::USIZE).expr;
                Some(BvCond::and(
                    BvCond::ule(start, end.clone()),
                    BvCond::ult(end, len_e),
                ))
            }
            (None, _) => Some(BvCond::ule(start, len_e)),
        }
    }

    fn eval_range_contains_cond(&self, r: &ExprRange, val: &BvSymVal) -> Option<BvCond> {
        let mut conds: Vec<BvCond> = Vec::new();
        if let Some(s) = &r.start {
            let sv = bv_cast(self.eval_sym_expr(s, Some(val.ty))?, val.ty);
            conds.push(if val.ty.signed {
                BvCond::sge(val.expr.clone(), sv.expr)
            } else {
                BvCond::uge(val.expr.clone(), sv.expr)
            });
        }
        if let Some(e) = &r.end {
            let ev = bv_cast(self.eval_sym_expr(e, Some(val.ty))?, val.ty);
            conds.push(match (val.ty.signed, r.limits) {
                (false, RangeLimits::HalfOpen(_)) => BvCond::ult(val.expr.clone(), ev.expr),
                (false, RangeLimits::Closed(_)) => BvCond::ule(val.expr.clone(), ev.expr),
                (true, RangeLimits::HalfOpen(_)) => BvCond::slt(val.expr.clone(), ev.expr),
                (true, RangeLimits::Closed(_)) => BvCond::sle(val.expr.clone(), ev.expr),
            });
        }
        Some(conds.into_iter().reduce(BvCond::and).unwrap_or(BvCond::True))
    }

    fn slice_len_expr(&self, expr: &Expr) -> Option<BvExpr> {
        match strip_parens(expr) {
            Expr::Path(p) => {
                let name = path_last_ident(p)?;
                match self.vars.get(&name)? {
                    BvVarKind::Slice { len_expr } => Some(len_expr.clone()),
                    _ => None,
                }
            }
            Expr::Reference(r) => self.slice_len_expr(&r.expr),
            _ => None,
        }
    }

    fn expr_has_bitwise_ast(&self, expr: &Expr) -> bool {
        match strip_parens(expr) {
            Expr::Binary(b) => {
                matches!(
                    b.op,
                    BinOp::BitAnd(_)
                        | BinOp::BitOr(_)
                        | BinOp::BitXor(_)
                        | BinOp::Shl(_)
                        | BinOp::Shr(_)
                ) || self.expr_has_bitwise_ast(&b.left)
                    || self.expr_has_bitwise_ast(&b.right)
            }
            Expr::Unary(u) => matches!(u.op, UnOp::Not(_)) || self.expr_has_bitwise_ast(&u.expr),
            Expr::Path(p) => path_last_ident(p).is_some_and(|n| {
                matches!(
                    self.vars.get(&n),
                    Some(BvVarKind::Int {
                        has_bitwise: true,
                        ..
                    })
                )
            }),
            Expr::Cast(c) => self.expr_has_bitwise_ast(&c.expr),
            Expr::MethodCall(mc) => {
                self.expr_has_bitwise_ast(&mc.receiver)
                    || mc.args.iter().any(|a| self.expr_has_bitwise_ast(a))
            }
            Expr::Block(b) => {
                single_block_expr(&b.block).is_some_and(|e| self.expr_has_bitwise_ast(e))
            }
            Expr::Unsafe(u) => {
                single_block_expr(&u.block).is_some_and(|e| self.expr_has_bitwise_ast(e))
            }
            _ => false,
        }
    }

    fn infer_int_type(&self, expr: &Expr) -> Option<BvIntType> {
        match strip_parens(expr) {
            Expr::Path(p) => {
                if let Some(it) = assoc_int_const(p).map(|(_, ty)| ty) {
                    return Some(it);
                }
                let name = path_last_ident(p)?;
                match self.vars.get(&name)? {
                    BvVarKind::Int { ty, .. } => Some(*ty),
                    _ => None,
                }
            }
            Expr::Lit(ExprLit {
                lit: Lit::Int(li), ..
            }) => {
                let suffix = li.suffix();
                if suffix.is_empty() {
                    None
                } else {
                    BvIntType::from_ident(suffix)
                }
            }
            Expr::Unary(ExprUnary {
                op: UnOp::Neg(_) | UnOp::Not(_),
                expr: inner,
                ..
            }) => self.infer_int_type(inner),
            Expr::Cast(c) => type_as_int(&c.ty),
            Expr::MethodCall(mc) => {
                let m = mc.method.to_string();
                if m == "len" {
                    return Some(BvIntType::USIZE);
                }
                if m == "get" {
                    return self.infer_int_type(&mc.receiver);
                }
                if m.starts_with("unchecked_")
                    || m.starts_with("wrapping_")
                    || m.starts_with("saturating_")
                    || matches!(m.as_str(), "min" | "max" | "clamp")
                {
                    return self
                        .infer_int_type(&mc.receiver)
                        .or_else(|| mc.args.first().and_then(|a| self.infer_int_type(a)));
                }
                None
            }
            Expr::Call(call) => {
                if let Expr::Path(ep) = strip_parens(&call.func) {
                    let segs: Vec<&syn::PathSegment> = ep.path.segments.iter().collect();
                    if segs.len() >= 2 && segs[segs.len() - 1].ident == "from" {
                        return BvIntType::from_ident(&segs[segs.len() - 2].ident.to_string());
                    }
                }
                None
            }
            Expr::If(eif) => single_block_expr(&eif.then_branch)
                .and_then(|e| self.infer_int_type(e))
                .or_else(|| {
                    eif.else_branch
                        .as_ref()
                        .and_then(|(_, e)| self.infer_int_type(e))
                }),
            Expr::Unsafe(u) => single_block_expr(&u.block).and_then(|e| self.infer_int_type(e)),
            Expr::Block(b) => single_block_expr(&b.block).and_then(|e| self.infer_int_type(e)),
            Expr::Binary(b) => {
                if matches!(b.op, BinOp::Shl(_) | BinOp::Shr(_)) {
                    self.infer_int_type(&b.left)
                } else {
                    self.infer_int_type(&b.left)
                        .or_else(|| self.infer_int_type(&b.right))
                }
            }
            _ => None,
        }
    }

    fn eval_lit_expr(&self, el: &ExprLit, expected_ty: Option<BvIntType>) -> Option<BvSymVal> {
        let Lit::Int(li) = &el.lit else {
            return None;
        };
        let suffix_ty = if li.suffix().is_empty() {
            expected_ty
        } else {
            BvIntType::from_ident(li.suffix())
        };
        let ty = suffix_ty.unwrap_or(BvIntType::USIZE);
        let val = li.base10_parse::<u128>().ok()?;
        Some(BvSymVal {
            expr: BvExpr::konst((val as u64) & bv_mask(ty.width), ty.width),
            ty,
        })
    }

    fn eval_sym_expr(&self, expr: &Expr, expected_ty: Option<BvIntType>) -> Option<BvSymVal> {
        match strip_parens(expr) {
            Expr::Unsafe(u) => {
                single_block_expr(&u.block).and_then(|e| self.eval_sym_expr(e, expected_ty))
            }
            Expr::Block(b) => {
                single_block_expr(&b.block).and_then(|e| self.eval_sym_expr(e, expected_ty))
            }
            Expr::If(eif) => {
                let cond = self.eval_sym_cond(&eif.cond)?;
                let then_e = single_block_expr(&eif.then_branch)?;
                let (_, else_raw) = eif.else_branch.as_ref()?;
                let ty = expected_ty
                    .or_else(|| self.infer_int_type(then_e))
                    .or_else(|| self.infer_int_type(else_raw))
                    .unwrap_or(BvIntType::USIZE);
                let tv = bv_cast(self.eval_sym_expr(then_e, Some(ty))?, ty);
                let ev = bv_cast(self.eval_sym_expr(else_raw, Some(ty))?, ty);
                Some(BvSymVal {
                    expr: BvExpr::ite(cond, tv.expr, ev.expr),
                    ty,
                })
            }
            Expr::Path(p) => {
                if let Some((val, ty)) = assoc_int_const(p) {
                    return Some(BvSymVal {
                        expr: BvExpr::konst(val & bv_mask(ty.width), ty.width),
                        ty,
                    });
                }
                let name = path_last_ident(p)?;
                match self.vars.get(&name)? {
                    BvVarKind::Int { expr, ty, .. } => Some(BvSymVal {
                        expr: expr.clone(),
                        ty: *ty,
                    }),
                    _ => None,
                }
            }
            Expr::Lit(el) => self.eval_lit_expr(el, expected_ty),
            Expr::Unary(u) => match u.op {
                UnOp::Neg(_) => {
                    if let Expr::Lit(ExprLit {
                        lit: Lit::Int(li), ..
                    }) = strip_parens(&u.expr)
                    {
                        let mag = li.base10_parse::<u128>().ok()?;
                        let ty = if !li.suffix().is_empty() {
                            BvIntType::from_ident(li.suffix())?
                        } else {
                            expected_ty.unwrap_or(BvIntType::ISIZE)
                        };
                        let bits = (0u128.wrapping_sub(mag) as u64) & bv_mask(ty.width);
                        return Some(BvSymVal {
                            expr: BvExpr::konst(bits, ty.width),
                            ty,
                        });
                    }
                    let inner = self.eval_sym_expr(&u.expr, expected_ty)?;
                    Some(BvSymVal {
                        expr: BvExpr::sub(BvExpr::konst(0, inner.ty.width), inner.expr),
                        ty: inner.ty,
                    })
                }
                UnOp::Not(_) => {
                    let inner = self.eval_sym_expr(&u.expr, expected_ty)?;
                    Some(BvSymVal {
                        expr: BvExpr::bit_not(inner.expr),
                        ty: inner.ty,
                    })
                }
                _ => None,
            },
            Expr::Cast(c) => {
                let dst_ty = type_as_int(&c.ty)?;
                if let Some(src) = self.eval_sym_expr(&c.expr, None) {
                    return Some(bv_cast(src, dst_ty));
                }
                if let Some(cond) = self.eval_sym_cond(&c.expr) {
                    return Some(BvSymVal {
                        expr: BvExpr::ite(
                            cond,
                            BvExpr::konst(1, dst_ty.width),
                            BvExpr::konst(0, dst_ty.width),
                        ),
                        ty: dst_ty,
                    });
                }
                None
            }
            Expr::Call(call) => {
                if let Expr::Path(ep) = strip_parens(&call.func) {
                    let segs: Vec<&syn::PathSegment> = ep.path.segments.iter().collect();
                    if segs.len() >= 2 && segs[segs.len() - 1].ident == "from" {
                        if let (Some(dst_ty), Some(arg)) = (
                            BvIntType::from_ident(&segs[segs.len() - 2].ident.to_string()),
                            call.args.first(),
                        ) {
                            let src = self.eval_sym_expr(arg, Some(dst_ty))?;
                            return Some(bv_cast(src, dst_ty));
                        }
                    }
                }
                None
            }
            Expr::MethodCall(mc) => self.eval_method_sym_expr(mc, expected_ty),
            Expr::Binary(b) => self.eval_binary_sym_expr(b, expected_ty),
            _ => None,
        }
    }

    fn eval_method_sym_expr(
        &self,
        mc: &ExprMethodCall,
        expected_ty: Option<BvIntType>,
    ) -> Option<BvSymVal> {
        let m = mc.method.to_string();
        if m == "len" && mc.args.is_empty() {
            let len_e = self.slice_len_expr(&mc.receiver)?;
            return Some(BvSymVal {
                expr: len_e,
                ty: BvIntType::USIZE,
            });
        }
        if m == "get" && mc.args.is_empty() {
            return self.eval_sym_expr(&mc.receiver, expected_ty);
        }
        if m == "wrapping_neg" && mc.args.is_empty() {
            let lv = self.eval_sym_expr(&mc.receiver, expected_ty)?;
            return Some(BvSymVal {
                expr: BvExpr::sub(BvExpr::konst(0, lv.ty.width), lv.expr),
                ty: lv.ty,
            });
        }

        let is_shift = matches!(
            m.as_str(),
            "unchecked_shl" | "unchecked_shr" | "wrapping_shl" | "wrapping_shr"
        );
        let ty = expected_ty
            .or_else(|| self.infer_int_type(&mc.receiver))
            .or_else(|| {
                if is_shift {
                    None
                } else {
                    mc.args.first().and_then(|a| self.infer_int_type(a))
                }
            })
            .unwrap_or(BvIntType::USIZE);

        if is_shift {
            let lv = bv_cast(self.eval_sym_expr(&mc.receiver, Some(ty))?, ty);
            let arg = mc.args.first()?;
            let rhs_ty = self.infer_int_type(arg).unwrap_or(BvIntType::U32);
            let rv = self.eval_sym_expr(arg, Some(rhs_ty))?;
            let shift_amt = if m.starts_with("wrapping_") {
                let masked = BvExpr::bit_and(
                    rv.expr,
                    BvExpr::konst((ty.width - 1) as u64, rv.ty.width),
                );
                bv_coerce_shift_amt(
                    BvSymVal {
                        expr: masked,
                        ty: rv.ty,
                    },
                    ty.width,
                )
            } else {
                bv_coerce_shift_amt(rv, ty.width)
            };
            let expr = match m.as_str() {
                "unchecked_shl" | "wrapping_shl" => BvExpr::shl(lv.expr, shift_amt),
                "unchecked_shr" | "wrapping_shr" => {
                    if ty.signed {
                        BvExpr::ashr(lv.expr, shift_amt)
                    } else {
                        BvExpr::lshr(lv.expr, shift_amt)
                    }
                }
                _ => unreachable!(),
            };
            return Some(BvSymVal { expr, ty });
        }

        if m == "clamp" && mc.args.len() == 2 {
            let x = bv_cast(self.eval_sym_expr(&mc.receiver, Some(ty))?, ty).expr;
            let lo = bv_cast(self.eval_sym_expr(&mc.args[0], Some(ty))?, ty).expr;
            let hi = bv_cast(self.eval_sym_expr(&mc.args[1], Some(ty))?, ty).expr;
            let ge_lo = if ty.signed {
                BvCond::sge(x.clone(), lo.clone())
            } else {
                BvCond::uge(x.clone(), lo.clone())
            };
            let clamped_lo = BvExpr::ite(ge_lo, x, lo);
            let le_hi = if ty.signed {
                BvCond::sle(clamped_lo.clone(), hi.clone())
            } else {
                BvCond::ule(clamped_lo.clone(), hi.clone())
            };
            return Some(BvSymVal {
                expr: BvExpr::ite(le_hi, clamped_lo, hi),
                ty,
            });
        }

        let arg = mc.args.first()?;
        let lv = bv_cast(self.eval_sym_expr(&mc.receiver, Some(ty))?, ty);
        let rv = bv_cast(self.eval_sym_expr(arg, Some(ty))?, ty);
        let expr = match m.as_str() {
            "wrapping_add" | "unchecked_add" => BvExpr::add(lv.expr, rv.expr),
            "wrapping_sub" | "unchecked_sub" => BvExpr::sub(lv.expr, rv.expr),
            "wrapping_mul" | "unchecked_mul" => bv_smart_mul(lv.expr, rv.expr, ty.width),
            "saturating_add" if !ty.signed => BvExpr::ite(
                BvCond::no_overflow(BvExpr::checked_add(lv.expr.clone(), rv.expr.clone())),
                BvExpr::add(lv.expr, rv.expr),
                BvExpr::konst(bv_mask(ty.width), ty.width),
            ),
            "saturating_sub" if !ty.signed => BvExpr::ite(
                BvCond::uge(lv.expr.clone(), rv.expr.clone()),
                BvExpr::sub(lv.expr, rv.expr),
                BvExpr::konst(0, ty.width),
            ),
            "min" => {
                let cmp = if ty.signed {
                    BvCond::sle(lv.expr.clone(), rv.expr.clone())
                } else {
                    BvCond::ule(lv.expr.clone(), rv.expr.clone())
                };
                BvExpr::ite(cmp, lv.expr, rv.expr)
            }
            "max" => {
                let cmp = if ty.signed {
                    BvCond::sge(lv.expr.clone(), rv.expr.clone())
                } else {
                    BvCond::uge(lv.expr.clone(), rv.expr.clone())
                };
                BvExpr::ite(cmp, lv.expr, rv.expr)
            }
            _ => return None,
        };
        Some(BvSymVal { expr, ty })
    }

    fn eval_binary_sym_expr(
        &self,
        b: &ExprBinary,
        expected_ty: Option<BvIntType>,
    ) -> Option<BvSymVal> {
        if matches!(b.op, BinOp::Shl(_) | BinOp::Shr(_)) {
            let ty = expected_ty
                .or_else(|| self.infer_int_type(&b.left))
                .unwrap_or(BvIntType::USIZE);
            let lv = bv_cast(self.eval_sym_expr(&b.left, Some(ty))?, ty);
            let rhs_ty = self.infer_int_type(&b.right).unwrap_or(BvIntType::U32);
            let rv = self.eval_sym_expr(&b.right, Some(rhs_ty))?;
            let shift_amt = bv_coerce_shift_amt(rv, ty.width);
            let expr = match b.op {
                BinOp::Shl(_) => BvExpr::shl(lv.expr, shift_amt),
                BinOp::Shr(_) => {
                    if ty.signed {
                        BvExpr::ashr(lv.expr, shift_amt)
                    } else {
                        BvExpr::lshr(lv.expr, shift_amt)
                    }
                }
                _ => unreachable!(),
            };
            return Some(BvSymVal { expr, ty });
        }

        let ty = expected_ty
            .or_else(|| self.infer_int_type(&b.left))
            .or_else(|| self.infer_int_type(&b.right))
            .unwrap_or(BvIntType::USIZE);
        let lv = bv_cast(self.eval_sym_expr(&b.left, Some(ty))?, ty);
        let rv = bv_cast(self.eval_sym_expr(&b.right, Some(ty))?, ty);

        let expr = match b.op {
            BinOp::Add(_) => BvExpr::add(lv.expr, rv.expr),
            BinOp::Sub(_) => BvExpr::sub(lv.expr, rv.expr),
            BinOp::Mul(_) => bv_smart_mul(lv.expr, rv.expr, ty.width),
            BinOp::Div(_) if !ty.signed => BvExpr::udiv(lv.expr, rv.expr),
            BinOp::Rem(_) if !ty.signed => BvExpr::urem(lv.expr, rv.expr),
            BinOp::BitAnd(_) => BvExpr::bit_and(lv.expr, rv.expr),
            BinOp::BitOr(_) => BvExpr::bit_or(lv.expr, rv.expr),
            BinOp::BitXor(_) => BvExpr::bit_xor(lv.expr, rv.expr),
            _ => return None,
        };
        Some(BvSymVal { expr, ty })
    }

    fn eval_sym_cond(&self, expr: &Expr) -> Option<BvCond> {
        match strip_parens(expr) {
            Expr::Binary(b) => match b.op {
                BinOp::And(_) => {
                    let l = self.eval_sym_cond(&b.left)?;
                    let r = self.eval_sym_cond(&b.right)?;
                    Some(BvCond::and(l, r))
                }
                BinOp::Or(_) => {
                    let l = self.eval_sym_cond(&b.left)?;
                    let r = self.eval_sym_cond(&b.right)?;
                    Some(BvCond::or(l, r))
                }
                BinOp::Lt(_)
                | BinOp::Le(_)
                | BinOp::Gt(_)
                | BinOp::Ge(_)
                | BinOp::Eq(_)
                | BinOp::Ne(_) => {
                    let ty = self
                        .infer_int_type(&b.left)
                        .or_else(|| self.infer_int_type(&b.right))
                        .unwrap_or(BvIntType::USIZE);
                    let lv = bv_cast(self.eval_sym_expr(&b.left, Some(ty))?, ty);
                    let rv = bv_cast(self.eval_sym_expr(&b.right, Some(ty))?, ty);
                    Some(match (b.op, ty.signed) {
                        (BinOp::Eq(_), _) => BvCond::eq(lv.expr, rv.expr),
                        (BinOp::Ne(_), _) => BvCond::ne(lv.expr, rv.expr),
                        (BinOp::Lt(_), false) => BvCond::ult(lv.expr, rv.expr),
                        (BinOp::Le(_), false) => BvCond::ule(lv.expr, rv.expr),
                        (BinOp::Gt(_), false) => BvCond::ugt(lv.expr, rv.expr),
                        (BinOp::Ge(_), false) => BvCond::uge(lv.expr, rv.expr),
                        (BinOp::Lt(_), true) => BvCond::slt(lv.expr, rv.expr),
                        (BinOp::Le(_), true) => BvCond::sle(lv.expr, rv.expr),
                        (BinOp::Gt(_), true) => BvCond::sgt(lv.expr, rv.expr),
                        (BinOp::Ge(_), true) => BvCond::sge(lv.expr, rv.expr),
                        _ => unreachable!(),
                    })
                }
                _ => None,
            },
            Expr::Unary(ExprUnary {
                op: UnOp::Not(_),
                expr: inner,
                ..
            }) => Some(BvCond::not(self.eval_sym_cond(inner)?)),
            Expr::Lit(ExprLit {
                lit: Lit::Bool(lb), ..
            }) => Some(if lb.value {
                BvCond::True
            } else {
                BvCond::False
            }),
            Expr::Path(p) => {
                let name = path_last_ident(p)?;
                if let Some(BvVarKind::Bool { cond }) = self.vars.get(&name) {
                    Some(cond.clone())
                } else {
                    None
                }
            }
            Expr::MethodCall(mc) => {
                let m = mc.method.to_string();
                if m == "is_empty" && mc.args.is_empty() {
                    let len_e = self.slice_len_expr(&mc.receiver)?;
                    return Some(BvCond::eq(len_e, BvExpr::konst(0, 64)));
                }
                if m == "is_power_of_two" && mc.args.is_empty() {
                    let ty = self
                        .infer_int_type(&mc.receiver)
                        .unwrap_or(BvIntType::USIZE);
                    let rv = bv_cast(self.eval_sym_expr(&mc.receiver, Some(ty))?, ty);
                    return Some(bv_is_power_of_two(rv.expr, ty.width));
                }
                if m == "contains" && mc.args.len() == 1 {
                    if let Expr::Range(r) = strip_parens(&mc.receiver) {
                        let arg_inner = match strip_parens(&mc.args[0]) {
                            Expr::Reference(er) => &er.expr,
                            other => other,
                        };
                        let ty = self
                            .infer_int_type(arg_inner)
                            .or_else(|| r.start.as_deref().and_then(|e| self.infer_int_type(e)))
                            .or_else(|| r.end.as_deref().and_then(|e| self.infer_int_type(e)))
                            .unwrap_or(BvIntType::USIZE);
                        let val = bv_cast(self.eval_sym_expr(arg_inner, Some(ty))?, ty);
                        return self.eval_range_contains_cond(r, &val);
                    }
                }
                None
            }
            _ => None,
        }
    }
}

// =================================================================================================
// Type & AST Helpers
// =================================================================================================

enum ClassifiedType {
    Int(BvIntType),
    NonZeroInt(BvIntType),
    Slice { fixed_len: Option<u64> },
    Bool,
    RawPtr,
    Unsupported,
}

fn type_as_int(ty: &Type) -> Option<BvIntType> {
    match classify_type(ty) {
        ClassifiedType::Int(it) => Some(it),
        _ => None,
    }
}

fn extract_first_type_arg(args: &PathArguments) -> Option<&Type> {
    if let PathArguments::AngleBracketed(ab) = args {
        for ga in &ab.args {
            if let GenericArgument::Type(t) = ga {
                return Some(t);
            }
        }
    }
    None
}

fn unwrap_option_or_result_inner(ty: &Type) -> Option<Type> {
    match ty {
        Type::Path(tp) => {
            let seg = tp.path.segments.last()?;
            let name = seg.ident.to_string();
            if name == "Option" || name == "Result" {
                extract_first_type_arg(&seg.arguments).cloned()
            } else {
                None
            }
        }
        Type::Group(g) => unwrap_option_or_result_inner(&g.elem),
        Type::Paren(p) => unwrap_option_or_result_inner(&p.elem),
        _ => None,
    }
}

fn type_path_name(ty: &Type) -> Option<String> {
    match ty {
        Type::Path(tp) => {
            if tp.qself.is_some() {
                return None;
            }
            let name = tp
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect::<Vec<_>>()
                .join("::");
            if name.is_empty() { None } else { Some(name) }
        }
        Type::Group(g) => type_path_name(&g.elem),
        Type::Paren(p) => type_path_name(&p.elem),
        _ => None,
    }
}

fn classify_type(ty: &Type) -> ClassifiedType {
    match ty {
        Type::Ptr(_) => ClassifiedType::RawPtr,
        Type::Path(tp) => {
            let Some(seg) = tp.path.segments.last() else {
                return ClassifiedType::Unsupported;
            };
            let name = seg.ident.to_string();
            if name == "bool" {
                return ClassifiedType::Bool;
            }
            if let Some(it) = BvIntType::from_ident(&name) {
                return ClassifiedType::Int(it);
            }
            if let Some(it) = BvIntType::from_nonzero_ident(&name) {
                return ClassifiedType::NonZeroInt(it);
            }
            if name == "NonZero" {
                if let Some(inner) = extract_first_type_arg(&seg.arguments).and_then(type_as_int) {
                    return ClassifiedType::NonZeroInt(inner);
                }
            }
            if name == "Vec" || name == "Box" {
                if let Some(Type::Slice(_)) = extract_first_type_arg(&seg.arguments) {
                    return ClassifiedType::Slice { fixed_len: None };
                }
                if name == "Vec" {
                    return ClassifiedType::Slice { fixed_len: None };
                }
            }
            ClassifiedType::Unsupported
        }
        Type::Slice(_) => ClassifiedType::Slice { fixed_len: None },
        Type::Array(arr) => {
            let fixed_len = eval_const_i128(&arr.len).and_then(|v| u64::try_from(v).ok());
            ClassifiedType::Slice { fixed_len }
        }
        Type::Reference(tr) => match tr.elem.as_ref() {
            Type::Slice(_) => ClassifiedType::Slice { fixed_len: None },
            Type::Array(arr) => {
                let fixed_len = eval_const_i128(&arr.len).and_then(|v| u64::try_from(v).ok());
                ClassifiedType::Slice { fixed_len }
            }
            inner => classify_type(inner),
        },
        Type::Group(g) => classify_type(&g.elem),
        Type::Paren(p) => classify_type(&p.elem),
        _ => ClassifiedType::Unsupported,
    }
}

fn assoc_int_const(ep: &ExprPath) -> Option<(u64, BvIntType)> {
    let segs: Vec<&syn::PathSegment> = ep.path.segments.iter().collect();
    if segs.len() < 2 {
        return None;
    }
    let ty_name = segs[segs.len() - 2].ident.to_string();
    let const_name = segs[segs.len() - 1].ident.to_string();
    if ty_name == "char" && const_name == "MAX" {
        return Some((0x10_FFFF, BvIntType::U32));
    }
    let it = BvIntType::from_ident(&ty_name)?;
    match const_name.as_str() {
        "MIN" => Some((it.min_bits(), it)),
        "MAX" => Some((it.max_bits(), it)),
        "BITS" => Some((it.width as u64, BvIntType::U32)),
        _ => None,
    }
}

fn strip_parens(mut expr: &Expr) -> &Expr {
    loop {
        match expr {
            Expr::Paren(p) => expr = &p.expr,
            Expr::Group(g) => expr = &g.expr,
            _ => return expr,
        }
    }
}

fn single_block_expr(block: &Block) -> Option<&Expr> {
    if block.stmts.len() == 1 {
        if let Stmt::Expr(e, None) = &block.stmts[0] {
            return Some(e);
        }
    }
    None
}

fn pat_ident(pat: &Pat) -> Option<String> {
    match pat {
        Pat::Ident(pi) => Some(pi.ident.to_string()),
        Pat::Type(pt) => pat_ident(&pt.pat),
        Pat::Reference(pr) => pat_ident(&pr.pat),
        _ => None,
    }
}

fn path_last_ident(ep: &ExprPath) -> Option<String> {
    ep.path.segments.last().map(|s| s.ident.to_string())
}

fn path_to_string(ep: &ExprPath) -> String {
    ep.path
        .segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect::<Vec<_>>()
        .join("::")
}

fn block_unconditionally_diverges(block: &Block) -> bool {
    let Some(last) = block.stmts.last() else {
        return false;
    };
    match last {
        Stmt::Expr(e, _) => expr_diverges(e),
        Stmt::Macro(sm) => {
            let name = sm
                .mac
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default();
            matches!(
                name.as_str(),
                "panic" | "unreachable" | "todo" | "unimplemented"
            )
        }
        _ => false,
    }
}

fn expr_diverges(expr: &Expr) -> bool {
    match strip_parens(expr) {
        Expr::Return(_) | Expr::Break(_) | Expr::Continue(_) => true,
        Expr::Macro(ExprMacro { mac, .. }) => {
            let name = mac
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default();
            matches!(
                name.as_str(),
                "panic" | "unreachable" | "todo" | "unimplemented"
            )
        }
        Expr::Block(b) => block_unconditionally_diverges(&b.block),
        _ => false,
    }
}

fn block_contains_unsafe_or_checked_op(block: &Block) -> bool {
    use syn::visit::{self, Visit};
    struct Detector(bool);
    impl<'ast> Visit<'ast> for Detector {
        fn visit_expr_unsafe(&mut self, _: &'ast syn::ExprUnsafe) {
            self.0 = true;
        }
        fn visit_expr_method_call(&mut self, mc: &'ast ExprMethodCall) {
            let m = mc.method.to_string();
            if m.contains("unchecked") {
                self.0 = true;
            }
            visit::visit_expr_method_call(self, mc);
        }
        fn visit_expr_call(&mut self, c: &'ast ExprCall) {
            if let Expr::Path(ep) = strip_parens(&c.func) {
                if let Some(last) = path_last_ident(ep) {
                    if last.contains("unchecked") || last.contains("transmute") {
                        self.0 = true;
                    }
                }
            }
            visit::visit_expr_call(self, c);
        }
    }
    let mut d = Detector(false);
    d.visit_block(block);
    d.0
}

// =================================================================================================
// Item Walker & Public Entry Points
// =================================================================================================

#[allow(clippy::too_many_arguments)]
fn analyze_fn_item(
    qualified_name: String,
    fn_ident: &str,
    sig: &syn::Signature,
    block: &Block,
    locator: &mut LineLocator<'_>,
    unit_enums: &EnumRegistry,
    functions_analyzed: &mut Vec<String>,
    sites: &mut Vec<BvSafetySite>,
    refusals: &mut Vec<String>,
    site_counter: &mut usize,
) {
    functions_analyzed.push(qualified_name.clone());
    let fn_line = locator.find_fn_line(fn_ident);

    if sig.abi.is_some() {
        refusals.push(format!(
            "function `{qualified_name}` declares an extern ABI (FFI is outside BV safety scope)"
        ));
    }

    let fn_ret_type = match &sig.output {
        ReturnType::Default => None,
        ReturnType::Type(_, ty) => Some((**ty).clone()),
    };

    let mut analyzer = BvFnAnalyzer {
        fn_name: qualified_name,
        fn_line,
        fn_ret_type: fn_ret_type.clone(),
        expected_result_ty: fn_ret_type,
        locator,
        unit_enums,
        vars: BTreeMap::new(),
        ssa_counters: BTreeMap::new(),
        domain_hyps: Vec::new(),
        path_hyps: Vec::new(),
        sites,
        refusals,
        site_counter,
        in_unsafe_block: false,
    };

    for input in &sig.inputs {
        if let FnArg::Typed(pt) = input {
            if let Some(name) = pat_ident(&pt.pat) {
                analyzer.bind_param(name, &pt.ty);
            }
        }
    }

    analyzer.walk_block(block, true);
}

#[allow(clippy::too_many_arguments)]
fn walk_items(
    items: &[Item],
    prefix: &str,
    locator: &mut LineLocator<'_>,
    unit_enums: &EnumRegistry,
    functions_analyzed: &mut Vec<String>,
    sites: &mut Vec<BvSafetySite>,
    refusals: &mut Vec<String>,
    site_counter: &mut usize,
) {
    for item in items {
        match item {
            Item::Fn(f) => {
                let ident = f.sig.ident.to_string();
                let qname = if prefix.is_empty() {
                    ident.clone()
                } else {
                    format!("{prefix}::{ident}")
                };
                analyze_fn_item(
                    qname,
                    &ident,
                    &f.sig,
                    &f.block,
                    locator,
                    unit_enums,
                    functions_analyzed,
                    sites,
                    refusals,
                    site_counter,
                );
            }
            Item::Impl(imp) => {
                let self_name = match imp.self_ty.as_ref() {
                    Type::Path(tp) => tp
                        .path
                        .segments
                        .last()
                        .map(|s| s.ident.to_string())
                        .unwrap_or_else(|| "Impl".to_string()),
                    _ => "Impl".to_string(),
                };
                let impl_prefix = if prefix.is_empty() {
                    self_name
                } else {
                    format!("{prefix}::{self_name}")
                };
                for ii in &imp.items {
                    if let ImplItem::Fn(m) = ii {
                        let ident = m.sig.ident.to_string();
                        let qname = format!("{impl_prefix}::{ident}");
                        analyze_fn_item(
                            qname,
                            &ident,
                            &m.sig,
                            &m.block,
                            locator,
                            unit_enums,
                            functions_analyzed,
                            sites,
                            refusals,
                            site_counter,
                        );
                    }
                }
            }
            Item::Mod(m) => {
                if let Some((_, content)) = &m.content {
                    let mod_prefix = if prefix.is_empty() {
                        m.ident.to_string()
                    } else {
                        format!("{prefix}::{}", m.ident)
                    };
                    walk_items(
                        content,
                        &mod_prefix,
                        locator,
                        unit_enums,
                        functions_analyzed,
                        sites,
                        refusals,
                        site_counter,
                    );
                }
            }
            Item::ForeignMod(_) => {
                refusals.push("extern FFI block is outside BV safety scope".into());
            }
            Item::Union(u) => {
                refusals.push(format!(
                    "union `{}` is outside BV safety scope",
                    u.ident
                ));
            }
            Item::Static(s) if !matches!(s.mutability, syn::StaticMutability::None) => {
                refusals.push(format!(
                    "mutable static `{}` is outside BV safety scope",
                    s.ident
                ));
            }
            Item::Macro(im) => {
                let name = im
                    .mac
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                if matches!(name.as_str(), "asm" | "global_asm" | "naked_asm") {
                    refusals.push(format!(
                        "top-level inline assembly macro `{name}!` is outside BV safety scope"
                    ));
                }
            }
            _ => {}
        }
    }
}

/// Extract exact fixed-width (`1..=64` bit) bit-vector safety obligations from Rust `source`
/// using `syn 2`.
///
/// Fails closed on unsupported constructs (raw pointers, non-unit-enum `transmute`, inline `asm!`,
/// `extern` FFI, `union`, `static mut`, and `while`/`loop` containing `unsafe`), recording them in
/// [`BvSafetyExtraction::refusals`].
pub fn extract_rust_bv_obligations(source: &str) -> BvSafetyExtraction {
    let assumptions = bv_safety_assumptions();
    let file = match syn::parse_file(source) {
        Ok(f) => f,
        Err(err) => {
            return BvSafetyExtraction {
                functions_analyzed: Vec::new(),
                sites: Vec::new(),
                refusals: vec![format!("failed to parse Rust source: {err}")],
                assumptions,
            };
        }
    };

    // Pass 1: collect all `#[repr(int)]` unit enums across the file and nested modules.
    let mut unit_enums = EnumRegistry::default();
    collect_unit_enums(&file.items, "", &mut unit_enums);

    // Pass 2: analyze every function/method item and extract exact BV claims & refusals.
    let mut locator = LineLocator::new(source);
    let mut functions_analyzed = Vec::new();
    let mut sites = Vec::new();
    let mut refusals = Vec::new();
    let mut site_counter = 0usize;

    walk_items(
        &file.items,
        "",
        &mut locator,
        &unit_enums,
        &mut functions_analyzed,
        &mut sites,
        &mut refusals,
        &mut site_counter,
    );

    // Deduplicate refusal messages deterministically while preserving order.
    let mut seen_refusals = BTreeSet::new();
    refusals.retain(|r| seen_refusals.insert(r.clone()));

    BvSafetyExtraction {
        functions_analyzed,
        sites,
        refusals,
        assumptions,
    }
}

/// Extract and verify all exact fixed-width bit-vector safety obligations in `source` using
/// [`gdp_wired_solver::bv::prove_bv_law`] with a caller-supplied [`WorkBudget`].
///
/// Every [`BvSiteStatus::Proven`] result has `kernel_checked == true` (independently verified by
/// `gdp_wired_kernel::rup::check_rup`). `all_proven` is `true` iff `refusals.is_empty()` AND
/// every site is `BvSiteStatus::Proven` with `kernel_checked == true`.
pub fn check_rust_bv_safety_with_budget(source: &str, mut budget: WorkBudget) -> BvSafetyReport {
    let extraction = extract_rust_bv_obligations(source);
    let mut results = Vec::with_capacity(extraction.sites.len());

    for site in extraction.sites {
        let verdict = prove_bv_law(&site.id, &site.claim, site.check_traps, &mut budget);
        let (status, kernel_checked, rup_steps, counterexample) = match &verdict {
            BvVerdict::Proven {
                checked: true,
                rup_steps,
                ..
            } => (BvSiteStatus::Proven, true, *rup_steps, None),
            BvVerdict::Proven {
                checked: false,
                rup_steps,
                ..
            } => (BvSiteStatus::Unproven, false, *rup_steps, None),
            BvVerdict::Counterexample { inputs, .. } => {
                (BvSiteStatus::Broken, false, 0, Some(inputs.clone()))
            }
            BvVerdict::Unknown { .. } => (BvSiteStatus::Unproven, false, 0, None),
        };
        results.push(BvSiteCheckResult {
            site,
            status,
            verdict,
            kernel_checked,
            rup_steps,
            counterexample,
        });
    }

    let all_proven = extraction.refusals.is_empty()
        && results
            .iter()
            .all(|r| r.status == BvSiteStatus::Proven && r.kernel_checked);

    BvSafetyReport {
        functions_analyzed: extraction.functions_analyzed,
        results,
        refusals: extraction.refusals,
        assumptions: extraction.assumptions,
        all_proven,
    }
}

/// Convenience entry point running [`check_rust_bv_safety_with_budget`] with the default work budget.
pub fn check_rust_bv_safety(source: &str) -> BvSafetyReport {
    check_rust_bv_safety_with_budget(source, WorkBudget::new(DEFAULT_BV_WORK_BUDGET))
}
