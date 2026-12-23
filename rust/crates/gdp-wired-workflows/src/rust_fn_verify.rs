//! Proof-Aware Ordinary Rust Functions Unified Verifier (`gdp-wired/rust_fn_verify`).
//!
//! Provides a single, zero-DSL entry point ([`verify_rust_functions`],
//! [`verify_rust_functions_with_options`], [`verify_rust_file`], [`verify_rust_files`]) for
//! verifying ordinary Rust functions — no `gdp_rule!` macro required — by automatically
//! extracting implicit safety/assertion obligations and lightweight doc-comment contracts
//! (`/// requires: ...`, `/// ensures: ...`, `/// invariant: ...`, `/// effects: ...`),
//! routing every function to the appropriate `gdp-wired` prover tier, and assembling one
//! unified [`UnifiedRustReport`].
//!
//! ## Zero-Solver-Trust Guarantee
//! Every [`ObligationStatus::Proven`] obligation carries `checked == true` ONLY when verified by
//! `gdp-wired-kernel` (`check`, `check_laws`, `check_k_induction`, or `rup::check_rup`). Any
//! unchecked solver result, unsupported construct, recursion cycle, or compile error fails closed
//! (`all_proven == false`).
//!
//! ## Verification Tiers
//! 1. [`ObligationTier::PureContract`]: path-sensitive symbolic execution over ordinary pure
//!    value-returning Rust functions (`u8`/`u16`/`u32`/`u64`/`usize`/`bool`, `&[T]`/`[T; N]`
//!    lengths, `let`, `let mut`, `if`/`else`, early `return`, `+`, `-` with underflow check,
//!    `*` by const, exact Euclidean `/` and `%` by positive constant `k`, `min`/`max`,
//!    `saturating_sub`, boolean ops, and modular calls to contract-annotated pure callees).
//! 2. [`ObligationTier::ImplicitAssert`]: automatic extraction of every `assert!`, `assert_eq!`,
//!    `assert_ne!`, `debug_assert!`, `debug_assert_eq!`, `debug_assert_ne!`, and `unreachable!()`
//!    in ordinary functions, proving they can never trigger under path conditions + `requires:`.
//! 3. [`ObligationTier::Stage1Safety`]: Stage-1 QF_LIA bounds, `get_unchecked`, unchecked
//!    arithmetic, division-by-zero, signed overflow, and `unreachable_unchecked` checks.
//! 4. [`ObligationTier::BvSafety`]: exact 64-bit bit-vector SAT + RUP/DRAT verification for
//!    bitwise masks, power-of-two ring indexing, wrapping math, `NonZero`, `char`, `Layout`, and
//!    `#[repr(int)]` unit-enum `transmute`.
//! 5. [`ObligationTier::LoopInduction`]: inductive `while`/`loop` verification via 1-induction,
//!    Houdini invariant discovery, and k-induction.
//! 6. [`ObligationTier::UnsafeStruct`]: `struct` representation invariants, `MaybeUninit` ghost
//!    initialization bitmaps, `set_len`/`assume_init_*`, and panic/unwind invariant safety.
//! 7. [`ObligationTier::ProphecyMut`]: RustHornBelt `(now, fin)` prophecy-variable `&mut` borrow
//!    contract verification.
//! 8. [`ObligationTier::Stage2Mir`]: stable `rustc --emit=mir` single-allocation raw-pointer and
//!    borrow-checked `unsafe` verification.

use crate::emit_rs::sha256_hex;
use crate::prophecy::{ProphecyStatus, prophecy_assumptions, verify_prophecy_rust};
use crate::unsafe_bv::{BvSiteStatus, bv_safety_assumptions, check_rust_bv_safety};
use crate::unsafe_loops_and_structs::{
    check_rust_loop_safety, loop_safety_assumptions, struct_safety_assumptions,
    verify_unsafe_struct_rust,
};
use crate::unsafe_mir::{
    MirCheckOptions, check_rust_mir_safety_with_options, mir_safety_assumptions,
};
use crate::unsafe_safety::{SiteStatus, check_rust_safety, stage1_rust_assumptions};
use gdp_wired_ir::{C, E, Goal, WorkBudget};
use gdp_wired_kernel::check;
use gdp_wired_solver::{ProveOptions, ProveOutcome, grow};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use syn::punctuated::Punctuated;
use syn::visit::{self, Visit};
use syn::{
    Attribute, BinOp, Block, Expr, ExprAssign, ExprBinary, ExprCall, ExprCast, ExprIf, ExprLit,
    ExprMethodCall, ExprPath, ExprReturn, ExprUnary, Fields, FnArg, GenericArgument, ImplItem,
    Item, Lit, Pat, PathArguments, ReturnType, Signature, Stmt, Token, Type, UnOp,
};

const MAX_PURE_PATHS: usize = 64;
const DEFAULT_PURE_WORK_BUDGET: u64 = 25_000_000;

// =================================================================================================
// Public Types
// =================================================================================================

/// Per-function normalized metadata and hashes for incremental proof invalidation (`proof_cache`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExtractedFnMeta {
    pub name: String,
    pub body_hash: String,
    pub contract_hash: String,
    pub callees: Vec<String>,
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
}

/// Configuration controlling which verification tiers run in [`verify_rust_functions_with_options`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RustFnVerifyOptions {
    pub enable_pure_contracts: bool,
    pub enable_implicit_asserts: bool,
    pub enable_stage1_safety: bool,
    pub enable_bv_safety: bool,
    pub enable_loops: bool,
    pub enable_structs: bool,
    pub enable_prophecy: bool,
    pub enable_mir: bool,
    pub auto_mir_on_unsafe: bool,
    pub mir_check_overflow_asserts: bool,
}

impl Default for RustFnVerifyOptions {
    fn default() -> Self {
        Self {
            enable_pure_contracts: true,
            enable_implicit_asserts: true,
            enable_stage1_safety: true,
            enable_bv_safety: true,
            enable_loops: true,
            enable_structs: true,
            enable_prophecy: true,
            enable_mir: false,
            auto_mir_on_unsafe: true,
            mir_check_overflow_asserts: false,
        }
    }
}

/// Prover tier that generated and discharged a [`UnifiedObligation`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ObligationTier {
    PureContract,
    ImplicitAssert,
    Stage1Safety,
    BvSafety,
    LoopInduction,
    UnsafeStruct,
    ProphecyMut,
    Stage2Mir,
}

/// Verification outcome of a single [`UnifiedObligation`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ObligationStatus {
    Proven,
    Broken,
    Unproven,
    Refused,
}

/// A single proof obligation verified across any `gdp-wired` Rust verification tier.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnifiedObligation {
    pub id: String,
    pub function: String,
    pub tier: ObligationTier,
    pub status: ObligationStatus,
    pub description: String,
    pub checked: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub witness: Option<BTreeMap<String, i64>>,
}

/// Per-function verification summary with incremental invalidation hashes and obligations.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FnVerificationSummary {
    pub name: String,
    pub body_hash: String,
    pub contract_hash: String,
    pub callees: Vec<String>,
    pub obligations: Vec<UnifiedObligation>,
    pub all_proven: bool,
}

/// Unified report aggregating every function summary, obligation, refusal, and TCB assumption.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnifiedRustReport {
    pub functions: BTreeMap<String, FnVerificationSummary>,
    pub obligations: Vec<UnifiedObligation>,
    pub refusals: Vec<String>,
    pub assumptions: Vec<String>,
    pub total_proven: usize,
    pub total_broken: usize,
    pub total_unproven: usize,
    pub total_refused: usize,
    pub all_proven: bool,
}

/// Explicit soundness assumptions of the unified ordinary Rust function verifier.
pub fn rust_fn_verify_assumptions() -> Vec<String> {
    vec![
        "Pure contract & implicit-assert natural-number model (assumption): Unsigned integers (`u8`/`u16`/`u32`/`u64`/`usize`) and slice lengths are modeled in exact mathematical naturals `N` (`>= 0`, with exact upper bounds for `u8`/`u16`/`u32` and `bool <= 1`); integer division `/` and remainder `%` by positive constant `k >= 1` are encoded via exact Euclidean constraints `k*q <= e <= k*q + (k - 1)` in QF_LIA, and ordinary `-` in contract-annotated pure functions emits explicit non-underflow obligations (`lhs >= rhs`). Machine-word upper-bound overflow is checked by `Stage1Safety` / `BvSafety`.".into(),
        "Zero-solver-trust kernel verification (checked): Every `ObligationStatus::Proven` obligation in `UnifiedRustReport` requires `checked == true` from `gdp-wired-kernel` (`check`, `check_laws`, `check_k_induction`, or `rup::check_rup`). Any unchecked proof, unsupported construct, recursion cycle, or `rustc` compile error fails closed (`all_proven == false`).".into(),
        "Closed-world per-item routing (assumption): Functions in a supplied Rust source are routed by syntactic profile across `PureContract`, `ImplicitAssert`, `Stage1Safety`, `BvSafety`, `LoopInduction`, `UnsafeStruct`, `ProphecyMut`, and `Stage2Mir`, with fail-closed refusals for `extern` FFI, `union`, `static mut`, `asm!`, raw pointer parameters, or unverified `unsafe`.".into(),
    ]
}

// =================================================================================================
// Doc-Comment Contract Extraction & Span-Free Canonical AST Hashing
// =================================================================================================

#[derive(Clone, Debug, Default)]
struct DocContracts {
    requires: Vec<String>,
    ensures: Vec<String>,
    invariants: Vec<String>,
    effects: Vec<String>,
}

fn starts_contract_continuation(s: &str) -> bool {
    s.starts_with("&&")
        || s.starts_with("||")
        || s.starts_with("=>")
        || s.starts_with("==>")
        || s.starts_with('+')
        || s.starts_with('-')
        || s.starts_with('*')
        || s.starts_with('/')
        || s.starts_with('%')
        || s.starts_with("==")
        || s.starts_with("!=")
        || s.starts_with('<')
        || s.starts_with('>')
        || s.starts_with('(')
        || s.starts_with(')')
}

fn ends_contract_open(s: &str) -> bool {
    let t = s.trim_end();
    let parens_open =
        t.chars().filter(|&c| c == '(').count() > t.chars().filter(|&c| c == ')').count();
    parens_open
        || t.ends_with("&&")
        || t.ends_with("||")
        || t.ends_with("=>")
        || t.ends_with('+')
        || t.ends_with('-')
        || t.ends_with('*')
        || t.ends_with('/')
        || t.ends_with('%')
}

fn strip_doc_directive<'a>(line: &'a str, kw: &str) -> Option<&'a str> {
    let p1 = format!("{kw}:");
    let p2 = format!("gdp: {kw}:");
    let p3 = format!("gdp:{kw}:");
    line.strip_prefix(&p1)
        .or_else(|| line.strip_prefix(&p2))
        .or_else(|| line.strip_prefix(&p3))
        .map(str::trim)
}

fn extract_doc_contracts(attrs: &[Attribute]) -> DocContracts {
    enum Active {
        None,
        Req,
        Ens,
        Inv,
        Eff,
    }
    let mut out = DocContracts::default();
    let mut active = Active::None;

    for attr in attrs {
        if !attr.path().is_ident("doc") {
            continue;
        }
        let Ok(nv) = attr.meta.require_name_value() else {
            continue;
        };
        let Expr::Lit(ExprLit {
            lit: Lit::Str(ls), ..
        }) = &nv.value
        else {
            continue;
        };
        for raw_line in ls.value().lines() {
            let line = raw_line.trim();
            if line.is_empty() {
                active = Active::None;
                continue;
            }
            if let Some(rest) = strip_doc_directive(line, "requires") {
                if !rest.is_empty() {
                    out.requires.push(rest.to_string());
                    active = Active::Req;
                }
            } else if let Some(rest) = strip_doc_directive(line, "ensures") {
                if !rest.is_empty() {
                    out.ensures.push(rest.to_string());
                    active = Active::Ens;
                }
            } else if let Some(rest) = strip_doc_directive(line, "invariant") {
                if !rest.is_empty() {
                    out.invariants.push(rest.to_string());
                    active = Active::Inv;
                }
            } else if let Some(rest) = strip_doc_directive(line, "effects") {
                if !rest.is_empty() {
                    out.effects.push(rest.to_string());
                    active = Active::Eff;
                }
            } else {
                let target = match active {
                    Active::Req => out.requires.last_mut(),
                    Active::Ens => out.ensures.last_mut(),
                    Active::Inv => out.invariants.last_mut(),
                    Active::Eff => out.effects.last_mut(),
                    Active::None => None,
                };
                if let Some(last) = target {
                    if starts_contract_continuation(line) || ends_contract_open(last) {
                        last.push(' ');
                        last.push_str(line);
                    } else {
                        active = Active::None;
                    }
                }
            }
        }
    }

    out
}

/// Promote standalone `// requires:`, `// ensures:`, and `// effects:` comments (plus immediate
/// continuation lines) into `///` doc comments while preserving exact line count so `syn 2`
/// attaches them to the following item.
fn promote_item_comment_contracts(source: &str) -> String {
    let mut out = String::with_capacity(source.len() + 64);
    let mut active = false;
    for line in source.split_inclusive('\n') {
        let trimmed = line.trim_start();
        if trimmed.starts_with("//") && !trimmed.starts_with("///") && !trimmed.starts_with("//!") {
            let body = trimmed[2..].trim_start();
            let is_directive = strip_doc_directive(body, "requires").is_some()
                || strip_doc_directive(body, "ensures").is_some()
                || strip_doc_directive(body, "effects").is_some();
            if is_directive || (active && !body.is_empty() && starts_contract_continuation(body)) {
                active = true;
                let indent_len = line.len() - trimmed.len();
                out.push_str(&line[..indent_len]);
                out.push_str("///");
                out.push_str(&trimmed[2..]);
                continue;
            }
        }
        active = false;
        out.push_str(line);
    }
    out
}

/// Normalize whitespace inside a contract line so cosmetic spacing changes do not perturb hashes.
fn normalize_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// Canonical span-free AST encoder so `body_hash` and `contract_hash` depend strictly on AST
/// structure and tokens — never on byte offsets, spans, comments, or whitespace.
mod canon {
    use syn::*;

    pub fn encode_sig(sig: &Signature) -> String {
        let mut out = String::new();
        if sig.constness.is_some() {
            out.push_str("const ");
        }
        if sig.asyncness.is_some() {
            out.push_str("async ");
        }
        if sig.unsafety.is_some() {
            out.push_str("unsafe ");
        }
        if let Some(abi) = &sig.abi {
            out.push_str("extern ");
            if let Some(n) = &abi.name {
                out.push_str(&n.value());
                out.push(' ');
            }
        }
        out.push_str("fn ");
        out.push_str(&sig.ident.to_string());
        encode_generics(&sig.generics, &mut out);
        out.push('(');
        for (i, inp) in sig.inputs.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            match inp {
                FnArg::Receiver(r) => {
                    if r.reference.is_some() {
                        out.push('&');
                    }
                    if r.mutability.is_some() {
                        out.push_str("mut ");
                    }
                    out.push_str("self");
                }
                FnArg::Typed(pt) => {
                    encode_pat(&pt.pat, &mut out);
                    out.push(':');
                    encode_type(&pt.ty, &mut out);
                }
            }
        }
        out.push(')');
        if let ReturnType::Type(_, ty) = &sig.output {
            out.push_str("->");
            encode_type(ty, &mut out);
        }
        out
    }

    pub fn encode_block(block: &Block) -> String {
        let mut out = String::new();
        encode_block_into(block, &mut out);
        out
    }

    fn encode_generics(g: &Generics, out: &mut String) {
        if g.params.is_empty() {
            return;
        }
        out.push('<');
        for (i, p) in g.params.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            match p {
                GenericParam::Lifetime(lt) => {
                    out.push('\'');
                    out.push_str(&lt.lifetime.ident.to_string());
                }
                GenericParam::Type(tp) => {
                    out.push_str(&tp.ident.to_string());
                }
                GenericParam::Const(cp) => {
                    out.push_str("const ");
                    out.push_str(&cp.ident.to_string());
                    out.push(':');
                    encode_type(&cp.ty, out);
                }
            }
        }
        out.push('>');
    }

    fn encode_path(path: &Path, out: &mut String) {
        if path.leading_colon.is_some() {
            out.push_str("::");
        }
        for (i, seg) in path.segments.iter().enumerate() {
            if i > 0 {
                out.push_str("::");
            }
            out.push_str(&seg.ident.to_string());
            match &seg.arguments {
                PathArguments::None => {}
                PathArguments::AngleBracketed(ab) => {
                    out.push('<');
                    for (j, arg) in ab.args.iter().enumerate() {
                        if j > 0 {
                            out.push(',');
                        }
                        match arg {
                            GenericArgument::Lifetime(lt) => {
                                out.push('\'');
                                out.push_str(&lt.ident.to_string());
                            }
                            GenericArgument::Type(t) => encode_type(t, out),
                            GenericArgument::Const(e) => encode_expr(e, out),
                            _ => out.push_str("_arg"),
                        }
                    }
                    out.push('>');
                }
                PathArguments::Parenthesized(p) => {
                    out.push('(');
                    for (j, t) in p.inputs.iter().enumerate() {
                        if j > 0 {
                            out.push(',');
                        }
                        encode_type(t, out);
                    }
                    out.push(')');
                    if let ReturnType::Type(_, rt) = &p.output {
                        out.push_str("->");
                        encode_type(rt, out);
                    }
                }
            }
        }
    }

    fn encode_type(ty: &Type, out: &mut String) {
        match ty {
            Type::Path(tp) => encode_path(&tp.path, out),
            Type::Reference(r) => {
                out.push('&');
                if let Some(lt) = &r.lifetime {
                    out.push('\'');
                    out.push_str(&lt.ident.to_string());
                    out.push(' ');
                }
                if r.mutability.is_some() {
                    out.push_str("mut ");
                }
                encode_type(&r.elem, out);
            }
            Type::Ptr(p) => {
                out.push('*');
                if p.mutability.is_some() {
                    out.push_str("mut ");
                } else {
                    out.push_str("const ");
                }
                encode_type(&p.elem, out);
            }
            Type::Slice(s) => {
                out.push('[');
                encode_type(&s.elem, out);
                out.push(']');
            }
            Type::Array(a) => {
                out.push('[');
                encode_type(&a.elem, out);
                out.push(';');
                encode_expr(&a.len, out);
                out.push(']');
            }
            Type::Tuple(t) => {
                out.push('(');
                for (i, e) in t.elems.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    encode_type(e, out);
                }
                out.push(')');
            }
            Type::Group(g) => encode_type(&g.elem, out),
            Type::Paren(p) => {
                out.push('(');
                encode_type(&p.elem, out);
                out.push(')');
            }
            Type::Never(_) => out.push('!'),
            Type::Infer(_) => out.push('_'),
            _ => out.push_str("ty?"),
        }
    }

    fn encode_pat(pat: &Pat, out: &mut String) {
        match pat {
            Pat::Ident(pi) => {
                if pi.by_ref.is_some() {
                    out.push_str("ref ");
                }
                if pi.mutability.is_some() {
                    out.push_str("mut ");
                }
                out.push_str(&pi.ident.to_string());
            }
            Pat::Type(pt) => {
                encode_pat(&pt.pat, out);
                out.push(':');
                encode_type(&pt.ty, out);
            }
            Pat::Reference(pr) => {
                out.push('&');
                if pr.mutability.is_some() {
                    out.push_str("mut ");
                }
                encode_pat(&pr.pat, out);
            }
            Pat::Tuple(pt) => {
                out.push('(');
                for (i, e) in pt.elems.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    encode_pat(e, out);
                }
                out.push(')');
            }
            Pat::Wild(_) => out.push('_'),
            Pat::Lit(pl) => encode_lit(&pl.lit, out),
            Pat::Path(pp) => encode_path(&pp.path, out),
            Pat::Range(pr) => {
                if let Some(s) = &pr.start {
                    encode_expr(s, out);
                }
                out.push_str(match pr.limits {
                    RangeLimits::HalfOpen(_) => "..",
                    RangeLimits::Closed(_) => "..=",
                });
                if let Some(e) = &pr.end {
                    encode_expr(e, out);
                }
            }
            Pat::Or(po) => {
                for (i, c) in po.cases.iter().enumerate() {
                    if i > 0 {
                        out.push('|');
                    }
                    encode_pat(c, out);
                }
            }
            Pat::Paren(pp) => {
                out.push('(');
                encode_pat(&pp.pat, out);
                out.push(')');
            }
            _ => out.push_str("pat?"),
        }
    }

    fn encode_lit(lit: &Lit, out: &mut String) {
        match lit {
            Lit::Int(li) => {
                out.push_str(li.base10_digits());
                out.push_str(li.suffix());
            }
            Lit::Float(lf) => {
                out.push_str(lf.base10_digits());
                out.push_str(lf.suffix());
            }
            Lit::Bool(lb) => out.push_str(if lb.value { "true" } else { "false" }),
            Lit::Str(ls) => {
                out.push('"');
                out.push_str(&ls.value());
                out.push('"');
            }
            Lit::Char(lc) => {
                out.push('\'');
                out.push(lc.value());
                out.push('\'');
            }
            Lit::Byte(lb) => {
                out.push_str(&format!("b{}", lb.value()));
            }
            Lit::ByteStr(lbs) => {
                out.push_str(&format!("b{:?}", lbs.value()));
            }
            Lit::CStr(lcs) => {
                out.push_str(&format!("c{:?}", lcs.value()));
            }
            _ => out.push_str("lit?"),
        }
    }

    fn encode_binop(op: &BinOp) -> &'static str {
        match op {
            BinOp::Add(_) => "+",
            BinOp::Sub(_) => "-",
            BinOp::Mul(_) => "*",
            BinOp::Div(_) => "/",
            BinOp::Rem(_) => "%",
            BinOp::And(_) => "&&",
            BinOp::Or(_) => "||",
            BinOp::BitXor(_) => "^",
            BinOp::BitAnd(_) => "&",
            BinOp::BitOr(_) => "|",
            BinOp::Shl(_) => "<<",
            BinOp::Shr(_) => ">>",
            BinOp::Eq(_) => "==",
            BinOp::Lt(_) => "<",
            BinOp::Le(_) => "<=",
            BinOp::Ne(_) => "!=",
            BinOp::Ge(_) => ">=",
            BinOp::Gt(_) => ">",
            BinOp::AddAssign(_) => "+=",
            BinOp::SubAssign(_) => "-=",
            BinOp::MulAssign(_) => "*=",
            BinOp::DivAssign(_) => "/=",
            BinOp::RemAssign(_) => "%=",
            BinOp::BitXorAssign(_) => "^=",
            BinOp::BitAndAssign(_) => "&=",
            BinOp::BitOrAssign(_) => "|=",
            BinOp::ShlAssign(_) => "<<=",
            BinOp::ShrAssign(_) => ">>=",
            _ => "op?",
        }
    }

    fn encode_macro(mac: &Macro, out: &mut String) {
        encode_path(&mac.path, out);
        out.push('!');
        out.push('(');
        let raw = mac.tokens.to_string();
        for tok in raw.split_whitespace() {
            out.push_str(tok);
            out.push(' ');
        }
        out.push(')');
    }

    fn encode_block_into(block: &Block, out: &mut String) {
        out.push('{');
        for stmt in &block.stmts {
            match stmt {
                Stmt::Local(loc) => {
                    out.push_str("let ");
                    encode_pat(&loc.pat, out);
                    if let Some(init) = &loc.init {
                        out.push('=');
                        encode_expr(&init.expr, out);
                        if let Some((_, div)) = &init.diverge {
                            out.push_str(" else ");
                            encode_expr(div, out);
                        }
                    }
                    out.push(';');
                }
                Stmt::Expr(e, semi) => {
                    encode_expr(e, out);
                    if semi.is_some() {
                        out.push(';');
                    }
                }
                Stmt::Macro(sm) => {
                    encode_macro(&sm.mac, out);
                    if sm.semi_token.is_some() {
                        out.push(';');
                    }
                }
                Stmt::Item(item) => {
                    out.push_str("item:");
                    match item {
                        Item::Fn(f) => {
                            out.push_str(&encode_sig(&f.sig));
                            encode_block_into(&f.block, out);
                        }
                        Item::Const(c) => {
                            out.push_str(&c.ident.to_string());
                            out.push('=');
                            encode_expr(&c.expr, out);
                        }
                        _ => out.push_str("other"),
                    }
                    out.push(';');
                }
            }
        }
        out.push('}');
    }

    fn encode_expr(expr: &Expr, out: &mut String) {
        match expr {
            Expr::Lit(el) => encode_lit(&el.lit, out),
            Expr::Path(ep) => encode_path(&ep.path, out),
            Expr::Paren(p) => {
                out.push('(');
                encode_expr(&p.expr, out);
                out.push(')');
            }
            Expr::Group(g) => encode_expr(&g.expr, out),
            Expr::Unary(u) => {
                out.push_str(match u.op {
                    UnOp::Deref(_) => "*",
                    UnOp::Not(_) => "!",
                    UnOp::Neg(_) => "-",
                    _ => "u?",
                });
                out.push('(');
                encode_expr(&u.expr, out);
                out.push(')');
            }
            Expr::Binary(b) => {
                out.push('(');
                encode_expr(&b.left, out);
                out.push_str(encode_binop(&b.op));
                encode_expr(&b.right, out);
                out.push(')');
            }
            Expr::Assign(a) => {
                encode_expr(&a.left, out);
                out.push('=');
                encode_expr(&a.right, out);
            }
            Expr::Cast(c) => {
                out.push('(');
                encode_expr(&c.expr, out);
                out.push_str(" as ");
                encode_type(&c.ty, out);
                out.push(')');
            }
            Expr::Reference(r) => {
                out.push('&');
                if r.mutability.is_some() {
                    out.push_str("mut ");
                }
                encode_expr(&r.expr, out);
            }
            Expr::Call(c) => {
                encode_expr(&c.func, out);
                out.push('(');
                for (i, a) in c.args.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    encode_expr(a, out);
                }
                out.push(')');
            }
            Expr::MethodCall(mc) => {
                encode_expr(&mc.receiver, out);
                out.push('.');
                out.push_str(&mc.method.to_string());
                out.push('(');
                for (i, a) in mc.args.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    encode_expr(a, out);
                }
                out.push(')');
            }
            Expr::Field(ef) => {
                encode_expr(&ef.base, out);
                out.push('.');
                match &ef.member {
                    Member::Named(id) => out.push_str(&id.to_string()),
                    Member::Unnamed(idx) => out.push_str(&idx.index.to_string()),
                }
            }
            Expr::Index(ei) => {
                encode_expr(&ei.expr, out);
                out.push('[');
                encode_expr(&ei.index, out);
                out.push(']');
            }
            Expr::If(eif) => {
                out.push_str("if ");
                encode_expr(&eif.cond, out);
                encode_block_into(&eif.then_branch, out);
                if let Some((_, eb)) = &eif.else_branch {
                    out.push_str("else ");
                    encode_expr(eb, out);
                }
            }
            Expr::While(ew) => {
                out.push_str("while ");
                encode_expr(&ew.cond, out);
                encode_block_into(&ew.body, out);
            }
            Expr::Loop(el) => {
                out.push_str("loop");
                encode_block_into(&el.body, out);
            }
            Expr::ForLoop(ef) => {
                out.push_str("for ");
                encode_pat(&ef.pat, out);
                out.push_str(" in ");
                encode_expr(&ef.expr, out);
                encode_block_into(&ef.body, out);
            }
            Expr::Match(em) => {
                out.push_str("match ");
                encode_expr(&em.expr, out);
                out.push('{');
                for arm in &em.arms {
                    encode_pat(&arm.pat, out);
                    if let Some((_, g)) = &arm.guard {
                        out.push_str(" if ");
                        encode_expr(g, out);
                    }
                    out.push_str("=>");
                    encode_expr(&arm.body, out);
                    out.push(',');
                }
                out.push('}');
            }
            Expr::Block(eb) => encode_block_into(&eb.block, out),
            Expr::Unsafe(eu) => {
                out.push_str("unsafe");
                encode_block_into(&eu.block, out);
            }
            Expr::Return(er) => {
                out.push_str("return");
                if let Some(e) = &er.expr {
                    out.push(' ');
                    encode_expr(e, out);
                }
            }
            Expr::Break(eb) => {
                out.push_str("break");
                if let Some(e) = &eb.expr {
                    out.push(' ');
                    encode_expr(e, out);
                }
            }
            Expr::Continue(_) => out.push_str("continue"),
            Expr::Macro(em) => encode_macro(&em.mac, out),
            Expr::Tuple(et) => {
                out.push('(');
                for (i, e) in et.elems.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    encode_expr(e, out);
                }
                out.push(')');
            }
            Expr::Array(ea) => {
                out.push('[');
                for (i, e) in ea.elems.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    encode_expr(e, out);
                }
                out.push(']');
            }
            Expr::Repeat(er) => {
                out.push('[');
                encode_expr(&er.expr, out);
                out.push(';');
                encode_expr(&er.len, out);
                out.push(']');
            }
            Expr::Range(er) => {
                if let Some(s) = &er.start {
                    encode_expr(s, out);
                }
                out.push_str(match er.limits {
                    RangeLimits::HalfOpen(_) => "..",
                    RangeLimits::Closed(_) => "..=",
                });
                if let Some(e) = &er.end {
                    encode_expr(e, out);
                }
            }
            Expr::Struct(es) => {
                encode_path(&es.path, out);
                out.push('{');
                for f in &es.fields {
                    match &f.member {
                        Member::Named(id) => out.push_str(&id.to_string()),
                        Member::Unnamed(idx) => out.push_str(&idx.index.to_string()),
                    }
                    out.push(':');
                    encode_expr(&f.expr, out);
                    out.push(',');
                }
                out.push('}');
            }
            Expr::Try(et) => {
                encode_expr(&et.expr, out);
                out.push('?');
            }
            _ => out.push_str("expr?"),
        }
    }
}

fn path_to_string(p: &syn::Path) -> String {
    p.segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect::<Vec<_>>()
        .join("::")
}

fn strip_parens(mut e: &Expr) -> &Expr {
    loop {
        match e {
            Expr::Paren(p) => e = &p.expr,
            Expr::Group(g) => e = &g.expr,
            _ => return e,
        }
    }
}

fn named_struct_type(ty: &Type) -> Option<String> {
    match ty {
        Type::Reference(r) => named_struct_type(&r.elem),
        Type::Group(g) => named_struct_type(&g.elem),
        Type::Paren(p) => named_struct_type(&p.elem),
        Type::Path(tp) => {
            let ident = tp.path.segments.last()?.ident.to_string();
            if matches!(
                ident.as_str(),
                "u8" | "u16"
                    | "u32"
                    | "u64"
                    | "u128"
                    | "usize"
                    | "i8"
                    | "i16"
                    | "i32"
                    | "i64"
                    | "i128"
                    | "isize"
                    | "bool"
                    | "char"
                    | "f32"
                    | "f64"
                    | "str"
                    | "String"
                    | "Vec"
                    | "Box"
                    | "Option"
                    | "Result"
            ) {
                None
            } else {
                Some(ident)
            }
        }
        _ => None,
    }
}

fn extract_callees(sig: &Signature, block: &Block, self_type: Option<&str>) -> Vec<String> {
    let mut var_structs: BTreeMap<String, String> = BTreeMap::new();
    for inp in &sig.inputs {
        if let FnArg::Typed(pt) = inp {
            if let Some(pname) = pat_ident(&pt.pat) {
                if let Some(st) = named_struct_type(&pt.ty) {
                    let resolved = if st == "Self" {
                        self_type.unwrap_or("Self").to_string()
                    } else {
                        st
                    };
                    var_structs.insert(pname, resolved);
                }
            }
        }
    }

    struct CalleeCollector<'a> {
        self_type: Option<&'a str>,
        var_structs: &'a BTreeMap<String, String>,
        callees: BTreeSet<String>,
    }

    impl<'ast> Visit<'ast> for CalleeCollector<'_> {
        fn visit_expr_call(&mut self, c: &'ast ExprCall) {
            if let Expr::Path(ep) = strip_parens(&c.func) {
                let raw = path_to_string(&ep.path);
                let normalized = if let (Some(st), Some(rest)) =
                    (self.self_type, raw.strip_prefix("Self::"))
                {
                    format!("{st}::{rest}")
                } else {
                    raw
                };
                if !normalized.is_empty() {
                    self.callees.insert(normalized);
                }
            }
            visit::visit_expr_call(self, c);
        }

        fn visit_expr_method_call(&mut self, mc: &'ast ExprMethodCall) {
            let mname = mc.method.to_string();
            if let Expr::Path(ep) = strip_parens(&mc.receiver) {
                if ep.path.segments.len() == 1 {
                    let recv = ep.path.segments[0].ident.to_string();
                    if recv == "self" {
                        if let Some(st) = self.self_type {
                            self.callees.insert(format!("{st}::{mname}"));
                        }
                    } else if let Some(st) = self.var_structs.get(&recv) {
                        self.callees.insert(format!("{st}::{mname}"));
                    }
                }
            }
            visit::visit_expr_method_call(self, mc);
        }
    }

    let mut collector = CalleeCollector {
        self_type,
        var_structs: &var_structs,
        callees: BTreeSet::new(),
    };
    collector.visit_block(block);
    collector.callees.into_iter().collect()
}

fn build_fn_meta(
    name: String,
    attrs: &[Attribute],
    sig: &Signature,
    block: &Block,
    self_type: Option<&str>,
) -> ExtractedFnMeta {
    let docs = extract_doc_contracts(attrs);
    let body_canon = canon::encode_block(block);
    let body_hash = sha256_hex(body_canon.as_bytes());

    let mut contract_buf = canon::encode_sig(sig);
    for r in &docs.requires {
        contract_buf.push_str("\nrequires:");
        contract_buf.push_str(&normalize_ws(r));
    }
    for e in &docs.ensures {
        contract_buf.push_str("\nensures:");
        contract_buf.push_str(&normalize_ws(e));
    }
    for inv in &docs.invariants {
        contract_buf.push_str("\ninvariant:");
        contract_buf.push_str(&normalize_ws(inv));
    }
    for eff in &docs.effects {
        contract_buf.push_str("\neffects:");
        contract_buf.push_str(&normalize_ws(eff));
    }
    let contract_hash = sha256_hex(contract_buf.as_bytes());
    let callees = extract_callees(sig, block, self_type);

    ExtractedFnMeta {
        name,
        body_hash,
        contract_hash,
        callees,
        requires: docs.requires,
        ensures: docs.ensures,
    }
}

fn collect_fn_meta_items(items: &[Item], prefix: &str, out: &mut Vec<ExtractedFnMeta>) {
    for item in items {
        match item {
            Item::Fn(f) => {
                let ident = f.sig.ident.to_string();
                let qname = if prefix.is_empty() {
                    ident
                } else {
                    format!("{prefix}::{ident}")
                };
                out.push(build_fn_meta(qname, &f.attrs, &f.sig, &f.block, None));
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
                    self_name.clone()
                } else {
                    format!("{prefix}::{self_name}")
                };
                for ii in &imp.items {
                    if let ImplItem::Fn(m) = ii {
                        let qname = format!("{impl_prefix}::{}", m.sig.ident);
                        out.push(build_fn_meta(
                            qname,
                            &m.attrs,
                            &m.sig,
                            &m.block,
                            Some(&self_name),
                        ));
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
                    collect_fn_meta_items(content, &mod_prefix, out);
                }
            }
            _ => {}
        }
    }
}

/// Extract per-function normalized `body_hash`, `contract_hash`, `callees`, `requires`, and
/// `ensures` metadata from Rust source code for incremental proof caching and dependency tracking.
pub fn extract_rust_fn_metadata(source: &str) -> Result<Vec<ExtractedFnMeta>, String> {
    let promoted = promote_item_comment_contracts(source);
    let file =
        syn::parse_file(&promoted).map_err(|err| format!("failed to parse Rust source: {err}"))?;
    let mut out = Vec::new();
    collect_fn_meta_items(&file.items, "", &mut out);
    Ok(out)
}

// =================================================================================================
// Verbatim Top-Level Item Slicer (for Conflict-Free Multi-Tier Routing)
// =================================================================================================

struct SlicedFile {
    preamble: String,
    items: Vec<(String, Item)>,
}

/// Split a Rust source file into its inner-attribute preamble and verbatim top-level item slices,
/// verified 1-to-1 against `syn::parse_file`. Returns `None` if an exotic syntax causes a mismatch
/// so callers can cleanly fall back to full-source analysis.
fn split_top_level_items(source: &str, parsed_items: &[Item]) -> Option<SlicedFile> {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;

    let mut preamble = String::new();
    let mut raw_chunks: Vec<String> = Vec::new();

    // Helper: advance past whitespace, comments, strings, chars, or nested block comments.
    let skip_raw_string = |pos: usize| -> Option<usize> {
        let mut k = pos;
        let mut hashes = 0usize;
        while k < len && bytes[k] == b'#' {
            hashes += 1;
            k += 1;
        }
        if k >= len || bytes[k] != b'"' {
            return None;
        }
        k += 1;
        while k < len {
            if bytes[k] == b'"' {
                let mut h = 0usize;
                let mut m = k + 1;
                while h < hashes && m < len && bytes[m] == b'#' {
                    h += 1;
                    m += 1;
                }
                if h == hashes {
                    return Some(m);
                }
            }
            k += 1;
        }
        Some(len)
    };

    // Consume leading inner attributes `#![...]` and leading whitespace/comments into preamble.
    let mut preamble_end = 0usize;
    loop {
        let start_scan = i;
        // Skip whitespace and comments.
        while i < len {
            if bytes[i].is_ascii_whitespace() {
                i += 1;
            } else if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'/' {
                // Keep outer doc comments `///` with the first item, NOT in preamble.
                if i + 2 < len && bytes[i + 2] == b'/' && !(i + 3 < len && bytes[i + 3] == b'/') {
                    break;
                }
                while i < len && bytes[i] != b'\n' {
                    i += 1;
                }
                if i < len {
                    i += 1;
                }
                if i + 2 < len && bytes[start_scan] == b'/' && bytes[start_scan + 1] == b'/' {
                    // Inner doc comment `//!` stays in preamble.
                    if start_scan + 2 < len && bytes[start_scan + 2] == b'!' {
                        preamble_end = i;
                    }
                }
            } else if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'*' {
                // Keep outer block doc comments `/** ... */` with item.
                if i + 2 < len && bytes[i + 2] == b'*' && !(i + 3 < len && bytes[i + 3] == b'*') {
                    break;
                }
                i += 2;
                let mut depth = 1usize;
                while i + 1 < len && depth > 0 {
                    if bytes[i] == b'/' && bytes[i + 1] == b'*' {
                        depth += 1;
                        i += 2;
                    } else if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                        depth -= 1;
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
            } else {
                break;
            }
        }
        if i + 2 < len && bytes[i] == b'#' && bytes[i + 1] == b'!' && bytes[i + 2] == b'[' {
            i += 3;
            let mut bdepth = 1usize;
            while i < len && bdepth > 0 {
                if bytes[i] == b'[' {
                    bdepth += 1;
                } else if bytes[i] == b']' {
                    bdepth -= 1;
                }
                i += 1;
            }
            preamble_end = i;
            continue;
        }
        i = preamble_end;
        break;
    }
    preamble.push_str(&source[..preamble_end]);

    // Split top-level items from `i..len`.
    let mut item_start = i;
    let mut brace_depth = 0usize;
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut seen_code_token = false;
    let mut seen_top_eq = false;
    let mut in_attr = false;

    while i < len {
        let b = bytes[i];

        // Whitespace
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }

        // Line comments
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }

        // Block comments (nested)
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            i += 2;
            let mut depth = 1usize;
            while i + 1 < len && depth > 0 {
                if bytes[i] == b'/' && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }

        // Raw strings: `r"..."`, `r#"..."#`, `br#"..."#`, `cr#"..."#`
        if b == b'r'
            && (i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_'))
        {
            if let Some(end) = skip_raw_string(i + 1) {
                seen_code_token = true;
                i = end;
                continue;
            }
        }
        if (b == b'b' || b == b'c')
            && i + 1 < len
            && bytes[i + 1] == b'r'
            && (i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_'))
        {
            if let Some(end) = skip_raw_string(i + 2) {
                seen_code_token = true;
                i = end;
                continue;
            }
        }

        // Normal string literals `"..."`
        if b == b'"' {
            seen_code_token = true;
            i += 1;
            while i < len {
                if bytes[i] == b'\\' {
                    i = (i + 2).min(len);
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }

        // Char literal vs lifetime `'`
        if b == b'\'' {
            seen_code_token = true;
            if i + 1 < len && bytes[i + 1] == b'\\' {
                i += 2;
                while i < len && bytes[i] != b'\'' {
                    if bytes[i] == b'\\' {
                        i = (i + 2).min(len);
                    } else {
                        i += 1;
                    }
                }
                if i < len {
                    i += 1;
                }
                continue;
            }
            // Check for single-char literal `'x'` (up to 4 UTF-8 bytes) followed immediately by `'`
            if let Some(ch) = source[i + 1..].chars().next() {
                let next_quote = i + 1 + ch.len_utf8();
                if next_quote < len && bytes[next_quote] == b'\'' {
                    i = next_quote + 1;
                    continue;
                }
            }
            // Lifetime token `'a`
            i += 1;
            continue;
        }

        // Outer attribute `#[...]` at depth 0 before code tokens
        if b == b'#'
            && brace_depth == 0
            && paren_depth == 0
            && bracket_depth == 0
            && i + 1 < len
            && bytes[i + 1] == b'['
        {
            in_attr = true;
            bracket_depth += 1;
            i += 2;
            continue;
        }

        match b {
            b'[' => {
                bracket_depth += 1;
                if !in_attr {
                    seen_code_token = true;
                }
                i += 1;
            }
            b']' => {
                bracket_depth = bracket_depth.saturating_sub(1);
                if bracket_depth == 0 && in_attr {
                    in_attr = false;
                }
                i += 1;
            }
            b'(' => {
                paren_depth += 1;
                if !in_attr {
                    seen_code_token = true;
                }
                i += 1;
            }
            b')' => {
                paren_depth = paren_depth.saturating_sub(1);
                i += 1;
            }
            b'{' => {
                brace_depth += 1;
                if !in_attr {
                    seen_code_token = true;
                }
                i += 1;
            }
            b'}' => {
                brace_depth = brace_depth.saturating_sub(1);
                i += 1;
                if brace_depth == 0
                    && paren_depth == 0
                    && bracket_depth == 0
                    && !in_attr
                    && seen_code_token
                    && !seen_top_eq
                {
                    // Consume an optional trailing `;` (e.g. `macro_rules! m { ... };`).
                    let mut look = i;
                    while look < len && bytes[look].is_ascii_whitespace() {
                        look += 1;
                    }
                    if look < len && bytes[look] == b';' {
                        i = look + 1;
                    }
                    raw_chunks.push(source[item_start..i].to_string());
                    item_start = i;
                    seen_code_token = false;
                    seen_top_eq = false;
                }
            }
            b';' if brace_depth == 0
                && paren_depth == 0
                && bracket_depth == 0
                && !in_attr
                && seen_code_token =>
            {
                i += 1;
                raw_chunks.push(source[item_start..i].to_string());
                item_start = i;
                seen_code_token = false;
                seen_top_eq = false;
            }
            b'=' if brace_depth == 0 && paren_depth == 0 && bracket_depth == 0 && !in_attr => {
                // Distinguish `=` (const/static/type) from `==` / `=>`
                let next_b = bytes.get(i + 1).copied().unwrap_or(0);
                if next_b != b'=' && next_b != b'>' {
                    seen_top_eq = true;
                }
                seen_code_token = true;
                i += 1;
            }
            _ => {
                if !in_attr {
                    seen_code_token = true;
                }
                i += 1;
            }
        }
    }

    if raw_chunks.len() != parsed_items.len() {
        return None;
    }

    // Verify each slice parses cleanly as a single Rust item.
    let mut items = Vec::with_capacity(raw_chunks.len());
    for (chunk, parsed) in raw_chunks.into_iter().zip(parsed_items.iter()) {
        if syn::parse_str::<Item>(&chunk).is_err() {
            return None;
        }
        items.push((chunk, parsed.clone()));
    }

    Some(SlicedFile { preamble, items })
}

// =================================================================================================
// Pure / Value-Returning Function Contract & Implicit Assert Engine (`PureContract`, `ImplicitAssert`)
// =================================================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PureParamKind {
    Nat { upper_bound: Option<u64> },
    Bool,
    Slice { fixed_len: Option<u64> },
    Unsupported,
}

#[derive(Clone, Debug)]
struct PureParam {
    name: String,
    kind: PureParamKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PureReturn {
    Unit,
    Nat { upper_bound: Option<u64> },
    Bool,
    Unsupported,
}

fn unsigned_upper_bound(ident: &str) -> Option<Option<u64>> {
    match ident {
        "u8" => Some(Some(u8::MAX as u64)),
        "u16" => Some(Some(u16::MAX as u64)),
        "u32" => Some(Some(u32::MAX as u64)),
        "u64" | "usize" => Some(None),
        _ => None,
    }
}

fn pat_ident(pat: &Pat) -> Option<String> {
    match pat {
        Pat::Ident(pi) => Some(pi.ident.to_string()),
        Pat::Type(pt) => pat_ident(&pt.pat),
        Pat::Reference(pr) => pat_ident(&pr.pat),
        _ => None,
    }
}

fn classify_pure_param_type(ty: &Type) -> PureParamKind {
    match ty {
        Type::Path(tp) => {
            let Some(seg) = tp.path.segments.last() else {
                return PureParamKind::Unsupported;
            };
            let id = seg.ident.to_string();
            if id == "bool" {
                return PureParamKind::Bool;
            }
            if let Some(ub) = unsigned_upper_bound(&id) {
                return PureParamKind::Nat { upper_bound: ub };
            }
            if id == "Vec" {
                return PureParamKind::Slice { fixed_len: None };
            }
            if id == "Box" {
                if let PathArguments::AngleBracketed(ab) = &seg.arguments {
                    if let Some(GenericArgument::Type(Type::Slice(_))) = ab.args.first() {
                        return PureParamKind::Slice { fixed_len: None };
                    }
                }
            }
            PureParamKind::Unsupported
        }
        Type::Slice(_) => PureParamKind::Slice { fixed_len: None },
        Type::Array(arr) => {
            let fixed_len = match strip_parens(&arr.len) {
                Expr::Lit(ExprLit {
                    lit: Lit::Int(li), ..
                }) => li.base10_parse::<u64>().ok(),
                _ => None,
            };
            PureParamKind::Slice { fixed_len }
        }
        Type::Reference(tr) => match tr.elem.as_ref() {
            Type::Slice(_) => PureParamKind::Slice { fixed_len: None },
            Type::Array(arr) => {
                let fixed_len = match strip_parens(&arr.len) {
                    Expr::Lit(ExprLit {
                        lit: Lit::Int(li), ..
                    }) => li.base10_parse::<u64>().ok(),
                    _ => None,
                };
                PureParamKind::Slice { fixed_len }
            }
            inner if tr.mutability.is_none() => classify_pure_param_type(inner),
            _ => PureParamKind::Unsupported,
        },
        Type::Group(g) => classify_pure_param_type(&g.elem),
        Type::Paren(p) => classify_pure_param_type(&p.elem),
        _ => PureParamKind::Unsupported,
    }
}

fn classify_pure_return_type(ret: &ReturnType) -> PureReturn {
    match ret {
        ReturnType::Default => PureReturn::Unit,
        ReturnType::Type(_, ty) => match ty.as_ref() {
            Type::Tuple(tt) if tt.elems.is_empty() => PureReturn::Unit,
            Type::Path(tp) => {
                let Some(seg) = tp.path.segments.last() else {
                    return PureReturn::Unsupported;
                };
                let id = seg.ident.to_string();
                if id == "bool" {
                    PureReturn::Bool
                } else if let Some(ub) = unsigned_upper_bound(&id) {
                    PureReturn::Nat { upper_bound: ub }
                } else {
                    PureReturn::Unsupported
                }
            }
            Type::Group(g) => classify_pure_return_type(&ReturnType::Type(
                Default::default(),
                g.elem.clone(),
            )),
            Type::Paren(p) => classify_pure_return_type(&ReturnType::Type(
                Default::default(),
                p.elem.clone(),
            )),
            _ => PureReturn::Unsupported,
        },
    }
}

// --- Pure Contract Expression Parser (supports +, -, *, /, %, min, max, saturating_sub, .len()) --

#[derive(Clone, Debug, PartialEq, Eq)]
enum CTok {
    Ident(String),
    Int(u64),
    Dot,
    Comma,
    LParen,
    RParen,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Lt,
    Le,
    Gt,
    Ge,
    EqEq,
    Ne,
    AndAnd,
    OrOr,
    Bang,
    Implies,
}

fn tokenize_pure_contract(input: &str) -> Result<Vec<CTok>, String> {
    let bytes = input.as_bytes();
    let mut i = 0usize;
    let mut out = Vec::new();
    while i < bytes.len() {
        let ch = bytes[i] as char;
        if ch.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if ch.is_ascii_digit() {
            let start = i;
            while i < bytes.len()
                && ((bytes[i] as char).is_ascii_digit() || bytes[i] == b'_')
            {
                i += 1;
            }
            let raw: String = input[start..i].chars().filter(|&c| c != '_').collect();
            let v: u64 = raw
                .parse()
                .map_err(|e| format!("invalid integer literal `{raw}` in contract: {e}"))?;
            out.push(CTok::Int(v));
            continue;
        }
        if ch.is_ascii_alphabetic() || ch == '_' {
            let start = i;
            while i < bytes.len()
                && ((bytes[i] as char).is_ascii_alphanumeric() || bytes[i] == b'_')
            {
                i += 1;
            }
            out.push(CTok::Ident(input[start..i].to_string()));
            continue;
        }
        if input[i..].starts_with("==>") {
            out.push(CTok::Implies);
            i += 3;
            continue;
        }
        if input[i..].starts_with("=>") {
            out.push(CTok::Implies);
            i += 2;
            continue;
        }
        if input[i..].starts_with("==") {
            out.push(CTok::EqEq);
            i += 2;
            continue;
        }
        if input[i..].starts_with("!=") {
            out.push(CTok::Ne);
            i += 2;
            continue;
        }
        if input[i..].starts_with("<=") {
            out.push(CTok::Le);
            i += 2;
            continue;
        }
        if input[i..].starts_with(">=") {
            out.push(CTok::Ge);
            i += 2;
            continue;
        }
        if input[i..].starts_with("&&") {
            out.push(CTok::AndAnd);
            i += 2;
            continue;
        }
        if input[i..].starts_with("||") {
            out.push(CTok::OrOr);
            i += 2;
            continue;
        }
        match ch {
            '.' => out.push(CTok::Dot),
            ',' => out.push(CTok::Comma),
            '(' => out.push(CTok::LParen),
            ')' => out.push(CTok::RParen),
            '+' => out.push(CTok::Plus),
            '-' => out.push(CTok::Minus),
            '*' => out.push(CTok::Star),
            '/' => out.push(CTok::Slash),
            '%' => out.push(CTok::Percent),
            '<' => out.push(CTok::Lt),
            '>' => out.push(CTok::Gt),
            '!' => out.push(CTok::Bang),
            _ => {
                return Err(format!(
                    "unexpected character `{ch}` in contract expression `{input}`"
                ));
            }
        }
        i += 1;
    }
    Ok(out)
}

#[derive(Clone, Copy, Debug)]
enum CCmp {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
}

#[derive(Clone, Debug)]
enum CExpr {
    Int(u64),
    Bool(bool),
    Ident(String),
    Call(String, Vec<CExpr>),
    Method(Box<CExpr>, String, Vec<CExpr>),
    Not(Box<CExpr>),
    Add(Box<CExpr>, Box<CExpr>),
    Sub(Box<CExpr>, Box<CExpr>),
    Mul(Box<CExpr>, Box<CExpr>),
    Div(Box<CExpr>, Box<CExpr>),
    Rem(Box<CExpr>, Box<CExpr>),
    Cmp(CCmp, Box<CExpr>, Box<CExpr>),
    And(Box<CExpr>, Box<CExpr>),
    Or(Box<CExpr>, Box<CExpr>),
    Implies(Box<CExpr>, Box<CExpr>),
}

struct PureContractParser {
    toks: Vec<CTok>,
    pos: usize,
}

impl PureContractParser {
    fn peek(&self) -> Option<&CTok> {
        self.toks.get(self.pos)
    }

    fn next(&mut self) -> Option<CTok> {
        let t = self.toks.get(self.pos).cloned();
        if t.is_some() {
            self.pos += 1;
        }
        t
    }

    fn parse_implies(&mut self) -> Result<CExpr, String> {
        let lhs = self.parse_or()?;
        if matches!(self.peek(), Some(CTok::Implies)) {
            self.next();
            let rhs = self.parse_implies()?;
            Ok(CExpr::Implies(Box::new(lhs), Box::new(rhs)))
        } else {
            Ok(lhs)
        }
    }

    fn parse_or(&mut self) -> Result<CExpr, String> {
        let mut lhs = self.parse_and()?;
        while matches!(self.peek(), Some(CTok::OrOr)) {
            self.next();
            let rhs = self.parse_and()?;
            lhs = CExpr::Or(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<CExpr, String> {
        let mut lhs = self.parse_cmp()?;
        while matches!(self.peek(), Some(CTok::AndAnd)) {
            self.next();
            let rhs = self.parse_cmp()?;
            lhs = CExpr::And(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<CExpr, String> {
        let lhs = self.parse_add()?;
        let op = match self.peek() {
            Some(CTok::Lt) => Some(CCmp::Lt),
            Some(CTok::Le) => Some(CCmp::Le),
            Some(CTok::Gt) => Some(CCmp::Gt),
            Some(CTok::Ge) => Some(CCmp::Ge),
            Some(CTok::EqEq) => Some(CCmp::Eq),
            Some(CTok::Ne) => Some(CCmp::Ne),
            _ => None,
        };
        if let Some(op) = op {
            self.next();
            let rhs = self.parse_add()?;
            Ok(CExpr::Cmp(op, Box::new(lhs), Box::new(rhs)))
        } else {
            Ok(lhs)
        }
    }

    fn parse_add(&mut self) -> Result<CExpr, String> {
        let mut lhs = self.parse_mul()?;
        loop {
            match self.peek() {
                Some(CTok::Plus) => {
                    self.next();
                    let rhs = self.parse_mul()?;
                    lhs = CExpr::Add(Box::new(lhs), Box::new(rhs));
                }
                Some(CTok::Minus) => {
                    self.next();
                    let rhs = self.parse_mul()?;
                    lhs = CExpr::Sub(Box::new(lhs), Box::new(rhs));
                }
                _ => break,
            }
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<CExpr, String> {
        let mut lhs = self.parse_unary()?;
        loop {
            match self.peek() {
                Some(CTok::Star) => {
                    self.next();
                    let rhs = self.parse_unary()?;
                    lhs = CExpr::Mul(Box::new(lhs), Box::new(rhs));
                }
                Some(CTok::Slash) => {
                    self.next();
                    let rhs = self.parse_unary()?;
                    lhs = CExpr::Div(Box::new(lhs), Box::new(rhs));
                }
                Some(CTok::Percent) => {
                    self.next();
                    let rhs = self.parse_unary()?;
                    lhs = CExpr::Rem(Box::new(lhs), Box::new(rhs));
                }
                _ => break,
            }
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<CExpr, String> {
        if matches!(self.peek(), Some(CTok::Bang)) {
            self.next();
            let inner = self.parse_unary()?;
            Ok(CExpr::Not(Box::new(inner)))
        } else {
            self.parse_postfix()
        }
    }

    fn parse_postfix(&mut self) -> Result<CExpr, String> {
        let mut base = self.parse_primary()?;
        while matches!(self.peek(), Some(CTok::Dot)) {
            self.next();
            let Some(CTok::Ident(method)) = self.next() else {
                return Err("expected method/field name after `.` in contract".into());
            };
            let mut args = Vec::new();
            if matches!(self.peek(), Some(CTok::LParen)) {
                self.next();
                if !matches!(self.peek(), Some(CTok::RParen)) {
                    loop {
                        args.push(self.parse_implies()?);
                        if matches!(self.peek(), Some(CTok::Comma)) {
                            self.next();
                        } else {
                            break;
                        }
                    }
                }
                match self.next() {
                    Some(CTok::RParen) => {}
                    other => {
                        return Err(format!(
                            "expected `)` closing `.{method}(...)` in contract, found {other:?}"
                        ));
                    }
                }
            }
            base = CExpr::Method(Box::new(base), method, args);
        }
        Ok(base)
    }

    fn parse_primary(&mut self) -> Result<CExpr, String> {
        match self.next() {
            Some(CTok::Int(v)) => Ok(CExpr::Int(v)),
            Some(CTok::Ident(id)) => {
                if id == "true" {
                    return Ok(CExpr::Bool(true));
                }
                if id == "false" {
                    return Ok(CExpr::Bool(false));
                }
                if matches!(self.peek(), Some(CTok::LParen)) {
                    self.next();
                    let mut args = Vec::new();
                    if !matches!(self.peek(), Some(CTok::RParen)) {
                        loop {
                            args.push(self.parse_implies()?);
                            if matches!(self.peek(), Some(CTok::Comma)) {
                                self.next();
                            } else {
                                break;
                            }
                        }
                    }
                    match self.next() {
                        Some(CTok::RParen) => Ok(CExpr::Call(id, args)),
                        other => Err(format!(
                            "expected `)` closing `{id}(...)` in contract, found {other:?}"
                        )),
                    }
                } else {
                    Ok(CExpr::Ident(id))
                }
            }
            Some(CTok::LParen) => {
                let inner = self.parse_implies()?;
                match self.next() {
                    Some(CTok::RParen) => Ok(inner),
                    other => Err(format!("expected `)` in contract, found {other:?}")),
                }
            }
            other => Err(format!("unexpected token {other:?} in contract expression")),
        }
    }
}

/// Lowered contract clause together with any exact Euclidean division/remainder definition
/// constraints (`k * q <= e && e <= k * q + (k - 1)`), which hold unconditionally in `N` and must
/// remain outside negation when checking postconditions.
#[derive(Clone, Debug)]
struct LoweredClause {
    raw: String,
    cond: C,
    def_hyps: Vec<C>,
}

struct PureContractLowerer<'a> {
    params: &'a [PureParam],
    ret: PureReturn,
    is_requires: bool,
    fresh: usize,
    def_hyps: Vec<C>,
}

impl<'a> PureContractLowerer<'a> {
    fn fresh_var(&mut self, prefix: &str) -> String {
        self.fresh += 1;
        format!("$c_{prefix}${}", self.fresh)
    }

    fn param(&self, name: &str) -> Option<&PureParam> {
        self.params.iter().find(|p| p.name == name)
    }

    fn const_val(e: &E) -> Option<u64> {
        match e {
            E::Const { value } => Some(*value),
            _ => None,
        }
    }

    fn fold_add(a: E, b: E) -> E {
        match (&a, &b) {
            (E::Const { value: x }, E::Const { value: y }) => {
                if let Some(s) = x.checked_add(*y) {
                    return E::konst(s);
                }
            }
            (E::Const { value: 0 }, _) => return b,
            (_, E::Const { value: 0 }) => return a,
            _ => {}
        }
        E::add(a, b)
    }

    fn fold_sub(a: E, b: E) -> E {
        match (&a, &b) {
            (E::Const { value: x }, E::Const { value: y }) => {
                return E::konst(x.saturating_sub(*y));
            }
            (_, E::Const { value: 0 }) => return a,
            _ => {}
        }
        E::sub(a, b)
    }

    fn fold_mul(a: E, b: E) -> E {
        match (&a, &b) {
            (E::Const { value: x }, E::Const { value: y }) => {
                if let Some(p) = x.checked_mul(*y) {
                    return E::konst(p);
                }
            }
            (E::Const { value: 0 }, _) | (_, E::Const { value: 0 }) => return E::konst(0),
            (E::Const { value: 1 }, _) => return b,
            (_, E::Const { value: 1 }) => return a,
            (E::Const { value: k }, rhs) => return E::mul(*k, rhs.clone()),
            (lhs, E::Const { value: k }) => return E::mul(*k, lhs.clone()),
            _ => {}
        }
        E::prod(a, b)
    }

    fn lower_val(&mut self, expr: &CExpr) -> Result<(E, bool), String> {
        match expr {
            CExpr::Int(v) => Ok((E::konst(*v), false)),
            CExpr::Bool(b) => Ok((E::konst(u64::from(*b)), true)),
            CExpr::Add(a, b) => {
                let (la, _) = self.lower_val(a)?;
                let (lb, _) = self.lower_val(b)?;
                Ok((Self::fold_add(la, lb), false))
            }
            CExpr::Sub(a, b) => {
                let (la, _) = self.lower_val(a)?;
                let (lb, _) = self.lower_val(b)?;
                Ok((Self::fold_sub(la, lb), false))
            }
            CExpr::Mul(a, b) => {
                let (la, _) = self.lower_val(a)?;
                let (lb, _) = self.lower_val(b)?;
                Ok((Self::fold_mul(la, lb), false))
            }
            CExpr::Div(a, b) => {
                let (la, _) = self.lower_val(a)?;
                let (lb, _) = self.lower_val(b)?;
                let Some(k) = Self::const_val(&lb) else {
                    return Err(
                        "division in pure contract requires a positive integer constant divisor"
                            .into(),
                    );
                };
                if k == 0 {
                    return Err("division by zero in contract expression".into());
                }
                if let Some(n) = Self::const_val(&la) {
                    return Ok((E::konst(n / k), false));
                }
                if k == 1 {
                    return Ok((la, false));
                }
                let q = self.fresh_var("div");
                let kq = E::mul(k, E::var(&q));
                self.def_hyps.push(C::le(kq.clone(), la.clone()));
                self.def_hyps
                    .push(C::le(la, E::add(kq, E::konst(k - 1))));
                Ok((E::var(q), false))
            }
            CExpr::Rem(a, b) => {
                let (la, _) = self.lower_val(a)?;
                let (lb, _) = self.lower_val(b)?;
                let Some(k) = Self::const_val(&lb) else {
                    return Err(
                        "remainder in pure contract requires a positive integer constant divisor"
                            .into(),
                    );
                };
                if k == 0 {
                    return Err("remainder by zero in contract expression".into());
                }
                if let Some(n) = Self::const_val(&la) {
                    return Ok((E::konst(n % k), false));
                }
                let q = self.fresh_var("remq");
                let r = self.fresh_var("rem");
                self.def_hyps
                    .push(C::eq(E::add(E::mul(k, E::var(&q)), E::var(&r)), la));
                self.def_hyps
                    .push(C::le(E::var(&r), E::konst(k - 1)));
                Ok((E::var(r), false))
            }
            CExpr::Call(name, args) => match name.as_str() {
                "min" if args.len() == 2 => {
                    let (a, _) = self.lower_val(&args[0])?;
                    let (b, _) = self.lower_val(&args[1])?;
                    Ok((E::min(a, b), false))
                }
                "max" if args.len() == 2 => {
                    let (a, _) = self.lower_val(&args[0])?;
                    let (b, _) = self.lower_val(&args[1])?;
                    Ok((E::max(a, b), false))
                }
                other => Err(format!("unknown contract function `{other}(...)`")),
            },
            CExpr::Method(recv, method, args) => match method.as_str() {
                "len" if args.is_empty() => {
                    if let CExpr::Ident(id) = recv.as_ref() {
                        if let Some(p) = self.param(id) {
                            if let PureParamKind::Slice { fixed_len } = p.kind {
                                let len_e = match fixed_len {
                                    Some(n) => E::konst(n),
                                    None => E::var(format!("{id}_len")),
                                };
                                return Ok((len_e, false));
                            }
                        }
                    }
                    Err("`.len()` in contract requires a slice/array parameter".into())
                }
                "min" if args.len() == 1 => {
                    let (a, _) = self.lower_val(recv)?;
                    let (b, _) = self.lower_val(&args[0])?;
                    Ok((E::min(a, b), false))
                }
                "max" if args.len() == 1 => {
                    let (a, _) = self.lower_val(recv)?;
                    let (b, _) = self.lower_val(&args[0])?;
                    Ok((E::max(a, b), false))
                }
                "saturating_sub" if args.len() == 1 => {
                    let (a, _) = self.lower_val(recv)?;
                    let (b, _) = self.lower_val(&args[0])?;
                    Ok((Self::fold_sub(a, b), false))
                }
                other => Err(format!("unsupported contract method `.{other}(...)`")),
            },
            CExpr::Ident(id) => {
                if id == "result" {
                    if self.is_requires {
                        return Err("`requires` contract cannot reference `result`".into());
                    }
                    return match self.ret {
                        PureReturn::Nat { .. } => Ok((E::var("result"), false)),
                        PureReturn::Bool => Ok((E::var("result"), true)),
                        PureReturn::Unit => Err("function returning `()` has no `result`".into()),
                        PureReturn::Unsupported => {
                            Err("unsupported return type for `result` in pure contract".into())
                        }
                    };
                }
                let p = self
                    .param(id)
                    .ok_or_else(|| format!("unknown identifier `{id}` in pure contract"))?;
                match p.kind {
                    PureParamKind::Nat { .. } => Ok((E::var(id), false)),
                    PureParamKind::Bool => Ok((E::var(id), true)),
                    PureParamKind::Slice { .. } => {
                        Err(format!("slice parameter `{id}` must use `{id}.len()` in contract"))
                    }
                    PureParamKind::Unsupported => Err(format!(
                        "unsupported parameter `{id}` in pure contract"
                    )),
                }
            }
            _ => Err("boolean expression used where arithmetic value was expected in contract".into()),
        }
    }

    fn lower_cond(&mut self, expr: &CExpr) -> Result<C, String> {
        match expr {
            CExpr::Bool(true) => Ok(C::true_c()),
            CExpr::Bool(false) => Ok(C::false_c()),
            CExpr::Implies(a, b) => {
                let la = self.lower_cond(a)?;
                let lb = self.lower_cond(b)?;
                Ok(C::implies(la, lb))
            }
            CExpr::Or(a, b) => {
                let la = self.lower_cond(a)?;
                let lb = self.lower_cond(b)?;
                Ok(C::or(vec![la, lb]))
            }
            CExpr::And(a, b) => {
                let la = self.lower_cond(a)?;
                let lb = self.lower_cond(b)?;
                Ok(C::and(vec![la, lb]))
            }
            CExpr::Not(x) => Ok(C::not(self.lower_cond(x)?)),
            CExpr::Method(recv, method, args) if method == "is_empty" && args.is_empty() => {
                if let CExpr::Ident(id) = recv.as_ref() {
                    if let Some(p) = self.param(id) {
                        if let PureParamKind::Slice { fixed_len } = p.kind {
                            let len_e = match fixed_len {
                                Some(n) => E::konst(n),
                                None => E::var(format!("{id}_len")),
                            };
                            return Ok(C::eq(len_e, E::konst(0)));
                        }
                    }
                }
                Err("`.is_empty()` in contract requires a slice/array parameter".into())
            }
            CExpr::Cmp(op, a, b) => {
                let (la, _) = self.lower_val(a)?;
                let (lb, _) = self.lower_val(b)?;
                Ok(match op {
                    CCmp::Lt => C::lt(la, lb),
                    CCmp::Le => C::le(la, lb),
                    CCmp::Gt => C::lt(lb, la),
                    CCmp::Ge => C::le(lb, la),
                    CCmp::Eq => C::eq(la, lb),
                    CCmp::Ne => C::not(C::eq(la, lb)),
                })
            }
            _ => {
                let (e, is_bool) = self.lower_val(expr)?;
                if is_bool {
                    Ok(C::eq(e, E::konst(1)))
                } else {
                    Err("arithmetic expression used where boolean condition was expected in contract".into())
                }
            }
        }
    }
}

fn parse_pure_contract_clause(
    text: &str,
    params: &[PureParam],
    ret: PureReturn,
    is_requires: bool,
) -> Result<LoweredClause, String> {
    let toks = tokenize_pure_contract(text)?;
    if toks.is_empty() {
        return Err("empty contract clause".into());
    }
    let mut parser = PureContractParser { toks, pos: 0 };
    let ast = parser.parse_implies()?;
    if parser.pos != parser.toks.len() {
        return Err(format!(
            "unexpected trailing token {:?} in contract `{text}`",
            parser.toks[parser.pos]
        ));
    }
    let mut lowerer = PureContractLowerer {
        params,
        ret,
        is_requires,
        fresh: 0,
        def_hyps: Vec::new(),
    };
    let cond = lowerer.lower_cond(&ast)?;
    Ok(LoweredClause {
        raw: text.to_string(),
        cond,
        def_hyps: lowerer.def_hyps,
    })
}

fn subst_e(e: &E, map: &BTreeMap<String, E>) -> E {
    match e {
        E::Const { .. } => e.clone(),
        E::Var { name } => map.get(name).cloned().unwrap_or_else(|| e.clone()),
        E::Add { a, b } => E::add(subst_e(a, map), subst_e(b, map)),
        E::Sub { a, b } => E::sub(subst_e(a, map), subst_e(b, map)),
        E::Min { a, b } => E::min(subst_e(a, map), subst_e(b, map)),
        E::Max { a, b } => E::max(subst_e(a, map), subst_e(b, map)),
        E::Prod { a, b } => E::prod(subst_e(a, map), subst_e(b, map)),
        E::Mul { k, a } => E::mul(*k, subst_e(a, map)),
        E::If { c, then, els } => E::ite(subst_c(c, map), subst_e(then, map), subst_e(els, map)),
        E::Get { map: mp, key } => E::get(mp.clone(), subst_e(key, map)),
        E::Tup { a, b } => E::tup(subst_e(a, map), subst_e(b, map)),
        E::Proj { k, a } => E::proj(*k, subst_e(a, map)),
    }
}

fn subst_c(c: &C, map: &BTreeMap<String, E>) -> C {
    match c {
        C::Flag { .. } => c.clone(),
        C::Not { x } => C::not(subst_c(x, map)),
        C::And { xs } => C::and(xs.iter().map(|y| subst_c(y, map)).collect()),
        C::Or { xs } => C::or(xs.iter().map(|y| subst_c(y, map)).collect()),
        C::Lt { a, b } => C::lt(subst_e(a, map), subst_e(b, map)),
        C::Le { a, b } => C::le(subst_e(a, map), subst_e(b, map)),
        C::Eq { a, b } => C::eq(subst_e(a, map), subst_e(b, map)),
        C::All {
            key,
            keys,
            c: body,
            witness,
            finite,
        } => {
            let bound = c.bound_keys();
            let mut inner = BTreeMap::new();
            for (k, v) in map {
                if !bound.iter().any(|b| b == k) {
                    inner.insert(k.clone(), v.clone());
                }
            }
            C::All {
                key: key.clone(),
                keys: keys.clone(),
                c: Box::new(subst_c(body, &inner)),
                witness: witness.as_ref().map(|w| Box::new(subst_e(w, &inner))),
                finite: finite.clone(),
            }
        }
    }
}

/// Rename internal `$c_*` variables in a lowered clause so instantiating a callee spec multiple
/// times never collides on fresh division quotient names.
fn freshen_clause(clause: &LoweredClause, prefix: &str, extra_subst: &BTreeMap<String, E>) -> (C, Vec<C>) {
    fn collect_internal_e(e: &E, out: &mut BTreeSet<String>) {
        match e {
            E::Var { name } if name.starts_with("$c_") => {
                out.insert(name.clone());
            }
            E::Add { a, b }
            | E::Sub { a, b }
            | E::Min { a, b }
            | E::Max { a, b }
            | E::Prod { a, b }
            | E::Tup { a, b } => {
                collect_internal_e(a, out);
                collect_internal_e(b, out);
            }
            E::Mul { a, .. } | E::Proj { a, .. } | E::Get { key: a, .. } => collect_internal_e(a, out),
            E::If { c, then, els } => {
                collect_internal_c(c, out);
                collect_internal_e(then, out);
                collect_internal_e(els, out);
            }
            _ => {}
        }
    }
    fn collect_internal_c(c: &C, out: &mut BTreeSet<String>) {
        match c {
            C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
                collect_internal_e(a, out);
                collect_internal_e(b, out);
            }
            C::And { xs } | C::Or { xs } => {
                for x in xs {
                    collect_internal_c(x, out);
                }
            }
            C::Not { x } => collect_internal_c(x, out),
            C::All { c, .. } => collect_internal_c(c, out),
            C::Flag { .. } => {}
        }
    }

    let mut internals = BTreeSet::new();
    collect_internal_c(&clause.cond, &mut internals);
    for h in &clause.def_hyps {
        collect_internal_c(h, &mut internals);
    }

    let mut map = extra_subst.clone();
    for v in internals {
        map.insert(v.clone(), E::var(format!("{prefix}_{v}")));
    }
    let cond = subst_c(&clause.cond, &map);
    let defs = clause.def_hyps.iter().map(|h| subst_c(h, &map)).collect();
    (cond, defs)
}

#[derive(Clone, Debug)]
struct PureFnSpec {
    name: String,
    params: Vec<PureParam>,
    ret: PureReturn,
    requires: Vec<LoweredClause>,
    ensures: Vec<LoweredClause>,
}

#[derive(Clone, Debug)]
enum PureVar {
    Nat(E),
    Bool(E),
    Slice { len: E },
    Unknown,
}

#[derive(Clone, Debug)]
struct PureExecState {
    domain_hyps: Vec<C>,
    path_hyps: Vec<C>,
    vars: BTreeMap<String, PureVar>,
    terminated: bool,
    return_val: Option<E>,
    fresh_counter: usize,
}

impl PureExecState {
    fn fresh(&mut self, prefix: &str) -> String {
        self.fresh_counter += 1;
        format!("${prefix}${}", self.fresh_counter)
    }

    fn all_hyps(&self, extra: &[C]) -> Vec<C> {
        let mut hyps =
            Vec::with_capacity(self.domain_hyps.len() + self.path_hyps.len() + extra.len());
        hyps.extend(self.domain_hyps.iter().cloned());
        hyps.extend(self.path_hyps.iter().cloned());
        hyps.extend(extra.iter().cloned());
        hyps
    }
}

fn clean_witness(raw: BTreeMap<String, i64>) -> BTreeMap<String, i64> {
    let user_only: BTreeMap<String, i64> = raw
        .iter()
        .filter(|(k, _)| !k.starts_with('⟦') && !k.starts_with('$'))
        .map(|(k, &v)| (k.clone(), v))
        .collect();
    if !user_only.is_empty() {
        user_only
    } else {
        raw.into_iter()
            .filter(|(k, _)| !k.starts_with('⟦'))
            .collect()
    }
}

/// Discharge a `Goal` through the fast deterministic interval/difference-bound pre-pass
/// (`fast_domain::try_fast_discharge_goal`), falling back to `gdp_wired_solver::grow`, and
/// STRICTLY verifying every proof tree in `gdp_wired_kernel::check`.
fn discharge_pure_goal(goal: &Goal) -> (ObligationStatus, bool, Option<BTreeMap<String, i64>>) {
    if goal.hyps.is_empty() {
        // Empty hypothesis set is trivially satisfiable (witness `{}`).
        return (ObligationStatus::Broken, false, Some(BTreeMap::new()));
    }
    let fast = crate::fast_domain::try_fast_discharge_goal(goal);
    if fast.solved && fast.checked {
        return (ObligationStatus::Proven, true, None);
    }
    let mut opts = ProveOptions {
        budget: WorkBudget::new(DEFAULT_PURE_WORK_BUDGET),
        ..ProveOptions::default()
    };
    match grow(goal, &mut opts) {
        ProveOutcome::Proved { tree } => {
            if check(goal, &tree) {
                (ObligationStatus::Proven, true, None)
            } else {
                (ObligationStatus::Unproven, false, None)
            }
        }
        ProveOutcome::Sat { witness } => (
            ObligationStatus::Broken,
            false,
            Some(clean_witness(witness)),
        ),
        ProveOutcome::Unknown { .. } => (ObligationStatus::Unproven, false, None),
    }
}

struct PureFnVerifier<'a> {
    fn_name: String,
    ret: PureReturn,
    strict_pure_contract: bool,
    check_implicit_asserts: bool,
    specs: &'a BTreeMap<String, PureFnSpec>,
    obligations: Vec<UnifiedObligation>,
    refusals: Vec<String>,
    ob_counter: usize,
}

impl<'a> PureFnVerifier<'a> {
    fn next_id(&mut self, tag: &str) -> String {
        self.ob_counter += 1;
        format!("pure_{}_{}_{}", self.fn_name.replace("::", "_"), tag, self.ob_counter)
    }

    fn check_condition_obligation(
        &mut self,
        tier: ObligationTier,
        tag: &str,
        description: String,
        st: &PureExecState,
        extra_defs: &[C],
        prop: C,
    ) {
        let id = self.next_id(tag);
        let mut extra = extra_defs.to_vec();
        extra.push(C::not(prop));
        let goal = Goal::new(id.clone(), st.all_hyps(&extra));
        let (status, checked, witness) = discharge_pure_goal(&goal);
        self.obligations.push(UnifiedObligation {
            id,
            function: self.fn_name.clone(),
            tier,
            status,
            description,
            checked,
            witness,
        });
    }

    fn check_unreachable_obligation(&mut self, st: &PureExecState, description: String) {
        let id = self.next_id("unreachable");
        let hyps = st.all_hyps(&[]);
        let (status, checked, witness) = if hyps.is_empty() {
            (ObligationStatus::Broken, false, Some(BTreeMap::new()))
        } else {
            let goal = Goal::new(id.clone(), hyps);
            discharge_pure_goal(&goal)
        };
        self.obligations.push(UnifiedObligation {
            id,
            function: self.fn_name.clone(),
            tier: ObligationTier::ImplicitAssert,
            status,
            description,
            checked,
            witness,
        });
    }

    fn check_underflow(&mut self, st: &PureExecState, lhs: &E, rhs: &E) {
        if !self.strict_pure_contract {
            return;
        }
        self.check_condition_obligation(
            ObligationTier::PureContract,
            "no_underflow",
            format!("unsigned subtraction in `{}` must not underflow (lhs >= rhs)", self.fn_name),
            st,
            &[],
            C::le(rhs.clone(), lhs.clone()),
        );
    }

    fn resolve_callee_spec(&self, p: &ExprPath) -> Option<&'a PureFnSpec> {
        let full = path_to_string(&p.path);
        if let Some(s) = self.specs.get(&full) {
            return Some(s);
        }
        let last = p.path.segments.last()?.ident.to_string();
        self.specs.get(&last)
    }

    fn is_bool_expr(&self, expr: &Expr, st: &PureExecState) -> bool {
        match strip_parens(expr) {
            Expr::Lit(ExprLit { lit: Lit::Bool(_), .. }) => true,
            Expr::Unary(ExprUnary { op: UnOp::Not(_), .. }) => true,
            Expr::Binary(b) => matches!(
                b.op,
                BinOp::And(_)
                    | BinOp::Or(_)
                    | BinOp::Lt(_)
                    | BinOp::Le(_)
                    | BinOp::Gt(_)
                    | BinOp::Ge(_)
                    | BinOp::Eq(_)
                    | BinOp::Ne(_)
            ),
            Expr::Path(p) => {
                p.path.segments.len() == 1
                    && matches!(
                        st.vars.get(&p.path.segments[0].ident.to_string()),
                        Some(PureVar::Bool(_))
                    )
            }
            Expr::MethodCall(mc) if mc.method == "is_empty" && mc.args.is_empty() => true,
            Expr::Call(c) => {
                if let Expr::Path(p) = strip_parens(&c.func) {
                    return self
                        .resolve_callee_spec(p)
                        .is_some_and(|s| s.ret == PureReturn::Bool);
                }
                false
            }
            Expr::If(eif) => eif
                .then_branch
                .stmts
                .last()
                .is_some_and(|s| matches!(s, Stmt::Expr(e, None) if self.is_bool_expr(e, st))),
            _ => false,
        }
    }

    fn eval_val_states(
        &mut self,
        expr: &Expr,
        st: PureExecState,
    ) -> Result<Vec<(PureExecState, Option<E>)>, String> {
        match strip_parens(expr) {
            Expr::Lit(ExprLit {
                lit: Lit::Int(li), ..
            }) => {
                let v = li.base10_parse::<u64>().map_err(|e| {
                    format!("unsupported integer literal in `{}`: {e}", self.fn_name)
                })?;
                Ok(vec![(st, Some(E::konst(v)))])
            }
            Expr::Lit(ExprLit {
                lit: Lit::Bool(lb), ..
            }) => Ok(vec![(st, Some(E::konst(u64::from(lb.value))))]),
            Expr::Lit(ExprLit {
                lit: Lit::Float(_), ..
            }) => {
                if self.strict_pure_contract {
                    Err(format!(
                        "floating-point literal in `{}` is refused fail-closed",
                        self.fn_name
                    ))
                } else {
                    Ok(vec![(st, None)])
                }
            }
            Expr::Path(p) => {
                if p.path.segments.len() == 1 {
                    let name = p.path.segments[0].ident.to_string();
                    match st.vars.get(&name).cloned() {
                        Some(PureVar::Nat(e)) | Some(PureVar::Bool(e)) => Ok(vec![(st, Some(e))]),
                        Some(PureVar::Unknown) if !self.strict_pure_contract => {
                            Ok(vec![(st, None)])
                        }
                        _ => {
                            if self.strict_pure_contract {
                                Err(format!(
                                    "unknown or unsupported variable `{name}` in `{}`",
                                    self.fn_name
                                ))
                            } else {
                                Ok(vec![(st, None)])
                            }
                        }
                    }
                } else if self.strict_pure_contract {
                    Err(format!(
                        "unsupported path `{}` in pure function `{}`",
                        path_to_string(&p.path),
                        self.fn_name
                    ))
                } else {
                    Ok(vec![(st, None)])
                }
            }
            Expr::Unary(u) => match u.op {
                UnOp::Not(_) => {
                    let cs = self.eval_cond_states(expr, st)?;
                    Ok(cs
                        .into_iter()
                        .map(|(s, c_opt)| {
                            (
                                s,
                                c_opt.map(|c| E::ite(c, E::konst(1), E::konst(0))),
                            )
                        })
                        .collect())
                }
                UnOp::Deref(_) => {
                    if self.strict_pure_contract {
                        // Allow deref of immutable `&u64` parameter if mapped as Nat/Bool.
                        self.eval_val_states(&u.expr, st)
                    } else {
                        let _ = self.eval_val_states(&u.expr, st.clone());
                        Ok(vec![(st, None)])
                    }
                }
                _ => {
                    if self.strict_pure_contract {
                        Err(format!("unsupported unary operator in `{}`", self.fn_name))
                    } else {
                        Ok(vec![(st, None)])
                    }
                }
            },
            Expr::Reference(r) => self.eval_val_states(&r.expr, st),
            Expr::Cast(c) => {
                let inner_states = self.eval_val_states(&c.expr, st)?;
                let target_ty = classify_pure_param_type(&c.ty);
                match target_ty {
                    PureParamKind::Nat { upper_bound } => {
                        let mut out = Vec::new();
                        for (s, v_opt) in inner_states {
                            if let (Some(ub), Some(ref e)) = (upper_bound, &v_opt) {
                                if self.strict_pure_contract {
                                    // Soundness: narrowing cast must be in range!
                                    self.check_condition_obligation(
                                        ObligationTier::PureContract,
                                        "cast_in_range",
                                        format!(
                                            "cast to narrow unsigned type in `{}` stays within 0..={ub}",
                                            self.fn_name
                                        ),
                                        &s,
                                        &[],
                                        C::le(e.clone(), E::konst(ub)),
                                    );
                                }
                            }
                            out.push((s, v_opt));
                        }
                        Ok(out)
                    }
                    _ => {
                        if self.strict_pure_contract {
                            Err(format!(
                                "unsupported cast target in pure function `{}`",
                                self.fn_name
                            ))
                        } else {
                            Ok(inner_states.into_iter().map(|(s, _)| (s, None)).collect())
                        }
                    }
                }
            }
            Expr::Binary(b) => self.eval_binary_val(b, st),
            Expr::MethodCall(mc) => self.eval_method_val(mc, st),
            Expr::Call(call) => self.eval_call_val(call, st),
            Expr::If(eif) => self.eval_if_val(eif, st),
            Expr::Block(eb) => self.eval_block_val(&eb.block, st),
            Expr::Unsafe(eu) => {
                if self.strict_pure_contract {
                    Err(format!(
                        "`unsafe` block in pure-contract function `{}` is refused fail-closed",
                        self.fn_name
                    ))
                } else {
                    // Still inspect for `assert!` / `unreachable!` inside the block.
                    let ended = self.exec_block_stmts(&eu.block, vec![st], false)?;
                    Ok(ended.into_iter().map(|s| (s, None)).collect())
                }
            }
            Expr::Index(ei) => {
                if self.strict_pure_contract {
                    Err(format!(
                        "slice indexing in pure-contract function `{}` is unsupported (refused fail-closed)",
                        self.fn_name
                    ))
                } else {
                    let states = self.eval_val_states(&ei.index, st)?;
                    Ok(states.into_iter().map(|(s, _)| (s, None)).collect())
                }
            }
            Expr::Macro(em) => {
                let ended = self.exec_macro(&em.mac, vec![st])?;
                Ok(ended.into_iter().map(|s| (s, None)).collect())
            }
            _ => {
                if self.strict_pure_contract {
                    Err(format!(
                        "unsupported expression in pure-contract function `{}` (refused fail-closed)",
                        self.fn_name
                    ))
                } else {
                    Ok(vec![(st, None)])
                }
            }
        }
    }

    fn eval_binary_val(
        &mut self,
        b: &ExprBinary,
        st: PureExecState,
    ) -> Result<Vec<(PureExecState, Option<E>)>, String> {
        if matches!(
            b.op,
            BinOp::And(_)
                | BinOp::Or(_)
                | BinOp::Lt(_)
                | BinOp::Le(_)
                | BinOp::Gt(_)
                | BinOp::Ge(_)
                | BinOp::Eq(_)
                | BinOp::Ne(_)
        ) {
            let cs = self.eval_cond_states(&Expr::Binary(b.clone()), st)?;
            return Ok(cs
                .into_iter()
                .map(|(s, c_opt)| (s, c_opt.map(|c| E::ite(c, E::konst(1), E::konst(0)))))
                .collect());
        }

        let left_states = self.eval_val_states(&b.left, st)?;
        let mut out = Vec::new();
        for (ls, lv_opt) in left_states {
            let right_states = self.eval_val_states(&b.right, ls)?;
            for (mut rs, rv_opt) in right_states {
                if rs.terminated {
                    out.push((rs, None));
                    continue;
                }
                let (Some(lv), Some(rv)) = (lv_opt.clone(), rv_opt) else {
                    if self.strict_pure_contract {
                        return Err(format!(
                            "unmodeled operand in binary arithmetic in `{}`",
                            self.fn_name
                        ));
                    }
                    out.push((rs, None));
                    continue;
                };
                match b.op {
                    BinOp::Add(_) => out.push((rs, Some(PureContractLowerer::fold_add(lv, rv)))),
                    BinOp::Sub(_) => {
                        self.check_underflow(&rs, &lv, &rv);
                        out.push((rs, Some(PureContractLowerer::fold_sub(lv, rv))));
                    }
                    BinOp::Mul(_) => out.push((rs, Some(PureContractLowerer::fold_mul(lv, rv)))),
                    BinOp::Div(_) => match rv {
                        E::Const { value: 0 } => {
                            let id = self.next_id("div_zero");
                            self.obligations.push(UnifiedObligation {
                                id,
                                function: self.fn_name.clone(),
                                tier: ObligationTier::PureContract,
                                status: ObligationStatus::Broken,
                                description: format!("division by zero constant in `{}`", self.fn_name),
                                checked: false,
                                witness: Some(BTreeMap::new()),
                            });
                            out.push((rs, None));
                        }
                        E::Const { value: 1 } => out.push((rs, Some(lv))),
                        E::Const { value: k } => {
                            if let E::Const { value: n } = lv {
                                out.push((rs, Some(E::konst(n / k))));
                            } else {
                                let q = rs.fresh("div");
                                let kq = E::mul(k, E::var(&q));
                                rs.path_hyps.push(C::le(kq.clone(), lv.clone()));
                                rs.path_hyps
                                    .push(C::le(lv, E::add(kq, E::konst(k - 1))));
                                out.push((rs, Some(E::var(q))));
                            }
                        }
                        _ => {
                            if self.strict_pure_contract {
                                return Err(format!(
                                    "non-constant division in pure-contract function `{}` is refused fail-closed",
                                    self.fn_name
                                ));
                            }
                            out.push((rs, None));
                        }
                    },
                    BinOp::Rem(_) => match rv {
                        E::Const { value: 0 } => {
                            let id = self.next_id("rem_zero");
                            self.obligations.push(UnifiedObligation {
                                id,
                                function: self.fn_name.clone(),
                                tier: ObligationTier::PureContract,
                                status: ObligationStatus::Broken,
                                description: format!("remainder by zero constant in `{}`", self.fn_name),
                                checked: false,
                                witness: Some(BTreeMap::new()),
                            });
                            out.push((rs, None));
                        }
                        E::Const { value: k } => {
                            if let E::Const { value: n } = lv {
                                out.push((rs, Some(E::konst(n % k))));
                            } else {
                                let q = rs.fresh("remq");
                                let r = rs.fresh("rem");
                                rs.path_hyps.push(C::eq(
                                    E::add(E::mul(k, E::var(&q)), E::var(&r)),
                                    lv,
                                ));
                                rs.path_hyps.push(C::le(E::var(&r), E::konst(k - 1)));
                                out.push((rs, Some(E::var(r))));
                            }
                        }
                        _ => {
                            if self.strict_pure_contract {
                                return Err(format!(
                                    "non-constant remainder in pure-contract function `{}` is refused fail-closed",
                                    self.fn_name
                                ));
                            }
                            out.push((rs, None));
                        }
                    },
                    _ => {
                        if self.strict_pure_contract {
                            return Err(format!(
                                "unsupported binary operator in pure-contract function `{}` (refused fail-closed)",
                                self.fn_name
                            ));
                        }
                        out.push((rs, None));
                    }
                }
            }
        }
        Ok(out)
    }

    fn eval_method_val(
        &mut self,
        mc: &ExprMethodCall,
        st: PureExecState,
    ) -> Result<Vec<(PureExecState, Option<E>)>, String> {
        let m = mc.method.to_string();
        match m.as_str() {
            "len" if mc.args.is_empty() => {
                if let Expr::Path(p) = strip_parens(&mc.receiver) {
                    if p.path.segments.len() == 1 {
                        let name = p.path.segments[0].ident.to_string();
                        if let Some(PureVar::Slice { len }) = st.vars.get(&name).cloned() {
                            return Ok(vec![(st, Some(len))]);
                        }
                    }
                }
                if self.strict_pure_contract {
                    Err(format!(
                        "unsupported `.len()` receiver in `{}`",
                        self.fn_name
                    ))
                } else {
                    Ok(vec![(st, None)])
                }
            }
            "min" | "max" | "saturating_sub" if mc.args.len() == 1 => {
                let recv_states = self.eval_val_states(&mc.receiver, st)?;
                let mut out = Vec::new();
                for (rs, rv_opt) in recv_states {
                    let arg_states = self.eval_val_states(&mc.args[0], rs)?;
                    for (as_, av_opt) in arg_states {
                        let val = match (rv_opt.clone(), av_opt) {
                            (Some(a), Some(b)) => match m.as_str() {
                                "min" => Some(E::min(a, b)),
                                "max" => Some(E::max(a, b)),
                                "saturating_sub" => Some(PureContractLowerer::fold_sub(a, b)),
                                _ => unreachable!(),
                            },
                            _ => None,
                        };
                        out.push((as_, val));
                    }
                }
                Ok(out)
            }
            "is_empty" if mc.args.is_empty() => {
                let cs = self.eval_cond_states(&Expr::MethodCall(mc.clone()), st)?;
                Ok(cs
                    .into_iter()
                    .map(|(s, c_opt)| (s, c_opt.map(|c| E::ite(c, E::konst(1), E::konst(0)))))
                    .collect())
            }
            _ => {
                if self.strict_pure_contract {
                    Err(format!(
                        "unsupported method call `.{m}()` in pure-contract function `{}` (refused fail-closed)",
                        self.fn_name
                    ))
                } else {
                    Ok(vec![(st, None)])
                }
            }
        }
    }

    fn eval_call_val(
        &mut self,
        call: &ExprCall,
        st: PureExecState,
    ) -> Result<Vec<(PureExecState, Option<E>)>, String> {
        let Expr::Path(ep) = strip_parens(&call.func) else {
            if self.strict_pure_contract {
                return Err(format!(
                    "indirect function call in `{}` is refused fail-closed",
                    self.fn_name
                ));
            }
            return Ok(vec![(st, None)]);
        };
        let full = path_to_string(&ep.path);
        let last = ep
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();

        // Built-in std::cmp::min / max
        if matches!(last.as_str(), "min" | "max")
            && call.args.len() == 2
            && (full == last || full.ends_with("::min") || full.ends_with("::max"))
            && !self.specs.contains_key(&last)
        {
            let a_states = self.eval_val_states(&call.args[0], st)?;
            let mut out = Vec::new();
            for (s1, va) in a_states {
                let b_states = self.eval_val_states(&call.args[1], s1)?;
                for (s2, vb) in b_states {
                    let val = match (va.clone(), vb) {
                        (Some(a), Some(b)) => Some(if last == "min" {
                            E::min(a, b)
                        } else {
                            E::max(a, b)
                        }),
                        _ => None,
                    };
                    out.push((s2, val));
                }
            }
            return Ok(out);
        }

        // Modular call to a contract-annotated pure function in the same module!
        let Some(callee_spec) = self.resolve_callee_spec(ep) else {
            if self.strict_pure_contract {
                return Err(format!(
                    "call to unknown function `{full}` in pure-contract function `{}` (refused fail-closed)",
                    self.fn_name
                ));
            }
            return Ok(vec![(st, None)]);
        };

        if call.args.len() != callee_spec.params.len() {
            return Err(format!(
                "arity mismatch calling `{}` from `{}`",
                callee_spec.name, self.fn_name
            ));
        }

        // Evaluate arguments sequentially across path states.
        let mut arg_tuples: Vec<(PureExecState, Vec<Option<E>>)> = vec![(st, Vec::new())];
        for (arg_expr, formal) in call.args.iter().zip(&callee_spec.params) {
            let mut next_tuples = Vec::new();
            for (s, mut vals) in arg_tuples {
                if s.terminated {
                    next_tuples.push((s, vals));
                    continue;
                }
                match formal.kind {
                    PureParamKind::Slice { .. } => {
                        let len_opt = match strip_parens(arg_expr) {
                            Expr::Path(p) if p.path.segments.len() == 1 => {
                                match s.vars.get(&p.path.segments[0].ident.to_string()) {
                                    Some(PureVar::Slice { len }) => Some(len.clone()),
                                    _ => None,
                                }
                            }
                            _ => None,
                        };
                        vals.push(len_opt);
                        next_tuples.push((s, vals));
                    }
                    _ => {
                        let evaled = self.eval_val_states(arg_expr, s)?;
                        for (s2, v) in evaled {
                            let mut v2 = vals.clone();
                            v2.push(v);
                            next_tuples.push((s2, v2));
                        }
                    }
                }
            }
            arg_tuples = next_tuples;
            if arg_tuples.len() > MAX_PURE_PATHS {
                return Err(format!(
                    "function `{}` exceeded pure symbolic path limit ({MAX_PURE_PATHS})",
                    self.fn_name
                ));
            }
        }

        let mut out = Vec::new();
        for (mut s, arg_vals) in arg_tuples {
            if s.terminated {
                out.push((s, None));
                continue;
            }
            let mut subst_map: BTreeMap<String, E> = BTreeMap::new();
            for (formal, val_opt) in callee_spec.params.iter().zip(&arg_vals) {
                if let Some(v) = val_opt {
                    match formal.kind {
                        PureParamKind::Slice { .. } => {
                            subst_map.insert(format!("{}_len", formal.name), v.clone());
                        }
                        _ => {
                            subst_map.insert(formal.name.clone(), v.clone());
                        }
                    }
                } else if self.strict_pure_contract {
                    return Err(format!(
                        "unmodeled argument for `{}` in call to `{}`",
                        formal.name, callee_spec.name
                    ));
                }
            }

            // 1. Check callee preconditions (`requires`) at call site!
            for (idx, req) in callee_spec.requires.iter().enumerate() {
                let pfx = s.fresh("callreq");
                let (inst_req, inst_defs) = freshen_clause(req, &pfx, &subst_map);
                self.check_condition_obligation(
                    ObligationTier::PureContract,
                    "call_pre",
                    format!(
                        "precondition #{idx} (`{}`) of callee `{}` holds at call site in `{}`",
                        req.raw, callee_spec.name, self.fn_name
                    ),
                    &s,
                    &inst_defs,
                    inst_req,
                );
            }

            // 2. Allocate fresh return variable for modular callee result.
            let ret_expr = match callee_spec.ret {
                PureReturn::Unit => None,
                PureReturn::Nat { upper_bound } => {
                    let rv = s.fresh(&format!("{}_res", callee_spec.name.replace("::", "_")));
                    if let Some(ub) = upper_bound {
                        s.domain_hyps.push(C::le(E::var(&rv), E::konst(ub)));
                    }
                    subst_map.insert("result".to_string(), E::var(&rv));
                    Some(E::var(rv))
                }
                PureReturn::Bool => {
                    let rv = s.fresh(&format!("{}_res", callee_spec.name.replace("::", "_")));
                    s.domain_hyps.push(C::le(E::var(&rv), E::konst(1)));
                    subst_map.insert("result".to_string(), E::var(&rv));
                    Some(E::var(rv))
                }
                PureReturn::Unsupported => None,
            };

            // 3. Assume callee postconditions (`ensures`) modularly!
            for ens in &callee_spec.ensures {
                let pfx = s.fresh("callens");
                let (inst_ens, inst_defs) = freshen_clause(ens, &pfx, &subst_map);
                s.path_hyps.extend(inst_defs);
                s.path_hyps.push(inst_ens);
            }

            out.push((s, ret_expr));
        }
        Ok(out)
    }

    fn eval_cond_states(
        &mut self,
        expr: &Expr,
        st: PureExecState,
    ) -> Result<Vec<(PureExecState, Option<C>)>, String> {
        match strip_parens(expr) {
            Expr::Lit(ExprLit {
                lit: Lit::Bool(lb), ..
            }) => Ok(vec![(
                st,
                Some(if lb.value { C::true_c() } else { C::false_c() }),
            )]),
            Expr::Unary(ExprUnary {
                op: UnOp::Not(_),
                expr: inner,
                ..
            }) => {
                let inner_s = self.eval_cond_states(inner, st)?;
                Ok(inner_s
                    .into_iter()
                    .map(|(s, c)| (s, c.map(C::not)))
                    .collect())
            }
            Expr::Path(p) => {
                if p.path.segments.len() == 1 {
                    let name = p.path.segments[0].ident.to_string();
                    if let Some(PureVar::Bool(e)) = st.vars.get(&name).cloned() {
                        return Ok(vec![(st, Some(C::eq(e, E::konst(1))))]);
                    }
                }
                if self.strict_pure_contract {
                    Err(format!(
                        "unsupported boolean identifier in `{}`",
                        self.fn_name
                    ))
                } else {
                    Ok(vec![(st, None)])
                }
            }
            Expr::MethodCall(mc) if mc.method == "is_empty" && mc.args.is_empty() => {
                if let Expr::Path(p) = strip_parens(&mc.receiver) {
                    if p.path.segments.len() == 1 {
                        let name = p.path.segments[0].ident.to_string();
                        if let Some(PureVar::Slice { len }) = st.vars.get(&name).cloned() {
                            return Ok(vec![(st, Some(C::eq(len, E::konst(0))))]);
                        }
                    }
                }
                Ok(vec![(st, None)])
            }
            Expr::Binary(b) => match b.op {
                BinOp::And(_) => {
                    let left_s = self.eval_cond_states(&b.left, st)?;
                    let mut out = Vec::new();
                    for (mut ls, lc_opt) in left_s {
                        let saved_len = ls.path_hyps.len();
                        if let Some(ref lc) = lc_opt {
                            ls.path_hyps.push(lc.clone());
                        }
                        let right_s = self.eval_cond_states(&b.right, ls)?;
                        for (mut rs, rc_opt) in right_s {
                            // Remove the temporary short-circuit assumption (keep any Euclidean defs
                            // added after `saved_len + 1`).
                            if lc_opt.is_some() && rs.path_hyps.len() > saved_len {
                                rs.path_hyps.remove(saved_len);
                            }
                            let combined = match (lc_opt.clone(), rc_opt) {
                                (Some(l), Some(r)) => Some(C::and(vec![l, r])),
                                _ => None,
                            };
                            out.push((rs, combined));
                        }
                    }
                    Ok(out)
                }
                BinOp::Or(_) => {
                    let left_s = self.eval_cond_states(&b.left, st)?;
                    let mut out = Vec::new();
                    for (mut ls, lc_opt) in left_s {
                        let saved_len = ls.path_hyps.len();
                        if let Some(ref lc) = lc_opt {
                            ls.path_hyps.push(C::not(lc.clone()));
                        }
                        let right_s = self.eval_cond_states(&b.right, ls)?;
                        for (mut rs, rc_opt) in right_s {
                            if lc_opt.is_some() && rs.path_hyps.len() > saved_len {
                                rs.path_hyps.remove(saved_len);
                            }
                            let combined = match (lc_opt.clone(), rc_opt) {
                                (Some(l), Some(r)) => Some(C::or(vec![l, r])),
                                _ => None,
                            };
                            out.push((rs, combined));
                        }
                    }
                    Ok(out)
                }
                BinOp::Lt(_)
                | BinOp::Le(_)
                | BinOp::Gt(_)
                | BinOp::Ge(_)
                | BinOp::Eq(_)
                | BinOp::Ne(_) => {
                    let left_s = self.eval_val_states(&b.left, st)?;
                    let mut out = Vec::new();
                    for (ls, lv_opt) in left_s {
                        let right_s = self.eval_val_states(&b.right, ls)?;
                        for (rs, rv_opt) in right_s {
                            let cond = match (lv_opt.clone(), rv_opt) {
                                (Some(l), Some(r)) => Some(match b.op {
                                    BinOp::Lt(_) => C::lt(l, r),
                                    BinOp::Le(_) => C::le(l, r),
                                    BinOp::Gt(_) => C::lt(r, l),
                                    BinOp::Ge(_) => C::le(r, l),
                                    BinOp::Eq(_) => C::eq(l, r),
                                    BinOp::Ne(_) => C::not(C::eq(l, r)),
                                    _ => unreachable!(),
                                }),
                                _ => None,
                            };
                            out.push((rs, cond));
                        }
                    }
                    Ok(out)
                }
                _ => Ok(vec![(st, None)]),
            },
            Expr::Call(_) => {
                let vs = self.eval_val_states(expr, st)?;
                Ok(vs
                    .into_iter()
                    .map(|(s, v)| (s, v.map(|e| C::eq(e, E::konst(1)))))
                    .collect())
            }
            _ => {
                if self.strict_pure_contract {
                    Err(format!(
                        "unsupported boolean condition in pure-contract function `{}`",
                        self.fn_name
                    ))
                } else {
                    Ok(vec![(st, None)])
                }
            }
        }
    }

    fn eval_if_val(
        &mut self,
        eif: &ExprIf,
        st: PureExecState,
    ) -> Result<Vec<(PureExecState, Option<E>)>, String> {
        let cond_states = self.eval_cond_states(&eif.cond, st)?;
        let mut out = Vec::new();
        for (cs, c_opt) in cond_states {
            if cs.terminated {
                out.push((cs, None));
                continue;
            }
            // Then branch
            let mut then_st = cs.clone();
            if let Some(c) = &c_opt {
                then_st.path_hyps.push(c.clone());
            }
            let then_res = self.eval_block_val(&eif.then_branch, then_st)?;
            out.extend(then_res);

            // Else branch
            let mut else_st = cs;
            if let Some(c) = c_opt {
                else_st.path_hyps.push(C::not(c));
            }
            if let Some((_, eb)) = &eif.else_branch {
                let else_res = self.eval_val_states(eb, else_st)?;
                out.extend(else_res);
            } else {
                out.push((else_st, None));
            }
            if out.len() > MAX_PURE_PATHS {
                return Err(format!(
                    "function `{}` exceeded pure symbolic path limit ({MAX_PURE_PATHS})",
                    self.fn_name
                ));
            }
        }
        Ok(out)
    }

    fn eval_block_val(
        &mut self,
        block: &Block,
        st: PureExecState,
    ) -> Result<Vec<(PureExecState, Option<E>)>, String> {
        let saved_vars = st.vars.clone();
        let mut declared = BTreeSet::new();
        let mut states = vec![st];
        let len = block.stmts.len();
        for (idx, stmt) in block.stmts.iter().enumerate() {
            let is_last = idx + 1 == len;
            if is_last {
                if let Stmt::Expr(tail, None) = stmt {
                    let mut out = Vec::new();
                    for s in states {
                        if s.terminated {
                            out.push((s, None));
                        } else {
                            let evaled = self.eval_val_states(tail, s)?;
                            for (mut s2, v) in evaled {
                                restore_shadowed(&mut s2.vars, &saved_vars, &declared);
                                out.push((s2, v));
                            }
                        }
                    }
                    return Ok(out);
                }
            }
            if let Stmt::Local(loc) = stmt {
                if let Some(n) = pat_ident(&loc.pat) {
                    declared.insert(n);
                }
            }
            states = self.exec_stmt(stmt, states)?;
        }
        for s in &mut states {
            restore_shadowed(&mut s.vars, &saved_vars, &declared);
        }
        Ok(states.into_iter().map(|s| (s, None)).collect())
    }

    fn exec_block_stmts(
        &mut self,
        block: &Block,
        mut states: Vec<PureExecState>,
        is_fn_root: bool,
    ) -> Result<Vec<PureExecState>, String> {
        let len = block.stmts.len();
        let saved_per_state: Vec<BTreeMap<String, PureVar>> =
            states.iter().map(|s| s.vars.clone()).collect();
        let mut declared = BTreeSet::new();

        for (idx, stmt) in block.stmts.iter().enumerate() {
            let is_last = idx + 1 == len;
            if is_last && is_fn_root && self.ret != PureReturn::Unit {
                if let Stmt::Expr(tail, None) = stmt {
                    let mut next = Vec::new();
                    for s in states {
                        if s.terminated {
                            next.push(s);
                            continue;
                        }
                        let evaled = self.eval_val_states(tail, s)?;
                        for (mut s2, v) in evaled {
                            if !s2.terminated {
                                s2.return_val = v;
                                s2.terminated = true;
                            }
                            next.push(s2);
                        }
                    }
                    return Ok(next);
                }
            }
            if let Stmt::Local(loc) = stmt {
                if let Some(n) = pat_ident(&loc.pat) {
                    declared.insert(n);
                }
            }
            states = self.exec_stmt(stmt, states)?;
            if states.len() > MAX_PURE_PATHS {
                return Err(format!(
                    "function `{}` exceeded pure symbolic path limit ({MAX_PURE_PATHS})",
                    self.fn_name
                ));
            }
        }
        if !is_fn_root && saved_per_state.len() == 1 {
            for s in &mut states {
                restore_shadowed(&mut s.vars, &saved_per_state[0], &declared);
            }
        }
        Ok(states)
    }

    fn exec_stmt(
        &mut self,
        stmt: &Stmt,
        states: Vec<PureExecState>,
    ) -> Result<Vec<PureExecState>, String> {
        match stmt {
            Stmt::Local(loc) => {
                let Some(name) = pat_ident(&loc.pat) else {
                    if self.strict_pure_contract {
                        return Err(format!(
                            "unsupported `let` pattern in pure-contract function `{}`",
                            self.fn_name
                        ));
                    }
                    return Ok(states);
                };
                let Some(init) = &loc.init else {
                    if self.strict_pure_contract {
                        return Err(format!(
                            "uninitialized local `{name}` in pure-contract function `{}`",
                            self.fn_name
                        ));
                    }
                    return Ok(states);
                };
                let mut next = Vec::new();
                for s in states {
                    if s.terminated {
                        next.push(s);
                        continue;
                    }
                    let is_bool = self.is_bool_expr(&init.expr, &s);
                    let evaled = self.eval_val_states(&init.expr, s)?;
                    for (mut s2, v_opt) in evaled {
                        if !s2.terminated {
                            let pv = match v_opt {
                                Some(e) if is_bool => PureVar::Bool(e),
                                Some(e) => PureVar::Nat(e),
                                None => PureVar::Unknown,
                            };
                            s2.vars.insert(name.clone(), pv);
                        }
                        next.push(s2);
                    }
                }
                Ok(next)
            }
            Stmt::Expr(expr, _) => self.exec_expr_stmt(expr, states),
            Stmt::Macro(sm) => self.exec_macro(&sm.mac, states),
            Stmt::Item(_) => Ok(states),
        }
    }

    fn exec_expr_stmt(
        &mut self,
        expr: &Expr,
        states: Vec<PureExecState>,
    ) -> Result<Vec<PureExecState>, String> {
        match strip_parens(expr) {
            Expr::Return(ExprReturn { expr: ret_e, .. }) => {
                let mut next = Vec::new();
                for mut s in states {
                    if s.terminated {
                        next.push(s);
                        continue;
                    }
                    if let Some(re) = ret_e {
                        let evaled = self.eval_val_states(re, s)?;
                        for (mut s2, v) in evaled {
                            if !s2.terminated {
                                s2.return_val = v;
                                s2.terminated = true;
                            }
                            next.push(s2);
                        }
                    } else {
                        s.terminated = true;
                        next.push(s);
                    }
                }
                Ok(next)
            }
            Expr::If(eif) => {
                let mut next = Vec::new();
                for s in states {
                    if s.terminated {
                        next.push(s);
                        continue;
                    }
                    let cond_states = self.eval_cond_states(&eif.cond, s)?;
                    for (cs, c_opt) in cond_states {
                        if cs.terminated {
                            next.push(cs);
                            continue;
                        }
                        let mut then_st = cs.clone();
                        if let Some(c) = &c_opt {
                            then_st.path_hyps.push(c.clone());
                        }
                        let then_end = self.exec_block_stmts(&eif.then_branch, vec![then_st], false)?;
                        next.extend(then_end);

                        let mut else_st = cs;
                        if let Some(c) = c_opt {
                            else_st.path_hyps.push(C::not(c));
                        }
                        if let Some((_, eb)) = &eif.else_branch {
                            let else_end = self.exec_expr_stmt(eb, vec![else_st])?;
                            next.extend(else_end);
                        } else {
                            next.push(else_st);
                        }
                    }
                }
                Ok(next)
            }
            Expr::Assign(ExprAssign { left, right, .. }) => {
                let target = match strip_parens(left) {
                    Expr::Path(p) if p.path.segments.len() == 1 => {
                        Some(p.path.segments[0].ident.to_string())
                    }
                    _ => None,
                };
                let mut next = Vec::new();
                for s in states {
                    if s.terminated {
                        next.push(s);
                        continue;
                    }
                    let is_bool = self.is_bool_expr(right, &s);
                    let evaled = self.eval_val_states(right, s)?;
                    for (mut s2, v_opt) in evaled {
                        if let Some(ref tname) = target {
                            let pv = match v_opt {
                                Some(e) if is_bool => PureVar::Bool(e),
                                Some(e) => PureVar::Nat(e),
                                None => PureVar::Unknown,
                            };
                            s2.vars.insert(tname.clone(), pv);
                        }
                        next.push(s2);
                    }
                }
                Ok(next)
            }
            Expr::Binary(b)
                if matches!(
                    b.op,
                    BinOp::AddAssign(_) | BinOp::SubAssign(_) | BinOp::MulAssign(_)
                ) =>
            {
                let target = match strip_parens(&b.left) {
                    Expr::Path(p) if p.path.segments.len() == 1 => {
                        Some(p.path.segments[0].ident.to_string())
                    }
                    _ => None,
                };
                let mut next = Vec::new();
                for s in states {
                    if s.terminated {
                        next.push(s);
                        continue;
                    }
                    let cur = target.as_ref().and_then(|t| match s.vars.get(t) {
                        Some(PureVar::Nat(e)) => Some(e.clone()),
                        _ => None,
                    });
                    let evaled = self.eval_val_states(&b.right, s)?;
                    for (mut s2, rv_opt) in evaled {
                        if let (Some(tname), Some(c), Some(r)) = (&target, cur.clone(), rv_opt) {
                            let updated = match b.op {
                                BinOp::AddAssign(_) => PureContractLowerer::fold_add(c, r),
                                BinOp::SubAssign(_) => {
                                    self.check_underflow(&s2, &c, &r);
                                    PureContractLowerer::fold_sub(c, r)
                                }
                                BinOp::MulAssign(_) => PureContractLowerer::fold_mul(c, r),
                                _ => unreachable!(),
                            };
                            s2.vars.insert(tname.clone(), PureVar::Nat(updated));
                        }
                        next.push(s2);
                    }
                }
                Ok(next)
            }
            Expr::Block(eb) => self.exec_block_stmts(&eb.block, states, false),
            Expr::Unsafe(eu) => {
                if self.strict_pure_contract {
                    Err(format!(
                        "`unsafe` block in pure-contract function `{}` is refused fail-closed",
                        self.fn_name
                    ))
                } else {
                    self.exec_block_stmts(&eu.block, states, false)
                }
            }
            Expr::Macro(em) => self.exec_macro(&em.mac, states),
            Expr::While(_) | Expr::Loop(_) | Expr::ForLoop(_) => {
                if self.strict_pure_contract {
                    Err(format!(
                        "loop in pure-contract function `{}` is refused fail-closed (use LoopInduction)",
                        self.fn_name
                    ))
                } else {
                    // Loops are verified by `LoopInduction`; stop straight-line assert tracking here.
                    Ok(states)
                }
            }
            other => {
                let mut next = Vec::new();
                for s in states {
                    if s.terminated {
                        next.push(s);
                        continue;
                    }
                    let evaled = self.eval_val_states(other, s)?;
                    next.extend(evaled.into_iter().map(|(s2, _)| s2));
                }
                Ok(next)
            }
        }
    }

    fn exec_macro(
        &mut self,
        mac: &syn::Macro,
        states: Vec<PureExecState>,
    ) -> Result<Vec<PureExecState>, String> {
        let name = mac
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();

        match name.as_str() {
            "assert" | "debug_assert" => {
                let parser = Punctuated::<Expr, Token![,]>::parse_terminated;
                let args = syn::parse::Parser::parse2(parser, mac.tokens.clone())
                    .map_err(|e| format!("failed to parse `{name}!(...)`: {e}"))?;
                let Some(cond_expr) = args.first() else {
                    return Err(format!("`{name}!` requires a condition expression"));
                };
                let mut next = Vec::new();
                for s in states {
                    if s.terminated {
                        next.push(s);
                        continue;
                    }
                    let evaled = self.eval_cond_states(cond_expr, s)?;
                    for (mut s2, c_opt) in evaled {
                        if let Some(c) = c_opt {
                            if self.check_implicit_asserts {
                                self.check_condition_obligation(
                                    ObligationTier::ImplicitAssert,
                                    &name,
                                    format!(
                                        "`{name}!(...)` in `{}` never fails on this path",
                                        self.fn_name
                                    ),
                                    &s2,
                                    &[],
                                    c.clone(),
                                );
                            }
                            s2.path_hyps.push(c);
                        } else if self.check_implicit_asserts {
                            let id = self.next_id(&name);
                            self.obligations.push(UnifiedObligation {
                                id,
                                function: self.fn_name.clone(),
                                tier: ObligationTier::ImplicitAssert,
                                status: ObligationStatus::Unproven,
                                description: format!(
                                    "`{name}!(...)` in `{}` uses an unmodeled condition",
                                    self.fn_name
                                ),
                                checked: false,
                                witness: None,
                            });
                        }
                        next.push(s2);
                    }
                }
                Ok(next)
            }
            "assert_eq" | "debug_assert_eq" | "assert_ne" | "debug_assert_ne" => {
                let parser = Punctuated::<Expr, Token![,]>::parse_terminated;
                let args = syn::parse::Parser::parse2(parser, mac.tokens.clone())
                    .map_err(|e| format!("failed to parse `{name}!(...)`: {e}"))?;
                if args.len() < 2 {
                    return Err(format!("`{name}!` requires at least 2 arguments"));
                }
                let is_eq = name.ends_with("_eq");
                let mut next = Vec::new();
                for s in states {
                    if s.terminated {
                        next.push(s);
                        continue;
                    }
                    let left_s = self.eval_val_states(&args[0], s)?;
                    for (ls, lv) in left_s {
                        let right_s = self.eval_val_states(&args[1], ls)?;
                        for (mut rs, rv) in right_s {
                            if let (Some(l), Some(r)) = (lv.clone(), rv) {
                                let c = if is_eq {
                                    C::eq(l, r)
                                } else {
                                    C::not(C::eq(l, r))
                                };
                                if self.check_implicit_asserts {
                                    self.check_condition_obligation(
                                        ObligationTier::ImplicitAssert,
                                        &name,
                                        format!(
                                            "`{name}!(...)` in `{}` never fails on this path",
                                            self.fn_name
                                        ),
                                        &rs,
                                        &[],
                                        c.clone(),
                                    );
                                }
                                rs.path_hyps.push(c);
                            } else if self.check_implicit_asserts {
                                let id = self.next_id(&name);
                                self.obligations.push(UnifiedObligation {
                                    id,
                                    function: self.fn_name.clone(),
                                    tier: ObligationTier::ImplicitAssert,
                                    status: ObligationStatus::Unproven,
                                    description: format!(
                                        "`{name}!(...)` in `{}` uses an unmodeled expression",
                                        self.fn_name
                                    ),
                                    checked: false,
                                    witness: None,
                                });
                            }
                            next.push(rs);
                        }
                    }
                }
                Ok(next)
            }
            "unreachable" => {
                let mut next = Vec::new();
                for mut s in states {
                    if !s.terminated {
                        if self.check_implicit_asserts {
                            self.check_unreachable_obligation(
                                &s,
                                format!("`unreachable!()` in `{}` is provably unreachable", self.fn_name),
                            );
                        }
                        s.terminated = true;
                    }
                    next.push(s);
                }
                Ok(next)
            }
            _ => Ok(states),
        }
    }
}

fn restore_shadowed(
    cur: &mut BTreeMap<String, PureVar>,
    saved: &BTreeMap<String, PureVar>,
    declared: &BTreeSet<String>,
) {
    for name in declared {
        if let Some(old) = saved.get(name) {
            cur.insert(name.clone(), old.clone());
        } else {
            cur.remove(name);
        }
    }
}

fn detect_pure_recursion(fn_callees: &BTreeMap<String, Vec<String>>) -> Vec<String> {
    let names: BTreeSet<&str> = fn_callees.keys().map(String::as_str).collect();
    let mut adj: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for (f, cs) in fn_callees {
        let mut edges = BTreeSet::new();
        for c in cs {
            if let Some(&known) = names.get(c.as_str()) {
                edges.insert(known);
            }
        }
        adj.insert(f.as_str(), edges);
    }

    fn dfs<'a>(
        u: &'a str,
        adj: &BTreeMap<&'a str, BTreeSet<&'a str>>,
        color: &mut BTreeMap<&'a str, u8>,
        cycles: &mut BTreeSet<String>,
    ) {
        color.insert(u, 1);
        if let Some(ns) = adj.get(u) {
            for &v in ns {
                match color.get(v).copied().unwrap_or(0) {
                    1 => {
                        cycles.insert(format!(
                            "recursive pure-contract cycle `{u}` -> `{v}` is refused fail-closed"
                        ));
                    }
                    0 => dfs(v, adj, color, cycles),
                    _ => {}
                }
            }
        }
        color.insert(u, 2);
    }

    let mut color = BTreeMap::new();
    let mut cycles = BTreeSet::new();
    for &n in &names {
        if color.get(n).copied().unwrap_or(0) == 0 {
            dfs(n, &adj, &mut color, &mut cycles);
        }
    }
    cycles.into_iter().collect()
}

// =================================================================================================
// Per-Function Syntactic Profiling & Multi-Tier Classification
// =================================================================================================

#[derive(Clone, Debug, Default)]
struct FnProfile {
    has_mut_borrow_param: bool,
    returns_mut_borrow: bool,
    has_self_receiver: bool,
    has_contract_docs: bool,
    has_loop: bool,
    has_unsafe: bool,
    has_bv_ops: bool,
    has_raw_ptr: bool,
    has_assert_or_unreachable: bool,
}

fn is_mut_non_slice_ref(ty: &Type) -> bool {
    match ty {
        Type::Reference(tr) if tr.mutability.is_some() => !matches!(
            tr.elem.as_ref(),
            Type::Slice(_) | Type::Array(_)
        ),
        Type::Group(g) => is_mut_non_slice_ref(&g.elem),
        Type::Paren(p) => is_mut_non_slice_ref(&p.elem),
        _ => false,
    }
}

fn type_has_raw_ptr(ty: &Type) -> bool {
    match ty {
        Type::Ptr(_) => true,
        Type::Reference(r) => type_has_raw_ptr(&r.elem),
        Type::Slice(s) => type_has_raw_ptr(&s.elem),
        Type::Array(a) => type_has_raw_ptr(&a.elem),
        Type::Tuple(t) => t.elems.iter().any(type_has_raw_ptr),
        Type::Group(g) => type_has_raw_ptr(&g.elem),
        Type::Paren(p) => type_has_raw_ptr(&p.elem),
        Type::Path(tp) => tp.path.segments.iter().any(|seg| {
            if seg.ident == "NonNull" {
                return true;
            }
            if let PathArguments::AngleBracketed(ab) = &seg.arguments {
                ab.args.iter().any(|a| match a {
                    GenericArgument::Type(inner) => type_has_raw_ptr(inner),
                    _ => false,
                })
            } else {
                false
            }
        }),
        _ => false,
    }
}

fn profile_fn(attrs: &[Attribute], sig: &Signature, block: &Block) -> FnProfile {
    let mut prof = FnProfile::default();
    let docs = extract_doc_contracts(attrs);
    prof.has_contract_docs = !docs.requires.is_empty() || !docs.ensures.is_empty();
    if sig.unsafety.is_some() {
        prof.has_unsafe = true;
    }

    for inp in &sig.inputs {
        match inp {
            FnArg::Receiver(r) => {
                prof.has_self_receiver = true;
                if r.mutability.is_some() {
                    prof.has_mut_borrow_param = true;
                }
            }
            FnArg::Typed(pt) => {
                if is_mut_non_slice_ref(&pt.ty) {
                    prof.has_mut_borrow_param = true;
                }
                if type_has_raw_ptr(&pt.ty) {
                    prof.has_raw_ptr = true;
                }
            }
        }
    }
    if let ReturnType::Type(_, ty) = &sig.output {
        if is_mut_non_slice_ref(ty) {
            prof.returns_mut_borrow = true;
        }
        if type_has_raw_ptr(ty) {
            prof.has_raw_ptr = true;
        }
    }

    struct BodyProfiler<'a> {
        p: &'a mut FnProfile,
    }
    impl<'ast> Visit<'ast> for BodyProfiler<'_> {
        fn visit_expr_unsafe(&mut self, u: &'ast syn::ExprUnsafe) {
            self.p.has_unsafe = true;
            visit::visit_expr_unsafe(self, u);
        }
        fn visit_expr_while(&mut self, w: &'ast syn::ExprWhile) {
            self.p.has_loop = true;
            visit::visit_expr_while(self, w);
        }
        fn visit_expr_loop(&mut self, l: &'ast syn::ExprLoop) {
            self.p.has_loop = true;
            visit::visit_expr_loop(self, l);
        }
        fn visit_expr_binary(&mut self, b: &'ast ExprBinary) {
            if matches!(
                b.op,
                BinOp::BitAnd(_)
                    | BinOp::BitOr(_)
                    | BinOp::BitXor(_)
                    | BinOp::Shl(_)
                    | BinOp::Shr(_)
                    | BinOp::BitAndAssign(_)
                    | BinOp::BitOrAssign(_)
                    | BinOp::BitXorAssign(_)
                    | BinOp::ShlAssign(_)
                    | BinOp::ShrAssign(_)
            ) {
                self.p.has_bv_ops = true;
            }
            visit::visit_expr_binary(self, b);
        }
        fn visit_expr_method_call(&mut self, mc: &'ast ExprMethodCall) {
            let m = mc.method.to_string();
            if m.contains("unchecked") {
                self.p.has_unsafe = true;
            }
            if m == "is_power_of_two"
                || m.starts_with("wrapping_")
                || matches!(
                    m.as_str(),
                    "unchecked_shl"
                        | "unchecked_shr"
                        | "new_unchecked"
                        | "from_u32_unchecked"
                        | "from_size_align_unchecked"
                )
            {
                self.p.has_bv_ops = true;
            }
            if matches!(
                m.as_str(),
                "as_ptr" | "as_mut_ptr" | "offset" | "byte_add" | "byte_sub"
            ) {
                self.p.has_raw_ptr = true;
            }
            visit::visit_expr_method_call(self, mc);
        }
        fn visit_expr_call(&mut self, c: &'ast ExprCall) {
            if let Expr::Path(ep) = strip_parens(&c.func) {
                let full = path_to_string(&ep.path);
                let last = ep
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                if matches!(
                    last.as_str(),
                    "transmute"
                        | "transmute_copy"
                        | "new_unchecked"
                        | "from_u32_unchecked"
                        | "from_size_align_unchecked"
                ) {
                    self.p.has_unsafe = true;
                    self.p.has_bv_ops = true;
                }
                if matches!(
                    last.as_str(),
                    "copy_nonoverlapping" | "from_raw_parts" | "from_raw_parts_mut"
                ) || full.contains("ptr::")
                {
                    self.p.has_unsafe = true;
                    self.p.has_raw_ptr = true;
                }
                if last == "unreachable_unchecked" {
                    self.p.has_unsafe = true;
                }
            }
            visit::visit_expr_call(self, c);
        }
        fn visit_expr_path(&mut self, ep: &'ast ExprPath) {
            let full = path_to_string(&ep.path);
            if full.ends_with("::MAX") || full.ends_with("::MIN") {
                self.p.has_bv_ops = true;
            }
            visit::visit_expr_path(self, ep);
        }
        fn visit_expr_cast(&mut self, c: &'ast ExprCast) {
            if type_has_raw_ptr(&c.ty) {
                self.p.has_raw_ptr = true;
            }
            visit::visit_expr_cast(self, c);
        }
        fn visit_type(&mut self, ty: &'ast Type) {
            if matches!(ty, Type::Ptr(_)) {
                self.p.has_raw_ptr = true;
            }
            visit::visit_type(self, ty);
        }
        fn visit_macro(&mut self, mac: &'ast syn::Macro) {
            let m = mac
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default();
            if matches!(
                m.as_str(),
                "assert"
                    | "assert_eq"
                    | "assert_ne"
                    | "debug_assert"
                    | "debug_assert_eq"
                    | "debug_assert_ne"
                    | "unreachable"
            ) {
                self.p.has_assert_or_unreachable = true;
            }
            visit::visit_macro(self, mac);
        }
    }

    let mut bp = BodyProfiler { p: &mut prof };
    bp.visit_block(block);
    prof
}

fn struct_has_maybe_uninit(s: &syn::ItemStruct) -> bool {
    fn ty_has_mu(ty: &Type) -> bool {
        match ty {
            Type::Path(tp) => tp.path.segments.iter().any(|seg| {
                if seg.ident == "MaybeUninit" {
                    return true;
                }
                if let PathArguments::AngleBracketed(ab) = &seg.arguments {
                    ab.args.iter().any(|a| match a {
                        GenericArgument::Type(inner) => ty_has_mu(inner),
                        _ => false,
                    })
                } else {
                    false
                }
            }),
            Type::Array(a) => ty_has_mu(&a.elem),
            Type::Slice(s) => ty_has_mu(&s.elem),
            Type::Reference(r) => ty_has_mu(&r.elem),
            Type::Tuple(t) => t.elems.iter().any(ty_has_mu),
            _ => false,
        }
    }
    match &s.fields {
        Fields::Named(n) => n.named.iter().any(|f| ty_has_mu(&f.ty)),
        Fields::Unnamed(u) => u.unnamed.iter().any(|f| ty_has_mu(&f.ty)),
        Fields::Unit => false,
    }
}

fn struct_has_leading_invariant(source: &str, struct_name: &str) -> bool {
    let needle = format!("struct {struct_name}");
    let lines: Vec<&str> = source.lines().collect();
    for (idx, line) in lines.iter().enumerate() {
        if line.contains(&needle) {
            let mut j = idx;
            while j > 0 {
                j -= 1;
                let t = lines[j].trim();
                if let Some(body) = t.strip_prefix("///").or_else(|| t.strip_prefix("//")) {
                    let b = body.trim();
                    if strip_doc_directive(b, "invariant").is_some() {
                        return true;
                    }
                } else if t.is_empty() || t.starts_with("#[") {
                    continue;
                } else {
                    break;
                }
            }
            break;
        }
    }
    false
}

fn impl_has_struct_unsafe_methods(imp: &syn::ItemImpl) -> bool {
    struct Detector(bool);
    impl<'ast> Visit<'ast> for Detector {
        fn visit_expr_method_call(&mut self, mc: &'ast ExprMethodCall) {
            let m = mc.method.to_string();
            if matches!(
                m.as_str(),
                "set_len"
                    | "assume_init_ref"
                    | "assume_init_mut"
                    | "assume_init_read"
                    | "assume_init_drop"
            ) {
                self.0 = true;
            }
            visit::visit_expr_method_call(self, mc);
        }
    }
    let mut d = Detector(false);
    d.visit_item_impl(imp);
    d.0
}

fn impl_target_name(imp: &syn::ItemImpl) -> Option<String> {
    match imp.self_ty.as_ref() {
        Type::Path(tp) => tp.path.segments.last().map(|s| s.ident.to_string()),
        _ => None,
    }
}

// =================================================================================================
// Unified Orchestrator Entry Points
// =================================================================================================

fn push_unique(vec: &mut Vec<String>, item: String) {
    if !vec.contains(&item) {
        vec.push(item);
    }
}

fn map_site_status(status: SiteStatus, checked: bool) -> (ObligationStatus, bool) {
    match status {
        SiteStatus::Proven if checked => (ObligationStatus::Proven, true),
        SiteStatus::Proven => (ObligationStatus::Unproven, false),
        SiteStatus::Broken => (ObligationStatus::Broken, false),
        SiteStatus::Unproven => (ObligationStatus::Unproven, false),
        SiteStatus::Refused => (ObligationStatus::Refused, false),
    }
}

fn extract_backtick_name(desc: &str) -> Option<String> {
    let start = desc.find('`')? + 1;
    let end = desc[start..].find('`')?;
    Some(desc[start..start + end].to_string())
}

fn normalize_mir_fn_name(mir_name: &str, known_fns: &BTreeMap<String, FnVerificationSummary>) -> String {
    if known_fns.contains_key(mir_name) {
        return mir_name.to_string();
    }
    // Strip generic suffix `foo::<T>` or leading `<impl ...>::`
    let stripped = mir_name
        .split("::<")
        .next()
        .unwrap_or(mir_name)
        .trim_start_matches("::");
    if known_fns.contains_key(stripped) {
        return stripped.to_string();
    }
    if let Some(last) = stripped.rsplit("::").next() {
        if known_fns.contains_key(last) {
            return last.to_string();
        }
    }
    stripped.to_string()
}

/// Verify ordinary Rust functions in `source` using default [`RustFnVerifyOptions`].
///
/// Automatically routes pure contracts, implicit `assert!`/`unreachable!`, Stage-1 safety,
/// exact 64-bit BV+RUP, loop induction, `unsafe` struct invariants/`MaybeUninit`, RustHornBelt
/// `&mut` prophecy contracts, and (when `unsafe` is present) Stage-2 MIR verification.
pub fn verify_rust_functions(source: &str) -> UnifiedRustReport {
    verify_rust_functions_with_options(source, &RustFnVerifyOptions::default())
}

/// Verify ordinary Rust functions in `source` with explicit [`RustFnVerifyOptions`].
pub fn verify_rust_functions_with_options(
    source: &str,
    opts: &RustFnVerifyOptions,
) -> UnifiedRustReport {
    let mut assumptions = rust_fn_verify_assumptions();
    let mut refusals: Vec<String> = Vec::new();
    let mut obligations: Vec<UnifiedObligation> = Vec::new();

    // Parse both raw source and comment-promoted source so syntax errors fail closed immediately.
    let raw_file = match syn::parse_file(source) {
        Ok(f) => f,
        Err(err) => {
            return UnifiedRustReport {
                functions: BTreeMap::new(),
                obligations: Vec::new(),
                refusals: vec![format!("failed to parse Rust source: {err}")],
                assumptions,
                total_proven: 0,
                total_broken: 0,
                total_unproven: 0,
                total_refused: 0,
                all_proven: false,
            };
        }
    };
    let promoted = promote_item_comment_contracts(source);
    let promoted_file = match syn::parse_file(&promoted) {
        Ok(f) => f,
        Err(_) => raw_file.clone(),
    };

    // Extract per-function metadata & initialize `functions` table.
    let mut meta_list = Vec::new();
    collect_fn_meta_items(&promoted_file.items, "", &mut meta_list);
    let mut functions: BTreeMap<String, FnVerificationSummary> = BTreeMap::new();
    for m in &meta_list {
        functions.insert(
            m.name.clone(),
            FnVerificationSummary {
                name: m.name.clone(),
                body_hash: m.body_hash.clone(),
                contract_hash: m.contract_hash.clone(),
                callees: m.callees.clone(),
                obligations: Vec::new(),
                all_proven: true,
            },
        );
    }

    // Fail closed on top-level forbidden items (`extern`, `union`, `static mut`, `asm!`).
    for item in &raw_file.items {
        match item {
            Item::ForeignMod(_) => {
                push_unique(&mut refusals, "extern FFI block is refused fail-closed".into());
            }
            Item::Union(u) => {
                push_unique(
                    &mut refusals,
                    format!("union `{}` is refused fail-closed", u.ident),
                );
            }
            Item::Static(s) if !matches!(s.mutability, syn::StaticMutability::None) => {
                push_unique(
                    &mut refusals,
                    format!("mutable static `{}` is refused fail-closed", s.ident),
                );
            }
            Item::Macro(im) => {
                let m = im
                    .mac
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                if matches!(m.as_str(), "asm" | "global_asm" | "naked_asm") {
                    push_unique(
                        &mut refusals,
                        format!("inline assembly macro `{m}!` is refused fail-closed"),
                    );
                }
            }
            _ => {}
        }
    }

    // Identify `UnsafeStruct`-qualifying structs (`/// invariant:`, `// invariant:`, `MaybeUninit`,
    // or `impl` calling `set_len`/`assume_init_*`).
    let mut unsafe_struct_names: BTreeSet<String> = BTreeSet::new();
    let mut scalar_struct_names: BTreeSet<String> = BTreeSet::new();
    for item in &promoted_file.items {
        if let Item::Struct(s) = item {
            let sname = s.ident.to_string();
            let docs = extract_doc_contracts(&s.attrs);
            if !docs.invariants.is_empty()
                || struct_has_leading_invariant(source, &sname)
                || struct_has_maybe_uninit(s)
            {
                unsafe_struct_names.insert(sname);
            } else {
                scalar_struct_names.insert(sname);
            }
        }
    }
    for item in &promoted_file.items {
        if let Item::Impl(imp) = item {
            if let Some(sname) = impl_target_name(imp) {
                if impl_has_struct_unsafe_methods(imp) {
                    unsafe_struct_names.insert(sname.clone());
                    scalar_struct_names.remove(&sname);
                }
            }
        }
    }

    // Profile every top-level `Item::Fn` and `Item::Impl` method.
    let mut fn_profiles: BTreeMap<String, FnProfile> = BTreeMap::new();
    let mut file_has_any_unsafe = false;
    let mut file_has_any_loop = false;
    for item in &promoted_file.items {
        match item {
            Item::Fn(f) => {
                let name = f.sig.ident.to_string();
                let prof = profile_fn(&f.attrs, &f.sig, &f.block);
                file_has_any_unsafe |= prof.has_unsafe;
                file_has_any_loop |= prof.has_loop;
                fn_profiles.insert(name, prof);
            }
            Item::Impl(imp) => {
                let sname = impl_target_name(imp).unwrap_or_else(|| "Impl".to_string());
                for ii in &imp.items {
                    if let ImplItem::Fn(m) = ii {
                        let qname = format!("{sname}::{}", m.sig.ident);
                        let prof = profile_fn(&m.attrs, &m.sig, &m.block);
                        file_has_any_unsafe |= prof.has_unsafe;
                        file_has_any_loop |= prof.has_loop;
                        fn_profiles.insert(qname, prof);
                    }
                }
            }
            _ => {}
        }
    }

    // Attempt verbatim top-level item slicing so each tier sees ONLY its relevant items without
    // cross-tier false refusals on mixed files.
    let sliced = split_top_level_items(source, &raw_file.items);
    let mir_active = opts.enable_mir || (opts.auto_mir_on_unsafe && file_has_any_unsafe);

    // Compute per-function tier ownership sets.
    let mut prophecy_target_fns: BTreeSet<String> = BTreeSet::new();
    let mut loop_target_fns: BTreeSet<String> = BTreeSet::new();
    let mut bv_target_fns: BTreeSet<String> = BTreeSet::new();
    let mut stage1_target_fns: BTreeSet<String> = BTreeSet::new();
    let mut mir_target_fns: BTreeSet<String> = BTreeSet::new();
    let mut pure_contract_fns: BTreeSet<String> = BTreeSet::new();
    let mut implicit_assert_fns: BTreeSet<String> = BTreeSet::new();

    for (fname, prof) in &fn_profiles {
        let is_unsafe_struct_method = fname
            .split_once("::")
            .is_some_and(|(s, _)| unsafe_struct_names.contains(s));

        // 1. Prophecy `&mut` tier
        let is_prophecy_fn = opts.enable_prophecy
            && !is_unsafe_struct_method
            && !prof.has_unsafe
            && !prof.has_loop
            && !prof.has_raw_ptr
            && (prof.has_mut_borrow_param || prof.returns_mut_borrow)
            && prof.has_contract_docs;
        if is_prophecy_fn {
            prophecy_target_fns.insert(fname.clone());
        }

        // 2. Pure contract tier (non-`&mut`, non-self, contract-annotated)
        let is_pure_contract_fn = opts.enable_pure_contracts
            && !is_prophecy_fn
            && !is_unsafe_struct_method
            && !prof.has_mut_borrow_param
            && !prof.returns_mut_borrow
            && !prof.has_self_receiver
            && prof.has_contract_docs;
        if is_pure_contract_fn {
            pure_contract_fns.insert(fname.clone());
        }

        // 3. Implicit assert tier (ordinary functions with assert!/debug_assert!/unreachable!)
        if opts.enable_implicit_asserts
            && !is_prophecy_fn
            && !is_unsafe_struct_method
            && prof.has_assert_or_unreachable
        {
            implicit_assert_fns.insert(fname.clone());
        }

        // 4. Loop induction tier
        let owned_by_loops = opts.enable_loops && prof.has_loop && !is_unsafe_struct_method;
        if owned_by_loops {
            loop_target_fns.insert(fname.clone());
        }

        // 5. BV+RUP tier
        let owned_by_bv = opts.enable_bv_safety
            && !owned_by_loops
            && !is_unsafe_struct_method
            && !prof.has_raw_ptr
            && prof.has_bv_ops;
        if owned_by_bv {
            bv_target_fns.insert(fname.clone());
        }

        // 6. Stage-2 MIR tier
        let owned_by_mir_raw_ptr = mir_active && prof.has_raw_ptr && !owned_by_loops && !is_unsafe_struct_method;
        let eligible_for_mir = mir_active
            && !owned_by_loops
            && !owned_by_bv
            && !is_unsafe_struct_method
            && (opts.enable_mir || prof.has_unsafe || prof.has_raw_ptr);
        if eligible_for_mir {
            mir_target_fns.insert(fname.clone());
        }

        // 7. Stage-1 safety tier
        if opts.enable_stage1_safety
            && !owned_by_loops
            && !owned_by_bv
            && !owned_by_mir_raw_ptr
            && !is_unsafe_struct_method
        {
            stage1_target_fns.insert(fname.clone());
        }
    }

    // Helper to synthesize a verbatim sub-source selecting specific items.
    let build_sub_source = |predicate: &dyn Fn(&Item) -> bool| -> Option<String> {
        let sf = sliced.as_ref()?;
        let mut buf = String::new();
        if !sf.preamble.is_empty() {
            buf.push_str(&sf.preamble);
            buf.push('\n');
        }
        let mut selected = 0usize;
        for (chunk, item) in &sf.items {
            if predicate(item) {
                buf.push_str(chunk);
                buf.push('\n');
                selected += 1;
            }
        }
        if selected > 0 { Some(buf) } else { None }
    };

    // =============================================================================================
    // TIER 1 & 2: Pure Function Contracts (`PureContract`) + Implicit Asserts (`ImplicitAssert`)
    // =============================================================================================
    if !pure_contract_fns.is_empty() || !implicit_assert_fns.is_empty() {
        let mut pure_specs: BTreeMap<String, PureFnSpec> = BTreeMap::new();
        let mut pure_parse_errors: BTreeMap<String, String> = BTreeMap::new();

        // Pass 1: build specs for all top-level functions so modular calls resolve forward & back.
        for item in &promoted_file.items {
            if let Item::Fn(f) = item {
                let name = f.sig.ident.to_string();
                let docs = extract_doc_contracts(&f.attrs);
                let mut params = Vec::new();
                for inp in &f.sig.inputs {
                    if let FnArg::Typed(pt) = inp {
                        if let Some(pname) = pat_ident(&pt.pat) {
                            params.push(PureParam {
                                name: pname,
                                kind: classify_pure_param_type(&pt.ty),
                            });
                        }
                    }
                }
                let ret = classify_pure_return_type(&f.sig.output);
                let is_target_pure = pure_contract_fns.contains(&name);

                if is_target_pure {
                    if let Some(bad) = params
                        .iter()
                        .find(|p| p.kind == PureParamKind::Unsupported)
                    {
                        pure_parse_errors.insert(
                            name.clone(),
                            format!(
                                "pure-contract function `{name}` has unsupported parameter `{}` (refused fail-closed)",
                                bad.name
                            ),
                        );
                        continue;
                    }
                    if ret == PureReturn::Unsupported && !docs.ensures.is_empty() {
                        pure_parse_errors.insert(
                            name.clone(),
                            format!(
                                "pure-contract function `{name}` has unsupported return type (refused fail-closed)"
                            ),
                        );
                        continue;
                    }
                }

                let mut reqs = Vec::new();
                let mut enss = Vec::new();
                let mut clause_err = None;
                if is_target_pure || implicit_assert_fns.contains(&name) {
                    for r in &docs.requires {
                        match parse_pure_contract_clause(r, &params, ret, true) {
                            Ok(lc) => reqs.push(lc),
                            Err(e) => {
                                if is_target_pure {
                                    clause_err = Some(format!(
                                        "failed to parse `requires: {r}` on `{name}`: {e}"
                                    ));
                                    break;
                                }
                            }
                        }
                    }
                    if clause_err.is_none() && is_target_pure {
                        for e in &docs.ensures {
                            match parse_pure_contract_clause(e, &params, ret, false) {
                                Ok(lc) => enss.push(lc),
                                Err(err) => {
                                    clause_err = Some(format!(
                                        "failed to parse `ensures: {e}` on `{name}`: {err}"
                                    ));
                                    break;
                                }
                            }
                        }
                    }
                }

                if let Some(err) = clause_err {
                    pure_parse_errors.insert(name, err);
                } else {
                    pure_specs.insert(
                        name.clone(),
                        PureFnSpec {
                            name,
                            params,
                            ret,
                            requires: reqs,
                            ensures: enss,
                        },
                    );
                }
            }
        }

        // Report parse/type refusals on pure-contract functions fail-closed.
        for (fname, err) in &pure_parse_errors {
            push_unique(&mut refusals, err.clone());
            obligations.push(UnifiedObligation {
                id: format!("pure_{}_refused", fname.replace("::", "_")),
                function: fname.clone(),
                tier: ObligationTier::PureContract,
                status: ObligationStatus::Refused,
                description: err.clone(),
                checked: false,
                witness: None,
            });
        }

        // Detect recursion among pure-contract functions (fail-closed!).
        let pure_callees: BTreeMap<String, Vec<String>> = meta_list
            .iter()
            .filter(|m| pure_contract_fns.contains(&m.name))
            .map(|m| (m.name.clone(), m.callees.clone()))
            .collect();
        let rec_refusals = detect_pure_recursion(&pure_callees);
        if !rec_refusals.is_empty() {
            for r in rec_refusals {
                push_unique(&mut refusals, r);
            }
        } else {
            // Pass 2: symbolically execute each pure-contract and/or implicit-assert function.
            for item in &promoted_file.items {
                let Item::Fn(f) = item else { continue };
                let name = f.sig.ident.to_string();
                let is_pure = pure_contract_fns.contains(&name);
                let is_assert = implicit_assert_fns.contains(&name);
                if !is_pure && !is_assert {
                    continue;
                }
                if pure_parse_errors.contains_key(&name) {
                    continue;
                }
                let Some(spec) = pure_specs.get(&name) else {
                    continue;
                };

                let mut init = PureExecState {
                    domain_hyps: Vec::new(),
                    path_hyps: Vec::new(),
                    vars: BTreeMap::new(),
                    terminated: false,
                    return_val: None,
                    fresh_counter: 0,
                };

                for p in &spec.params {
                    match p.kind {
                        PureParamKind::Nat { upper_bound } => {
                            if let Some(ub) = upper_bound {
                                init.domain_hyps
                                    .push(C::le(E::var(&p.name), E::konst(ub)));
                            }
                            init.vars
                                .insert(p.name.clone(), PureVar::Nat(E::var(&p.name)));
                        }
                        PureParamKind::Bool => {
                            init.domain_hyps
                                .push(C::le(E::var(&p.name), E::konst(1)));
                            init.vars
                                .insert(p.name.clone(), PureVar::Bool(E::var(&p.name)));
                        }
                        PureParamKind::Slice { fixed_len } => {
                            let len_e = match fixed_len {
                                Some(n) => E::konst(n),
                                None => E::var(format!("{}_len", p.name)),
                            };
                            init.vars.insert(p.name.clone(), PureVar::Slice { len: len_e });
                        }
                        PureParamKind::Unsupported => {
                            init.vars.insert(p.name.clone(), PureVar::Unknown);
                        }
                    }
                }
                for req in &spec.requires {
                    init.path_hyps.extend(req.def_hyps.iter().cloned());
                    init.path_hyps.push(req.cond.clone());
                }

                let mut verifier = PureFnVerifier {
                    fn_name: name.clone(),
                    ret: spec.ret,
                    strict_pure_contract: is_pure,
                    check_implicit_asserts: is_assert || (is_pure && opts.enable_implicit_asserts),
                    specs: &pure_specs,
                    obligations: Vec::new(),
                    refusals: Vec::new(),
                    ob_counter: 0,
                };

                match verifier.exec_block_stmts(&f.block, vec![init], true) {
                    Ok(end_states) => {
                        if is_pure && !spec.ensures.is_empty() {
                            // Verify each `ensures:` clause across every non-unreachable exit path.
                            for (e_idx, ens) in spec.ensures.iter().enumerate() {
                                let mut agg_status = ObligationStatus::Proven;
                                let mut agg_checked = true;
                                let mut agg_witness: Option<BTreeMap<String, i64>> = None;
                                let mut checked_any_path = false;

                                for (p_idx, st) in end_states.iter().enumerate() {
                                    let mut extra = ens.def_hyps.clone();
                                    match (spec.ret, &st.return_val) {
                                        (PureReturn::Unit, _) => {}
                                        (_, Some(rv)) => {
                                            extra.push(C::eq(E::var("result"), rv.clone()));
                                        }
                                        (_, None) => {
                                            // Path ended at `unreachable!()` (already checked) or missing return.
                                            if st.terminated {
                                                // If terminated via unreachable!(), path_hyps should already be UNSAT.
                                                continue;
                                            }
                                            agg_status = ObligationStatus::Refused;
                                            agg_checked = false;
                                            break;
                                        }
                                    }
                                    checked_any_path = true;
                                    extra.push(C::not(ens.cond.clone()));
                                    let gname = format!(
                                        "pure_{}_ens_{}_p{}",
                                        name.replace("::", "_"),
                                        e_idx,
                                        p_idx
                                    );
                                    let goal = Goal::new(gname, st.all_hyps(&extra));
                                    let (p_st, p_chk, p_wit) = discharge_pure_goal(&goal);
                                    match p_st {
                                        ObligationStatus::Proven if p_chk => {}
                                        ObligationStatus::Broken => {
                                            agg_status = ObligationStatus::Broken;
                                            agg_checked = false;
                                            if agg_witness.is_none() {
                                                agg_witness = p_wit;
                                            }
                                        }
                                        ObligationStatus::Refused => {
                                            if agg_status != ObligationStatus::Broken {
                                                agg_status = ObligationStatus::Refused;
                                                agg_checked = false;
                                            }
                                        }
                                        _ => {
                                            if agg_status == ObligationStatus::Proven {
                                                agg_status = ObligationStatus::Unproven;
                                                agg_checked = false;
                                            }
                                        }
                                    }
                                }

                                if !checked_any_path && agg_status == ObligationStatus::Proven {
                                    // All paths diverged (e.g. via unreachable!()); vacuously checked iff no broken unreachable!
                                    agg_checked = true;
                                }

                                let id = verifier.next_id(&format!("ensures_{e_idx}"));
                                verifier.obligations.push(UnifiedObligation {
                                    id,
                                    function: name.clone(),
                                    tier: ObligationTier::PureContract,
                                    status: agg_status,
                                    description: format!(
                                        "postcondition `ensures: {}` of `{name}`",
                                        ens.raw
                                    ),
                                    checked: agg_checked && agg_status == ObligationStatus::Proven,
                                    witness: agg_witness,
                                });
                            }
                        }
                    }
                    Err(err) => {
                        push_unique(&mut refusals, err.clone());
                        let id = verifier.next_id("refused");
                        verifier.obligations.push(UnifiedObligation {
                            id,
                            function: name.clone(),
                            tier: ObligationTier::PureContract,
                            status: ObligationStatus::Refused,
                            description: err,
                            checked: false,
                            witness: None,
                        });
                    }
                }

                for r in verifier.refusals {
                    push_unique(&mut refusals, r);
                }
                obligations.extend(verifier.obligations);
            }
        }
    }

    // =============================================================================================
    // TIER 3: Stage-1 Safety (`check_rust_safety`)
    // =============================================================================================
    if opts.enable_stage1_safety && (!stage1_target_fns.is_empty() || sliced.is_none()) {
        let stage1_src = build_sub_source(&|item| match item {
            Item::Fn(f) => stage1_target_fns.contains(&f.sig.ident.to_string()),
            Item::Impl(imp) => {
                let sname = impl_target_name(imp).unwrap_or_else(|| "Impl".to_string());
                !unsafe_struct_names.contains(&sname)
                    && imp.items.iter().any(|ii| {
                        matches!(ii, ImplItem::Fn(m) if stage1_target_fns.contains(&format!("{sname}::{}", m.sig.ident)))
                    })
            }
            Item::Use(_) | Item::Type(_) | Item::Const(_) | Item::Enum(_) | Item::Struct(_) => true,
            _ => false,
        });
        let run_src = stage1_src.as_deref().unwrap_or(source);
        let s1 = check_rust_safety(run_src);
        if !s1.results.is_empty() || !s1.refusals.is_empty() {
            for a in stage1_rust_assumptions() {
                push_unique(&mut assumptions, a);
            }
        }
        for r in s1.refusals {
            push_unique(&mut refusals, r);
        }
        for res in s1.results {
            let checked = res
                .verdict
                .as_ref()
                .is_some_and(|v| v.proven && v.checked);
            let (status, chk) = map_site_status(res.status, checked);
            let witness = res
                .miri_plan
                .as_ref()
                .map(|m| m.counterexample.clone())
                .or_else(|| res.verdict.as_ref().and_then(|v| v.witness.clone()));
            obligations.push(UnifiedObligation {
                id: res.site.id,
                function: res.site.function,
                tier: ObligationTier::Stage1Safety,
                status,
                description: res.site.description,
                checked: chk,
                witness,
            });
        }
    }

    // =============================================================================================
    // TIER 4: Exact 64-bit Bit-Vector SAT + RUP (`check_rust_bv_safety`)
    // =============================================================================================
    if opts.enable_bv_safety && !bv_target_fns.is_empty() {
        let bv_src = build_sub_source(&|item| match item {
            Item::Fn(f) => bv_target_fns.contains(&f.sig.ident.to_string()),
            Item::Impl(imp) => {
                let sname = impl_target_name(imp).unwrap_or_else(|| "Impl".to_string());
                !unsafe_struct_names.contains(&sname)
                    && imp.items.iter().any(|ii| {
                        matches!(ii, ImplItem::Fn(m) if bv_target_fns.contains(&format!("{sname}::{}", m.sig.ident)))
                    })
            }
            Item::Use(_) | Item::Type(_) | Item::Const(_) | Item::Enum(_) | Item::Struct(_) => true,
            _ => false,
        });
        let run_src = bv_src.as_deref().unwrap_or(source);
        let bv = check_rust_bv_safety(run_src);
        if !bv.results.is_empty() || !bv.refusals.is_empty() {
            for a in bv_safety_assumptions() {
                push_unique(&mut assumptions, a);
            }
        }
        for r in bv.refusals {
            push_unique(&mut refusals, r);
        }
        for res in bv.results {
            let (status, chk) = match res.status {
                BvSiteStatus::Proven if res.kernel_checked => (ObligationStatus::Proven, true),
                BvSiteStatus::Proven => (ObligationStatus::Unproven, false),
                BvSiteStatus::Broken => (ObligationStatus::Broken, false),
                BvSiteStatus::Unproven => (ObligationStatus::Unproven, false),
                BvSiteStatus::Refused => (ObligationStatus::Refused, false),
            };
            let witness = res.counterexample.map(|m| {
                m.into_iter()
                    .map(|(k, v)| (k, v as i64))
                    .collect::<BTreeMap<String, i64>>()
            });
            obligations.push(UnifiedObligation {
                id: res.site.id,
                function: res.site.function,
                tier: ObligationTier::BvSafety,
                status,
                description: res.site.description,
                checked: chk,
                witness,
            });
        }
    }

    // =============================================================================================
    // TIER 5: Inductive `while` / `loop` Verification (`check_rust_loop_safety`)
    // =============================================================================================
    if opts.enable_loops && file_has_any_loop && !loop_target_fns.is_empty() {
        let loop_src = build_sub_source(&|item| match item {
            Item::Fn(f) => loop_target_fns.contains(&f.sig.ident.to_string()),
            Item::Impl(imp) => {
                let sname = impl_target_name(imp).unwrap_or_else(|| "Impl".to_string());
                !unsafe_struct_names.contains(&sname)
                    && imp.items.iter().any(|ii| {
                        matches!(ii, ImplItem::Fn(m) if loop_target_fns.contains(&format!("{sname}::{}", m.sig.ident)))
                    })
            }
            Item::Use(_) | Item::Type(_) | Item::Const(_) | Item::Enum(_) | Item::Struct(_) => true,
            _ => false,
        });
        let run_src = loop_src.as_deref().unwrap_or(source);
        let lr = check_rust_loop_safety(run_src);
        if !lr.results.is_empty() || !lr.refusals.is_empty() {
            for a in loop_safety_assumptions() {
                push_unique(&mut assumptions, a);
            }
        }
        for r in lr.refusals {
            push_unique(&mut refusals, r);
        }
        for res in lr.results {
            let checked = res
                .verdict
                .as_ref()
                .is_some_and(|v| v.proven && v.checked);
            let (status, chk) = map_site_status(res.status, checked);
            let witness = res
                .counterexample_trace
                .as_ref()
                .and_then(|trace| trace.last())
                .map(|frame| {
                    frame
                        .iter()
                        .map(|(k, &v)| (k.clone(), v as i64))
                        .collect::<BTreeMap<String, i64>>()
                })
                .or_else(|| res.verdict.as_ref().and_then(|v| v.witness.clone()));
            obligations.push(UnifiedObligation {
                id: res.id,
                function: res.function,
                tier: ObligationTier::LoopInduction,
                status,
                description: res.description,
                checked: chk,
                witness,
            });
        }
    }

    // =============================================================================================
    // TIER 6: `struct` Invariants & `MaybeUninit` Init-Bitmaps (`verify_unsafe_struct_rust`)
    // =============================================================================================
    if opts.enable_structs && !unsafe_struct_names.is_empty() {
        let struct_src = build_sub_source(&|item| match item {
            Item::Struct(s) => unsafe_struct_names.contains(&s.ident.to_string()),
            Item::Impl(imp) => impl_target_name(imp)
                .is_some_and(|n| unsafe_struct_names.contains(&n)),
            Item::Use(_) | Item::Type(_) | Item::Const(_) => true,
            _ => false,
        });
        let run_src = struct_src.as_deref().unwrap_or(source);
        let sr = verify_unsafe_struct_rust(run_src);
        if !sr.results.is_empty() || !sr.refusals.is_empty() {
            for a in struct_safety_assumptions() {
                push_unique(&mut assumptions, a);
            }
        }
        for r in sr.refusals {
            push_unique(&mut refusals, r);
        }
        for res in sr.results {
            let checked = res
                .verdict
                .as_ref()
                .is_some_and(|v| v.proven && v.checked);
            let (status, chk) = map_site_status(res.status, checked);
            let fn_name = match &res.kind {
                crate::unsafe_loops_and_structs::StructObligationKind::ConstructorInvariant { .. } => {
                    extract_backtick_name(&res.description).unwrap_or_else(|| res.struct_name.clone())
                }
                crate::unsafe_loops_and_structs::StructObligationKind::MethodPreservesInvariant {
                    method,
                    ..
                }
                | crate::unsafe_loops_and_structs::StructObligationKind::MethodUnsafeSite {
                    method,
                    ..
                }
                | crate::unsafe_loops_and_structs::StructObligationKind::UnwindInvariantSafety {
                    method,
                    ..
                } => format!("{}::{method}", res.struct_name),
            };
            let witness = res.verdict.as_ref().and_then(|v| v.witness.clone());
            obligations.push(UnifiedObligation {
                id: res.id,
                function: fn_name,
                tier: ObligationTier::UnsafeStruct,
                status,
                description: res.description,
                checked: chk,
                witness,
            });
        }
    }

    // =============================================================================================
    // TIER 7: RustHornBelt `(now, fin)` Prophecy `&mut` Verification (`verify_prophecy_rust`)
    // =============================================================================================
    if opts.enable_prophecy && !prophecy_target_fns.is_empty() {
        // Include transitive helper callees referenced by prophecy target functions (if compatible).
        let mut prophecy_needed_fns = prophecy_target_fns.clone();
        let mut changed = true;
        while changed {
            changed = false;
            for m in &meta_list {
                if prophecy_needed_fns.contains(&m.name) {
                    for callee in &m.callees {
                        if let Some(cprof) = fn_profiles.get(callee) {
                            if !cprof.has_unsafe
                                && !cprof.has_loop
                                && !cprof.has_raw_ptr
                                && prophecy_needed_fns.insert(callee.clone())
                            {
                                changed = true;
                            }
                        }
                    }
                }
            }
        }

        let prop_src = build_sub_source(&|item| match item {
            Item::Struct(s) => scalar_struct_names.contains(&s.ident.to_string()),
            Item::Fn(f) => prophecy_needed_fns.contains(&f.sig.ident.to_string()),
            Item::Impl(imp) => {
                let sname = impl_target_name(imp).unwrap_or_else(|| "Impl".to_string());
                scalar_struct_names.contains(&sname)
                    && imp.items.iter().any(|ii| {
                        matches!(ii, ImplItem::Fn(m) if prophecy_needed_fns.contains(&format!("{sname}::{}", m.sig.ident)))
                    })
            }
            _ => false,
        });
        let run_src = prop_src.as_deref().unwrap_or(source);
        let pr = verify_prophecy_rust(run_src);
        for a in prophecy_assumptions() {
            push_unique(&mut assumptions, a);
        }
        for r in pr.refusals {
            push_unique(&mut refusals, r);
        }
        for f_rep in pr.functions {
            // Only emit prophecy obligations for `&mut` target functions (avoid duplicating pure
            // helper obligations already handled by `PureContract`).
            if !prophecy_target_fns.contains(&f_rep.name) {
                continue;
            }
            if f_rep.status == ProphecyStatus::Refused {
                let reason = if f_rep.refusals.is_empty() {
                    format!("prophecy verifier refused `{}` fail-closed", f_rep.name)
                } else {
                    f_rep.refusals.join("; ")
                };
                push_unique(&mut refusals, reason.clone());
                obligations.push(UnifiedObligation {
                    id: format!("prophecy_{}_refused", f_rep.name.replace("::", "_")),
                    function: f_rep.name,
                    tier: ObligationTier::ProphecyMut,
                    status: ObligationStatus::Refused,
                    description: reason,
                    checked: false,
                    witness: None,
                });
                continue;
            }
            for ob in f_rep.obligations {
                let (status, checked) = match ob.status {
                    ProphecyStatus::Proven if ob.kernel_checked => (ObligationStatus::Proven, true),
                    ProphecyStatus::Proven => (ObligationStatus::Unproven, false),
                    ProphecyStatus::Refuted => (ObligationStatus::Broken, false),
                    ProphecyStatus::Unknown => (ObligationStatus::Unproven, false),
                    ProphecyStatus::Refused => (ObligationStatus::Refused, false),
                };
                obligations.push(UnifiedObligation {
                    id: ob.id,
                    function: ob.function,
                    tier: ObligationTier::ProphecyMut,
                    status,
                    description: ob.description,
                    checked,
                    witness: ob.witness,
                });
            }
        }
    }

    // =============================================================================================
    // TIER 8: Stage-2 Stable `rustc --emit=mir` Verification (`check_rust_mir_safety_with_options`)
    // =============================================================================================
    if mir_active && !mir_target_fns.is_empty() {
        let mir_src = build_sub_source(&|item| match item {
            Item::Use(_) | Item::Type(_) | Item::Const(_) | Item::Enum(_) => true,
            Item::Struct(s) => !unsafe_struct_names.contains(&s.ident.to_string()),
            Item::Fn(f) => {
                let n = f.sig.ident.to_string();
                mir_target_fns.contains(&n)
                    || (!loop_target_fns.contains(&n) && !bv_target_fns.contains(&n))
            }
            Item::Impl(imp) => {
                let sname = impl_target_name(imp).unwrap_or_else(|| "Impl".to_string());
                !unsafe_struct_names.contains(&sname)
                    && !imp.items.iter().any(|ii| {
                        matches!(ii, ImplItem::Fn(m) if loop_target_fns.contains(&format!("{sname}::{}", m.sig.ident)) || bv_target_fns.contains(&format!("{sname}::{}", m.sig.ident)))
                    })
            }
            _ => false,
        });
        let run_src = mir_src.as_deref().unwrap_or(source);
        let mir_opts = MirCheckOptions {
            check_overflow_asserts: opts.mir_check_overflow_asserts,
        };
        let mr = check_rust_mir_safety_with_options(run_src, &mir_opts);
        if !mr.results.is_empty() || !mr.refusals.is_empty() || !mr.compile_errors.is_empty() {
            for a in mir_safety_assumptions() {
                push_unique(&mut assumptions, a);
            }
        }
        for ce in mr.compile_errors {
            push_unique(&mut refusals, format!("rustc MIR compile error: {ce}"));
        }
        for r in mr.refusals {
            push_unique(&mut refusals, r);
        }
        for res in mr.results {
            let checked = res
                .verdict
                .as_ref()
                .is_some_and(|v| v.proven && v.checked);
            let (status, chk) = map_site_status(res.status, checked);
            let fn_name = normalize_mir_fn_name(&res.site.function, &functions);
            let witness = res.verdict.as_ref().and_then(|v| v.witness.clone());
            obligations.push(UnifiedObligation {
                id: res.site.id,
                function: fn_name,
                tier: ObligationTier::Stage2Mir,
                status,
                description: res.site.description,
                checked: chk,
                witness,
            });
        }
    }

    // =============================================================================================
    // Assemble Per-Function Summaries & Aggregate Counts
    // =============================================================================================
    for ob in &obligations {
        let entry = functions.entry(ob.function.clone()).or_insert_with(|| {
            FnVerificationSummary {
                name: ob.function.clone(),
                body_hash: String::new(),
                contract_hash: String::new(),
                callees: Vec::new(),
                obligations: Vec::new(),
                all_proven: true,
            }
        });
        entry.obligations.push(ob.clone());
    }

    for summary in functions.values_mut() {
        summary.all_proven = summary
            .obligations
            .iter()
            .all(|o| o.status == ObligationStatus::Proven && o.checked);
    }

    let total_proven = obligations
        .iter()
        .filter(|o| o.status == ObligationStatus::Proven && o.checked)
        .count();
    let total_broken = obligations
        .iter()
        .filter(|o| o.status == ObligationStatus::Broken)
        .count();
    let total_unproven = obligations
        .iter()
        .filter(|o| {
            o.status == ObligationStatus::Unproven
                || (o.status == ObligationStatus::Proven && !o.checked)
        })
        .count();
    let total_refused = obligations
        .iter()
        .filter(|o| o.status == ObligationStatus::Refused)
        .count();

    let all_proven = refusals.is_empty()
        && total_broken == 0
        && total_unproven == 0
        && total_refused == 0
        && obligations
            .iter()
            .all(|o| o.status == ObligationStatus::Proven && o.checked);

    UnifiedRustReport {
        functions,
        obligations,
        refusals,
        assumptions,
        total_proven,
        total_broken,
        total_unproven,
        total_refused,
        all_proven,
    }
}

/// Read a Rust source file from disk and verify it using [`verify_rust_functions_with_options`].
pub fn verify_rust_file(path: &Path, opts: &RustFnVerifyOptions) -> Result<UnifiedRustReport, String> {
    let source = std::fs::read_to_string(path)
        .map_err(|err| format!("failed to read `{}`: {err}", path.display()))?;
    Ok(verify_rust_functions_with_options(&source, opts))
}

/// Read and verify multiple Rust source files from disk using [`verify_rust_functions_with_options`].
pub fn verify_rust_files(
    paths: &[&Path],
    opts: &RustFnVerifyOptions,
) -> Result<Vec<(String, UnifiedRustReport)>, String> {
    let mut out = Vec::with_capacity(paths.len());
    for path in paths {
        let report = verify_rust_file(path, opts)?;
        out.push((path.display().to_string(), report));
    }
    Ok(out)
}

/// Combined incremental verification result integrating ordinary-function proving, optional MIR
/// transitive effect auditing, and Blood/Salsa-style contract/effect early-cutoff invalidation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct IncrementalRustReport {
    pub report: UnifiedRustReport,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub effects: Option<crate::effect_mir::MirEffectReport>,
    pub invalidation: crate::proof_cache::InvalidationPlan,
    pub cache_stats: crate::proof_cache::CacheStats,
    pub all_clean: bool,
}

/// Run unified ordinary-function verification together with optional MIR transitive effect
/// inference (`effect_policy`) and definition-level incremental invalidation (`cache`).
///
/// Builds a [`crate::proof_cache::DepGraph`] from each function's canonical `body_hash`,
/// `contract_hash`, `effect_hash` (from `effect_mir` when enabled, else `""`), and syntactic
/// `callees`, computes the [`crate::proof_cache::InvalidationPlan`] with contract/effect early
/// cutoff, and updates `cache.dep_graph`.
pub fn verify_rust_functions_incremental(
    cache: &mut crate::proof_cache::ProofCache,
    source: &str,
    opts: &RustFnVerifyOptions,
    effect_policy: Option<&crate::effect_mir::EffectPolicy>,
) -> IncrementalRustReport {
    let effects = effect_policy.map(|pol| {
        crate::effect_mir::analyze_rust_effects_with_policy(source, pol)
    });

    let mut next_graph = crate::proof_cache::DepGraph::new();
    if let Ok(metas) = extract_rust_fn_metadata(source) {
        for m in metas {
            let effect_hash = effects
                .as_ref()
                .and_then(|eff| eff.functions.get(&m.name))
                .map(|s| s.effect_digest.clone())
                .unwrap_or_default();
            next_graph.insert(crate::proof_cache::DefRecord {
                def_id: m.name,
                body_hash: m.body_hash,
                contract_hash: m.contract_hash,
                effect_hash,
                callees: m.callees,
            });
        }
    }

    let invalidation = cache.plan_and_update_graph(next_graph);
    let report = verify_rust_functions_with_options(source, opts);
    let effects_clean = effects.as_ref().map(|e| e.all_clean).unwrap_or(true);
    let all_clean = report.all_proven && report.refusals.is_empty() && effects_clean;

    IncrementalRustReport {
        report,
        effects,
        invalidation,
        cache_stats: cache.stats.clone(),
        all_clean,
    }
}

// =================================================================================================
// Unit Tests
// =================================================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pure_contract_clamp_proven_kernel_checked() {
        let src = r#"
/// requires: lo <= hi
/// ensures: result >= lo && result <= hi
pub fn clamp(x: u64, lo: u64, hi: u64) -> u64 {
    if x < lo { lo } else if x > hi { hi } else { x }
}
"#;
        let report = verify_rust_functions(src);
        assert!(report.all_proven, "report = {report:#?}");
        assert!(report.refusals.is_empty());
        assert_eq!(report.total_broken, 0);
        let f = report.functions.get("clamp").expect("clamp summary");
        assert!(f.all_proven);
        assert!(f.obligations.iter().any(|o| {
            o.tier == ObligationTier::PureContract
                && o.status == ObligationStatus::Proven
                && o.checked
        }));
    }

    #[test]
    fn pure_contract_pagination_broken_refuted_and_fixed_proven() {
        let broken_src = r#"
/// ensures: result * 25 >= rows
pub fn page_count(rows: u64) -> u64 {
    rows / 25
}
"#;
        let broken = verify_rust_functions(broken_src);
        assert!(!broken.all_proven, "broken page_count must fail");
        assert!(broken.total_broken >= 1);
        let broken_ob = broken
            .obligations
            .iter()
            .find(|o| o.tier == ObligationTier::PureContract && o.status == ObligationStatus::Broken)
            .expect("expected Broken PureContract obligation");
        let witness = broken_ob
            .witness
            .as_ref()
            .expect("expected concrete counterexample witness");
        let rows = *witness.get("rows").expect("witness must include `rows`");
        let res = *witness.get("result").expect("witness must include `result`");
        assert!(rows >= 1, "counterexample rows={rows} must be >= 1");
        assert_eq!(res, rows / 25);
        assert!(res * 25 < rows, "witness must violate result * 25 >= rows");

        let fixed_add_src = r#"
/// ensures: result * 25 >= rows
/// ensures: result * 25 < rows + 25
pub fn page_count(rows: u64) -> u64 {
    (rows + 24) / 25
}
"#;
        let fixed_add = verify_rust_functions(fixed_add_src);
        assert!(fixed_add.all_proven, "fixed (rows + 24) / 25 must prove: {fixed_add:#?}");
        assert!(fixed_add.total_proven >= 2);
        assert!(fixed_add.obligations.iter().all(|o| o.checked));

        let fixed_branch_src = r#"
/// ensures: result * 25 >= rows
/// ensures: rows == 0 => result == 0
pub fn page_count_branch(rows: u64) -> u64 {
    if rows == 0 {
        0
    } else {
        (rows - 1) / 25 + 1
    }
}
"#;
        let fixed_branch = verify_rust_functions(fixed_branch_src);
        assert!(
            fixed_branch.all_proven,
            "fixed branch page_count must prove: {fixed_branch:#?}"
        );
        assert!(fixed_branch.obligations.iter().all(|o| o.checked));
    }

    #[test]
    fn implicit_assert_and_unreachable_proven_and_broken() {
        let good_src = r#"
/// requires: a >= b
pub fn safe_diff(a: u64, b: u64) -> u64 {
    assert!(a >= b);
    let d = a - b;
    debug_assert!(d <= a);
    if d > a {
        unreachable!();
    }
    d
}
"#;
        let good = verify_rust_functions(good_src);
        assert!(good.all_proven, "good implicit asserts must prove: {good:#?}");
        let assert_obs: Vec<_> = good
            .obligations
            .iter()
            .filter(|o| o.tier == ObligationTier::ImplicitAssert)
            .collect();
        assert_eq!(assert_obs.len(), 3, "expected assert!, debug_assert!, unreachable!");
        assert!(assert_obs.iter().all(|o| o.status == ObligationStatus::Proven && o.checked));

        let bad_src = r#"
pub fn buggy_guard(x: u64) -> u64 {
    if x >= 10 {
        assert!(x > 10, "strictly greater");
    }
    x
}
"#;
        let bad = verify_rust_functions(bad_src);
        assert!(!bad.all_proven, "buggy assert must fail");
        let bad_ob = bad
            .obligations
            .iter()
            .find(|o| o.tier == ObligationTier::ImplicitAssert && o.status == ObligationStatus::Broken)
            .expect("expected Broken ImplicitAssert obligation");
        let wit = bad_ob.witness.as_ref().expect("expected witness");
        assert_eq!(wit.get("x").copied(), Some(10));
    }

    #[test]
    fn modular_pure_callee_contract() {
        let good_src = r#"
/// requires: lo <= hi
/// ensures: result >= lo && result <= hi
pub fn clamp(x: u64, lo: u64, hi: u64) -> u64 {
    if x < lo { lo } else if x > hi { hi } else { x }
}

/// requires: lo <= hi
/// ensures: result >= lo && result <= hi
pub fn clamped_add(a: u64, b: u64, lo: u64, hi: u64) -> u64 {
    clamp(a + b, lo, hi)
}
"#;
        let good = verify_rust_functions(good_src);
        assert!(good.all_proven, "modular clamped_add must prove: {good:#?}");
        let ca = good.functions.get("clamped_add").expect("clamped_add");
        assert!(ca.callees.contains(&"clamp".to_string()));
        assert!(ca.obligations.len() >= 2, "call precondition + postcondition");
        assert!(ca.obligations.iter().all(|o| o.status == ObligationStatus::Proven && o.checked));

        // Missing precondition on caller must catch call-site precondition violation!
        let bad_caller_src = r#"
/// requires: lo <= hi
/// ensures: result >= lo && result <= hi
pub fn clamp(x: u64, lo: u64, hi: u64) -> u64 {
    if x < lo { lo } else if x > hi { hi } else { x }
}

/// ensures: result >= lo && result <= hi
pub fn bad_clamped_add(a: u64, b: u64, lo: u64, hi: u64) -> u64 {
    clamp(a + b, lo, hi)
}
"#;
        let bad = verify_rust_functions(bad_caller_src);
        assert!(!bad.all_proven);
        let bca = bad.functions.get("bad_clamped_add").expect("bad_clamped_add");
        assert!(!bca.all_proven);
        assert!(bca.obligations.iter().any(|o| {
            o.tier == ObligationTier::PureContract
                && o.status == ObligationStatus::Broken
                && o.witness.is_some()
        }));
    }

    #[test]
    fn mut_transfer_routed_automatically_to_prophecy() {
        let src = r#"
/// requires: from.now >= amount
/// ensures: from.fin + to.fin == from.now + to.now
/// ensures: from.fin == from.now - amount
pub fn transfer(from: &mut u64, to: &mut u64, amount: u64) {
    *from -= amount;
    *to += amount;
}
"#;
        let report = verify_rust_functions(src);
        assert!(report.all_proven, "prophecy transfer must prove: {report:#?}");
        let f = report.functions.get("transfer").expect("transfer");
        assert!(f.all_proven);
        assert!(f.obligations.iter().any(|o| {
            o.tier == ObligationTier::ProphecyMut
                && o.status == ObligationStatus::Proven
                && o.checked
        }));
    }

    #[test]
    fn unsafe_slice_get_unchecked_routed_to_stage1_and_stage2_mir() {
        let src = r#"
pub fn safe_slice_get(s: &[u64], i: usize) -> u64 {
    if i < s.len() {
        unsafe { *s.get_unchecked(i) }
    } else {
        0
    }
}
"#;
        let report = verify_rust_functions(src);
        assert!(report.all_proven, "safe_slice_get must prove: {report:#?}");
        let f = report.functions.get("safe_slice_get").expect("safe_slice_get");
        assert!(f.obligations.iter().any(|o| {
            o.tier == ObligationTier::Stage1Safety
                && o.status == ObligationStatus::Proven
                && o.checked
        }));
        assert!(f.obligations.iter().any(|o| {
            o.tier == ObligationTier::Stage2Mir
                && o.status == ObligationStatus::Proven
                && o.checked
        }));
    }

    #[test]
    fn bitwise_power_of_two_mask_and_wrapping_routed_to_bv_rup() {
        let src = r#"
pub fn ring_mask_get(buf: &[u64], head: usize, offset: usize) -> u64 {
    if buf.len() > 0 && buf.len().is_power_of_two() {
        let idx = head.wrapping_add(offset) & (buf.len() - 1);
        unsafe { *buf.get_unchecked(idx) }
    } else {
        0
    }
}
"#;
        let report = verify_rust_functions(src);
        assert!(report.all_proven, "ring_mask_get must prove via BV+RUP: {report:#?}");
        let f = report.functions.get("ring_mask_get").expect("ring_mask_get");
        assert!(f.obligations.iter().any(|o| {
            o.tier == ObligationTier::BvSafety
                && o.status == ObligationStatus::Proven
                && o.checked
        }));
    }

    #[test]
    fn while_loop_binary_search_routed_to_loop_induction() {
        let src = r#"
pub fn binary_search_unchecked(arr: &[u64], target: u64) -> usize {
    let mut lo: usize = 0;
    let mut hi: usize = arr.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let val = unsafe { *arr.get_unchecked(mid) };
        if val < target {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}
"#;
        let report = verify_rust_functions(src);
        assert!(
            report.all_proven,
            "binary_search_unchecked must prove via loop induction: {report:#?}"
        );
        let f = report
            .functions
            .get("binary_search_unchecked")
            .expect("binary_search_unchecked");
        assert!(f.obligations.iter().any(|o| {
            o.tier == ObligationTier::LoopInduction
                && o.status == ObligationStatus::Proven
                && o.checked
        }));
    }

    #[test]
    fn mixed_multi_tier_module_verifies_without_false_refusals() {
        let src = r#"
/// requires: lo <= hi
/// ensures: result >= lo && result <= hi
pub fn clamp(x: u64, lo: u64, hi: u64) -> u64 {
    if x < lo { lo } else if x > hi { hi } else { x }
}

/// requires: from.now >= amount
/// ensures: from.fin + to.fin == from.now + to.now
pub fn transfer(from: &mut u64, to: &mut u64, amount: u64) {
    *from -= amount;
    *to += amount;
}

pub fn slice_get(s: &[u64], i: usize) -> u64 {
    if i < s.len() {
        unsafe { *s.get_unchecked(i) }
    } else {
        0
    }
}

pub fn masked_get(s: &[u64], idx: usize) -> u64 {
    if s.len() > 0 && s.len().is_power_of_two() {
        let m = idx & (s.len() - 1);
        unsafe { *s.get_unchecked(m) }
    } else {
        0
    }
}

pub fn scan_loop(arr: &[u64]) -> u64 {
    let mut i: usize = 0;
    let mut acc: u64 = 0;
    while i < arr.len() {
        let v = unsafe { *arr.get_unchecked(i) };
        acc = acc.wrapping_add(v);
        i += 1;
    }
    acc
}
"#;
        let report = verify_rust_functions(src);
        assert!(
            report.all_proven,
            "mixed multi-tier file must prove cleanly: {report:#?}"
        );
        assert!(report.refusals.is_empty());
        assert!(report.obligations.iter().any(|o| o.tier == ObligationTier::PureContract));
        assert!(report.obligations.iter().any(|o| o.tier == ObligationTier::ProphecyMut));
        assert!(report.obligations.iter().any(|o| o.tier == ObligationTier::Stage1Safety));
        assert!(report.obligations.iter().any(|o| o.tier == ObligationTier::Stage2Mir));
        assert!(report.obligations.iter().any(|o| o.tier == ObligationTier::BvSafety));
        assert!(report.obligations.iter().any(|o| o.tier == ObligationTier::LoopInduction));
        assert!(report.obligations.iter().all(|o| o.checked));
    }

    #[test]
    fn extract_fn_metadata_hashes_body_and_contract_independently() {
        let v1 = r#"
/// requires: lo <= hi
/// ensures: result >= lo && result <= hi
pub fn clamp(x: u64, lo: u64, hi: u64) -> u64 {
    if x < lo { lo } else if x > hi { hi } else { x }
}

/// requires: lo <= hi
/// ensures: result >= lo && result <= hi
pub fn clamped_add(a: u64, b: u64, lo: u64, hi: u64) -> u64 {
    clamp(a + b, lo, hi)
}
"#;
        // Same contract, refactored body!
        let v2_body_changed = r#"
/// requires: lo <= hi
/// ensures: result >= lo && result <= hi
pub fn clamp(x: u64, lo: u64, hi: u64) -> u64 {
    let mut r = x;
    if r < lo { r = lo; }
    if r > hi { r = hi; }
    r
}

/// requires: lo <= hi
/// ensures: result >= lo && result <= hi
pub fn clamped_add(a: u64, b: u64, lo: u64, hi: u64) -> u64 {
    clamp(a + b, lo, hi)
}
"#;
        // Same body, strengthened contract!
        let v3_contract_changed = r#"
/// requires: lo <= hi
/// ensures: result >= lo && result <= hi
/// ensures: result == min(max(x, lo), hi)
pub fn clamp(x: u64, lo: u64, hi: u64) -> u64 {
    if x < lo { lo } else if x > hi { hi } else { x }
}
"#;

        let m1 = extract_rust_fn_metadata(v1).expect("m1");
        let m2 = extract_rust_fn_metadata(v2_body_changed).expect("m2");
        let m3 = extract_rust_fn_metadata(v3_contract_changed).expect("m3");

        let c1 = m1.iter().find(|m| m.name == "clamp").unwrap();
        let c2 = m2.iter().find(|m| m.name == "clamp").unwrap();
        let c3 = m3.iter().find(|m| m.name == "clamp").unwrap();

        assert_ne!(c1.body_hash, c2.body_hash, "body edit must change body_hash");
        assert_eq!(
            c1.contract_hash, c2.contract_hash,
            "body-only edit must keep contract_hash stable"
        );
        assert_eq!(c1.body_hash, c3.body_hash, "contract-only edit must keep body_hash stable");
        assert_ne!(
            c1.contract_hash, c3.contract_hash,
            "contract edit must change contract_hash"
        );

        let ca1 = m1.iter().find(|m| m.name == "clamped_add").unwrap();
        let ca2 = m2.iter().find(|m| m.name == "clamped_add").unwrap();
        assert_eq!(ca1.callees, vec!["clamp".to_string()]);
        assert_eq!(
            ca1.body_hash, ca2.body_hash,
            "editing an earlier function must not perturb a later function's body_hash"
        );
        assert_eq!(
            ca1.contract_hash, ca2.contract_hash,
            "editing an earlier function must not perturb a later function's contract_hash"
        );
    }

    #[test]
    fn pure_contract_safe_sub_and_fail_closed_refusals() {
        let safe_sub_src = r#"
/// ensures: a >= b => result + b == a
/// ensures: a < b => result == 0
pub fn safe_sub(a: u64, b: u64) -> u64 {
    if a >= b {
        a - b
    } else {
        0
    }
}
"#;
        let report = verify_rust_functions(safe_sub_src);
        assert!(report.all_proven, "safe_sub must prove: {report:#?}");
        assert!(report.obligations.iter().all(|o| o.checked));

        // Recursive pure function must fail closed.
        let rec_src = r#"
/// ensures: result >= n
pub fn rec(n: u64) -> u64 {
    if n == 0 { 0 } else { rec(n - 1) + 1 }
}
"#;
        let rec_report = verify_rust_functions(rec_src);
        assert!(!rec_report.all_proven, "recursive pure function must fail closed");
        assert!(!rec_report.refusals.is_empty());

        // Extern FFI must fail closed.
        let ffi_src = r#"
extern "C" {
    fn external_side_effect(x: u64) -> u64;
}
"#;
        let ffi_report = verify_rust_functions(ffi_src);
        assert!(!ffi_report.all_proven, "extern FFI must fail closed");
        assert!(!ffi_report.refusals.is_empty());
    }

    #[test]
    fn unsafe_struct_invariant_routed_automatically() {
        let src = r#"
use core::mem::MaybeUninit;

/// invariant: self.len <= 8
/// invariant: forall i: i < self.len => self.init[i] == 1
pub struct FixedVec {
    buf: [MaybeUninit<u64>; 8],
    len: usize,
}

impl FixedVec {
    pub fn new() -> Self {
        Self {
            buf: [MaybeUninit::uninit(); 8],
            len: 0,
        }
    }

    pub fn push(&mut self, val: u64) -> bool {
        if self.len < 8 {
            self.buf[self.len].write(val);
            self.len += 1;
            true
        } else {
            false
        }
    }

    pub fn get(&self, idx: usize) -> Option<&u64> {
        if idx < self.len {
            Some(unsafe { self.buf[idx].assume_init_ref() })
        } else {
            None
        }
    }
}
"#;
        let report = verify_rust_functions(src);
        assert!(
            report.all_proven,
            "FixedVec MaybeUninit struct must prove: {report:#?}"
        );
        assert!(report.obligations.iter().any(|o| {
            o.tier == ObligationTier::UnsafeStruct
                && o.status == ObligationStatus::Proven
                && o.checked
        }));
    }

    #[test]
    fn incremental_early_cutoff_mir_effects_and_trust_report_integration() {
        let v1 = r#"
/// effects: pure
/// requires: lo <= hi
/// ensures: result >= lo && result <= hi
pub fn clamp(x: u64, lo: u64, hi: u64) -> u64 {
    if x < lo { lo } else if x > hi { hi } else { x }
}

/// effects: pure
/// requires: lo <= hi
/// ensures: result >= lo && result <= hi
pub fn clamped_sub(a: u64, b: u64, lo: u64, hi: u64) -> u64 {
    clamp(a.saturating_sub(b), lo, hi)
}
"#;
        // Edit clamp's body ONLY — contract and pure effects are unchanged -> early cutoff!
        let v2_body_only = r#"
/// effects: pure
/// requires: lo <= hi
/// ensures: result >= lo && result <= hi
pub fn clamp(x: u64, lo: u64, hi: u64) -> u64 {
    if x > hi { hi } else if x < lo { lo } else { x }
}

/// effects: pure
/// requires: lo <= hi
/// ensures: result >= lo && result <= hi
pub fn clamped_sub(a: u64, b: u64, lo: u64, hi: u64) -> u64 {
    clamp(a.saturating_sub(b), lo, hi)
}
"#;
        let mut cache = crate::proof_cache::ProofCache::new();
        let opts = RustFnVerifyOptions::default();
        let policy = crate::effect_mir::EffectPolicy::default();

        let r1 = verify_rust_functions_incremental(&mut cache, v1, &opts, Some(&policy));
        assert!(r1.all_clean, "v1 must be clean: {r1:#?}");
        assert_eq!(r1.invalidation.dirty_defs.len(), 2);

        let mut tr = crate::trust_report::TrustReport::new();
        tr.record_rust_fn_verify(&r1.report)
            .record_mir_effects(r1.effects.as_ref().expect("effects"))
            .record_proof_cache(&r1.cache_stats, crate::proof_cache::CacheMode::ZeroTrustReplay);
        assert!(tr.is_clean(), "TrustReport must be clean:\n{}", tr.render_text());

        // Body-only change to `clamp` must trigger early cutoff so `clamped_sub` stays clean!
        let r2 = verify_rust_functions_incremental(&mut cache, v2_body_only, &opts, Some(&policy));
        assert!(r2.all_clean, "v2 must be clean: {r2:#?}");
        assert_eq!(r2.invalidation.dirty_defs, vec!["clamp".to_string()]);
        assert_eq!(r2.invalidation.cutoff_defs, vec!["clamp".to_string()]);
        assert_eq!(r2.invalidation.clean_defs, vec!["clamped_sub".to_string()]);
    }
}
