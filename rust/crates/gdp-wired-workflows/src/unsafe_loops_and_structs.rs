//! Inductive `while`/`loop` `unsafe` safety verification and `struct` representation-invariant,
//! `MaybeUninit` initialization-bitmap, and panic/unwind safety verification.
//!
//! SOUNDNESS INVARIANT (zero solver trust):
//! - Part A (`check_rust_loop_safety`): every `SiteStatus::Proven` loop obligation is backed by a
//!   `gdp_wired_kernel` proof check (`check_laws` via `prove_machine_laws` / `infer_laws`, or
//!   `check_k_induction` via `prove_k_induction`), and every `SiteStatus::Broken` obligation with a
//!   counterexample trace is confirmed by concrete replay against `gdp_wired_ir::init_state` /
//!   `allowed` / `step_state` / `eval_law`.
//! - Part B (`verify_unsafe_struct_rust`): every `SiteStatus::Proven` constructor invariant,
//!   method preservation obligation, `MaybeUninit`/`get_unchecked`/`set_len` site, and
//!   panic/unwind-safety obligation is backed by `gdp_wired_kernel::check(&goal, &tree) == true`.
//! - Both verifiers fail closed: unsupported `unsafe` constructs (raw pointers, `transmute`,
//!   inline `asm!`, FFI, unions, mutable statics, unmodeled loop index updates) are recorded in
//!   `refusals`, preventing `all_proven` from ever becoming `true`.

use crate::authz::prove_machine_laws;
use crate::unsafe_safety::SiteStatus;
use gdp_wired_discover::{
    BmcOptions, InferOptions, find_bounded_run, infer_laws, minimize_run, prove_k_induction,
};
use gdp_wired_ir::{
    C, Counterexample, E, Env, Goal, Law, Machine, SAFE_MAX, Verdict, allowed, eval_law,
    init_state, search, step_state,
};
use gdp_wired_kernel::{Subst, check, check_laws, subst_c};
use gdp_wired_solver::{ProveOptions, ProveOutcome, grow};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use syn::{
    Attribute, BinOp, Block, Expr, ExprAssign, ExprBinary, ExprCall, ExprCast, ExprField, ExprIf,
    ExprIndex, ExprLit, ExprLoop, ExprMacro, ExprMethodCall, ExprPath, ExprReturn, ExprStruct,
    ExprUnary, ExprWhile, Fields, FnArg, GenericArgument, GenericParam, ImplItem, Item, Lit,
    Member, Meta, Pat, PathArguments, Stmt, Type, UnOp,
};

const CONSERVATIVE_U64_MAX: u64 = 1u64 << 50;
const MAX_STRUCT_PATHS: usize = 32;

// =================================================================================================
// Shared AST / Line-Location / Kernel-Goal Helpers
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
        for idx in self.cursor..self.lines.len() {
            if self.lines[idx].contains(&needle) {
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

    fn find_struct_line(&mut self, struct_ident: &str) -> usize {
        let needle = format!("struct {struct_ident}");
        for (idx, line) in self.lines.iter().enumerate() {
            if line.contains(&needle) {
                self.cursor = idx;
                return idx + 1;
            }
        }
        1
    }

    fn find_next(&mut self, needle: &str, start_line: usize) -> usize {
        let start_idx = start_line.saturating_sub(1).max(self.cursor);
        for idx in start_idx..self.lines.len() {
            if self.lines[idx].contains(needle) {
                self.cursor = idx;
                return idx + 1;
            }
        }
        let fallback_start = start_line.saturating_sub(1);
        for idx in fallback_start..self.lines.len() {
            if self.lines[idx].contains(needle) {
                return idx + 1;
            }
        }
        start_line.max(1)
    }

    /// Collect `// invariant: ...` and `// gdp: invariant: ...` comments immediately preceding
    /// `target_line` (1-indexed).
    fn leading_invariant_comments(&self, target_line: usize) -> Vec<String> {
        let mut out = Vec::new();
        if target_line <= 1 || target_line > self.lines.len() + 1 {
            return out;
        }
        let mut idx = target_line - 2;
        loop {
            let trimmed = self.lines[idx].trim();
            if let Some(rest) = strip_invariant_comment(trimmed) {
                out.push(rest.to_string());
            } else if trimmed.is_empty() || trimmed.starts_with("//") {
                // Skip adjacent blank or non-invariant comments right above the loop.
            } else {
                break;
            }
            if idx == 0 {
                break;
            }
            idx -= 1;
        }
        out.reverse();
        out
    }
}

fn strip_invariant_comment(line: &str) -> Option<&str> {
    let body = line
        .strip_prefix("///")
        .or_else(|| line.strip_prefix("//"))?
        .trim();
    if let Some(rest) = body.strip_prefix("gdp:") {
        let rest = rest.trim();
        rest.strip_prefix("invariant:").map(str::trim)
    } else {
        body.strip_prefix("invariant:").map(str::trim)
    }
}

fn extract_doc_directives(attrs: &[Attribute], keyword: &str) -> Vec<String> {
    let prefix_a = format!("{keyword}:");
    let prefix_b = format!("gdp: {keyword}:");
    let prefix_c = format!("gdp:{keyword}:");
    let mut out = Vec::new();
    for attr in attrs {
        if !attr.path().is_ident("doc") {
            continue;
        }
        if let Meta::NameValue(nv) = &attr.meta {
            if let Expr::Lit(ExprLit {
                lit: Lit::Str(ls), ..
            }) = &nv.value
            {
                let text = ls.value();
                for line in text.lines() {
                    let trimmed = line.trim();
                    if let Some(rest) = trimmed
                        .strip_prefix(&prefix_a)
                        .or_else(|| trimmed.strip_prefix(&prefix_b))
                        .or_else(|| trimmed.strip_prefix(&prefix_c))
                    {
                        let r = rest.trim();
                        if !r.is_empty() {
                            out.push(r.to_string());
                        }
                    }
                }
            }
        }
    }
    out
}

/// Prove a quantifier-free `Goal` (including map reads `E::Get` and `E::If`) via
/// `gdp_wired_solver::grow` and strictly verify every proof tree in `gdp_wired_kernel::check`.
fn prove_goal_checked(goal: &Goal) -> Verdict {
    let mut opts = ProveOptions::default();
    match grow(goal, &mut opts) {
        ProveOutcome::Proved { tree } => {
            if check(goal, &tree) {
                Verdict::proven_checked(None)
            } else {
                Verdict::failed(
                    Some(goal.name.clone()),
                    "unknown",
                    Some("gdp_wired_kernel::check rejected generated proof tree".into()),
                    None,
                )
            }
        }
        ProveOutcome::Sat { witness } => Verdict::failed(
            Some(goal.name.clone()),
            "sat",
            Some("obligation is satisfiable (counterexample witness found)".into()),
            Some(witness),
        ),
        ProveOutcome::Unknown { why } => {
            Verdict::failed(Some(goal.name.clone()), "unknown", Some(why), None)
        }
    }
}

fn strip_parens(mut expr: &Expr) -> &Expr {
    loop {
        match expr {
            Expr::Paren(p) => expr = &p.expr,
            Expr::Group(g) => expr = &g.expr,
            Expr::Unsafe(u) => {
                if let Some(single) = single_block_expr(&u.block) {
                    expr = single;
                } else {
                    return expr;
                }
            }
            _ => return expr,
        }
    }
}

fn strip_parens_and_deref(mut expr: &Expr) -> &Expr {
    loop {
        match expr {
            Expr::Paren(p) => expr = &p.expr,
            Expr::Group(g) => expr = &g.expr,
            Expr::Unary(ExprUnary {
                op: UnOp::Deref(_),
                expr: inner,
                ..
            }) => expr = inner,
            Expr::Reference(r) => expr = &r.expr,
            Expr::Unsafe(u) => {
                if let Some(single) = single_block_expr(&u.block) {
                    expr = single;
                } else {
                    return expr;
                }
            }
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

fn pat_is_mut(pat: &Pat) -> bool {
    match pat {
        Pat::Ident(pi) => pi.mutability.is_some(),
        Pat::Type(pt) => pat_is_mut(&pt.pat),
        _ => false,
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

fn macro_last_ident(mac: &syn::Macro) -> String {
    mac.path
        .segments
        .last()
        .map(|s| s.ident.to_string())
        .unwrap_or_default()
}

fn expr_diverges(expr: &Expr) -> bool {
    match strip_parens(expr) {
        Expr::Return(_) | Expr::Break(_) | Expr::Continue(_) => true,
        Expr::Macro(ExprMacro { mac, .. }) => matches!(
            macro_last_ident(mac).as_str(),
            "panic" | "unreachable" | "todo" | "unimplemented"
        ),
        Expr::Block(b) => block_unconditionally_diverges(&b.block),
        _ => false,
    }
}

fn block_unconditionally_diverges(block: &Block) -> bool {
    let Some(last) = block.stmts.last() else {
        return false;
    };
    match last {
        Stmt::Expr(e, _) => expr_diverges(e),
        Stmt::Macro(sm) => matches!(
            macro_last_ident(&sm.mac).as_str(),
            "panic" | "unreachable" | "todo" | "unimplemented"
        ),
        _ => false,
    }
}

fn block_is_unconditional_break(block: &Block) -> bool {
    let Some(last) = block.stmts.last() else {
        return false;
    };
    matches!(last, Stmt::Expr(Expr::Break(_), _))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UnsignedType {
    U8,
    U16,
    U32,
    U64OrUsize,
}

impl UnsignedType {
    fn from_ident(name: &str) -> Option<Self> {
        match name {
            "u8" => Some(Self::U8),
            "u16" => Some(Self::U16),
            "u32" => Some(Self::U32),
            "u64" | "usize" => Some(Self::U64OrUsize),
            _ => None,
        }
    }

    fn max_val(self) -> u64 {
        match self {
            Self::U8 => u8::MAX as u64,
            Self::U16 => u16::MAX as u64,
            Self::U32 => u32::MAX as u64,
            Self::U64OrUsize => CONSERVATIVE_U64_MAX,
        }
    }

    fn exact_upper_bound(self) -> Option<u64> {
        match self {
            Self::U8 => Some(u8::MAX as u64),
            Self::U16 => Some(u16::MAX as u64),
            Self::U32 => Some(u32::MAX as u64),
            Self::U64OrUsize => None,
        }
    }
}

enum SimpleType {
    Unsigned(UnsignedType),
    Slice { fixed_len: Option<u64> },
    Bool,
    RawPtr,
    Other,
}

fn classify_simple_type(ty: &Type) -> SimpleType {
    match ty {
        Type::Ptr(_) => SimpleType::RawPtr,
        Type::Path(tp) => {
            let Some(seg) = tp.path.segments.last() else {
                return SimpleType::Other;
            };
            let name = seg.ident.to_string();
            if name == "bool" {
                return SimpleType::Bool;
            }
            if let Some(ut) = UnsignedType::from_ident(&name) {
                return SimpleType::Unsigned(ut);
            }
            if name == "Vec" {
                return SimpleType::Slice { fixed_len: None };
            }
            if name == "Box" {
                if let PathArguments::AngleBracketed(ab) = &seg.arguments {
                    if let Some(GenericArgument::Type(Type::Slice(_))) = ab.args.first() {
                        return SimpleType::Slice { fixed_len: None };
                    }
                }
            }
            SimpleType::Other
        }
        Type::Slice(_) => SimpleType::Slice { fixed_len: None },
        Type::Array(arr) => {
            let fixed_len = match &arr.len {
                Expr::Lit(ExprLit {
                    lit: Lit::Int(li), ..
                }) => li.base10_parse::<u64>().ok(),
                _ => None,
            };
            SimpleType::Slice { fixed_len }
        }
        Type::Reference(tr) => match tr.elem.as_ref() {
            Type::Slice(_) => SimpleType::Slice { fixed_len: None },
            Type::Array(arr) => {
                let fixed_len = match &arr.len {
                    Expr::Lit(ExprLit {
                        lit: Lit::Int(li), ..
                    }) => li.base10_parse::<u64>().ok(),
                    _ => None,
                };
                SimpleType::Slice { fixed_len }
            }
            inner => classify_simple_type(inner),
        },
        Type::Group(g) => classify_simple_type(&g.elem),
        Type::Paren(p) => classify_simple_type(&p.elem),
        _ => SimpleType::Other,
    }
}

fn type_contains_raw_ptr(ty: &Type) -> bool {
    match ty {
        Type::Ptr(_) => true,
        Type::Reference(r) => type_contains_raw_ptr(&r.elem),
        Type::Slice(s) => type_contains_raw_ptr(&s.elem),
        Type::Array(a) => type_contains_raw_ptr(&a.elem),
        Type::Tuple(t) => t.elems.iter().any(type_contains_raw_ptr),
        Type::Group(g) => type_contains_raw_ptr(&g.elem),
        Type::Paren(p) => type_contains_raw_ptr(&p.elem),
        Type::Path(tp) => tp.path.segments.iter().any(|seg| {
            let n = seg.ident.to_string();
            if matches!(n.as_str(), "NonNull") {
                return true;
            }
            if let PathArguments::AngleBracketed(ab) = &seg.arguments {
                ab.args.iter().any(|arg| match arg {
                    GenericArgument::Type(inner) => type_contains_raw_ptr(inner),
                    _ => false,
                })
            } else {
                false
            }
        }),
        _ => false,
    }
}

fn scan_forbidden_constructs_block(block: &Block, context: &str, refusals: &mut Vec<String>) {
    use syn::visit::{self, Visit};
    struct Scanner<'a> {
        context: &'a str,
        refusals: &'a mut Vec<String>,
    }
    impl<'ast> Visit<'ast> for Scanner<'_> {
        fn visit_type(&mut self, ty: &'ast Type) {
            if matches!(ty, Type::Ptr(_)) {
                push_unique_refusal(
                    self.refusals,
                    format!("`{}` uses a raw pointer type (refused fail-closed)", self.context),
                );
            }
            visit::visit_type(self, ty);
        }
        fn visit_expr_cast(&mut self, c: &'ast ExprCast) {
            if type_contains_raw_ptr(&c.ty) {
                push_unique_refusal(
                    self.refusals,
                    format!("`{}` casts to a raw pointer (refused fail-closed)", self.context),
                );
            }
            visit::visit_expr_cast(self, c);
        }
        fn visit_expr_call(&mut self, c: &'ast ExprCall) {
            if let Expr::Path(p) = strip_parens(&c.func) {
                let full = path_to_string(p);
                let last = path_last_ident(p).unwrap_or_default();
                if matches!(
                    last.as_str(),
                    "transmute"
                        | "transmute_copy"
                        | "from_raw_parts"
                        | "from_raw_parts_mut"
                        | "copy_nonoverlapping"
                ) || full.contains("ptr::read")
                    || full.contains("ptr::write")
                    || full.contains("ptr::copy")
                    || full.contains("ptr::offset")
                    || full.contains("ptr::add")
                    || full.contains("ptr::sub")
                {
                    push_unique_refusal(
                        self.refusals,
                        format!(
                            "`{}` invokes unsupported low-level unsafe primitive `{full}` (refused fail-closed)",
                            self.context
                        ),
                    );
                }
            }
            visit::visit_expr_call(self, c);
        }
        fn visit_expr_method_call(&mut self, mc: &'ast ExprMethodCall) {
            let m = mc.method.to_string();
            if matches!(m.as_str(), "as_ptr" | "as_mut_ptr" | "offset" | "byte_add" | "byte_sub") {
                push_unique_refusal(
                    self.refusals,
                    format!(
                        "`{}` calls raw pointer method `.{m}()` (refused fail-closed)",
                        self.context
                    ),
                );
            }
            visit::visit_expr_method_call(self, mc);
        }
        fn visit_macro(&mut self, mac: &'ast syn::Macro) {
            let name = macro_last_ident(mac);
            if matches!(name.as_str(), "asm" | "global_asm" | "naked_asm") {
                push_unique_refusal(
                    self.refusals,
                    format!(
                        "`{}` uses inline assembly `{name}!` (refused fail-closed)",
                        self.context
                    ),
                );
            }
            visit::visit_macro(self, mac);
        }
        fn visit_item_foreign_mod(&mut self, _: &'ast syn::ItemForeignMod) {
            push_unique_refusal(
                self.refusals,
                format!("`{}` contains an extern FFI block (refused fail-closed)", self.context),
            );
        }
        fn visit_item_union(&mut self, u: &'ast syn::ItemUnion) {
            push_unique_refusal(
                self.refusals,
                format!(
                    "`{}` declares union `{}` (refused fail-closed)",
                    self.context, u.ident
                ),
            );
        }
    }
    let mut s = Scanner { context, refusals };
    s.visit_block(block);
}

fn push_unique_refusal(refusals: &mut Vec<String>, msg: String) {
    if !refusals.contains(&msg) {
        refusals.push(msg);
    }
}

fn is_true_cond(c: &C) -> bool {
    matches!(c, C::And { xs } if xs.is_empty())
}

fn and_conds(cs: Vec<C>) -> C {
    let mut flat = Vec::new();
    for c in cs {
        if is_true_cond(&c) {
            continue;
        }
        match c {
            C::And { xs } => flat.extend(xs),
            other => flat.push(other),
        }
    }
    match flat.len() {
        0 => C::true_c(),
        1 => flat.pop().unwrap(),
        _ => C::and(flat),
    }
}

fn collect_vars_e(e: &E, out: &mut BTreeSet<String>) {
    match e {
        E::Var { name } => {
            out.insert(name.clone());
        }
        E::Const { .. } => {}
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            collect_vars_e(a, out);
            collect_vars_e(b, out);
        }
        E::Mul { a, .. } | E::Proj { a, .. } | E::Get { key: a, .. } => collect_vars_e(a, out),
        E::If { c, then, els } => {
            collect_vars_c(c, out);
            collect_vars_e(then, out);
            collect_vars_e(els, out);
        }
    }
}

fn collect_vars_c(c: &C, out: &mut BTreeSet<String>) {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            collect_vars_e(a, out);
            collect_vars_e(b, out);
        }
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                collect_vars_c(x, out);
            }
        }
        C::Not { x } => collect_vars_c(x, out),
        C::Flag { .. } => {}
        C::All { c, .. } => collect_vars_c(c, out),
    }
}

/// Collect all subtraction guards `a >= b` appearing in an `E` expression so natural monus
/// cannot mask unsigned underflow.
fn collect_sub_guards_e(e: &E, out: &mut Vec<C>) {
    match e {
        E::Var { .. } | E::Const { .. } => {}
        E::Sub { a, b } => {
            collect_sub_guards_e(a, out);
            collect_sub_guards_e(b, out);
            out.push(C::le((**b).clone(), (**a).clone()));
        }
        E::Add { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            collect_sub_guards_e(a, out);
            collect_sub_guards_e(b, out);
        }
        E::Mul { a, .. } | E::Proj { a, .. } | E::Get { key: a, .. } => {
            collect_sub_guards_e(a, out);
        }
        E::If { c, then, els } => {
            collect_sub_guards_c(c, out);
            collect_sub_guards_e(then, out);
            collect_sub_guards_e(els, out);
        }
    }
}

fn collect_sub_guards_c(c: &C, out: &mut Vec<C>) {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            collect_sub_guards_e(a, out);
            collect_sub_guards_e(b, out);
        }
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                collect_sub_guards_c(x, out);
            }
        }
        C::Not { x } => collect_sub_guards_c(x, out),
        C::Flag { .. } => {}
        C::All { c, .. } => collect_sub_guards_c(c, out),
    }
}

// =================================================================================================
// PART A: Inductive `while` / `loop` `unsafe` Safety Verifier (`check_rust_loop_safety`)
// =================================================================================================

/// Category of an `unsafe` / index / arithmetic safety obligation inside a Rust `while` or `loop`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum LoopSiteKind {
    LoopGetUnchecked,
    LoopSliceIndex,
    LoopUncheckedArith { op: String },
    LoopDivOrRemByZero,
}

/// Verification result for a single safety site extracted from a `while` or `loop`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LoopObligationResult {
    pub id: String,
    pub function: String,
    pub span_line: usize,
    pub kind: LoopSiteKind,
    pub status: SiteStatus,
    pub inferred_invariants: Vec<String>,
    pub verdict: Option<Verdict>,
    pub counterexample_trace: Option<Vec<BTreeMap<String, u64>>>,
    pub description: String,
}

/// Aggregate report returned by [`check_rust_loop_safety`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LoopSafetyReport {
    pub functions_analyzed: Vec<String>,
    pub results: Vec<LoopObligationResult>,
    pub refusals: Vec<String>,
    pub assumptions: Vec<String>,
    pub all_proven: bool,
}

/// Explicit soundness assumptions attached to every [`LoopSafetyReport`].
pub fn loop_safety_assumptions() -> Vec<String> {
    vec![
        "Natural-number index & length model (assumption): Tracked slice lengths and unsigned loop indices (`usize`/`u64`/`u32`/`u16`/`u8`) are modeled as exact natural numbers (`>= 0`, within safe integer domain `<= 2^53 - 1`); subtraction in index expressions emits explicit non-underflow obligations (`lhs >= rhs`), and integer floor division by constant `k >= 1` is encoded exactly in linear integer arithmetic (`k * q <= num <= k * q + k - 1`).".into(),
        "Borrowing, aliasing & sequential execution (assumption): Safe slice references (`&[T]`, `&mut [T]`, `[T; N]`) satisfy Rust's borrow-checker validity and non-aliasing guarantees with no concurrent or interior-mutable mutation of slice lengths or loop-control indices.".into(),
        "Zero-solver-trust inductive kernel verification (checked): Every `while`/`loop` is lowered into a `gdp_wired_ir::Machine`; `SiteStatus::Proven` is issued only when `gdp_wired_kernel::check_laws` (via direct 1-induction or Houdini invariant discovery) or `gdp_wired_kernel::check_k_induction` accepts the proof certificate. Every `SiteStatus::Broken` counterexample trace is concretely replayed against `gdp_wired_ir::{init_state, allowed, step_state, eval_law}`.".into(),
        "Fail-closed AST & abstraction scope (checked): Raw pointers, `transmute`, inline `asm!`, FFI `extern` blocks/ABIs, unions, mutable statics, and loops whose index/control variables have unmodeled updates are explicitly refused in `refusals` rather than approximated.".into(),
    ]
}

#[derive(Clone, Debug)]
struct PreLoopEnv {
    /// Machine parameter names (slice lengths and immutable scalar params).
    params: Vec<String>,
    /// Mapping from Rust slice variable name -> length parameter name (e.g. `arr` -> `arr_len`).
    slice_lens: BTreeMap<String, String>,
    /// Preconditions over `params`.
    pre_conds: Vec<C>,
    /// Known scalar expressions for immutable locals/params (in terms of `params`).
    immutable_exprs: BTreeMap<String, E>,
    /// Mutable locals declared before the loop with their current initial expression (over `params`).
    mutable_inits: BTreeMap<String, Option<E>>,
    /// Unsigned integer type of each variable when known.
    var_types: BTreeMap<String, UnsignedType>,
    /// Boolean parameter/local variable names (encoded 0/1).
    bool_vars: BTreeSet<String>,
}

impl PreLoopEnv {
    fn new() -> Self {
        Self {
            params: Vec::new(),
            slice_lens: BTreeMap::new(),
            pre_conds: Vec::new(),
            immutable_exprs: BTreeMap::new(),
            mutable_inits: BTreeMap::new(),
            var_types: BTreeMap::new(),
            bool_vars: BTreeSet::new(),
        }
    }

    fn add_param(&mut self, name: String) {
        if !self.params.contains(&name) {
            self.params.push(name);
        }
    }

    fn eval_e(&self, expr: &Expr) -> Option<E> {
        match strip_parens(expr) {
            Expr::Lit(ExprLit {
                lit: Lit::Int(li), ..
            }) => {
                let v = li.base10_parse::<u64>().ok()?;
                if v <= SAFE_MAX as u64 {
                    Some(E::konst(v))
                } else {
                    None
                }
            }
            Expr::Lit(ExprLit {
                lit: Lit::Bool(lb), ..
            }) => Some(E::konst(u64::from(lb.value))),
            Expr::Path(p) => {
                let name = path_last_ident(p)?;
                if let Some(opt_e) = self.mutable_inits.get(&name) {
                    opt_e.clone()
                } else if let Some(e) = self.immutable_exprs.get(&name) {
                    Some(e.clone())
                } else if self.params.contains(&name) {
                    Some(E::var(name))
                } else {
                    None
                }
            }
            Expr::MethodCall(mc) if mc.method == "len" && mc.args.is_empty() => {
                let recv = match strip_parens_and_deref(&mc.receiver) {
                    Expr::Path(p) => path_last_ident(p)?,
                    _ => return None,
                };
                self.slice_lens.get(&recv).map(|lp| E::var(lp.clone()))
            }
            Expr::Binary(b) => {
                let l = self.eval_e(&b.left)?;
                let r = self.eval_e(&b.right)?;
                match b.op {
                    BinOp::Add(_) => Some(E::add(l, r)),
                    BinOp::Sub(_) => Some(E::sub(l, r)),
                    BinOp::Mul(_) => match (&l, &r) {
                        (E::Const { value }, rhs) => Some(E::mul(*value, rhs.clone())),
                        (lhs, E::Const { value }) => Some(E::mul(*value, lhs.clone())),
                        _ => None,
                    },
                    _ => None,
                }
            }
            Expr::Cast(c) => self.eval_e(&c.expr),
            _ => None,
        }
    }

    fn eval_c(&self, expr: &Expr) -> Option<C> {
        match strip_parens(expr) {
            Expr::Lit(ExprLit {
                lit: Lit::Bool(lb), ..
            }) => Some(if lb.value { C::true_c() } else { C::false_c() }),
            Expr::Unary(ExprUnary {
                op: UnOp::Not(_),
                expr: inner,
                ..
            }) => Some(C::not(self.eval_c(inner)?)),
            Expr::MethodCall(mc) if mc.method == "is_empty" && mc.args.is_empty() => {
                let recv = match strip_parens_and_deref(&mc.receiver) {
                    Expr::Path(p) => path_last_ident(p)?,
                    _ => return None,
                };
                let lp = self.slice_lens.get(&recv)?;
                Some(C::eq(E::var(lp.clone()), E::konst(0)))
            }
            Expr::Path(p) => {
                let name = path_last_ident(p)?;
                if self.bool_vars.contains(&name) {
                    let e = self.eval_e(expr)?;
                    Some(C::eq(e, E::konst(1)))
                } else {
                    None
                }
            }
            Expr::Binary(b) => match b.op {
                BinOp::And(_) => Some(C::and(vec![
                    self.eval_c(&b.left)?,
                    self.eval_c(&b.right)?,
                ])),
                BinOp::Or(_) => Some(C::or(vec![
                    self.eval_c(&b.left)?,
                    self.eval_c(&b.right)?,
                ])),
                BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_) | BinOp::Eq(_)
                | BinOp::Ne(_) => {
                    let l = self.eval_e(&b.left)?;
                    let r = self.eval_e(&b.right)?;
                    Some(match b.op {
                        BinOp::Lt(_) => C::lt(l, r),
                        BinOp::Le(_) => C::le(l, r),
                        BinOp::Gt(_) => C::lt(r, l),
                        BinOp::Ge(_) => C::le(r, l),
                        BinOp::Eq(_) => C::eq(l, r),
                        BinOp::Ne(_) => C::not(C::eq(l, r)),
                        _ => unreachable!(),
                    })
                }
                _ => None,
            },
            _ => None,
        }
    }
}

/// Extracted safety obligation site inside a loop body.
#[derive(Clone, Debug)]
struct ExtractedLoopSite {
    kind: LoopSiteKind,
    span_line: usize,
    path_cond: C,
    safe_cond: C,
    description: String,
    /// Names of loop-body / loop-carried variables referenced in `path_cond` or `safe_cond`.
    referenced_vars: BTreeSet<String>,
}

/// Symbolic state while lowering one iteration of a `while`/`loop` body.
struct LoopBodyLowerer<'a, 'src> {
    pre: &'a PreLoopEnv,
    /// Variables treated as loop-carried state variables (names in `Machine.state`).
    state_vars: BTreeSet<String>,
    /// Extra nondeterministic / division inputs added to the `Machine`.
    inputs: Vec<String>,
    /// Extra `assume` constraints on `inputs` (over `params`, `state_vars`, `inputs`, and `gdp_step`).
    assumes: Vec<C>,
    /// Current SSA values for loop-carried state vars and loop-local immutable/mutable bindings.
    env: BTreeMap<String, Option<E>>,
    /// Variables that received an unmodeled update inside the loop body.
    unmodeled_vars: BTreeSet<String>,
    /// Whether any branch inside the loop body executes `break` or `return`.
    has_early_exit: bool,
    /// Current symbolic `exited` expression (`0` = still looping, `1` = exited).
    exited_expr: E,
    /// Extracted unsafe/index/arith/div sites in the loop body.
    sites: Vec<ExtractedLoopSite>,
    /// Refusals encountered while lowering this loop.
    refusals: Vec<String>,
    fn_name: &'a str,
    loop_line: usize,
    locator: &'a mut LineLocator<'src>,
    div_counter: usize,
    branch_counter: usize,
}

impl<'a, 'src> LoopBodyLowerer<'a, 'src> {
    fn fresh_div_input(&mut self) -> String {
        let n = format!("gdp_div_{}", self.div_counter);
        self.div_counter += 1;
        self.inputs.push(n.clone());
        n
    }

    fn fresh_branch_input(&mut self) -> String {
        let n = format!("gdp_branch_{}", self.branch_counter);
        self.branch_counter += 1;
        self.inputs.push(n.clone());
        self.assumes.push(C::le(E::var(n.clone()), E::konst(1)));
        n
    }

    fn lookup_var(&self, name: &str) -> Option<E> {
        if let Some(opt) = self.env.get(name) {
            opt.clone()
        } else if self.state_vars.contains(name) {
            Some(E::var(name.to_string()))
        } else if let Some(e) = self.pre.immutable_exprs.get(name) {
            Some(e.clone())
        } else if let Some(Some(e)) = self.pre.mutable_inits.get(name) {
            Some(e.clone())
        } else if self.pre.params.contains(&name.to_string()) {
            Some(E::var(name.to_string()))
        } else {
            None
        }
    }

    fn slice_len_var(&self, recv: &Expr) -> Option<String> {
        match strip_parens_and_deref(recv) {
            Expr::Path(p) => {
                let name = path_last_ident(p)?;
                self.pre.slice_lens.get(&name).cloned()
            }
            _ => None,
        }
    }

    fn infer_unsigned_type(&self, expr: &Expr) -> UnsignedType {
        match strip_parens(expr) {
            Expr::Path(p) => path_last_ident(p)
                .and_then(|n| self.pre.var_types.get(&n).copied())
                .unwrap_or(UnsignedType::U64OrUsize),
            Expr::Binary(b) => self.infer_unsigned_type(&b.left),
            _ => UnsignedType::U64OrUsize,
        }
    }

    /// Lower an expression to `E`, also scanning for unsafe sites and encoding constant integer
    /// division `num / k` in exact linear integer arithmetic!
    fn lower_expr(&mut self, expr: &Expr, path_cond: &C) -> Option<E> {
        match strip_parens(expr) {
            Expr::Lit(ExprLit {
                lit: Lit::Int(li), ..
            }) => {
                let v = li.base10_parse::<u64>().ok()?;
                if v <= SAFE_MAX as u64 {
                    Some(E::konst(v))
                } else {
                    None
                }
            }
            Expr::Lit(ExprLit {
                lit: Lit::Bool(lb), ..
            }) => Some(E::konst(u64::from(lb.value))),
            Expr::Path(p) => {
                let name = path_last_ident(p)?;
                self.lookup_var(&name)
            }
            Expr::Unary(u) => match u.op {
                UnOp::Deref(_) => {
                    // Inspect inner expression for unsafe sites (e.g. `*arr.get_unchecked(i)`),
                    // element value itself is unmodeled.
                    let _ = self.lower_expr(&u.expr, path_cond);
                    None
                }
                _ => {
                    let _ = self.lower_expr(&u.expr, path_cond);
                    None
                }
            },
            Expr::Reference(r) => self.lower_expr(&r.expr, path_cond),
            Expr::Cast(c) => self.lower_expr(&c.expr, path_cond),
            Expr::Unsafe(u) => {
                if let Some(single) = single_block_expr(&u.block) {
                    self.lower_expr(single, path_cond)
                } else {
                    self.lower_block_stmts(&u.block.stmts, path_cond);
                    None
                }
            }
            Expr::Block(b) => {
                if let Some(single) = single_block_expr(&b.block) {
                    self.lower_expr(single, path_cond)
                } else {
                    self.lower_block_stmts(&b.block.stmts, path_cond);
                    None
                }
            }
            Expr::Index(idx) => {
                let idx_e = self.lower_expr(&idx.index, path_cond);
                let slice_len = self.slice_len_var(&idx.expr);
                if let Some(len_var) = slice_len {
                    let span_line = self.locator.find_next("[", self.loop_line);
                    if let Some(ie) = idx_e {
                        let mut guards = Vec::new();
                        collect_sub_guards_e(&ie, &mut guards);
                        guards.push(C::lt(ie, E::var(len_var.clone())));
                        let safe = and_conds(guards);
                        let mut refs = BTreeSet::new();
                        collect_vars_c(path_cond, &mut refs);
                        collect_vars_c(&safe, &mut refs);
                        self.sites.push(ExtractedLoopSite {
                            kind: LoopSiteKind::LoopSliceIndex,
                            span_line,
                            path_cond: path_cond.clone(),
                            safe_cond: safe,
                            description: format!("loop slice index must satisfy idx < {len_var}"),
                            referenced_vars: refs,
                        });
                    } else {
                        push_unique_refusal(
                            &mut self.refusals,
                            format!(
                                "function `{}` has a loop slice index with unmodeled index expression (refused fail-closed)",
                                self.fn_name
                            ),
                        );
                    }
                }
                None
            }
            Expr::MethodCall(mc) => {
                let m = mc.method.to_string();
                match m.as_str() {
                    "len" if mc.args.is_empty() => {
                        let len_var = self.slice_len_var(&mc.receiver)?;
                        Some(E::var(len_var))
                    }
                    "get_unchecked" | "get_unchecked_mut" if mc.args.len() == 1 => {
                        let idx_e = self.lower_expr(&mc.args[0], path_cond);
                        let slice_len = self.slice_len_var(&mc.receiver);
                        let span_line = self.locator.find_next(&m, self.loop_line);
                        match (slice_len, idx_e) {
                            (Some(len_var), Some(ie)) => {
                                let mut guards = Vec::new();
                                collect_sub_guards_e(&ie, &mut guards);
                                guards.push(C::lt(ie, E::var(len_var.clone())));
                                let safe = and_conds(guards);
                                let mut refs = BTreeSet::new();
                                collect_vars_c(path_cond, &mut refs);
                                collect_vars_c(&safe, &mut refs);
                                self.sites.push(ExtractedLoopSite {
                                    kind: LoopSiteKind::LoopGetUnchecked,
                                    span_line,
                                    path_cond: path_cond.clone(),
                                    safe_cond: safe,
                                    description: format!(
                                        "loop `.{m}(idx)` must satisfy idx < {len_var}"
                                    ),
                                    referenced_vars: refs,
                                });
                            }
                            _ => {
                                push_unique_refusal(
                                    &mut self.refusals,
                                    format!(
                                        "function `{}` calls `.{m}` in a loop with untracked slice or index expression (refused fail-closed)",
                                        self.fn_name
                                    ),
                                );
                            }
                        }
                        None
                    }
                    "unchecked_add" | "unchecked_sub" | "unchecked_mul" if mc.args.len() == 1 => {
                        let op = m.strip_prefix("unchecked_").unwrap().to_string();
                        let a_e = self.lower_expr(&mc.receiver, path_cond);
                        let b_e = self.lower_expr(&mc.args[0], path_cond);
                        let ty = self.infer_unsigned_type(&mc.receiver);
                        let span_line = self.locator.find_next(&m, self.loop_line);
                        if let (Some(a), Some(b)) = (a_e, b_e) {
                            let (safe, res) = match op.as_str() {
                                "add" => (
                                    C::le(E::add(a.clone(), b.clone()), E::konst(ty.max_val())),
                                    Some(E::add(a, b)),
                                ),
                                "sub" => (C::le(b.clone(), a.clone()), Some(E::sub(a, b))),
                                "mul" => {
                                    let prod = match (&a, &b) {
                                        (E::Const { value }, rhs) => Some(E::mul(*value, rhs.clone())),
                                        (lhs, E::Const { value }) => Some(E::mul(*value, lhs.clone())),
                                        _ => Some(E::prod(a.clone(), b.clone())),
                                    };
                                    let safe = C::le(
                                        prod.clone().unwrap(),
                                        E::konst(ty.max_val()),
                                    );
                                    (safe, prod)
                                }
                                _ => return None,
                            };
                            let mut refs = BTreeSet::new();
                            collect_vars_c(path_cond, &mut refs);
                            collect_vars_c(&safe, &mut refs);
                            self.sites.push(ExtractedLoopSite {
                                kind: LoopSiteKind::LoopUncheckedArith { op: op.clone() },
                                span_line,
                                path_cond: path_cond.clone(),
                                safe_cond: safe,
                                description: format!(
                                    "loop `.unchecked_{op}` must not overflow or underflow"
                                ),
                                referenced_vars: refs,
                            });
                            res
                        } else {
                            push_unique_refusal(
                                &mut self.refusals,
                                format!(
                                    "function `{}` calls `.{m}` in a loop with unmodeled operands (refused fail-closed)",
                                    self.fn_name
                                ),
                            );
                            None
                        }
                    }
                    "saturating_sub" if mc.args.len() == 1 => {
                        let a = self.lower_expr(&mc.receiver, path_cond)?;
                        let b = self.lower_expr(&mc.args[0], path_cond)?;
                        Some(E::sub(a, b))
                    }
                    "min" if mc.args.len() == 1 => {
                        let a = self.lower_expr(&mc.receiver, path_cond)?;
                        let b = self.lower_expr(&mc.args[0], path_cond)?;
                        Some(E::min(a, b))
                    }
                    "max" if mc.args.len() == 1 => {
                        let a = self.lower_expr(&mc.receiver, path_cond)?;
                        let b = self.lower_expr(&mc.args[0], path_cond)?;
                        Some(E::max(a, b))
                    }
                    _ => {
                        // Still scan receiver & args for nested unsafe sites!
                        let _ = self.lower_expr(&mc.receiver, path_cond);
                        for arg in &mc.args {
                            let _ = self.lower_expr(arg, path_cond);
                        }
                        None
                    }
                }
            }
            Expr::Binary(b) => {
                let lhs = self.lower_expr(&b.left, path_cond);
                let rhs = self.lower_expr(&b.right, path_cond);
                match b.op {
                    BinOp::Add(_) => Some(E::add(lhs?, rhs?)),
                    BinOp::Sub(_) => Some(E::sub(lhs?, rhs?)),
                    BinOp::Mul(_) => match (lhs?, rhs?) {
                        (E::Const { value }, r) => Some(E::mul(value, r)),
                        (l, E::Const { value }) => Some(E::mul(value, l)),
                        _ => None,
                    },
                    BinOp::Div(_) | BinOp::Rem(_) => {
                        let is_div = matches!(b.op, BinOp::Div(_));
                        let op_str = if is_div { "/" } else { "%" };
                        let span_line = self.locator.find_next(op_str, self.loop_line);
                        if let Some(d_e) = rhs.clone() {
                            // Emit division-by-zero safety obligation unless divisor is a positive literal.
                            let is_nonzero_const =
                                matches!(d_e, E::Const { value } if value > 0);
                            if !is_nonzero_const {
                                let safe = C::lt(E::konst(0), d_e.clone());
                                let mut refs = BTreeSet::new();
                                collect_vars_c(path_cond, &mut refs);
                                collect_vars_c(&safe, &mut refs);
                                self.sites.push(ExtractedLoopSite {
                                    kind: LoopSiteKind::LoopDivOrRemByZero,
                                    span_line,
                                    path_cond: path_cond.clone(),
                                    safe_cond: safe,
                                    description: format!(
                                        "loop division/remainder `{op_str}` divisor must be non-zero"
                                    ),
                                    referenced_vars: refs,
                                });
                            }
                            // Exact QF_LIA encoding for integer floor division by constant `k >= 1`
                            // (e.g., `(hi - lo) / 2` in binary search!).
                            if is_div {
                                if let (Some(num), E::Const { value: k }) = (lhs, d_e) {
                                    if k == 1 {
                                        return Some(num);
                                    }
                                    if k >= 2 {
                                        let q_name = self.fresh_div_input();
                                        let q = E::var(q_name);
                                        let active = and_conds(vec![
                                            C::flag("gdp_step"),
                                            path_cond.clone(),
                                        ]);
                                        if let E::Sub { a: hi, b: lo } = &num {
                                            // Pure linear form avoiding E::Sub term columns:
                                            // active && lo <= hi => k*q + lo <= hi <= k*q + lo + (k - 1)
                                            // active && hi < lo  => q == 0
                                            let kq_plus_lo =
                                                E::add(E::mul(k, q.clone()), (**lo).clone());
                                            let in_bounds = C::and(vec![
                                                C::le(kq_plus_lo.clone(), (**hi).clone()),
                                                C::le(
                                                    (**hi).clone(),
                                                    E::add(kq_plus_lo, E::konst(k - 1)),
                                                ),
                                            ]);
                                            self.assumes.push(C::implies(
                                                and_conds(vec![
                                                    active.clone(),
                                                    C::le((**lo).clone(), (**hi).clone()),
                                                ]),
                                                in_bounds,
                                            ));
                                            self.assumes.push(C::implies(
                                                and_conds(vec![
                                                    active,
                                                    C::lt((**hi).clone(), (**lo).clone()),
                                                ]),
                                                C::eq(q.clone(), E::konst(0)),
                                            ));
                                        } else {
                                            let kq = E::mul(k, q.clone());
                                            let in_bounds = C::and(vec![
                                                C::le(kq.clone(), num.clone()),
                                                C::le(num, E::add(kq, E::konst(k - 1))),
                                            ]);
                                            self.assumes.push(C::implies(active, in_bounds));
                                        }
                                        return Some(q);
                                    }
                                }
                            }
                        } else {
                            push_unique_refusal(
                                &mut self.refusals,
                                format!(
                                    "function `{}` performs `{op_str}` in a loop with unmodeled divisor (refused fail-closed)",
                                    self.fn_name
                                ),
                            );
                        }
                        None
                    }
                    _ => None,
                }
            }
            Expr::Call(c) => {
                for arg in &c.args {
                    let _ = self.lower_expr(arg, path_cond);
                }
                None
            }
            Expr::Tuple(t) => {
                for elem in &t.elems {
                    let _ = self.lower_expr(elem, path_cond);
                }
                None
            }
            Expr::If(eif) => {
                let br_cond = self.lower_cond_or_nondet(&eif.cond, path_cond);
                let then_e = single_block_expr(&eif.then_branch)
                    .and_then(|e| self.lower_expr(e, &and_conds(vec![path_cond.clone(), br_cond.clone()])));
                let else_e = eif.else_branch.as_ref().and_then(|(_, eb)| {
                    self.lower_expr(eb, &and_conds(vec![path_cond.clone(), C::not(br_cond.clone())]))
                });
                match (then_e, else_e) {
                    (Some(t), Some(f)) => Some(E::ite(br_cond, t, f)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn lower_cond(&mut self, expr: &Expr, path_cond: &C) -> Option<C> {
        match strip_parens(expr) {
            Expr::Lit(ExprLit {
                lit: Lit::Bool(lb), ..
            }) => Some(if lb.value { C::true_c() } else { C::false_c() }),
            Expr::Unary(ExprUnary {
                op: UnOp::Not(_),
                expr: inner,
                ..
            }) => Some(C::not(self.lower_cond(inner, path_cond)?)),
            Expr::MethodCall(mc) if mc.method == "is_empty" && mc.args.is_empty() => {
                let len_var = self.slice_len_var(&mc.receiver)?;
                Some(C::eq(E::var(len_var), E::konst(0)))
            }
            Expr::Path(p) => {
                let name = path_last_ident(p)?;
                if self.pre.bool_vars.contains(&name) {
                    let e = self.lookup_var(&name)?;
                    Some(C::eq(e, E::konst(1)))
                } else {
                    None
                }
            }
            Expr::Binary(b) => match b.op {
                BinOp::And(_) => {
                    let l = self.lower_cond(&b.left, path_cond);
                    let r = self.lower_cond(&b.right, path_cond);
                    Some(C::and(vec![l?, r?]))
                }
                BinOp::Or(_) => {
                    let l = self.lower_cond(&b.left, path_cond);
                    let r = self.lower_cond(&b.right, path_cond);
                    Some(C::or(vec![l?, r?]))
                }
                BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_) | BinOp::Eq(_)
                | BinOp::Ne(_) => {
                    let l = self.lower_expr(&b.left, path_cond);
                    let r = self.lower_expr(&b.right, path_cond);
                    let (l, r) = (l?, r?);
                    Some(match b.op {
                        BinOp::Lt(_) => C::lt(l, r),
                        BinOp::Le(_) => C::le(l, r),
                        BinOp::Gt(_) => C::lt(r, l),
                        BinOp::Ge(_) => C::le(r, l),
                        BinOp::Eq(_) => C::eq(l, r),
                        BinOp::Ne(_) => C::not(C::eq(l, r)),
                        _ => unreachable!(),
                    })
                }
                _ => {
                    let _ = self.lower_expr(expr, path_cond);
                    None
                }
            },
            other => {
                let _ = self.lower_expr(other, path_cond);
                None
            }
        }
    }

    fn lower_cond_or_nondet(&mut self, expr: &Expr, path_cond: &C) -> C {
        if let Some(c) = self.lower_cond(expr, path_cond) {
            c
        } else {
            let b = self.fresh_branch_input();
            C::eq(E::var(b), E::konst(1))
        }
    }

    fn lower_block_stmts(&mut self, stmts: &[Stmt], path_cond: &C) {
        for stmt in stmts {
            match stmt {
                Stmt::Local(loc) => {
                    let val = loc
                        .init
                        .as_ref()
                        .and_then(|init| self.lower_expr(&init.expr, path_cond));
                    if let Some(name) = pat_ident(&loc.pat) {
                        self.env.insert(name, val);
                    }
                }
                Stmt::Expr(e, _) => self.lower_stmt_expr(e, path_cond),
                Stmt::Macro(sm) => {
                    let name = macro_last_ident(&sm.mac);
                    if matches!(name.as_str(), "asm" | "global_asm" | "naked_asm") {
                        push_unique_refusal(
                            &mut self.refusals,
                            format!(
                                "function `{}` uses inline assembly `{name}!` in loop (refused fail-closed)",
                                self.fn_name
                            ),
                        );
                    }
                }
                Stmt::Item(_) => {}
            }
        }
    }

    fn lower_stmt_expr(&mut self, expr: &Expr, path_cond: &C) {
        match strip_parens(expr) {
            Expr::Assign(a) => {
                let rhs = self.lower_expr(&a.right, path_cond);
                if let Expr::Path(p) = strip_parens(&a.left) {
                    if let Some(name) = path_last_ident(p) {
                        if rhs.is_none() {
                            self.unmodeled_vars.insert(name.clone());
                        }
                        self.env.insert(name, rhs);
                    }
                }
            }
            Expr::Binary(b)
                if matches!(
                    b.op,
                    BinOp::AddAssign(_) | BinOp::SubAssign(_) | BinOp::MulAssign(_)
                ) =>
            {
                let rhs = self.lower_expr(&b.right, path_cond);
                if let Expr::Path(p) = strip_parens(&b.left) {
                    if let Some(name) = path_last_ident(p) {
                        let cur = self.lookup_var(&name);
                        let next = match (cur, rhs) {
                            (Some(c), Some(r)) => match b.op {
                                BinOp::AddAssign(_) => Some(E::add(c, r)),
                                BinOp::SubAssign(_) => Some(E::sub(c, r)),
                                BinOp::MulAssign(_) => match r {
                                    E::Const { value } => Some(E::mul(value, c)),
                                    _ => None,
                                },
                                _ => None,
                            },
                            _ => None,
                        };
                        if next.is_none() {
                            self.unmodeled_vars.insert(name.clone());
                        }
                        self.env.insert(name, next);
                    }
                }
            }
            Expr::If(eif) => {
                let br_cond = self.lower_cond_or_nondet(&eif.cond, path_cond);
                let saved_env = self.env.clone();
                let saved_exited = self.exited_expr.clone();

                let then_path = and_conds(vec![path_cond.clone(), br_cond.clone()]);
                self.lower_block_stmts(&eif.then_branch.stmts, &then_path);
                let then_env = self.env.clone();
                let then_exited = self.exited_expr.clone();

                self.env = saved_env;
                self.exited_expr = saved_exited;
                let else_path = and_conds(vec![path_cond.clone(), C::not(br_cond.clone())]);
                if let Some((_, eb)) = &eif.else_branch {
                    match eb.as_ref() {
                        Expr::Block(b) => self.lower_block_stmts(&b.block.stmts, &else_path),
                        Expr::If(_) => self.lower_stmt_expr(eb, &else_path),
                        other => self.lower_stmt_expr(other, &else_path),
                    }
                }
                let else_env = self.env.clone();
                let else_exited = self.exited_expr.clone();

                // Merge SSA environment for all state vars and modified locals.
                let mut all_keys: BTreeSet<String> = self.state_vars.clone();
                all_keys.extend(then_env.keys().cloned());
                all_keys.extend(else_env.keys().cloned());
                let mut merged = BTreeMap::new();
                for k in all_keys {
                    let tv = then_env
                        .get(&k)
                        .cloned()
                        .unwrap_or_else(|| self.state_vars.contains(&k).then(|| E::var(k.clone())));
                    let ev = else_env
                        .get(&k)
                        .cloned()
                        .unwrap_or_else(|| self.state_vars.contains(&k).then(|| E::var(k.clone())));
                    let val = match (tv, ev) {
                        (Some(t), Some(f)) => {
                            if t == f {
                                Some(t)
                            } else {
                                Some(E::ite(br_cond.clone(), t, f))
                            }
                        }
                        _ => {
                            if self.state_vars.contains(&k) {
                                self.unmodeled_vars.insert(k.clone());
                            }
                            None
                        }
                    };
                    merged.insert(k, val);
                }
                self.env = merged;
                self.exited_expr = if then_exited == else_exited {
                    then_exited
                } else {
                    E::ite(br_cond, then_exited, else_exited)
                };
            }
            Expr::Break(_) => {
                self.has_early_exit = true;
                self.exited_expr = E::konst(1);
            }
            Expr::Return(r) => {
                if let Some(re) = &r.expr {
                    let _ = self.lower_expr(re, path_cond);
                }
                self.has_early_exit = true;
                self.exited_expr = E::konst(1);
            }
            Expr::Unsafe(u) => self.lower_block_stmts(&u.block.stmts, path_cond),
            Expr::Block(b) => self.lower_block_stmts(&b.block.stmts, path_cond),
            Expr::While(_) | Expr::Loop(_) | Expr::ForLoop(_) => {
                push_unique_refusal(
                    &mut self.refusals,
                    format!(
                        "function `{}` contains a nested loop inside a loop (refused fail-closed)",
                        self.fn_name
                    ),
                );
            }
            other => {
                let _ = self.lower_expr(other, path_cond);
            }
        }
    }
}

fn collect_assigned_vars_in_block(block: &Block, out: &mut BTreeSet<String>) {
    use syn::visit::{self, Visit};
    struct Collector<'a>(&'a mut BTreeSet<String>);
    impl<'ast> Visit<'ast> for Collector<'_> {
        fn visit_expr_assign(&mut self, a: &'ast ExprAssign) {
            if let Expr::Path(p) = strip_parens(&a.left) {
                if let Some(n) = path_last_ident(p) {
                    self.0.insert(n);
                }
            }
            visit::visit_expr_assign(self, a);
        }
        fn visit_expr_binary(&mut self, b: &'ast ExprBinary) {
            if matches!(
                b.op,
                BinOp::AddAssign(_)
                    | BinOp::SubAssign(_)
                    | BinOp::MulAssign(_)
                    | BinOp::DivAssign(_)
                    | BinOp::RemAssign(_)
            ) {
                if let Expr::Path(p) = strip_parens(&b.left) {
                    if let Some(n) = path_last_ident(p) {
                        self.0.insert(n);
                    }
                }
            }
            visit::visit_expr_binary(self, b);
        }
    }
    let mut c = Collector(out);
    c.visit_block(block);
}

fn block_has_unsafe_or_loop_site(block: &Block) -> bool {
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
        fn visit_expr_index(&mut self, i: &'ast ExprIndex) {
            self.0 = true;
            visit::visit_expr_index(self, i);
        }
        fn visit_expr_binary(&mut self, b: &'ast ExprBinary) {
            if matches!(b.op, BinOp::Div(_) | BinOp::Rem(_)) {
                self.0 = true;
            }
            visit::visit_expr_binary(self, b);
        }
    }
    let mut d = Detector(false);
    d.visit_block(block);
    d.0
}

fn parse_loop_invariant_str(
    text: &str,
    pre: &PreLoopEnv,
    state_vars: &BTreeSet<String>,
) -> Option<C> {
    let expr = syn::parse_str::<Expr>(text).ok()?;
    fn lower_inv_e(e: &Expr, pre: &PreLoopEnv, state_vars: &BTreeSet<String>) -> Option<E> {
        match strip_parens(e) {
            Expr::Lit(ExprLit {
                lit: Lit::Int(li), ..
            }) => li.base10_parse::<u64>().ok().map(E::konst),
            Expr::Path(p) => {
                let n = path_last_ident(p)?;
                if state_vars.contains(&n) || pre.params.contains(&n) {
                    Some(E::var(n))
                } else {
                    pre.immutable_exprs.get(&n).cloned()
                }
            }
            Expr::MethodCall(mc) if mc.method == "len" && mc.args.is_empty() => {
                if let Expr::Path(p) = strip_parens_and_deref(&mc.receiver) {
                    let n = path_last_ident(p)?;
                    pre.slice_lens.get(&n).map(|lp| E::var(lp.clone()))
                } else {
                    None
                }
            }
            Expr::Binary(b) => {
                let l = lower_inv_e(&b.left, pre, state_vars)?;
                let r = lower_inv_e(&b.right, pre, state_vars)?;
                match b.op {
                    BinOp::Add(_) => Some(E::add(l, r)),
                    BinOp::Sub(_) => Some(E::sub(l, r)),
                    BinOp::Mul(_) => match (&l, &r) {
                        (E::Const { value }, rhs) => Some(E::mul(*value, rhs.clone())),
                        (lhs, E::Const { value }) => Some(E::mul(*value, lhs.clone())),
                        _ => None,
                    },
                    _ => None,
                }
            }
            _ => None,
        }
    }
    fn lower_inv_c(e: &Expr, pre: &PreLoopEnv, state_vars: &BTreeSet<String>) -> Option<C> {
        match strip_parens(e) {
            Expr::Unary(ExprUnary {
                op: UnOp::Not(_),
                expr: inner,
                ..
            }) => Some(C::not(lower_inv_c(inner, pre, state_vars)?)),
            Expr::Binary(b) => match b.op {
                BinOp::And(_) => Some(C::and(vec![
                    lower_inv_c(&b.left, pre, state_vars)?,
                    lower_inv_c(&b.right, pre, state_vars)?,
                ])),
                BinOp::Or(_) => Some(C::or(vec![
                    lower_inv_c(&b.left, pre, state_vars)?,
                    lower_inv_c(&b.right, pre, state_vars)?,
                ])),
                BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_) | BinOp::Eq(_)
                | BinOp::Ne(_) => {
                    let l = lower_inv_e(&b.left, pre, state_vars)?;
                    let r = lower_inv_e(&b.right, pre, state_vars)?;
                    Some(match b.op {
                        BinOp::Lt(_) => C::lt(l, r),
                        BinOp::Le(_) => C::le(l, r),
                        BinOp::Gt(_) => C::lt(r, l),
                        BinOp::Ge(_) => C::le(r, l),
                        BinOp::Eq(_) => C::eq(l, r),
                        BinOp::Ne(_) => C::not(C::eq(l, r)),
                        _ => unreachable!(),
                    })
                }
                _ => None,
            },
            _ => None,
        }
    }
    lower_inv_c(&expr, pre, state_vars)
}

fn replay_counterexample_trace(m: &Machine, cex: &Counterexample) -> Vec<BTreeMap<String, u64>> {
    let mut trace = Vec::new();
    let Ok(mut st) = init_state(m, &cex.params) else {
        return trace;
    };
    let snapshot = |params: &Env, st: &gdp_wired_ir::State| -> BTreeMap<String, u64> {
        let mut row = BTreeMap::new();
        for (k, &v) in params {
            row.insert(k.clone(), v);
        }
        for (k, &v) in &st.scalars {
            if !k.starts_with("gdp_") {
                row.insert(k.clone(), v);
            }
        }
        row
    };
    trace.push(snapshot(&cex.params, &st));
    for req in &cex.trace {
        if !matches!(allowed(m, &cex.params, &st, req), Ok(true)) {
            break;
        }
        let Ok((next, _)) = step_state(m, &cex.params, &st, req) else {
            break;
        };
        st = next;
        trace.push(snapshot(&cex.params, &st));
    }
    trace
}

#[allow(clippy::too_many_arguments)]
fn verify_loop_block(
    fn_name: &str,
    loop_line: usize,
    loop_cond_expr: Option<&Expr>,
    body_stmts: &[Stmt],
    pre: &PreLoopEnv,
    fn_doc_invariants: &[String],
    locator: &mut LineLocator<'_>,
    results: &mut Vec<LoopObligationResult>,
    refusals: &mut Vec<String>,
    site_counter: &mut usize,
) {
    // Only analyze loops that actually contain unsafe / index / div-rem operations.
    let synthetic_block = Block {
        brace_token: Default::default(),
        stmts: body_stmts.to_vec(),
    };
    if !block_has_unsafe_or_loop_site(&synthetic_block)
        && !loop_cond_expr.is_some_and(|e| {
            let b = Block {
                brace_token: Default::default(),
                stmts: vec![Stmt::Expr(e.clone(), None)],
            };
            block_has_unsafe_or_loop_site(&b)
        })
    {
        return;
    }

    // Collect loop-carried mutable variables modified inside the loop.
    let mut assigned = BTreeSet::new();
    collect_assigned_vars_in_block(&synthetic_block, &mut assigned);
    let mut candidate_state_vars = BTreeSet::new();
    for v in &assigned {
        if pre.mutable_inits.contains_key(v) {
            candidate_state_vars.insert(v.clone());
        }
    }

    // Also include mutable pre-loop vars that are read in the loop condition even if not modified.
    let mut lowerer = LoopBodyLowerer {
        pre,
        state_vars: candidate_state_vars.clone(),
        inputs: Vec::new(),
        assumes: Vec::new(),
        env: BTreeMap::new(),
        unmodeled_vars: BTreeSet::new(),
        has_early_exit: false,
        exited_expr: E::konst(0),
        sites: Vec::new(),
        refusals: Vec::new(),
        fn_name,
        loop_line,
        locator,
        div_counter: 0,
        branch_counter: 0,
    };

    // Lower loop condition (must be expressible in our IR over state_vars + params).
    let loop_cond = match loop_cond_expr {
        Some(ce) => match lowerer.lower_cond(ce, &C::true_c()) {
            Some(c) => c,
            None => {
                push_unique_refusal(
                    refusals,
                    format!(
                        "function `{fn_name}` has a loop with unmodeled loop condition (refused fail-closed)"
                    ),
                );
                return;
            }
        },
        None => C::true_c(),
    };

    // Lower loop body statements.
    lowerer.lower_block_stmts(body_stmts, &C::true_c());

    // Propagate any lowering refusals.
    for r in &lowerer.refusals {
        push_unique_refusal(refusals, r.clone());
    }
    if lowerer.sites.is_empty() {
        return;
    }

    // Compute which loop-carried variables are actually depended upon by loop_cond, any site,
    // any assumption, or user invariants; pure data accumulators (e.g., `sum += arr[i]`) are
    // safely sliced out, while unmodeled dependencies fail closed!
    let mut needed: BTreeSet<String> = BTreeSet::new();
    collect_vars_c(&loop_cond, &mut needed);
    for s in &lowerer.sites {
        needed.extend(s.referenced_vars.iter().cloned());
    }
    for a in &lowerer.assumes {
        collect_vars_c(a, &mut needed);
    }

    // Collect explicit user invariants (function doc comments + leading loop comments).
    let mut raw_invariants: Vec<String> = fn_doc_invariants.to_vec();
    raw_invariants.extend(lowerer.locator.leading_invariant_comments(loop_line));
    let mut parsed_user_invariants: Vec<(String, C)> = Vec::new();
    for text in &raw_invariants {
        if let Some(c) = parse_loop_invariant_str(text, pre, &candidate_state_vars) {
            collect_vars_c(&c, &mut needed);
            parsed_user_invariants.push((text.clone(), c));
        }
    }

    // Transitive closure over state variable update expressions.
    let mut changed = true;
    while changed {
        changed = false;
        let snapshot: Vec<String> = needed.iter().cloned().collect();
        for v in snapshot {
            if let Some(Some(upd)) = lowerer.env.get(&v) {
                let mut deps = BTreeSet::new();
                collect_vars_e(upd, &mut deps);
                for d in deps {
                    if needed.insert(d) {
                        changed = true;
                    }
                }
            }
        }
    }

    let active_state_vars: Vec<String> = candidate_state_vars
        .iter()
        .filter(|v| needed.contains(*v))
        .cloned()
        .collect();

    // Fail closed if any active (depended-upon) loop variable has an unmodeled update or init!
    for v in &active_state_vars {
        if lowerer.unmodeled_vars.contains(v)
            || lowerer.env.get(v).is_some_and(Option::is_none)
        {
            push_unique_refusal(
                refusals,
                format!(
                    "function `{fn_name}` loop variable `{v}` has an unmodeled update affecting loop safety (refused fail-closed)"
                ),
            );
            return;
        }
        if !pre.mutable_inits.get(v).is_some_and(Option::is_some) {
            push_unique_refusal(
                refusals,
                format!(
                    "function `{fn_name}` loop variable `{v}` has an unmodeled pre-loop initialization (refused fail-closed)"
                ),
            );
            return;
        }
    }

    // Verify each extracted loop site via its own tightly-scoped `gdp_wired_ir::Machine`!
    for site in lowerer.sites {
        *site_counter += 1;
        let site_id = format!("loop_{}_{}", fn_name.replace("::", "_"), *site_counter);

        let mut step_flags = IndexMap::new();
        let step_cond = if lowerer.has_early_exit {
            C::and(vec![
                C::eq(E::var("gdp_exited"), E::konst(0)),
                loop_cond.clone(),
            ])
        } else {
            loop_cond.clone()
        };
        step_flags.insert("gdp_step".to_string(), step_cond);

        let mut init_state_map = IndexMap::new();
        let mut step_state_map = IndexMap::new();

        for v in &active_state_vars {
            let init_e = pre.mutable_inits[v].clone().unwrap();
            init_state_map.insert(v.clone(), init_e);
            let upd_e = lowerer
                .env
                .get(v)
                .and_then(|o| o.clone())
                .unwrap_or_else(|| E::var(v.clone()));
            let guarded_upd = if upd_e == E::var(v.clone()) {
                E::var(v.clone())
            } else {
                E::ite(C::flag("gdp_step"), upd_e, E::var(v.clone()))
            };
            step_state_map.insert(v.clone(), guarded_upd);
        }

        if lowerer.has_early_exit {
            init_state_map.insert("gdp_exited".to_string(), E::konst(0));
            step_state_map.insert(
                "gdp_exited".to_string(),
                E::ite(
                    C::flag("gdp_step"),
                    lowerer.exited_expr.clone(),
                    E::var("gdp_exited"),
                ),
            );
        }

        // Site safety latch `gdp_ok`: starts at 1, flips to 0 if `gdp_step && path_cond && !safe_cond`.
        init_state_map.insert("gdp_ok".to_string(), E::konst(1));
        let fail_trigger = and_conds(vec![
            C::flag("gdp_step"),
            site.path_cond.clone(),
            C::not(site.safe_cond.clone()),
        ]);
        step_state_map.insert(
            "gdp_ok".to_string(),
            E::ite(fail_trigger, E::konst(0), E::var("gdp_ok")),
        );

        let pre_c = if pre.pre_conds.is_empty() {
            None
        } else {
            Some(and_conds(pre.pre_conds.clone()))
        };
        let assume_c = if lowerer.assumes.is_empty() {
            None
        } else {
            Some(and_conds(lowerer.assumes.clone()))
        };

        let machine = Machine {
            name: site_id.clone(),
            params: pre.params.clone(),
            inputs: lowerer.inputs.clone(),
            state: init_state_map,
            step: gdp_wired_ir::StepDef {
                flags: Some(step_flags),
                state: Some(step_state_map),
                maps: None,
            },
            pre: pre_c,
            assume: assume_c,
            ..Machine::default()
        };

        let target_law = Law::new(
            format!("safe_{site_id}"),
            C::eq(E::var("gdp_ok"), E::konst(1)),
        );
        let mut user_laws: Vec<Law> = Vec::new();
        let mut user_law_texts: Vec<String> = Vec::new();
        for (idx, (text, cond)) in parsed_user_invariants.iter().enumerate() {
            user_laws.push(Law::new(format!("user_inv_{idx}"), cond.clone()));
            user_law_texts.push(text.clone());
        }

        let mut laws_with_target = vec![target_law.clone()];
        laws_with_target.extend(user_laws.iter().cloned());

        // Step 1: Direct 1-induction (`prove_machine_laws`, kernel-checked via `check_laws`).
        let direct = prove_machine_laws(&machine, &laws_with_target);
        if direct.proven && direct.checked {
            let kernel_ok = direct
                .proof
                .as_ref()
                .is_some_and(|p| check_laws(&machine, &laws_with_target, p));
            if kernel_ok {
                results.push(LoopObligationResult {
                    id: site_id,
                    function: fn_name.to_string(),
                    span_line: site.span_line,
                    kind: site.kind,
                    status: SiteStatus::Proven,
                    inferred_invariants: user_law_texts,
                    verdict: Some(direct),
                    counterexample_trace: None,
                    description: site.description,
                });
                continue;
            }
        }

        // Step 1.5: Fast targeted Houdini over simple loop-bounds inequalities (`s <= p`, `s1 <= s2`),
        // avoiding full 256-candidate search for common binary-search / two-pointer bounds.
        {
            let state_vars: Vec<String> = machine
                .state
                .keys()
                .filter(|k| k.as_str() != "gdp_ok")
                .cloned()
                .collect();
            let mut cands: Vec<(String, Law)> = Vec::new();
            for s in &state_vars {
                for p in &machine.params {
                    let txt = format!("{s} <= {p}");
                    cands.push((
                        txt,
                        Law::new(format!("seed_{s}_le_{p}"), C::le(E::var(s), E::var(p))),
                    ));
                }
            }
            for i in 0..state_vars.len() {
                for j in 0..state_vars.len() {
                    if i != j {
                        let a = &state_vars[i];
                        let b = &state_vars[j];
                        let txt = format!("{a} <= {b}");
                        cands.push((
                            txt,
                            Law::new(format!("seed_{a}_le_{b}"), C::le(E::var(a), E::var(b))),
                        ));
                    }
                }
            }
            // Houdini fixpoint over this tiny pool (each step verified by `prove_machine_laws`).
            let mut active = cands;
            let mut seed_proved: Option<(Verdict, Vec<String>)> = None;
            for _round in 0..=active.len() {
                if active.is_empty() {
                    break;
                }
                let mut combined = laws_with_target.clone();
                combined.extend(active.iter().map(|(_, l)| l.clone()));
                let v = prove_machine_laws(&machine, &combined);
                if v.proven && v.checked {
                    if v.proof.as_ref().is_some_and(|p| check_laws(&machine, &combined, p)) {
                        let texts: Vec<String> = active.into_iter().map(|(t, _)| t).collect();
                        seed_proved = Some((v, texts));
                    }
                    break;
                }
                let failed_opt = v.goal.as_deref().and_then(|g| {
                    g.strip_suffix(" @start")
                        .or_else(|| g.strip_suffix(" @step"))
                });
                if let Some(failed) = failed_opt {
                    let before = active.len();
                    active.retain(|(_, l)| l.name != failed);
                    if active.len() == before {
                        break; // Failed on target/user law itself; cannot drop.
                    }
                } else {
                    break;
                }
            }
            if let Some((v, seed_texts)) = seed_proved {
                let mut inv_texts = user_law_texts;
                inv_texts.extend(seed_texts);
                results.push(LoopObligationResult {
                    id: site_id,
                    function: fn_name.to_string(),
                    span_line: site.span_line,
                    kind: site.kind,
                    status: SiteStatus::Proven,
                    inferred_invariants: inv_texts,
                    verdict: Some(v),
                    counterexample_trace: None,
                    description: site.description,
                });
                continue;
            }
        }

        // Step 2: Automatic Houdini invariant discovery (`infer_laws`, kernel-checked via `check_laws`).
        let fast_infer = InferOptions {
            max_candidates: 64,
            minimize: false,
            ..InferOptions::default()
        };
        let inferred = infer_laws(&machine, &laws_with_target, &fast_infer);
        if inferred.proven && inferred.checked {
            let mut combined = laws_with_target.clone();
            combined.extend(inferred.laws.iter().cloned());
            let kernel_ok = inferred
                .verdict
                .proof
                .as_ref()
                .is_some_and(|p| check_laws(&machine, &combined, p));
            if kernel_ok {
                let mut inv_texts = user_law_texts;
                inv_texts.extend(inferred.detailed().into_iter().map(|l| l.text));
                results.push(LoopObligationResult {
                    id: site_id,
                    function: fn_name.to_string(),
                    span_line: site.span_line,
                    kind: site.kind,
                    status: SiteStatus::Proven,
                    inferred_invariants: inv_texts,
                    verdict: Some(inferred.verdict),
                    counterexample_trace: None,
                    description: site.description,
                });
                continue;
            }
        }

        // Step 3: k-induction (`prove_k_induction`, kernel-checked via `check_k_induction`).
        let mut kind_opts = ProveOptions::default();
        let kind_v = prove_k_induction(&machine, &user_laws, &target_law, 6, &mut kind_opts);
        if kind_v.proven && kind_v.checked {
            results.push(LoopObligationResult {
                id: site_id,
                function: fn_name.to_string(),
                span_line: site.span_line,
                kind: site.kind,
                status: SiteStatus::Proven,
                inferred_invariants: user_law_texts,
                verdict: Some(kind_v),
                counterexample_trace: None,
                description: site.description,
            });
            continue;
        }

        // Step 4: Concrete counterexample search (symbolic BMC + concrete replay + minimization).
        let bmc_cex = find_bounded_run(&machine, &target_law, &BmcOptions::default()).map(|r| {
            Counterexample {
                params: r.params,
                trace: r.trace,
                final_state: r.final_state,
            }
        });
        let cex_opt = bmc_cex.or_else(|| search(&machine, &target_law, 16, 120));
        if let Some(cex) = cex_opt {
            let minimized = minimize_run(&machine, &target_law, &cex);
            // Confirm counterexample against reference evaluator before reporting Broken.
            let confirmed = matches!(
                eval_law(&target_law, &minimized.params, &minimized.final_state, &machine),
                Ok(false)
            );
            if confirmed {
                let trace = replay_counterexample_trace(&machine, &minimized);
                results.push(LoopObligationResult {
                    id: site_id,
                    function: fn_name.to_string(),
                    span_line: site.span_line,
                    kind: site.kind,
                    status: SiteStatus::Broken,
                    inferred_invariants: Vec::new(),
                    verdict: Some(inferred.verdict),
                    counterexample_trace: Some(trace),
                    description: site.description,
                });
                continue;
            }
        }

        // Step 5: Neither kernel-proven nor concretely refuted -> fail closed (`Unproven`).
        results.push(LoopObligationResult {
            id: site_id,
            function: fn_name.to_string(),
            span_line: site.span_line,
            kind: site.kind,
            status: SiteStatus::Unproven,
            inferred_invariants: Vec::new(),
            verdict: Some(inferred.verdict),
            counterexample_trace: None,
            description: site.description,
        });
    }
}

#[allow(clippy::too_many_arguments)]
fn walk_fn_block_for_loops(
    fn_name: &str,
    fn_line: usize,
    stmts: &[Stmt],
    pre: &mut PreLoopEnv,
    fn_doc_invariants: &[String],
    locator: &mut LineLocator<'_>,
    results: &mut Vec<LoopObligationResult>,
    refusals: &mut Vec<String>,
    site_counter: &mut usize,
) {
    for stmt in stmts {
        match stmt {
            Stmt::Local(loc) => {
                if let Some(name) = pat_ident(&loc.pat) {
                    let is_mut = pat_is_mut(&loc.pat);
                    if let Pat::Type(pt) = &loc.pat {
                        if let SimpleType::Unsigned(ut) = classify_simple_type(&pt.ty) {
                            pre.var_types.insert(name.clone(), ut);
                        }
                    }
                    let init_e = loc
                        .init
                        .as_ref()
                        .and_then(|init| pre.eval_e(&init.expr));
                    if is_mut {
                        pre.mutable_inits.insert(name, init_e);
                    } else if let Some(e) = init_e {
                        pre.immutable_exprs.insert(name, e);
                    }
                }
            }
            Stmt::Macro(sm) => {
                let mname = macro_last_ident(&sm.mac);
                if matches!(mname.as_str(), "assert" | "debug_assert") {
                    if let Ok(cond_expr) = syn::parse2::<Expr>(sm.mac.tokens.clone()) {
                        if let Some(c) = pre.eval_c(&cond_expr) {
                            pre.pre_conds.push(c);
                        }
                    }
                }
            }
            Stmt::Expr(e, _) => {
                walk_fn_expr_for_loops(
                    fn_name,
                    fn_line,
                    e,
                    pre,
                    fn_doc_invariants,
                    locator,
                    results,
                    refusals,
                    site_counter,
                );
            }
            Stmt::Item(_) => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn walk_fn_expr_for_loops(
    fn_name: &str,
    fn_line: usize,
    expr: &Expr,
    pre: &mut PreLoopEnv,
    fn_doc_invariants: &[String],
    locator: &mut LineLocator<'_>,
    results: &mut Vec<LoopObligationResult>,
    refusals: &mut Vec<String>,
    site_counter: &mut usize,
) {
    match strip_parens(expr) {
        Expr::Assign(a) => {
            if let Expr::Path(p) = strip_parens(&a.left) {
                if let Some(name) = path_last_ident(p) {
                    let e = pre.eval_e(&a.right);
                    pre.mutable_inits.insert(name, e);
                }
            }
        }
        Expr::Binary(b)
            if matches!(b.op, BinOp::AddAssign(_) | BinOp::SubAssign(_)) =>
        {
            if let Expr::Path(p) = strip_parens(&b.left) {
                if let Some(name) = path_last_ident(p) {
                    let cur = pre.mutable_inits.get(&name).cloned().flatten();
                    let rhs = pre.eval_e(&b.right);
                    let next = match (cur, rhs) {
                        (Some(c), Some(r)) => match b.op {
                            BinOp::AddAssign(_) => Some(E::add(c, r)),
                            BinOp::SubAssign(_) => Some(E::sub(c, r)),
                            _ => None,
                        },
                        _ => None,
                    };
                    pre.mutable_inits.insert(name, next);
                }
            }
        }
        Expr::If(ExprIf {
            cond,
            then_branch,
            else_branch,
            ..
        }) => {
            let cond_c = pre.eval_c(cond);
            let then_div = block_unconditionally_diverges(then_branch);
            let else_div = else_branch
                .as_ref()
                .is_some_and(|(_, eb)| expr_diverges(eb));

            if then_div && !else_div {
                if let Some(c) = cond_c {
                    pre.pre_conds.push(C::not(c));
                }
                if let Some((_, eb)) = else_branch {
                    walk_fn_expr_for_loops(
                        fn_name,
                        fn_line,
                        eb,
                        pre,
                        fn_doc_invariants,
                        locator,
                        results,
                        refusals,
                        site_counter,
                    );
                }
            } else if else_div && !then_div {
                if let Some(c) = cond_c {
                    pre.pre_conds.push(c);
                }
                walk_fn_block_for_loops(
                    fn_name,
                    fn_line,
                    &then_branch.stmts,
                    pre,
                    fn_doc_invariants,
                    locator,
                    results,
                    refusals,
                    site_counter,
                );
            } else {
                let mut then_pre = pre.clone();
                if let Some(c) = &cond_c {
                    then_pre.pre_conds.push(c.clone());
                }
                walk_fn_block_for_loops(
                    fn_name,
                    fn_line,
                    &then_branch.stmts,
                    &mut then_pre,
                    fn_doc_invariants,
                    locator,
                    results,
                    refusals,
                    site_counter,
                );
                if let Some((_, eb)) = else_branch {
                    let mut else_pre = pre.clone();
                    if let Some(c) = cond_c {
                        else_pre.pre_conds.push(C::not(c));
                    }
                    walk_fn_expr_for_loops(
                        fn_name,
                        fn_line,
                        eb,
                        &mut else_pre,
                        fn_doc_invariants,
                        locator,
                        results,
                        refusals,
                        site_counter,
                    );
                }
            }
        }
        Expr::While(ExprWhile { cond, body, .. }) => {
            let loop_line = locator.find_next("while", fn_line);
            verify_loop_block(
                fn_name,
                loop_line,
                Some(cond),
                &body.stmts,
                pre,
                fn_doc_invariants,
                locator,
                results,
                refusals,
                site_counter,
            );
        }
        Expr::Loop(ExprLoop { body, .. }) => {
            let loop_line = locator.find_next("loop", fn_line);
            // Recognize `loop { if exit_cond { break; } body... }`!
            if let Some(Stmt::Expr(
                Expr::If(ExprIf {
                    cond,
                    then_branch,
                    else_branch: None,
                    ..
                }),
                _,
            )) = body.stmts.first()
            {
                if block_is_unconditional_break(then_branch) {
                    let neg_cond = Expr::Unary(ExprUnary {
                        attrs: Vec::new(),
                        op: UnOp::Not(Default::default()),
                        expr: cond.clone(),
                    });
                    verify_loop_block(
                        fn_name,
                        loop_line,
                        Some(&neg_cond),
                        &body.stmts[1..],
                        pre,
                        fn_doc_invariants,
                        locator,
                        results,
                        refusals,
                        site_counter,
                    );
                    return;
                }
            }
            verify_loop_block(
                fn_name,
                loop_line,
                None,
                &body.stmts,
                pre,
                fn_doc_invariants,
                locator,
                results,
                refusals,
                site_counter,
            );
        }
        Expr::Block(b) => {
            walk_fn_block_for_loops(
                fn_name,
                fn_line,
                &b.block.stmts,
                pre,
                fn_doc_invariants,
                locator,
                results,
                refusals,
                site_counter,
            );
        }
        Expr::Unsafe(u) => {
            walk_fn_block_for_loops(
                fn_name,
                fn_line,
                &u.block.stmts,
                pre,
                fn_doc_invariants,
                locator,
                results,
                refusals,
                site_counter,
            );
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_loop_fn(
    qualified_name: String,
    fn_ident: &str,
    attrs: &[Attribute],
    sig: &syn::Signature,
    block: &Block,
    locator: &mut LineLocator<'_>,
    functions_analyzed: &mut Vec<String>,
    results: &mut Vec<LoopObligationResult>,
    refusals: &mut Vec<String>,
    site_counter: &mut usize,
) {
    functions_analyzed.push(qualified_name.clone());
    let fn_line = locator.find_fn_line(fn_ident);

    if sig.abi.is_some() {
        push_unique_refusal(
            refusals,
            format!("function `{qualified_name}` declares an extern ABI (FFI is refused fail-closed)"),
        );
        return;
    }

    scan_forbidden_constructs_block(block, &qualified_name, refusals);

    let mut pre = PreLoopEnv::new();
    for input in &sig.inputs {
        if let FnArg::Typed(pt) = input {
            if type_contains_raw_ptr(&pt.ty) {
                push_unique_refusal(
                    refusals,
                    format!(
                        "function `{qualified_name}` takes a raw pointer parameter (refused fail-closed)"
                    ),
                );
                continue;
            }
            if let Some(name) = pat_ident(&pt.pat) {
                match classify_simple_type(&pt.ty) {
                    SimpleType::Slice { fixed_len } => {
                        let len_param = format!("{name}_len");
                        pre.add_param(len_param.clone());
                        if let Some(n) = fixed_len {
                            pre.pre_conds.push(C::eq(E::var(len_param.clone()), E::konst(n)));
                        }
                        pre.slice_lens.insert(name, len_param);
                    }
                    SimpleType::Unsigned(ut) => {
                        pre.add_param(name.clone());
                        pre.var_types.insert(name.clone(), ut);
                        if let Some(ub) = ut.exact_upper_bound() {
                            pre.pre_conds.push(C::le(E::var(name.clone()), E::konst(ub)));
                        }
                        if pat_is_mut(&pt.pat) {
                            pre.mutable_inits.insert(name.clone(), Some(E::var(name)));
                        }
                    }
                    SimpleType::Bool => {
                        pre.add_param(name.clone());
                        pre.bool_vars.insert(name.clone());
                        pre.pre_conds.push(C::le(E::var(name), E::konst(1)));
                    }
                    SimpleType::RawPtr => {
                        push_unique_refusal(
                            refusals,
                            format!(
                                "function `{qualified_name}` takes a raw pointer parameter `{name}` (refused fail-closed)"
                            ),
                        );
                    }
                    SimpleType::Other => {}
                }
            }
        }
    }

    let fn_doc_invariants = extract_doc_directives(attrs, "invariant");
    walk_fn_block_for_loops(
        &qualified_name,
        fn_line,
        &block.stmts,
        &mut pre,
        &fn_doc_invariants,
        locator,
        results,
        refusals,
        site_counter,
    );
}

fn walk_items_for_loops(
    items: &[Item],
    prefix: &str,
    locator: &mut LineLocator<'_>,
    functions_analyzed: &mut Vec<String>,
    results: &mut Vec<LoopObligationResult>,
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
                analyze_loop_fn(
                    qname,
                    &ident,
                    &f.attrs,
                    &f.sig,
                    &f.block,
                    locator,
                    functions_analyzed,
                    results,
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
                        .unwrap_or_else(|| "Impl".into()),
                    _ => "Impl".into(),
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
                        analyze_loop_fn(
                            qname,
                            &ident,
                            &m.attrs,
                            &m.sig,
                            &m.block,
                            locator,
                            functions_analyzed,
                            results,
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
                    walk_items_for_loops(
                        content,
                        &mod_prefix,
                        locator,
                        functions_analyzed,
                        results,
                        refusals,
                        site_counter,
                    );
                }
            }
            Item::ForeignMod(_) => {
                push_unique_refusal(
                    refusals,
                    "extern FFI block is outside loop safety verification scope".into(),
                );
            }
            Item::Union(u) => {
                push_unique_refusal(
                    refusals,
                    format!("union `{}` is outside loop safety verification scope", u.ident),
                );
            }
            Item::Static(s) if !matches!(s.mutability, syn::StaticMutability::None) => {
                push_unique_refusal(
                    refusals,
                    format!(
                        "mutable static `{}` is outside loop safety verification scope",
                        s.ident
                    ),
                );
            }
            Item::Macro(im) => {
                let name = macro_last_ident(&im.mac);
                if matches!(name.as_str(), "asm" | "global_asm" | "naked_asm") {
                    push_unique_refusal(
                        refusals,
                        format!(
                            "top-level inline assembly macro `{name}!` is outside loop safety scope"
                        ),
                    );
                }
            }
            _ => {}
        }
    }
}

/// Inductively verify `unsafe` bounds, slice indexing, unchecked arithmetic, and division-by-zero
/// safety inside Rust `while` and `loop` constructs.
///
/// Lowers each loop to a `gdp_wired_ir::Machine` and proves safety via kernel-checked 1-induction,
/// Houdini invariant discovery (`infer_laws`), or k-induction (`prove_k_induction`). Refuted sites
/// carry replay-confirmed counterexample traces from `find_bounded_run` + `minimize_run`.
pub fn check_rust_loop_safety(source: &str) -> LoopSafetyReport {
    let assumptions = loop_safety_assumptions();
    let file = match syn::parse_file(source) {
        Ok(f) => f,
        Err(err) => {
            return LoopSafetyReport {
                functions_analyzed: Vec::new(),
                results: Vec::new(),
                refusals: vec![format!("failed to parse Rust source: {err}")],
                assumptions,
                all_proven: false,
            };
        }
    };

    let mut locator = LineLocator::new(source);
    let mut functions_analyzed = Vec::new();
    let mut results = Vec::new();
    let mut refusals = Vec::new();
    let mut site_counter = 0usize;

    walk_items_for_loops(
        &file.items,
        "",
        &mut locator,
        &mut functions_analyzed,
        &mut results,
        &mut refusals,
        &mut site_counter,
    );

    let all_proven = refusals.is_empty()
        && results.iter().all(|r| r.status == SiteStatus::Proven);

    LoopSafetyReport {
        functions_analyzed,
        results,
        refusals,
        assumptions,
        all_proven,
    }
}

// =================================================================================================
// PART B: Struct Invariants, `MaybeUninit` Init-Bitmap & Unwind-Safety Verifier
// =================================================================================================

/// Category of a struct verification obligation emitted by [`verify_unsafe_struct_rust`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum StructObligationKind {
    ConstructorInvariant {
        invariant: String,
    },
    MethodPreservesInvariant {
        method: String,
        invariant: String,
    },
    MethodUnsafeSite {
        method: String,
        site_kind: String,
    },
    UnwindInvariantSafety {
        method: String,
        panic_site: String,
        invariant: String,
    },
}

/// Verification result for a single struct obligation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StructObligationResult {
    pub id: String,
    pub struct_name: String,
    pub kind: StructObligationKind,
    pub span_line: usize,
    pub status: SiteStatus,
    pub verdict: Option<Verdict>,
    pub description: String,
}

/// Aggregate report returned by [`verify_unsafe_struct_rust`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnsafeStructReport {
    pub structs_analyzed: Vec<String>,
    pub methods_analyzed: Vec<String>,
    pub results: Vec<StructObligationResult>,
    pub refusals: Vec<String>,
    pub assumptions: Vec<String>,
    pub all_proven: bool,
}

/// Explicit soundness assumptions attached to every [`UnsafeStructReport`].
pub fn struct_safety_assumptions() -> Vec<String> {
    vec![
        "Rust borrow-checker exclusivity & type soundness (assumption): `&self` and `&mut self` methods obey Rust's aliasing and exclusivity rules; external calls not taking `&mut self` (such as `val.clone()`, `iter.next()`, `f()`) cannot mutate `self`'s fields, but MAY panic/unwind.".into(),
        "Ghost initialization-bitmap model (checked): A struct's `MaybeUninit<T>` buffer is tracked by an exact ghost map `init: Map<Nat, Nat>` (`0 = uninit`, `1 = init`). Constructors start with `init[*] == 0`; `.write(...)` sets `init[idx] = 1`; `.assume_init_ref()`/`.assume_init_mut()` require `idx < cap && init[idx] == 1`; `.assume_init_read()`/`.assume_init_drop()` require `idx < cap && init[idx] == 1` and clear `init[idx] = 0` to catch double-read/double-drop; `set_len(new_len)` requires `new_len <= cap && forall i < new_len: init[i] == 1`.".into(),
        "Panic/unwind invariant safety (checked): At every potentially-panicking call or macro inside a `&mut self` method (unknown function/method calls, `.clone()`, `.unwrap()`, `.expect()`, `.next()`, `.assume_init_drop()`, `panic!()`), all struct representation invariants are verified against the intermediate state before the call continues.".into(),
        "Zero-solver-trust kernel verification & fail-closed scope (checked): Every `SiteStatus::Proven` obligation is verified by `gdp_wired_kernel::check` returning `true`. Raw pointers, `transmute`, inline `asm!`, FFI, unions, mutable statics, and unmodeled self-mutating calls or loops are explicitly refused in `refusals`.".into(),
    ]
}

#[derive(Clone, Debug)]
enum StructFieldKind {
    Scalar { ty: UnsignedType },
    Bool,
    Buffer {
        is_maybe_uninit: bool,
        fixed_cap: Option<E>,
    },
    Other,
}

#[derive(Clone, Debug)]
enum ParsedInvariant {
    /// Quantifier-free condition over `self.<field>` (and const generic params).
    Plain { raw: String, cond: C },
    /// Universally quantified invariant `forall <var>: <cond>` (may reference `self.init[idx]`).
    Forall { raw: String, var: String, cond: C },
}

impl ParsedInvariant {
    fn raw(&self) -> &str {
        match self {
            Self::Plain { raw, .. } | Self::Forall { raw, .. } => raw,
        }
    }
}

#[derive(Clone, Debug)]
struct StructDef {
    name: String,
    const_generics: BTreeSet<String>,
    fields: IndexMap<String, StructFieldKind>,
    buffer_field: Option<String>,
    invariants: Vec<ParsedInvariant>,
}

impl StructDef {
    /// Expression for the buffer's capacity in terms of current `self` field expressions.
    fn cap_expr(&self, field_vals: &BTreeMap<String, E>) -> Option<E> {
        if let Some(e) = field_vals.get("cap") {
            return Some(e.clone());
        }
        if let Some(buf_name) = &self.buffer_field {
            if let Some(StructFieldKind::Buffer {
                fixed_cap: Some(c), ..
            }) = self.fields.get(buf_name)
            {
                return Some(c.clone());
            }
        }
        None
    }

    fn buffer_is_maybe_uninit(&self, field: &str) -> bool {
        matches!(
            self.fields.get(field),
            Some(StructFieldKind::Buffer {
                is_maybe_uninit: true,
                ..
            })
        )
    }
}

fn is_maybe_uninit_type(ty: &Type) -> bool {
    match ty {
        Type::Path(tp) => tp
            .path
            .segments
            .last()
            .is_some_and(|s| s.ident == "MaybeUninit"),
        Type::Group(g) => is_maybe_uninit_type(&g.elem),
        Type::Paren(p) => is_maybe_uninit_type(&p.elem),
        _ => false,
    }
}

fn classify_struct_field(ty: &Type, const_generics: &BTreeSet<String>) -> StructFieldKind {
    match ty {
        Type::Path(tp) => {
            let Some(seg) = tp.path.segments.last() else {
                return StructFieldKind::Other;
            };
            let name = seg.ident.to_string();
            if name == "bool" {
                return StructFieldKind::Bool;
            }
            if let Some(ut) = UnsignedType::from_ident(&name) {
                return StructFieldKind::Scalar { ty: ut };
            }
            if name == "Vec" || name == "Box" {
                let mut is_mu = false;
                if let PathArguments::AngleBracketed(ab) = &seg.arguments {
                    if let Some(GenericArgument::Type(inner)) = ab.args.first() {
                        match inner {
                            Type::Slice(s) => is_mu = is_maybe_uninit_type(&s.elem),
                            other => is_mu = is_maybe_uninit_type(other),
                        }
                    }
                }
                return StructFieldKind::Buffer {
                    is_maybe_uninit: is_mu,
                    fixed_cap: None,
                };
            }
            StructFieldKind::Other
        }
        Type::Array(arr) => {
            let is_mu = is_maybe_uninit_type(&arr.elem);
            let fixed_cap = match strip_parens(&arr.len) {
                Expr::Lit(ExprLit {
                    lit: Lit::Int(li), ..
                }) => li.base10_parse::<u64>().ok().map(E::konst),
                Expr::Path(p) => path_last_ident(p)
                    .filter(|n| const_generics.contains(n))
                    .map(E::var),
                _ => None,
            };
            StructFieldKind::Buffer {
                is_maybe_uninit: is_mu,
                fixed_cap,
            }
        }
        Type::Group(g) => classify_struct_field(&g.elem, const_generics),
        Type::Paren(p) => classify_struct_field(&p.elem, const_generics),
        _ => StructFieldKind::Other,
    }
}

/// Placeholder map name used inside parsed `ParsedInvariant` AST before instantiating with
/// symbolic `init_at(k)`.
const INV_INIT_MAP: &str = "$INV_INIT";
/// Prefix used inside parsed `ParsedInvariant` AST for `self.<field>` references.
const INV_FIELD_PREFIX: &str = "$SELF$";

fn split_top_level_implies(s: &str) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    let bytes = s.as_bytes();
    for i in 0..bytes.len().saturating_sub(1) {
        match bytes[i] {
            b'(' | b'[' => depth += 1,
            b')' | b']' => depth = depth.saturating_sub(1),
            b'=' if depth == 0 && bytes[i + 1] == b'>' => {
                return Some((s[..i].trim(), s[i + 2..].trim()));
            }
            _ => {}
        }
    }
    None
}

fn split_top_level_and(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'(' | b'[' => depth += 1,
            b')' | b']' => depth = depth.saturating_sub(1),
            b'&' if depth == 0 && i + 1 < bytes.len() && bytes[i + 1] == b'&' => {
                parts.push(s[start..i].trim());
                i += 2;
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    let tail = s[start..].trim();
    if !tail.is_empty() {
        parts.push(tail);
    }
    parts
}

fn lower_inv_expr(
    expr: &Expr,
    sdef: &StructDef,
    bound_var: Option<&str>,
    extra_params: &BTreeSet<String>,
) -> Option<E> {
    match strip_parens(expr) {
        Expr::Lit(ExprLit {
            lit: Lit::Int(li), ..
        }) => li.base10_parse::<u64>().ok().map(E::konst),
        Expr::Lit(ExprLit {
            lit: Lit::Bool(lb), ..
        }) => Some(E::konst(u64::from(lb.value))),
        Expr::Path(p) => {
            let name = path_last_ident(p)?;
            if bound_var == Some(name.as_str())
                || sdef.const_generics.contains(&name)
                || extra_params.contains(&name)
            {
                Some(E::var(name))
            } else if sdef.fields.contains_key(&name) {
                Some(E::var(format!("{INV_FIELD_PREFIX}{name}")))
            } else {
                None
            }
        }
        Expr::Field(ExprField {
            base,
            member: Member::Named(ident),
            ..
        }) => {
            if let Expr::Path(p) = strip_parens(base) {
                if path_last_ident(p).as_deref() == Some("self") {
                    let fname = ident.to_string();
                    if sdef.fields.contains_key(&fname) {
                        return Some(E::var(format!("{INV_FIELD_PREFIX}{fname}")));
                    }
                }
            }
            None
        }
        Expr::Index(ExprIndex { expr: base, index, .. }) => {
            let is_init = match strip_parens(base) {
                Expr::Path(p) => path_last_ident(p).as_deref() == Some("init"),
                Expr::Field(ExprField {
                    base: b,
                    member: Member::Named(id),
                    ..
                }) => {
                    id == "init"
                        && matches!(strip_parens(b), Expr::Path(p) if path_last_ident(p).as_deref() == Some("self"))
                }
                _ => false,
            };
            if is_init {
                let k = lower_inv_expr(index, sdef, bound_var, extra_params)?;
                Some(E::get(INV_INIT_MAP, k))
            } else {
                None
            }
        }
        Expr::Binary(b) => {
            let l = lower_inv_expr(&b.left, sdef, bound_var, extra_params)?;
            let r = lower_inv_expr(&b.right, sdef, bound_var, extra_params)?;
            match b.op {
                BinOp::Add(_) => Some(E::add(l, r)),
                BinOp::Sub(_) => Some(E::sub(l, r)),
                BinOp::Mul(_) => match (&l, &r) {
                    (E::Const { value }, rhs) => Some(E::mul(*value, rhs.clone())),
                    (lhs, E::Const { value }) => Some(E::mul(*value, lhs.clone())),
                    _ => None,
                },
                _ => None,
            }
        }
        _ => None,
    }
}

fn lower_inv_cond_str(
    text: &str,
    sdef: &StructDef,
    bound_var: Option<&str>,
    extra_params: &BTreeSet<String>,
) -> Option<C> {
    let trimmed = text.trim();
    if let Some((lhs, rhs)) = split_top_level_implies(trimmed) {
        let lc = lower_inv_cond_str(lhs, sdef, bound_var, extra_params)?;
        let rc = lower_inv_cond_str(rhs, sdef, bound_var, extra_params)?;
        return Some(C::implies(lc, rc));
    }
    let expr = syn::parse_str::<Expr>(trimmed).ok()?;
    fn lower_c(
        expr: &Expr,
        sdef: &StructDef,
        bound_var: Option<&str>,
        extra_params: &BTreeSet<String>,
    ) -> Option<C> {
        match strip_parens(expr) {
            Expr::Lit(ExprLit {
                lit: Lit::Bool(lb), ..
            }) => Some(if lb.value { C::true_c() } else { C::false_c() }),
            Expr::Unary(ExprUnary {
                op: UnOp::Not(_),
                expr: inner,
                ..
            }) => Some(C::not(lower_c(inner, sdef, bound_var, extra_params)?)),
            Expr::Binary(b) => match b.op {
                BinOp::And(_) => Some(C::and(vec![
                    lower_c(&b.left, sdef, bound_var, extra_params)?,
                    lower_c(&b.right, sdef, bound_var, extra_params)?,
                ])),
                BinOp::Or(_) => Some(C::or(vec![
                    lower_c(&b.left, sdef, bound_var, extra_params)?,
                    lower_c(&b.right, sdef, bound_var, extra_params)?,
                ])),
                BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_) | BinOp::Eq(_)
                | BinOp::Ne(_) => {
                    let l = lower_inv_expr(&b.left, sdef, bound_var, extra_params)?;
                    let r = lower_inv_expr(&b.right, sdef, bound_var, extra_params)?;
                    Some(match b.op {
                        BinOp::Lt(_) => C::lt(l, r),
                        BinOp::Le(_) => C::le(l, r),
                        BinOp::Gt(_) => C::lt(r, l),
                        BinOp::Ge(_) => C::le(r, l),
                        BinOp::Eq(_) => C::eq(l, r),
                        BinOp::Ne(_) => C::not(C::eq(l, r)),
                        _ => unreachable!(),
                    })
                }
                _ => None,
            },
            _ => None,
        }
    }
    lower_c(&expr, sdef, bound_var, extra_params)
}

fn parse_struct_invariants(
    raw_lines: &[String],
    sdef: &StructDef,
    extra_params: &BTreeSet<String>,
    refusals: &mut Vec<String>,
) -> Vec<ParsedInvariant> {
    let mut out = Vec::new();
    for line in raw_lines {
        let trimmed = line.trim();
        // Form 1: `forall i: <cond>`
        if let Some(rest) = trimmed.strip_prefix("forall ") {
            let rest = rest.trim();
            if let Some((var_part, body_part)) = rest.split_once(':') {
                let var = var_part.trim().to_string();
                if let Some(cond) =
                    lower_inv_cond_str(body_part.trim(), sdef, Some(&var), extra_params)
                {
                    out.push(ParsedInvariant::Forall {
                        raw: trimmed.to_string(),
                        var,
                        cond,
                    });
                    continue;
                }
            }
            push_unique_refusal(
                refusals,
                format!(
                    "struct `{}` has unparseable `forall` invariant `{trimmed}` (refused fail-closed)",
                    sdef.name
                ),
            );
            continue;
        }

        // Split top-level `&&` so compound doc lines like `self.len <= self.cap && self.init_prefix(self.len)`
        // become clean individual invariants.
        let pieces = split_top_level_and(trimmed);
        for piece in pieces {
            // Form 2: `self.init_prefix(<expr>)`
            if let Some(inner) = piece
                .strip_prefix("self.init_prefix(")
                .and_then(|s| s.strip_suffix(')'))
            {
                if let Ok(len_expr) = syn::parse_str::<Expr>(inner.trim()) {
                    if let Some(bound_e) = lower_inv_expr(&len_expr, sdef, None, extra_params) {
                        let var = "i".to_string();
                        let cond = C::implies(
                            C::lt(E::var(var.clone()), bound_e),
                            C::eq(E::get(INV_INIT_MAP, E::var(var.clone())), E::konst(1)),
                        );
                        out.push(ParsedInvariant::Forall {
                            raw: piece.to_string(),
                            var,
                            cond,
                        });
                        continue;
                    }
                }
            }
            // Form 3: nested `forall` after `&&`
            if let Some(rest) = piece.strip_prefix("forall ") {
                let rest = rest.trim();
                if let Some((var_part, body_part)) = rest.split_once(':') {
                    let var = var_part.trim().to_string();
                    if let Some(cond) =
                        lower_inv_cond_str(body_part.trim(), sdef, Some(&var), extra_params)
                    {
                        out.push(ParsedInvariant::Forall {
                            raw: piece.to_string(),
                            var,
                            cond,
                        });
                        continue;
                    }
                }
            }
            // Form 4: plain quantifier-free invariant
            if let Some(cond) = lower_inv_cond_str(piece, sdef, None, extra_params) {
                out.push(ParsedInvariant::Plain {
                    raw: piece.to_string(),
                    cond,
                });
            } else {
                push_unique_refusal(
                    refusals,
                    format!(
                        "struct `{}` has unparseable invariant `{piece}` (refused fail-closed)",
                        sdef.name
                    ),
                );
            }
        }
    }
    out
}

/// Symbolic state along one execution path inside a struct constructor or method.
#[derive(Clone, Debug)]
struct StructExecPath {
    /// Entry-state `self.<field>` variable names (`self$<field>$0`).
    entry_fields: BTreeMap<String, E>,
    /// Current SSA values of `self.<field>`.
    cur_fields: BTreeMap<String, E>,
    /// Local variables (params and `let` bindings).
    locals: BTreeMap<String, LocalVal>,
    /// Path constraints accumulated from branches, `assert!`, and method preconditions.
    hyps: Vec<C>,
    /// `true` in constructors (all slots start uninit = 0); `false` in methods (`init0[k]`).
    init_base_zero: bool,
    /// Ordered sequence of ghost `init[idx] := val` updates performed on this path.
    init_updates: Vec<(E, E)>,
    /// Whether this path has already returned.
    returned: bool,
    /// For constructors: constructed `Self { ... }` field map when returning.
    constructed_self: Option<BTreeMap<String, E>>,
}

#[derive(Clone, Debug)]
enum LocalVal {
    Scalar(E),
    Bool(C),
    SlotRef { buf_field: String, idx: E },
    Unknown,
}

impl StructExecPath {
    /// Symbolic value of `init[key]` at the current point on this path.
    fn init_at(&self, key: E) -> E {
        let mut acc = if self.init_base_zero {
            E::konst(0)
        } else {
            E::get("init0", key.clone())
        };
        for (w_idx, w_val) in &self.init_updates {
            if w_idx == &key {
                acc = w_val.clone();
            } else {
                acc = E::ite(C::eq(key.clone(), w_idx.clone()), w_val.clone(), acc);
            }
        }
        acc
    }

    /// Instantiate a `ParsedInvariant` at the given `fields` snapshot and ghost-init state,
    /// using `k_term` for any `forall` bound variable.
    fn instantiate_inv(
        inv: &ParsedInvariant,
        fields: &BTreeMap<String, E>,
        init_fn: &impl Fn(E) -> E,
        k_term: Option<&E>,
    ) -> C {
        let mut vars = IndexMap::new();
        for (fname, fe) in fields {
            vars.insert(format!("{INV_FIELD_PREFIX}{fname}"), fe.clone());
        }
        let body = match inv {
            ParsedInvariant::Plain { cond, .. } => cond,
            ParsedInvariant::Forall { var, cond, .. } => {
                if let Some(kt) = k_term {
                    vars.insert(var.clone(), kt.clone());
                }
                cond
            }
        };
        let sub = Subst::vars_only(vars);
        let c1 = subst_c(body, &sub);
        replace_inv_init_map_c(&c1, init_fn)
    }

    /// Build all entry-state invariant hypotheses instantiated at `inst_keys` (complete for the
    /// array-property fragment when `inst_keys` contains every key read from `init0`).
    fn entry_invariant_hyps(&self, sdef: &StructDef, inst_keys: &[E]) -> Vec<C> {
        if self.init_base_zero {
            return Vec::new();
        }
        let init0 = |k: E| E::get("init0", k);
        let mut out = Vec::new();
        for inv in &sdef.invariants {
            match inv {
                ParsedInvariant::Plain { .. } => {
                    out.push(Self::instantiate_inv(inv, &self.entry_fields, &init0, None));
                }
                ParsedInvariant::Forall { .. } => {
                    for k in inst_keys {
                        out.push(Self::instantiate_inv(
                            inv,
                            &self.entry_fields,
                            &init0,
                            Some(k),
                        ));
                    }
                }
            }
        }
        out
    }
}

fn replace_inv_init_map_e(e: &E, init_fn: &impl Fn(E) -> E) -> E {
    match e {
        E::Var { .. } | E::Const { .. } => e.clone(),
        E::Get { map, key } => {
            let k = replace_inv_init_map_e(key, init_fn);
            if map == INV_INIT_MAP {
                init_fn(k)
            } else {
                E::get(map.clone(), k)
            }
        }
        E::Add { a, b } => E::add(
            replace_inv_init_map_e(a, init_fn),
            replace_inv_init_map_e(b, init_fn),
        ),
        E::Sub { a, b } => E::sub(
            replace_inv_init_map_e(a, init_fn),
            replace_inv_init_map_e(b, init_fn),
        ),
        E::Min { a, b } => E::min(
            replace_inv_init_map_e(a, init_fn),
            replace_inv_init_map_e(b, init_fn),
        ),
        E::Max { a, b } => E::max(
            replace_inv_init_map_e(a, init_fn),
            replace_inv_init_map_e(b, init_fn),
        ),
        E::Prod { a, b } => E::prod(
            replace_inv_init_map_e(a, init_fn),
            replace_inv_init_map_e(b, init_fn),
        ),
        E::Mul { k, a } => E::mul(*k, replace_inv_init_map_e(a, init_fn)),
        E::Tup { a, b } => E::tup(
            replace_inv_init_map_e(a, init_fn),
            replace_inv_init_map_e(b, init_fn),
        ),
        E::Proj { k, a } => E::proj(*k, replace_inv_init_map_e(a, init_fn)),
        E::If { c, then, els } => E::ite(
            replace_inv_init_map_c(c, init_fn),
            replace_inv_init_map_e(then, init_fn),
            replace_inv_init_map_e(els, init_fn),
        ),
    }
}

fn replace_inv_init_map_c(c: &C, init_fn: &impl Fn(E) -> E) -> C {
    match c {
        C::Lt { a, b } => C::lt(
            replace_inv_init_map_e(a, init_fn),
            replace_inv_init_map_e(b, init_fn),
        ),
        C::Le { a, b } => C::le(
            replace_inv_init_map_e(a, init_fn),
            replace_inv_init_map_e(b, init_fn),
        ),
        C::Eq { a, b } => C::eq(
            replace_inv_init_map_e(a, init_fn),
            replace_inv_init_map_e(b, init_fn),
        ),
        C::And { xs } => C::and(xs.iter().map(|x| replace_inv_init_map_c(x, init_fn)).collect()),
        C::Or { xs } => C::or(xs.iter().map(|x| replace_inv_init_map_c(x, init_fn)).collect()),
        C::Not { x } => C::not(replace_inv_init_map_c(x, init_fn)),
        C::Flag { .. } => c.clone(),
        C::All {
            key,
            keys,
            c: body,
            witness,
            finite,
        } => C::All {
            key: key.clone(),
            keys: keys.clone(),
            c: Box::new(replace_inv_init_map_c(body, init_fn)),
            witness: witness
                .as_ref()
                .map(|w| Box::new(replace_inv_init_map_e(w, init_fn))),
            finite: finite.clone(),
        },
    }
}

fn collect_init0_keys_e(e: &E, out: &mut Vec<E>) {
    match e {
        E::Var { .. } | E::Const { .. } => {}
        E::Get { map, key } => {
            if map == "init0" && !out.contains(key) {
                out.push((**key).clone());
            }
            collect_init0_keys_e(key, out);
        }
        E::Add { a, b }
        | E::Sub { a, b }
        | E::Min { a, b }
        | E::Max { a, b }
        | E::Prod { a, b }
        | E::Tup { a, b } => {
            collect_init0_keys_e(a, out);
            collect_init0_keys_e(b, out);
        }
        E::Mul { a, .. } | E::Proj { a, .. } => collect_init0_keys_e(a, out),
        E::If { c, then, els } => {
            collect_init0_keys_c(c, out);
            collect_init0_keys_e(then, out);
            collect_init0_keys_e(els, out);
        }
    }
}

fn collect_init0_keys_c(c: &C, out: &mut Vec<E>) {
    match c {
        C::Lt { a, b } | C::Le { a, b } | C::Eq { a, b } => {
            collect_init0_keys_e(a, out);
            collect_init0_keys_e(b, out);
        }
        C::And { xs } | C::Or { xs } => {
            for x in xs {
                collect_init0_keys_c(x, out);
            }
        }
        C::Not { x } => collect_init0_keys_c(x, out),
        C::Flag { .. } => {}
        C::All { c, .. } => collect_init0_keys_c(c, out),
    }
}

/// Check a single obligation `safe_cond` on `path` using `gdp_wired_solver::grow` +
/// `gdp_wired_kernel::check`, instantiating entry `forall` invariants at every `init0` key read!
fn check_struct_obligation_on_path(
    goal_name: String,
    sdef: &StructDef,
    path: &StructExecPath,
    extra_hyps: &[C],
    safe_cond: C,
) -> (SiteStatus, Verdict) {
    let negated = C::not(safe_cond);
    let mut keys = Vec::new();
    for h in &path.hyps {
        collect_init0_keys_c(h, &mut keys);
    }
    for h in extra_hyps {
        collect_init0_keys_c(h, &mut keys);
    }
    collect_init0_keys_c(&negated, &mut keys);

    let mut hyps = path.entry_invariant_hyps(sdef, &keys);
    hyps.extend(path.hyps.iter().cloned());
    hyps.extend(extra_hyps.iter().cloned());
    hyps.push(negated);

    let goal = Goal::new(goal_name, hyps);
    let verdict = prove_goal_checked(&goal);
    let status = if verdict.proven && verdict.checked {
        SiteStatus::Proven
    } else if verdict.stuck.as_deref() == Some("sat") {
        SiteStatus::Broken
    } else if verdict.stuck.as_deref() == Some("refused") {
        SiteStatus::Refused
    } else {
        SiteStatus::Unproven
    };
    (status, verdict)
}

/// Check whether `inv` holds at `(fields_snapshot, path's init state)`.
fn check_invariant_on_path(
    goal_name: String,
    sdef: &StructDef,
    path: &StructExecPath,
    fields_snapshot: &BTreeMap<String, E>,
    inv: &ParsedInvariant,
) -> (SiteStatus, Verdict) {
    let k_arb = E::var("gdp_k_arb");
    let init_fn = |k: E| path.init_at(k);
    let inst = match inv {
        ParsedInvariant::Plain { .. } => {
            StructExecPath::instantiate_inv(inv, fields_snapshot, &init_fn, None)
        }
        ParsedInvariant::Forall { .. } => {
            StructExecPath::instantiate_inv(inv, fields_snapshot, &init_fn, Some(&k_arb))
        }
    };
    check_struct_obligation_on_path(goal_name, sdef, path, &[], inst)
}

#[derive(Clone, Debug)]
struct PendingStructCheck {
    id: String,
    kind: StructObligationKind,
    span_line: usize,
    description: String,
    status: SiteStatus,
    verdict: Verdict,
}

fn combine_status_verdict(
    prev: Option<(SiteStatus, Verdict)>,
    next: (SiteStatus, Verdict),
) -> (SiteStatus, Verdict) {
    match prev {
        None => next,
        Some((ps, pv)) => match (ps, next.0) {
            (SiteStatus::Broken, _) => (ps, pv),
            (_, SiteStatus::Broken) => next,
            (SiteStatus::Refused, _) => (ps, pv),
            (_, SiteStatus::Refused) => next,
            (SiteStatus::Unproven, _) => (ps, pv),
            (_, SiteStatus::Unproven) => next,
            (SiteStatus::Proven, SiteStatus::Proven) => (SiteStatus::Proven, pv),
        },
    }
}

struct MethodVerifier<'a, 'src> {
    sdef: &'a StructDef,
    method_name: String,
    method_line: usize,
    is_constructor: bool,
    is_mut_self: bool,
    locator: &'a mut LineLocator<'src>,
    refusals: &'a mut Vec<String>,
    checks: Vec<PendingStructCheck>,
    obligation_counter: &'a mut usize,
    /// Aggregated unwind checks keyed by `(panic_site, invariant_raw)`.
    unwind_agg: IndexMap<(String, String), UnwindAggEntry>,
}

type UnwindAggEntry = (usize, String, (SiteStatus, Verdict));

impl<'a, 'src> MethodVerifier<'a, 'src> {
    fn next_id(&mut self, tag: &str) -> String {
        *self.obligation_counter += 1;
        format!(
            "struct_{}_{}_{}_{}",
            self.sdef.name, self.method_name, tag, *self.obligation_counter
        )
    }

    fn record_site_check(
        &mut self,
        site_kind: &str,
        needle: &str,
        path: &StructExecPath,
        safe_cond: C,
        description: String,
    ) {
        let id = self.next_id(site_kind);
        let span_line = self.locator.find_next(needle, self.method_line);
        let (status, verdict) =
            check_struct_obligation_on_path(id.clone(), self.sdef, path, &[], safe_cond);
        self.checks.push(PendingStructCheck {
            id,
            kind: StructObligationKind::MethodUnsafeSite {
                method: self.method_name.clone(),
                site_kind: site_kind.to_string(),
            },
            span_line,
            description,
            status,
            verdict,
        });
    }

    fn record_unwind_check(&mut self, panic_site: &str, needle: &str, path: &StructExecPath) {
        if !self.is_mut_self || self.is_constructor {
            return;
        }
        let span_line = self.locator.find_next(needle, self.method_line);
        for inv in &self.sdef.invariants {
            let key = (panic_site.to_string(), inv.raw().to_string());
            let goal_name = format!(
                "unwind_{}_{}_{}",
                self.sdef.name,
                self.method_name,
                self.unwind_agg.len() + 1
            );
            let res = check_invariant_on_path(goal_name, self.sdef, path, &path.cur_fields, inv);
            let desc = format!(
                "invariant `{}` must hold at potentially-panicking site `{panic_site}` in `{}::{}`",
                inv.raw(),
                self.sdef.name,
                self.method_name
            );
            match self.unwind_agg.get_mut(&key) {
                Some((_, _, existing)) => {
                    let prev = existing.clone();
                    *existing = combine_status_verdict(Some(prev), res);
                }
                None => {
                    self.unwind_agg.insert(key, (span_line, desc, res));
                }
            }
        }
    }

    /// Recognize buffer slot expression `self.<buf>[idx]` or `self.<buf>.get_unchecked[_mut](idx)`
    /// or a local `SlotRef` bound to one. Returns `(buf_field, idx_expr, is_unchecked)`.
    fn recognize_slot_access(
        &mut self,
        expr: &Expr,
        path: &mut StructExecPath,
    ) -> Option<(String, E, bool)> {
        match strip_parens_and_deref(expr) {
            Expr::Path(p) => {
                let name = path_last_ident(p)?;
                if let Some(LocalVal::SlotRef { buf_field, idx }) = path.locals.get(&name) {
                    return Some((buf_field.clone(), idx.clone(), true));
                }
                None
            }
            Expr::Index(idx) => {
                let buf_field = self.recognize_self_buffer(&idx.expr)?;
                let idx_e = self.eval_expr(&idx.index, path)?;
                Some((buf_field, idx_e, false))
            }
            Expr::MethodCall(mc)
                if matches!(
                    mc.method.to_string().as_str(),
                    "get_unchecked" | "get_unchecked_mut"
                ) && mc.args.len() == 1 =>
            {
                let buf_field = self.recognize_self_buffer(&mc.receiver)?;
                let idx_e = self.eval_expr(&mc.args[0], path)?;
                Some((buf_field, idx_e, true))
            }
            _ => None,
        }
    }

    fn recognize_self_field(&self, expr: &Expr) -> Option<String> {
        if let Expr::Field(ExprField {
            base,
            member: Member::Named(id),
            ..
        }) = strip_parens_and_deref(expr)
        {
            if let Expr::Path(p) = strip_parens_and_deref(base) {
                if path_last_ident(p).as_deref() == Some("self") {
                    let fname = id.to_string();
                    if self.sdef.fields.contains_key(&fname) {
                        return Some(fname);
                    }
                }
            }
        }
        None
    }

    fn recognize_self_buffer(&self, expr: &Expr) -> Option<String> {
        let fname = self.recognize_self_field(expr)?;
        if matches!(
            self.sdef.fields.get(&fname),
            Some(StructFieldKind::Buffer { .. })
        ) {
            Some(fname)
        } else {
            None
        }
    }

    fn is_self_expr(expr: &Expr) -> bool {
        matches!(
            strip_parens_and_deref(expr),
            Expr::Path(p) if path_last_ident(p).as_deref() == Some("self")
        )
    }

    fn eval_expr(&mut self, expr: &Expr, path: &mut StructExecPath) -> Option<E> {
        match strip_parens(expr) {
            Expr::Lit(ExprLit {
                lit: Lit::Int(li), ..
            }) => {
                let v = li.base10_parse::<u64>().ok()?;
                if v <= SAFE_MAX as u64 {
                    Some(E::konst(v))
                } else {
                    None
                }
            }
            Expr::Lit(ExprLit {
                lit: Lit::Bool(lb), ..
            }) => Some(E::konst(u64::from(lb.value))),
            Expr::Path(p) => {
                let name = path_last_ident(p)?;
                if self.sdef.const_generics.contains(&name) {
                    return Some(E::var(name));
                }
                match path.locals.get(&name) {
                    Some(LocalVal::Scalar(e)) => Some(e.clone()),
                    _ => None,
                }
            }
            Expr::Field(_) => {
                let fname = self.recognize_self_field(expr)?;
                path.cur_fields.get(&fname).cloned()
            }
            Expr::Reference(r) => self.eval_expr(&r.expr, path),
            Expr::Unary(u) => match u.op {
                UnOp::Deref(_) => {
                    let _ = self.eval_expr(&u.expr, path);
                    None
                }
                _ => {
                    let _ = self.eval_expr(&u.expr, path);
                    None
                }
            },
            Expr::Cast(c) => self.eval_expr(&c.expr, path),
            Expr::Unsafe(u) => {
                if let Some(single) = single_block_expr(&u.block) {
                    self.eval_expr(single, path)
                } else {
                    let mut paths = vec![path.clone()];
                    self.exec_stmts(&u.block.stmts, &mut paths);
                    if let Some(first) = paths.into_iter().next() {
                        *path = first;
                    }
                    None
                }
            }
            Expr::Block(b) => {
                if let Some(single) = single_block_expr(&b.block) {
                    self.eval_expr(single, path)
                } else {
                    let mut paths = vec![path.clone()];
                    self.exec_stmts(&b.block.stmts, &mut paths);
                    if let Some(first) = paths.into_iter().next() {
                        *path = first;
                    }
                    None
                }
            }
            Expr::Binary(b) => {
                let l = self.eval_expr(&b.left, path);
                let r = self.eval_expr(&b.right, path);
                match b.op {
                    BinOp::Add(_) => Some(E::add(l?, r?)),
                    BinOp::Sub(_) => {
                        let (le, re) = (l?, r?);
                        Some(E::sub(le, re))
                    }
                    BinOp::Mul(_) => match (l?, r?) {
                        (E::Const { value }, rhs) => Some(E::mul(value, rhs)),
                        (lhs, E::Const { value }) => Some(E::mul(value, lhs)),
                        _ => None,
                    },
                    _ => None,
                }
            }
            Expr::MethodCall(mc) => self.eval_method_call(mc, path),
            Expr::Call(c) => self.eval_call(c, path),
            Expr::Index(idx) => {
                let idx_e = self.eval_expr(&idx.index, path);
                if let Some(buf_field) = self.recognize_self_buffer(&idx.expr) {
                    if let Some(ie) = idx_e {
                        let bound = if self.sdef.buffer_is_maybe_uninit(&buf_field) {
                            self.sdef.cap_expr(&path.cur_fields)
                        } else {
                            path.cur_fields
                                .get("len")
                                .cloned()
                                .or_else(|| self.sdef.cap_expr(&path.cur_fields))
                        };
                        if let Some(b) = bound {
                            let mut guards = Vec::new();
                            collect_sub_guards_e(&ie, &mut guards);
                            guards.push(C::lt(ie, b));
                            self.record_site_check(
                                "index",
                                "[",
                                path,
                                and_conds(guards),
                                format!("buffer index in `{}::{}` must be in bounds", self.sdef.name, self.method_name),
                            );
                        }
                    }
                }
                None
            }
            Expr::Macro(em) => {
                let mname = macro_last_ident(&em.mac);
                if matches!(
                    mname.as_str(),
                    "panic" | "todo" | "unimplemented" | "unreachable" | "assert" | "assert_eq"
                        | "assert_ne"
                ) {
                    self.record_unwind_check(&format!("{mname}!"), &mname, path);
                }
                None
            }
            Expr::Struct(es) => {
                if let Some(map) = self.extract_constructed_self(es, path) {
                    path.constructed_self = Some(map);
                }
                None
            }
            Expr::Repeat(rep) => {
                // e.g. `[MaybeUninit::uninit(); 16]` or `[const { MaybeUninit::uninit() }; CAP]`
                let _ = &rep.expr;
                None
            }
            Expr::Array(arr) => {
                for el in &arr.elems {
                    let _ = self.eval_expr(el, path);
                }
                None
            }
            Expr::Tuple(tup) => {
                for el in &tup.elems {
                    let _ = self.eval_expr(el, path);
                }
                None
            }
            _ => None,
        }
    }

    fn eval_call(&mut self, c: &ExprCall, path: &mut StructExecPath) -> Option<E> {
        let full = match strip_parens(&c.func) {
            Expr::Path(p) => path_to_string(p),
            _ => "<closure_call>".to_string(),
        };
        let last = match strip_parens(&c.func) {
            Expr::Path(p) => path_last_ident(p).unwrap_or_default(),
            _ => String::new(),
        };

        // Evaluate arguments first (including constructor returns like `Some(Self { ... })`).
        for arg in &c.args {
            let _ = self.eval_expr(arg, path);
        }

        // Known non-panicking constructors / helpers.
        if matches!(
            last.as_str(),
            "Some"
                | "None"
                | "Ok"
                | "Err"
                | "uninit"
                | "uninit_array"
                | "zeroed"
                | "new"
                | "size_of"
                | "align_of"
        ) || full.starts_with("MaybeUninit::")
            || full.starts_with("core::mem::MaybeUninit::")
            || full.starts_with("std::mem::MaybeUninit::")
            || full.starts_with("Option::")
            || full.starts_with("Result::")
        {
            return None;
        }

        // Unknown external function call inside `&mut self`: may panic/unwind!
        self.record_unwind_check(&format!("{full}()"), &last, path);
        None
    }

    fn eval_method_call(&mut self, mc: &ExprMethodCall, path: &mut StructExecPath) -> Option<E> {
        let m = mc.method.to_string();

        // 1. `slot.write(val)` on `self.buf[idx]` / `self.buf.get_unchecked_mut(idx)`
        if m == "write" && mc.args.len() == 1 {
            // Evaluate value expression FIRST (if it calls e.g. `val.clone()`, unwind check runs
            // before slot write!).
            let _ = self.eval_expr(&mc.args[0], path);
            if let Some((buf_field, idx_e, _is_unchecked)) =
                self.recognize_slot_access(&mc.receiver, path)
            {
                if let Some(cap) = self.sdef.cap_expr(&path.cur_fields) {
                    let mut guards = Vec::new();
                    collect_sub_guards_e(&idx_e, &mut guards);
                    guards.push(C::lt(idx_e.clone(), cap));
                    self.record_site_check(
                        "write_bounds",
                        "write",
                        path,
                        and_conds(guards),
                        format!(
                            "`self.{buf_field}[idx].write(...)` in `{}::{}` requires idx < cap",
                            self.sdef.name, self.method_name
                        ),
                    );
                }
                path.init_updates.push((idx_e, E::konst(1)));
                return None;
            }
        }

        // 2. `assume_init_ref` / `assume_init_mut` -> requires `idx < cap && init[idx] == 1`
        if matches!(m.as_str(), "assume_init_ref" | "assume_init_mut") && mc.args.is_empty() {
            if let Some((buf_field, idx_e, _)) = self.recognize_slot_access(&mc.receiver, path) {
                let mut guards = Vec::new();
                collect_sub_guards_e(&idx_e, &mut guards);
                if let Some(cap) = self.sdef.cap_expr(&path.cur_fields) {
                    guards.push(C::lt(idx_e.clone(), cap));
                }
                guards.push(C::eq(path.init_at(idx_e), E::konst(1)));
                self.record_site_check(
                    &m,
                    &m,
                    path,
                    and_conds(guards),
                    format!(
                        "`self.{buf_field}[idx].{m}()` in `{}::{}` requires idx < cap && init[idx] == 1",
                        self.sdef.name, self.method_name
                    ),
                );
                return None;
            }
        }

        // 3. `assume_init_read` / `assume_init_drop` -> requires `idx < cap && init[idx] == 1` AND sets `init[idx] = 0`!
        if matches!(m.as_str(), "assume_init_read" | "assume_init_drop") && mc.args.is_empty() {
            if let Some((buf_field, idx_e, _)) = self.recognize_slot_access(&mc.receiver, path) {
                let mut guards = Vec::new();
                collect_sub_guards_e(&idx_e, &mut guards);
                if let Some(cap) = self.sdef.cap_expr(&path.cur_fields) {
                    guards.push(C::lt(idx_e.clone(), cap));
                }
                guards.push(C::eq(path.init_at(idx_e.clone()), E::konst(1)));
                self.record_site_check(
                    &m,
                    &m,
                    path,
                    and_conds(guards),
                    format!(
                        "`self.{buf_field}[idx].{m}()` in `{}::{}` requires idx < cap && init[idx] == 1 (and consumes init)",
                        self.sdef.name, self.method_name
                    ),
                );
                // Slot is now moved out / dropped -> uninitialized! Prevents double-read / double-drop.
                path.init_updates.push((idx_e, E::konst(0)));
                // Dropping arbitrary T can panic/unwind!
                if m == "assume_init_drop" {
                    self.record_unwind_check("assume_init_drop()", "assume_init_drop", path);
                }
                return None;
            }
        }

        // 4. `self.set_len(new_len)` or `self.buf.set_len(new_len)`
        if m == "set_len" && mc.args.len() == 1 {
            let is_self_or_buf =
                Self::is_self_expr(&mc.receiver) || self.recognize_self_buffer(&mc.receiver).is_some();
            if is_self_or_buf {
                if let Some(new_len) = self.eval_expr(&mc.args[0], path) {
                    let k_arb = E::var("gdp_k_set_len");
                    let mut guards = Vec::new();
                    collect_sub_guards_e(&new_len, &mut guards);
                    if let Some(cap) = self.sdef.cap_expr(&path.cur_fields) {
                        guards.push(C::le(new_len.clone(), cap));
                    }
                    guards.push(C::implies(
                        C::lt(k_arb.clone(), new_len.clone()),
                        C::eq(path.init_at(k_arb), E::konst(1)),
                    ));
                    self.record_site_check(
                        "set_len",
                        "set_len",
                        path,
                        and_conds(guards),
                        format!(
                            "`set_len(new_len)` in `{}::{}` requires new_len <= cap && forall i < new_len: init[i] == 1",
                            self.sdef.name, self.method_name
                        ),
                    );
                    if path.cur_fields.contains_key("len") {
                        path.cur_fields.insert("len".to_string(), new_len);
                    }
                    return None;
                } else {
                    push_unique_refusal(
                        self.refusals,
                        format!(
                            "`{}::{}` calls `set_len` with an unmodeled length expression (refused fail-closed)",
                            self.sdef.name, self.method_name
                        ),
                    );
                    return None;
                }
            }
        }

        // 5. Standalone `self.buf.get_unchecked(idx)` / `get_unchecked_mut(idx)`
        if matches!(m.as_str(), "get_unchecked" | "get_unchecked_mut") && mc.args.len() == 1 {
            if let Some(buf_field) = self.recognize_self_buffer(&mc.receiver) {
                if let Some(idx_e) = self.eval_expr(&mc.args[0], path) {
                    let bound = if self.sdef.buffer_is_maybe_uninit(&buf_field) {
                        self.sdef.cap_expr(&path.cur_fields)
                    } else {
                        path.cur_fields
                            .get("len")
                            .cloned()
                            .or_else(|| self.sdef.cap_expr(&path.cur_fields))
                    };
                    if let Some(b) = bound {
                        let mut guards = Vec::new();
                        collect_sub_guards_e(&idx_e, &mut guards);
                        guards.push(C::lt(idx_e, b));
                        self.record_site_check(
                            &m,
                            &m,
                            path,
                            and_conds(guards),
                            format!(
                                "`self.{buf_field}.{m}(idx)` in `{}::{}` must be in bounds",
                                self.sdef.name, self.method_name
                            ),
                        );
                    }
                    return None;
                }
            }
        }

        // 6. Pure length/capacity readers on `self` or `self.buf`
        if m == "len" && mc.args.is_empty() {
            if Self::is_self_expr(&mc.receiver) {
                return path.cur_fields.get("len").cloned();
            }
            if let Some(buf_field) = self.recognize_self_buffer(&mc.receiver) {
                if let Some(StructFieldKind::Buffer {
                    fixed_cap: Some(c), ..
                }) = self.sdef.fields.get(&buf_field)
                {
                    return Some(c.clone());
                }
                return path.cur_fields.get("len").cloned();
            }
        }
        if m == "capacity" && mc.args.is_empty() && Self::is_self_expr(&mc.receiver) {
            return self.sdef.cap_expr(&path.cur_fields);
        }

        // 7. Known pure scalar arithmetic helpers
        if matches!(
            m.as_str(),
            "saturating_sub" | "min" | "max" | "wrapping_add" | "wrapping_sub"
        ) && mc.args.len() == 1
        {
            let a = self.eval_expr(&mc.receiver, path);
            let b = self.eval_expr(&mc.args[0], path);
            return match (m.as_str(), a, b) {
                ("saturating_sub", Some(x), Some(y)) => Some(E::sub(x, y)),
                ("min", Some(x), Some(y)) => Some(E::min(x, y)),
                ("max", Some(x), Some(y)) => Some(E::max(x, y)),
                _ => None,
            };
        }

        // Evaluate receiver & arguments before checking unwind/refusal.
        let _ = self.eval_expr(&mc.receiver, path);
        for arg in &mc.args {
            let _ = self.eval_expr(arg, path);
        }

        // If calling an unknown method on `self` in a `&mut self` method, fail closed!
        if Self::is_self_expr(&mc.receiver) && !matches!(m.as_str(), "is_empty") {
            push_unique_refusal(
                self.refusals,
                format!(
                    "`{}::{}` calls unmodeled self method `.{m}()` (refused fail-closed)",
                    self.sdef.name, self.method_name
                ),
            );
            return None;
        }

        // Known non-panicking standard methods (e.g., `Option::is_some`, `is_none`).
        if matches!(m.as_str(), "is_empty" | "is_some" | "is_none" | "is_ok" | "is_err") {
            return None;
        }

        // Potentially-panicking method call (e.g., `val.clone()`, `iter.next()`, `.unwrap()`, `.expect()`):
        // check ALL struct invariants at this intermediate state!
        let recv_label = match strip_parens(&mc.receiver) {
            Expr::Path(p) => format!("{}.{m}()", path_to_string(p)),
            _ => format!(".{m}()"),
        };
        self.record_unwind_check(&recv_label, &m, path);
        None
    }

    fn eval_cond(&mut self, expr: &Expr, path: &mut StructExecPath) -> Option<C> {
        match strip_parens(expr) {
            Expr::Lit(ExprLit {
                lit: Lit::Bool(lb), ..
            }) => Some(if lb.value { C::true_c() } else { C::false_c() }),
            Expr::Unary(ExprUnary {
                op: UnOp::Not(_),
                expr: inner,
                ..
            }) => Some(C::not(self.eval_cond(inner, path)?)),
            Expr::Path(p) => {
                let name = path_last_ident(p)?;
                match path.locals.get(&name).cloned() {
                    Some(LocalVal::Bool(c)) => Some(c),
                    Some(LocalVal::Scalar(e)) => Some(C::eq(e, E::konst(1))),
                    _ => None,
                }
            }
            Expr::MethodCall(mc) if mc.method == "is_empty" && mc.args.is_empty() => {
                if Self::is_self_expr(&mc.receiver) {
                    let len = path.cur_fields.get("len")?.clone();
                    return Some(C::eq(len, E::konst(0)));
                }
                None
            }
            Expr::Binary(b) => match b.op {
                BinOp::And(_) => {
                    let l = self.eval_cond(&b.left, path)?;
                    let r = self.eval_cond(&b.right, path)?;
                    Some(C::and(vec![l, r]))
                }
                BinOp::Or(_) => {
                    let l = self.eval_cond(&b.left, path)?;
                    let r = self.eval_cond(&b.right, path)?;
                    Some(C::or(vec![l, r]))
                }
                BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_) | BinOp::Eq(_)
                | BinOp::Ne(_) => {
                    let l = self.eval_expr(&b.left, path)?;
                    let r = self.eval_expr(&b.right, path)?;
                    Some(match b.op {
                        BinOp::Lt(_) => C::lt(l, r),
                        BinOp::Le(_) => C::le(l, r),
                        BinOp::Gt(_) => C::lt(r, l),
                        BinOp::Ge(_) => C::le(r, l),
                        BinOp::Eq(_) => C::eq(l, r),
                        BinOp::Ne(_) => C::not(C::eq(l, r)),
                        _ => unreachable!(),
                    })
                }
                _ => {
                    let _ = self.eval_expr(expr, path);
                    None
                }
            },
            other => {
                let _ = self.eval_expr(other, path);
                None
            }
        }
    }

    fn extract_constructed_self(
        &mut self,
        es: &ExprStruct,
        path: &mut StructExecPath,
    ) -> Option<BTreeMap<String, E>> {
        let name = es.path.segments.last()?.ident.to_string();
        if name != "Self" && name != self.sdef.name {
            return None;
        }
        let mut fields = BTreeMap::new();
        for fv in &es.fields {
            if let Member::Named(id) = &fv.member {
                let fname = id.to_string();
                let val = self.eval_expr(&fv.expr, path);
                if let Some(e) = val {
                    fields.insert(fname, e);
                }
            }
        }
        Some(fields)
    }

    fn exec_stmts(&mut self, stmts: &[Stmt], paths: &mut Vec<StructExecPath>) {
        for stmt in stmts {
            let mut next_paths = Vec::new();
            for mut p in std::mem::take(paths) {
                if p.returned {
                    next_paths.push(p);
                    continue;
                }
                match stmt {
                    Stmt::Local(loc) => {
                        let name = pat_ident(&loc.pat);
                        let val = if let Some(init) = &loc.init {
                            if let Some((buf_field, idx, _)) =
                                self.recognize_slot_access(&init.expr, &mut p)
                            {
                                LocalVal::SlotRef { buf_field, idx }
                            } else if let Some(e) = self.eval_expr(&init.expr, &mut p) {
                                LocalVal::Scalar(e)
                            } else {
                                LocalVal::Unknown
                            }
                        } else {
                            LocalVal::Unknown
                        };
                        if let Some(n) = name {
                            p.locals.insert(n, val);
                        }
                        next_paths.push(p);
                    }
                    Stmt::Macro(sm) => {
                        let mname = macro_last_ident(&sm.mac);
                        if matches!(mname.as_str(), "assert" | "debug_assert") {
                            if let Ok(cond_expr) = syn::parse2::<Expr>(sm.mac.tokens.clone()) {
                                if let Some(c) = self.eval_cond(&cond_expr, &mut p) {
                                    // Note: `assert!` can panic if `!c` is reachable, so check unwind safety
                                    // on the failing branch `!c`!
                                    let mut fail_p = p.clone();
                                    fail_p.hyps.push(C::not(c.clone()));
                                    self.record_unwind_check(
                                        &format!("{mname}!"),
                                        &mname,
                                        &fail_p,
                                    );
                                    p.hyps.push(c);
                                }
                            }
                        } else if matches!(
                            mname.as_str(),
                            "panic" | "todo" | "unimplemented" | "unreachable" | "assert_eq"
                                | "assert_ne"
                        ) {
                            self.record_unwind_check(&format!("{mname}!"), &mname, &p);
                            if matches!(
                                mname.as_str(),
                                "panic" | "todo" | "unimplemented" | "unreachable"
                            ) {
                                p.returned = true;
                            }
                        }
                        next_paths.push(p);
                    }
                    Stmt::Expr(e, _) => {
                        self.exec_expr_stmt(e, p, &mut next_paths);
                    }
                    Stmt::Item(_) => {
                        next_paths.push(p);
                    }
                }
                if next_paths.len() > MAX_STRUCT_PATHS {
                    push_unique_refusal(
                        self.refusals,
                        format!(
                            "`{}::{}` exceeded symbolic path limit ({MAX_STRUCT_PATHS}) (refused fail-closed)",
                            self.sdef.name, self.method_name
                        ),
                    );
                    next_paths.truncate(MAX_STRUCT_PATHS);
                    break;
                }
            }
            *paths = next_paths;
        }
    }

    fn exec_expr_stmt(
        &mut self,
        expr: &Expr,
        mut p: StructExecPath,
        out: &mut Vec<StructExecPath>,
    ) {
        match strip_parens(expr) {
            Expr::Assign(a) => {
                let rhs = self.eval_expr(&a.right, &mut p);
                if let Some(fname) = self.recognize_self_field(&a.left) {
                    if let Some(e) = rhs {
                        p.cur_fields.insert(fname, e);
                    } else {
                        push_unique_refusal(
                            self.refusals,
                            format!(
                                "`{}::{}` assigns unmodeled value to `self.{fname}` (refused fail-closed)",
                                self.sdef.name, self.method_name
                            ),
                        );
                    }
                } else if let Expr::Path(ep) = strip_parens(&a.left) {
                    if let Some(n) = path_last_ident(ep) {
                        p.locals.insert(
                            n,
                            rhs.map_or(LocalVal::Unknown, LocalVal::Scalar),
                        );
                    }
                }
                out.push(p);
            }
            Expr::Binary(b)
                if matches!(b.op, BinOp::AddAssign(_) | BinOp::SubAssign(_)) =>
            {
                let rhs = self.eval_expr(&b.right, &mut p);
                if let Some(fname) = self.recognize_self_field(&b.left) {
                    let cur = p.cur_fields.get(&fname).cloned();
                    match (cur, rhs) {
                        (Some(c), Some(r)) => {
                            let next = match b.op {
                                BinOp::AddAssign(_) => E::add(c, r),
                                BinOp::SubAssign(_) => {
                                    // Emit underflow check `c >= r` for unsigned field subtraction!
                                    self.record_site_check(
                                        "sub_underflow",
                                        "-=",
                                        &p,
                                        C::le(r.clone(), c.clone()),
                                        format!(
                                            "`self.{fname} -= rhs` in `{}::{}` must not underflow",
                                            self.sdef.name, self.method_name
                                        ),
                                    );
                                    E::sub(c, r)
                                }
                                _ => unreachable!(),
                            };
                            p.cur_fields.insert(fname, next);
                        }
                        _ => {
                            push_unique_refusal(
                                self.refusals,
                                format!(
                                    "`{}::{}` performs unmodeled compound assignment to `self.{fname}` (refused fail-closed)",
                                    self.sdef.name, self.method_name
                                ),
                            );
                        }
                    }
                } else if let Expr::Path(ep) = strip_parens(&b.left) {
                    if let Some(n) = path_last_ident(ep) {
                        if let (Some(LocalVal::Scalar(c)), Some(r)) =
                            (p.locals.get(&n).cloned(), rhs)
                        {
                            let next = match b.op {
                                BinOp::AddAssign(_) => E::add(c, r),
                                BinOp::SubAssign(_) => E::sub(c, r),
                                _ => unreachable!(),
                            };
                            p.locals.insert(n, LocalVal::Scalar(next));
                        }
                    }
                }
                out.push(p);
            }
            Expr::If(eif) => {
                let cond_c = self.eval_cond(&eif.cond, &mut p);

                let mut then_p = p.clone();
                if let Some(c) = &cond_c {
                    then_p.hyps.push(c.clone());
                }
                let mut then_paths = vec![then_p];
                self.exec_stmts(&eif.then_branch.stmts, &mut then_paths);
                out.extend(then_paths);

                let mut else_p = p;
                if let Some(c) = cond_c {
                    else_p.hyps.push(C::not(c));
                }
                if let Some((_, eb)) = &eif.else_branch {
                    match eb.as_ref() {
                        Expr::Block(b) => {
                            let mut else_paths = vec![else_p];
                            self.exec_stmts(&b.block.stmts, &mut else_paths);
                            out.extend(else_paths);
                        }
                        other => self.exec_expr_stmt(other, else_p, out),
                    }
                } else {
                    out.push(else_p);
                }
            }
            Expr::Return(ExprReturn { expr: ret_e, .. }) => {
                if let Some(re) = ret_e {
                    let _ = self.eval_expr(re, &mut p);
                }
                p.returned = true;
                out.push(p);
            }
            Expr::Unsafe(u) => {
                let mut sub = vec![p];
                self.exec_stmts(&u.block.stmts, &mut sub);
                out.extend(sub);
            }
            Expr::Block(b) => {
                let mut sub = vec![p];
                self.exec_stmts(&b.block.stmts, &mut sub);
                out.extend(sub);
            }
            Expr::While(_) | Expr::Loop(_) | Expr::ForLoop(_) => {
                push_unique_refusal(
                    self.refusals,
                    format!(
                        "`{}::{}` contains a loop inside a struct method (verify loops with `check_rust_loop_safety`; refused fail-closed here)",
                        self.sdef.name, self.method_name
                    ),
                );
                out.push(p);
            }
            other => {
                let _ = self.eval_expr(other, &mut p);
                out.push(p);
            }
        }
    }
}

fn returns_self(ret: &syn::ReturnType, struct_name: &str) -> bool {
    let syn::ReturnType::Type(_, ty) = ret else {
        return false;
    };
    fn mentions_self_ty(ty: &Type, struct_name: &str) -> bool {
        match ty {
            Type::Path(tp) => tp.path.segments.iter().any(|s| {
                let n = s.ident.to_string();
                if n == "Self" || n == struct_name {
                    return true;
                }
                if let PathArguments::AngleBracketed(ab) = &s.arguments {
                    ab.args.iter().any(|a| match a {
                        GenericArgument::Type(inner) => mentions_self_ty(inner, struct_name),
                        _ => false,
                    })
                } else {
                    false
                }
            }),
            Type::Group(g) => mentions_self_ty(&g.elem, struct_name),
            Type::Paren(p) => mentions_self_ty(&p.elem, struct_name),
            _ => false,
        }
    }
    mentions_self_ty(ty, struct_name)
}

#[allow(clippy::too_many_arguments)]
fn verify_struct_method(
    sdef: &StructDef,
    m: &syn::ImplItemFn,
    locator: &mut LineLocator<'_>,
    methods_analyzed: &mut Vec<String>,
    results: &mut Vec<StructObligationResult>,
    refusals: &mut Vec<String>,
    obligation_counter: &mut usize,
) {
    let mname = m.sig.ident.to_string();
    let qname = format!("{}::{mname}", sdef.name);
    methods_analyzed.push(qname.clone());
    let method_line = locator.find_fn_line(&mname);

    if m.sig.abi.is_some() {
        push_unique_refusal(
            refusals,
            format!("method `{qname}` declares an extern ABI (refused fail-closed)"),
        );
        return;
    }

    scan_forbidden_constructs_block(&m.block, &qname, refusals);

    let mut has_self = false;
    let mut is_mut_self = false;
    let mut param_locals: BTreeMap<String, LocalVal> = BTreeMap::new();
    let mut param_hyps: Vec<C> = Vec::new();
    let mut param_names: BTreeSet<String> = BTreeSet::new();

    for inp in &m.sig.inputs {
        match inp {
            FnArg::Receiver(r) => {
                has_self = true;
                if r.mutability.is_some() {
                    is_mut_self = true;
                }
            }
            FnArg::Typed(pt) => {
                if type_contains_raw_ptr(&pt.ty) {
                    push_unique_refusal(
                        refusals,
                        format!("method `{qname}` takes a raw pointer parameter (refused fail-closed)"),
                    );
                    continue;
                }
                if let Some(pname) = pat_ident(&pt.pat) {
                    match classify_simple_type(&pt.ty) {
                        SimpleType::Unsigned(ut) => {
                            param_names.insert(pname.clone());
                            if let Some(ub) = ut.exact_upper_bound() {
                                param_hyps.push(C::le(E::var(pname.clone()), E::konst(ub)));
                            }
                            param_locals.insert(pname.clone(), LocalVal::Scalar(E::var(pname)));
                        }
                        SimpleType::Bool => {
                            param_names.insert(pname.clone());
                            param_hyps.push(C::le(E::var(pname.clone()), E::konst(1)));
                            param_locals.insert(
                                pname.clone(),
                                LocalVal::Bool(C::eq(E::var(pname), E::konst(1))),
                            );
                        }
                        _ => {
                            param_locals.insert(pname, LocalVal::Unknown);
                        }
                    }
                }
            }
        }
    }

    let is_constructor = !has_self && returns_self(&m.sig.output, &sdef.name);
    if !has_self && !is_constructor {
        return;
    }

    // Parse optional `/// requires: ...` doc comments on the method.
    let req_lines = extract_doc_directives(&m.attrs, "requires");
    let req_invs = parse_struct_invariants(&req_lines, sdef, &param_names, refusals);

    let mut entry_fields = BTreeMap::new();
    for (fname, fkind) in &sdef.fields {
        match fkind {
            StructFieldKind::Scalar { ty } => {
                let vname = format!("self${fname}$0");
                if let Some(ub) = ty.exact_upper_bound() {
                    param_hyps.push(C::le(E::var(vname.clone()), E::konst(ub)));
                }
                entry_fields.insert(fname.clone(), E::var(vname));
            }
            StructFieldKind::Bool => {
                let vname = format!("self${fname}$0");
                param_hyps.push(C::le(E::var(vname.clone()), E::konst(1)));
                entry_fields.insert(fname.clone(), E::var(vname));
            }
            _ => {}
        }
    }

    // Add `requires` preconditions to initial path hypotheses.
    let mut init_hyps = param_hyps;
    for req in &req_invs {
        match req {
            ParsedInvariant::Plain { .. } => {
                let c = StructExecPath::instantiate_inv(
                    req,
                    &entry_fields,
                    &|k| E::get("init0", k),
                    None,
                );
                init_hyps.push(c);
            }
            ParsedInvariant::Forall { .. } => {
                // Handled by adding to entry_hyps at `gdp_k_arb` and `gdp_k_set_len`.
                for k_name in ["gdp_k_arb", "gdp_k_set_len"] {
                    let c = StructExecPath::instantiate_inv(
                        req,
                        &entry_fields,
                        &|k| E::get("init0", k),
                        Some(&E::var(k_name)),
                    );
                    init_hyps.push(c);
                }
            }
        }
    }

    let init_path = StructExecPath {
        entry_fields: entry_fields.clone(),
        cur_fields: entry_fields,
        locals: param_locals,
        hyps: init_hyps,
        init_base_zero: is_constructor,
        init_updates: Vec::new(),
        returned: false,
        constructed_self: None,
    };

    let mut verifier = MethodVerifier {
        sdef,
        method_name: mname.clone(),
        method_line,
        is_constructor,
        is_mut_self,
        locator,
        refusals,
        checks: Vec::new(),
        obligation_counter,
        unwind_agg: IndexMap::new(),
    };

    let mut paths = vec![init_path];
    verifier.exec_stmts(&m.block.stmts, &mut paths);

    // Emit collected unsafe site checks.
    for chk in verifier.checks {
        results.push(StructObligationResult {
            id: chk.id,
            struct_name: sdef.name.clone(),
            kind: chk.kind,
            span_line: chk.span_line,
            status: chk.status,
            verdict: Some(chk.verdict),
            description: chk.description,
        });
    }

    // Emit aggregated unwind-safety checks.
    for ((panic_site, inv_raw), (span_line, desc, (status, verdict))) in verifier.unwind_agg {
        *verifier.obligation_counter += 1;
        let id = format!(
            "struct_{}_{}_unwind_{}",
            sdef.name, mname, *verifier.obligation_counter
        );
        results.push(StructObligationResult {
            id,
            struct_name: sdef.name.clone(),
            kind: StructObligationKind::UnwindInvariantSafety {
                method: mname.clone(),
                panic_site,
                invariant: inv_raw,
            },
            span_line,
            status,
            verdict: Some(verdict),
            description: desc,
        });
    }

    // Check invariants on constructor return OR `&mut self` method exits!
    if is_constructor {
        let constructed_paths: Vec<&StructExecPath> = paths
            .iter()
            .filter(|p| p.constructed_self.is_some())
            .collect();
        if constructed_paths.is_empty() {
            push_unique_refusal(
                verifier.refusals,
                format!(
                    "constructor `{qname}` did not return a tracked `Self {{ ... }}` struct literal (refused fail-closed)"
                ),
            );
            return;
        }
        for inv in &sdef.invariants {
            let mut agg: Option<(SiteStatus, Verdict)> = None;
            for (p_idx, path) in constructed_paths.iter().enumerate() {
                let fields_snap = path.constructed_self.as_ref().unwrap();
                let gname = format!("ctor_{}_{}_{}", sdef.name, mname, p_idx);
                let res = check_invariant_on_path(gname, sdef, path, fields_snap, inv);
                agg = Some(combine_status_verdict(agg, res));
            }
            if let Some((status, verdict)) = agg {
                *verifier.obligation_counter += 1;
                results.push(StructObligationResult {
                    id: format!(
                        "struct_{}_{}_ctor_inv_{}",
                        sdef.name, mname, *verifier.obligation_counter
                    ),
                    struct_name: sdef.name.clone(),
                    kind: StructObligationKind::ConstructorInvariant {
                        invariant: inv.raw().to_string(),
                    },
                    span_line: method_line,
                    status,
                    verdict: Some(verdict),
                    description: format!(
                        "constructor `{qname}` must establish invariant `{}`",
                        inv.raw()
                    ),
                });
            }
        }
    } else if is_mut_self {
        for inv in &sdef.invariants {
            let mut agg: Option<(SiteStatus, Verdict)> = None;
            for (p_idx, path) in paths.iter().enumerate() {
                let gname = format!("pres_{}_{}_{}", sdef.name, mname, p_idx);
                let res = check_invariant_on_path(gname, sdef, path, &path.cur_fields, inv);
                agg = Some(combine_status_verdict(agg, res));
            }
            if let Some((status, verdict)) = agg {
                *verifier.obligation_counter += 1;
                results.push(StructObligationResult {
                    id: format!(
                        "struct_{}_{}_pres_inv_{}",
                        sdef.name, mname, *verifier.obligation_counter
                    ),
                    struct_name: sdef.name.clone(),
                    kind: StructObligationKind::MethodPreservesInvariant {
                        method: mname.clone(),
                        invariant: inv.raw().to_string(),
                    },
                    span_line: method_line,
                    status,
                    verdict: Some(verdict),
                    description: format!(
                        "method `{qname}` must preserve invariant `{}` on every exit path",
                        inv.raw()
                    ),
                });
            }
        }
    }
}

/// Verify `struct` representation invariants, `MaybeUninit` initialization bitmaps, `set_len` /
/// `get_unchecked` / `assume_init_*` obligations, and panic/unwind invariant safety across all
/// constructors and methods.
pub fn verify_unsafe_struct_rust(source: &str) -> UnsafeStructReport {
    let assumptions = struct_safety_assumptions();
    let file = match syn::parse_file(source) {
        Ok(f) => f,
        Err(err) => {
            return UnsafeStructReport {
                structs_analyzed: Vec::new(),
                methods_analyzed: Vec::new(),
                results: Vec::new(),
                refusals: vec![format!("failed to parse Rust source: {err}")],
                assumptions,
                all_proven: false,
            };
        }
    };

    let mut locator = LineLocator::new(source);
    let mut structs: IndexMap<String, StructDef> = IndexMap::new();
    let mut methods_analyzed = Vec::new();
    let mut results = Vec::new();
    let mut refusals = Vec::new();
    let mut obligation_counter = 0usize;

    // Pass 1: Collect structs and check top-level forbidden items.
    for item in &file.items {
        match item {
            Item::Struct(s) => {
                let name = s.ident.to_string();
                let span_line = locator.find_struct_line(&name);
                let mut const_generics = BTreeSet::new();
                for gp in &s.generics.params {
                    if let GenericParam::Const(cp) = gp {
                        const_generics.insert(cp.ident.to_string());
                    }
                }
                let mut fields = IndexMap::new();
                let mut buffer_field = None;
                if let Fields::Named(named) = &s.fields {
                    for f in &named.named {
                        let Some(ident) = &f.ident else { continue };
                        let fname = ident.to_string();
                        if type_contains_raw_ptr(&f.ty) {
                            push_unique_refusal(
                                &mut refusals,
                                format!(
                                    "struct `{name}` field `{fname}` contains a raw pointer (refused fail-closed)"
                                ),
                            );
                        }
                        let kind = classify_struct_field(&f.ty, &const_generics);
                        if matches!(kind, StructFieldKind::Buffer { .. }) && buffer_field.is_none()
                        {
                            buffer_field = Some(fname.clone());
                        }
                        fields.insert(fname, kind);
                    }
                }
                let mut sdef = StructDef {
                    name: name.clone(),
                    const_generics,
                    fields,
                    buffer_field,
                    invariants: Vec::new(),
                };
                let doc_invs = extract_doc_directives(&s.attrs, "invariant");
                let leading_invs = locator.leading_invariant_comments(span_line);
                let mut all_raw = doc_invs;
                for l in leading_invs {
                    if !all_raw.contains(&l) {
                        all_raw.push(l);
                    }
                }
                sdef.invariants =
                    parse_struct_invariants(&all_raw, &sdef, &BTreeSet::new(), &mut refusals);
                structs.insert(name, sdef);
            }
            Item::Union(u) => {
                push_unique_refusal(
                    &mut refusals,
                    format!("union `{}` is outside unsafe-struct verification scope (refused fail-closed)", u.ident),
                );
            }
            Item::ForeignMod(_) => {
                push_unique_refusal(
                    &mut refusals,
                    "extern FFI block is outside unsafe-struct verification scope (refused fail-closed)".into(),
                );
            }
            Item::Static(s) if !matches!(s.mutability, syn::StaticMutability::None) => {
                push_unique_refusal(
                    &mut refusals,
                    format!(
                        "mutable static `{}` is outside unsafe-struct verification scope (refused fail-closed)",
                        s.ident
                    ),
                );
            }
            Item::Macro(im) => {
                let name = macro_last_ident(&im.mac);
                if matches!(name.as_str(), "asm" | "global_asm" | "naked_asm") {
                    push_unique_refusal(
                        &mut refusals,
                        format!(
                            "inline assembly macro `{name}!` is outside unsafe-struct verification scope (refused fail-closed)"
                        ),
                    );
                }
            }
            _ => {}
        }
    }

    // Pass 2: Verify every `impl` block targeting a collected struct.
    for item in &file.items {
        if let Item::Impl(imp) = item {
            let target_name = match imp.self_ty.as_ref() {
                Type::Path(tp) => tp.path.segments.last().map(|s| s.ident.to_string()),
                _ => None,
            };
            let Some(sname) = target_name else { continue };
            let Some(sdef) = structs.get(&sname) else {
                continue;
            };
            for ii in &imp.items {
                if let ImplItem::Fn(m) = ii {
                    verify_struct_method(
                        sdef,
                        m,
                        &mut locator,
                        &mut methods_analyzed,
                        &mut results,
                        &mut refusals,
                        &mut obligation_counter,
                    );
                }
            }
        }
    }

    let structs_analyzed: Vec<String> = structs.keys().cloned().collect();
    let all_proven = refusals.is_empty()
        && results.iter().all(|r| r.status == SiteStatus::Proven);

    UnsafeStructReport {
        structs_analyzed,
        methods_analyzed,
        results,
        refusals,
        assumptions,
        all_proven,
    }
}
