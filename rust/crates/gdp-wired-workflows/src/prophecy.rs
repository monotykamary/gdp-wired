//! RustHornBelt `(now, fin)` Prophecy-Variable `&mut` Borrow Verifier (`gdp-wired/prophecy`).
//!
//! Inspired by Rattle's RustHornBelt / RefinedRust design: because `rustc`'s borrow checker
//! already guarantees exclusivity (uniqueness) of every live `&mut T` reference, a mutable borrow
//! `r: &mut u64` (or `&mut` struct field) can be encoded in pure first-order linear natural
//! arithmetic as a prophecy pair `(r$now, r$fin)` — with **zero separation logic** and **zero
//! new trusted kernel code**:
//!
//! - `x$now`: value of `*x` at borrow entry.
//! - `x$fin`: prophecy variable standing for the final value of `*x` when the borrow expires.
//! - Reading `*x` reads the current SSA binding `x$cur`.
//! - Writing `*x = expr` advances the current SSA binding `x$cur' = expr`.
//! - **Modular reborrow into a helper call** `helper(&mut *x)`: checks the callee's `requires`
//!   against `x$cur`, allocates a fresh prophecy variable `x$mid` for the callee's `param$fin`,
//!   assumes the callee's `ensures(x$cur, x$mid)`, and updates `x$cur := x$mid` without inlining
//!   the callee body.
//! - **Returning a `&mut` borrow** (e.g., `fn pick<'a>(cond: bool, a: &'a mut u64, b: &'a mut u64) -> &'a mut u64`):
//!   links `result$now == cur[ret]` and `fin[ret] == result$fin`, while expiring every
//!   non-returned live borrow `y` via `fin[y] == cur[y]`. Calling `*pick(cond, a, b) += 1` then
//!   proves `a.fin + b.fin == a.now + b.now + 1` purely in QF_LIA!
//! - **Zero solver trust**: every generated `gdp_wired_ir::Goal` is solved by
//!   `gdp_wired_solver::grow` and strictly verified by `gdp_wired_kernel::check` before any
//!   obligation is marked [`ProphecyStatus::Proven`] with `kernel_checked == true`.

use crate::emit_rs::sha256_hex;
use gdp_wired_ir::{C, E, Goal, WorkBudget};
use gdp_wired_kernel::check;
use gdp_wired_solver::{ProveOptions, ProveOutcome, grow};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use syn::{
    Attribute, BinOp, Block, Expr, ExprAssign, ExprBinary, ExprCall, ExprCast, ExprField, ExprIf,
    ExprLit, ExprMacro, ExprMethodCall, ExprPath, ExprReference, ExprReturn, ExprUnary, Fields,
    FnArg, GenericParam, ImplItem, Item, Lit, Member, Pat, PathArguments, ReturnType, Stmt, Type,
    UnOp,
};

/// Canonical variable name for a scalar `&mut` return value's entry value (`result$now`).
pub const RESULT_NOW_VAR: &str = "result$now";

/// Canonical variable name for a scalar `&mut` return value's prophecy expiry value (`result$fin`).
pub const RESULT_FIN_VAR: &str = "result$fin";

/// Canonical variable name for a by-value return value (`result`).
pub const RESULT_VAR: &str = "result";

const MAX_EXEC_PATHS: usize = 64;
const DEFAULT_PROPHECY_BUDGET: u64 = 25_000_000;

fn sanitize_ir_id(name: &str) -> String {
    name.replace("::", "$")
        .replace(['.', ':', '*', '[', ']', ',', '|'], "$")
}

/// Canonical prophecy variable name for a mutable borrow's entry value (`<name>$now`).
pub fn now_var(name: &str) -> String {
    format!("{}$now", sanitize_ir_id(name))
}

/// Canonical prophecy variable name for a mutable borrow's expiry value (`<name>$fin`).
pub fn fin_var(name: &str) -> String {
    format!("{}$fin", sanitize_ir_id(name))
}

/// Explicit soundness assumptions attached to every [`ProphecyReport`].
pub fn prophecy_assumptions() -> Vec<String> {
    vec![
        "Rust borrow-checker exclusivity (TCB assumption): Every `&mut T` parameter and reborrow obeys `rustc`'s uniqueness (no aliasing), lifetime validity, and well-typedness guarantees; verified source must compile under safe Rust.".into(),
        "Natural-number arithmetic model (assumption): Unsigned integers (`u8`/`u16`/`u32`/`u64`/`usize`) are modeled in exact mathematical naturals `N` (`>= 0`) with explicit underflow proof obligations (`lhs >= rhs`) on `-` / `-=` (saturating_sub uses exact monus). Upper-bound machine-word overflow is outside the linear prophecy model; pair with `prove_bv` or `check_rust_safety` for bit-width overflow.".into(),
        "Fail-closed AST & modularity scope (checked): Analysis operates on parsed Rust AST items within the supplied source. Raw pointers, interior mutability (`Cell`/`RefCell`/`UnsafeCell`/`Mutex`/`RwLock`/`OnceCell`/`OnceLock`/`Atomic*`), `unsafe` blocks/fns, floats, signed integers, loops without invariants, recursion, closures, and unknown external calls are explicitly refused rather than approximated.".into(),
        "Zero-solver-trust kernel verification (checked): Every postcondition, callee precondition, assertion, and underflow obligation is encoded as a `gdp_wired_ir::Goal`, solved by `gdp_wired_solver::grow`, and independently accepted only when `gdp_wired_kernel::check` returns `true`.".into(),
    ]
}

// =================================================================================================
// Core Prophecy IR Types
// =================================================================================================

/// A RustHornBelt `(now, fin)` mutable borrow pair representing `&mut u64` or `&mut` struct field.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProphecyBorrow {
    /// Logical borrow path (e.g. `"from"`, `"a"`, or `"wallet.balance"`).
    pub name: String,
    /// IR variable for value at borrow entry (`x$now`).
    pub now_var: String,
    /// IR variable for prophecy value at borrow expiry (`x$fin`).
    pub fin_var: String,
    /// Owning `&mut Struct` parameter name when expanded from a struct field.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub owner: Option<String>,
    /// Struct field name when expanded from a `&mut Struct` parameter.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub field: Option<String>,
}

impl ProphecyBorrow {
    /// Construct a scalar mutable borrow `(name$now, name$fin)`.
    pub fn new(name: impl Into<String>) -> Self {
        let name = name.into();
        Self {
            now_var: now_var(&name),
            fin_var: fin_var(&name),
            name,
            owner: None,
            field: None,
        }
    }

    /// Construct a mutable struct-field borrow `(owner$field$now, owner$field$fin)`.
    pub fn field(owner: impl Into<String>, field: impl Into<String>) -> Self {
        let owner = owner.into();
        let field = field.into();
        let name = format!("{owner}.{field}");
        Self {
            now_var: now_var(&name),
            fin_var: fin_var(&name),
            name,
            owner: Some(owner),
            field: Some(field),
        }
    }

    /// Entry-value IR expression (`x$now`).
    pub fn now(&self) -> E {
        E::var(&self.now_var)
    }

    /// Final prophecy IR expression (`x$fin`).
    pub fn fin(&self) -> E {
        E::var(&self.fin_var)
    }
}

/// Scalar field type inside a `&mut Struct` parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProphecyFieldKind {
    Nat {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        upper_bound: Option<u64>,
    },
    Bool,
}

/// Parameter passing mode and type in a [`ProphecyFunction`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProphecyParamKind {
    /// By-value natural integer (`u8`/`u16`/`u32`/`u64`/`usize` or immutable `&u64`).
    Nat {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        upper_bound: Option<u64>,
    },
    /// By-value boolean (`bool` or `&bool`, encoded as `0 | 1`).
    Bool,
    /// Mutable borrow of a natural integer (`&mut u64`, `&mut usize`, etc.).
    MutNat {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        upper_bound: Option<u64>,
    },
    /// Mutable borrow of a boolean (`&mut bool`).
    MutBool,
    /// Mutable borrow of a struct with scalar fields (`&mut StructName`).
    MutStruct {
        struct_name: String,
        fields: Vec<(String, ProphecyFieldKind)>,
    },
    /// Shared read-only borrow of a struct with scalar fields (`&StructName`).
    RefStruct {
        struct_name: String,
        fields: Vec<(String, ProphecyFieldKind)>,
    },
}

/// Formal parameter of a [`ProphecyFunction`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProphecyParam {
    pub name: String,
    pub kind: ProphecyParamKind,
}

impl ProphecyParam {
    pub fn nat(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            kind: ProphecyParamKind::Nat { upper_bound: None },
        }
    }

    pub fn boolean(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            kind: ProphecyParamKind::Bool,
        }
    }

    pub fn mut_nat(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            kind: ProphecyParamKind::MutNat { upper_bound: None },
        }
    }

    pub fn mut_bool(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            kind: ProphecyParamKind::MutBool,
        }
    }
}

/// Return type of a [`ProphecyFunction`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProphecyReturn {
    Unit,
    Nat,
    Bool,
    MutNat,
    MutBool,
}

impl ProphecyReturn {
    pub fn is_mut(self) -> bool {
        matches!(self, Self::MutNat | Self::MutBool)
    }
}

/// Pre/post contract attached to a [`ProphecyFunction`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProphecyContract {
    pub requires: Vec<C>,
    pub ensures: Vec<C>,
}

impl ProphecyContract {
    pub fn new(requires: Vec<C>, ensures: Vec<C>) -> Self {
        Self { requires, ensures }
    }
}

/// Pure natural-valued expression in a [`ProphecyFunction`] body.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProphecyValExpr {
    Const(u64),
    Var(String),
    Deref(String),
    Add(Box<ProphecyValExpr>, Box<ProphecyValExpr>),
    /// Checked natural subtraction (`lhs - rhs`): emits `lhs >= rhs` underflow obligation.
    Sub(Box<ProphecyValExpr>, Box<ProphecyValExpr>),
    /// Saturating natural subtraction (`lhs.saturating_sub(rhs)`): exact monus, no underflow check.
    SaturatingSub(Box<ProphecyValExpr>, Box<ProphecyValExpr>),
    Mul(Box<ProphecyValExpr>, Box<ProphecyValExpr>),
    Min(Box<ProphecyValExpr>, Box<ProphecyValExpr>),
    Max(Box<ProphecyValExpr>, Box<ProphecyValExpr>),
    Ite {
        cond: Box<ProphecyBoolExpr>,
        then_expr: Box<ProphecyValExpr>,
        else_expr: Box<ProphecyValExpr>,
    },
}

impl ProphecyValExpr {
    pub fn konst(v: u64) -> Self {
        Self::Const(v)
    }
    pub fn var(name: impl Into<String>) -> Self {
        Self::Var(name.into())
    }
    pub fn deref(target: impl Into<String>) -> Self {
        Self::Deref(target.into())
    }
    #[allow(clippy::should_implement_trait)]
    pub fn add(a: Self, b: Self) -> Self {
        Self::Add(Box::new(a), Box::new(b))
    }
    #[allow(clippy::should_implement_trait)]
    pub fn sub(a: Self, b: Self) -> Self {
        Self::Sub(Box::new(a), Box::new(b))
    }
    pub fn saturating_sub(a: Self, b: Self) -> Self {
        Self::SaturatingSub(Box::new(a), Box::new(b))
    }
    #[allow(clippy::should_implement_trait)]
    pub fn mul(a: Self, b: Self) -> Self {
        Self::Mul(Box::new(a), Box::new(b))
    }
    pub fn min(a: Self, b: Self) -> Self {
        Self::Min(Box::new(a), Box::new(b))
    }
    pub fn max(a: Self, b: Self) -> Self {
        Self::Max(Box::new(a), Box::new(b))
    }
}

/// Pure boolean expression in a [`ProphecyFunction`] body.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProphecyBoolExpr {
    Const(bool),
    Var(String),
    Deref(String),
    Lt(Box<ProphecyValExpr>, Box<ProphecyValExpr>),
    Le(Box<ProphecyValExpr>, Box<ProphecyValExpr>),
    Gt(Box<ProphecyValExpr>, Box<ProphecyValExpr>),
    Ge(Box<ProphecyValExpr>, Box<ProphecyValExpr>),
    Eq(Box<ProphecyValExpr>, Box<ProphecyValExpr>),
    Ne(Box<ProphecyValExpr>, Box<ProphecyValExpr>),
    BoolEq(Box<ProphecyBoolExpr>, Box<ProphecyBoolExpr>),
    And(Box<ProphecyBoolExpr>, Box<ProphecyBoolExpr>),
    Or(Box<ProphecyBoolExpr>, Box<ProphecyBoolExpr>),
    Not(Box<ProphecyBoolExpr>),
}

impl ProphecyBoolExpr {
    pub fn ge(a: ProphecyValExpr, b: ProphecyValExpr) -> Self {
        Self::Ge(Box::new(a), Box::new(b))
    }
    pub fn le(a: ProphecyValExpr, b: ProphecyValExpr) -> Self {
        Self::Le(Box::new(a), Box::new(b))
    }
    pub fn lt(a: ProphecyValExpr, b: ProphecyValExpr) -> Self {
        Self::Lt(Box::new(a), Box::new(b))
    }
    pub fn gt(a: ProphecyValExpr, b: ProphecyValExpr) -> Self {
        Self::Gt(Box::new(a), Box::new(b))
    }
    pub fn eq(a: ProphecyValExpr, b: ProphecyValExpr) -> Self {
        Self::Eq(Box::new(a), Box::new(b))
    }
    pub fn var(name: impl Into<String>) -> Self {
        Self::Var(name.into())
    }
}

/// Call argument passed to a helper function.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProphecyCallArg {
    Val(ProphecyValExpr),
    Bool(ProphecyBoolExpr),
    /// Mutable reborrow of a scalar borrow, local mutable variable, or `&mut Struct` / field.
    MutBorrow(String),
    /// Shared borrow of a struct parameter.
    RefStruct(String),
}

/// Executable statement in a [`ProphecyFunction`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProphecyStmt {
    /// Immutable or mutable local natural variable `let [mut] name = value;`.
    LetVal {
        name: String,
        value: ProphecyValExpr,
        mutable: bool,
    },
    /// Immutable or mutable local boolean variable `let [mut] name = value;`.
    LetBool {
        name: String,
        value: ProphecyBoolExpr,
        mutable: bool,
    },
    /// Create a local reborrow `let name = &mut *target;` (or `&mut s.field`).
    Reborrow { name: String, target: String },
    /// Mutate through a mutable borrow (`*target = value;` or `s.field = value;`).
    Write {
        target: String,
        value: ProphecyValExpr,
    },
    /// Mutate a boolean through a mutable borrow (`*target = value;`).
    WriteBool {
        target: String,
        value: ProphecyBoolExpr,
    },
    /// Reassign a mutable local natural variable (`name = value;`).
    AssignVal {
        name: String,
        value: ProphecyValExpr,
    },
    /// Reassign a mutable local boolean variable (`name = value;`).
    AssignBool {
        name: String,
        value: ProphecyBoolExpr,
    },
    /// Modular call to a helper returning `()`, `Nat`, or `Bool`.
    Call {
        callee: String,
        args: Vec<ProphecyCallArg>,
        dest: Option<String>,
        dest_is_bool: bool,
        dest_mutable: bool,
    },
    /// Modular call to a helper returning `&mut u64` or `&mut bool`, bound to local borrow `dest`.
    CallMut {
        callee: String,
        args: Vec<ProphecyCallArg>,
        dest: String,
    },
    /// Built-in verified swap `std::mem::swap(a, b)` on two disjoint scalar borrows.
    Swap { a: String, b: String },
    /// Explicitly expire a temporary local borrow (e.g., after `*pick_max(a, b) += 1;`).
    Expire(String),
    /// Conditional branch.
    If {
        cond: ProphecyBoolExpr,
        then_body: Vec<ProphecyStmt>,
        else_body: Vec<ProphecyStmt>,
    },
    /// Explicit assertion (`assert!`, `assert_eq!`, `assert_ne!`): proved then assumed.
    Assert(ProphecyBoolExpr),
    /// Return `()`.
    ReturnUnit,
    /// Return a natural value.
    ReturnVal(ProphecyValExpr),
    /// Return a boolean value.
    ReturnBool(ProphecyBoolExpr),
    /// Return a `&mut` borrow, linking `result$now == cur[target]` and `fin[target] == result$fin`.
    ReturnMut(String),
}

/// Complete function representation in the RustHornBelt `(now, fin)` prophecy IR.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProphecyFunction {
    pub name: String,
    pub params: Vec<ProphecyParam>,
    pub ret: ProphecyReturn,
    pub contract: ProphecyContract,
    pub body: Vec<ProphecyStmt>,
}

impl ProphecyFunction {
    /// Enumerate every entry-level [`ProphecyBorrow`] introduced by this function's `&mut` params.
    pub fn borrows(&self) -> Vec<ProphecyBorrow> {
        let mut out = Vec::new();
        for p in &self.params {
            match &p.kind {
                ProphecyParamKind::MutNat { .. } | ProphecyParamKind::MutBool => {
                    out.push(ProphecyBorrow::new(&p.name));
                }
                ProphecyParamKind::MutStruct { fields, .. } => {
                    for (fname, _) in fields {
                        out.push(ProphecyBorrow::field(&p.name, fname));
                    }
                }
                ProphecyParamKind::Nat { .. }
                | ProphecyParamKind::Bool
                | ProphecyParamKind::RefStruct { .. } => {}
            }
        }
        out
    }

    /// Collect all callee names invoked inside this function's body.
    pub fn callees(&self) -> BTreeSet<String> {
        fn walk(stmts: &[ProphecyStmt], out: &mut BTreeSet<String>) {
            for s in stmts {
                match s {
                    ProphecyStmt::Call { callee, .. } | ProphecyStmt::CallMut { callee, .. } => {
                        out.insert(callee.clone());
                    }
                    ProphecyStmt::If {
                        then_body,
                        else_body,
                        ..
                    } => {
                        walk(then_body, out);
                        walk(else_body, out);
                    }
                    _ => {}
                }
            }
        }
        let mut out = BTreeSet::new();
        walk(&self.body, &mut out);
        out
    }
}

// =================================================================================================
// Verification Report Types
// =================================================================================================

/// Verification verdict status for an obligation or function.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProphecyStatus {
    /// Proved by `gdp-wired-solver::grow` and independently checked by `gdp-wired-kernel::check`.
    Proven,
    /// Refuted with a concrete counterexample witness.
    Refuted,
    /// Solver returned `Unknown` (budget exhausted or undecided nonlinear term).
    Unknown,
    /// Refused fail-closed (unsupported construct, aliasing, recursion, or parse error).
    Refused,
}

/// Kind of proof obligation generated during prophecy symbolic execution.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProphecyObligationKind {
    /// Function postcondition (`ensures`) on an execution path.
    Postcondition,
    /// Callee precondition (`requires`) at a modular call site.
    CallPrecondition,
    /// Explicit `assert!(...)` inside the function body.
    Assertion,
    /// Natural subtraction underflow obligation (`lhs >= rhs`) on `-` / `-=`.
    NoUnderflow,
}

/// Result of discharging a single `gdp_wired_ir::Goal` via `grow` + `gdp_wired_kernel::check`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProphecyObligationResult {
    pub id: String,
    pub function: String,
    pub kind: ProphecyObligationKind,
    pub description: String,
    pub status: ProphecyStatus,
    /// `true` ONLY when `gdp_wired_kernel::check(&goal, &tree)` returned `true`.
    pub kernel_checked: bool,
    pub goal: Goal,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub witness: Option<BTreeMap<String, i64>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proof_digest: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

/// Verification report for one function.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProphecyFnReport {
    pub name: String,
    pub borrows: Vec<ProphecyBorrow>,
    pub returns_mut: bool,
    pub status: ProphecyStatus,
    pub kernel_checked: bool,
    pub obligations: Vec<ProphecyObligationResult>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub assumed_callees: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub refusals: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub counterexample: Option<BTreeMap<String, i64>>,
}

/// Aggregate verification report returned by [`verify_prophecy_rust`] and [`verify_prophecy_module`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProphecyReport {
    pub functions: Vec<ProphecyFnReport>,
    pub refusals: Vec<String>,
    pub assumptions: Vec<String>,
    /// `true` iff at least one function was verified, `refusals` is empty, and every function is
    /// `ProphecyStatus::Proven` with `kernel_checked == true`.
    pub all_proven: bool,
}

// =================================================================================================
// Core Prophecy Symbolic Encoder & Kernel Verifier
// =================================================================================================

#[derive(Clone, Debug)]
struct LiveBorrow {
    name: String,
    cur: E,
    fin_var: String,
    is_bool: bool,
    parents: Vec<String>,
    alive: bool,
    created_seq: usize,
}

#[derive(Clone, Debug)]
struct ExecState {
    domain_hyps: Vec<C>,
    path_hyps: Vec<C>,
    borrows: IndexMap<String, LiveBorrow>,
    /// Value variables (by-value params, immutable locals, shared struct fields).
    vals: BTreeMap<String, E>,
    /// Boolean value variables (encoded as `0 | 1`).
    bool_vals: BTreeMap<String, E>,
    /// Struct parameter field maps (for expanding whole `&mut Struct` or `&Struct` args).
    mut_struct_fields: BTreeMap<String, Vec<String>>,
    ref_struct_fields: BTreeMap<String, Vec<String>>,
    /// Counter for fresh prophecy / SSA names.
    fresh_counter: usize,
    /// Sequence counter for borrow creation ordering (children always expire before parents).
    borrow_seq: usize,
    /// Whether this path has already returned.
    terminated: bool,
}

impl ExecState {
    fn fresh(&mut self, prefix: &str) -> String {
        self.fresh_counter += 1;
        format!("{}${}", sanitize_ir_id(prefix), self.fresh_counter)
    }

    fn add_borrow(
        &mut self,
        name: String,
        cur: E,
        fin_var: String,
        is_bool: bool,
        parents: Vec<String>,
    ) {
        if self.borrows.get(&name).is_some_and(|b| b.alive) {
            self.expire_borrow(&name);
        }
        self.borrow_seq += 1;
        let seq = self.borrow_seq;
        if is_bool {
            self.domain_hyps.push(C::le(E::var(&fin_var), E::konst(1)));
        }
        self.borrows.insert(
            name.clone(),
            LiveBorrow {
                name,
                cur,
                fin_var,
                is_bool,
                parents,
                alive: true,
                created_seq: seq,
            },
        );
    }

    /// Expire any live child borrows that borrowed from `parent` (recursively, LIFO).
    fn expire_children_of(&mut self, parent: &str) {
        let mut children: Vec<(usize, String)> = self
            .borrows
            .values()
            .filter(|b| b.alive && b.parents.iter().any(|p| p == parent))
            .map(|b| (b.created_seq, b.name.clone()))
            .collect();
        children.sort_by_key(|b| std::cmp::Reverse(b.0));
        for (_, child_name) in children {
            self.expire_borrow(&child_name);
        }
    }

    /// Expire borrow `name` by constraining `fin_var == cur` (first expiring any live children).
    fn expire_borrow(&mut self, name: &str) {
        let is_alive = self.borrows.get(name).is_some_and(|b| b.alive);
        if !is_alive {
            return;
        }
        self.expire_children_of(name);
        if let Some(b) = self.borrows.get_mut(name) {
            if b.alive {
                self.path_hyps.push(C::eq(E::var(&b.fin_var), b.cur.clone()));
                b.alive = false;
            }
        }
    }

    /// Expire all remaining live borrows in reverse creation order (children before parents).
    fn expire_all_remaining(&mut self) {
        let mut live: Vec<(usize, String)> = self
            .borrows
            .values()
            .filter(|b| b.alive)
            .map(|b| (b.created_seq, b.name.clone()))
            .collect();
        live.sort_by_key(|b| std::cmp::Reverse(b.0));
        for (_, name) in live {
            self.expire_borrow(&name);
        }
    }

    fn all_hyps(&self, extra: C) -> Vec<C> {
        let mut hyps = Vec::with_capacity(self.domain_hyps.len() + self.path_hyps.len() + 1);
        hyps.extend(self.domain_hyps.iter().cloned());
        hyps.extend(self.path_hyps.iter().cloned());
        hyps.push(extra);
        hyps
    }
}

struct PendingObligation {
    kind: ProphecyObligationKind,
    description: String,
    goal: Goal,
}

/// Substitute IR variables inside an `E` expression.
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

/// Substitute IR variables inside a `C` condition.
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

fn conjoin(xs: &[C]) -> C {
    match xs.len() {
        0 => C::true_c(),
        1 => xs[0].clone(),
        _ => C::and(xs.to_vec()),
    }
}

/// Signature + contract exposed to callers for modular verification.
#[derive(Clone, Debug)]
pub struct ProphecyFnSpec {
    pub name: String,
    pub params: Vec<ProphecyParam>,
    pub ret: ProphecyReturn,
    pub contract: ProphecyContract,
}

impl From<&ProphecyFunction> for ProphecyFnSpec {
    fn from(f: &ProphecyFunction) -> Self {
        Self {
            name: f.name.clone(),
            params: f.params.clone(),
            ret: f.ret,
            contract: f.contract.clone(),
        }
    }
}

struct SymbolicRunner<'a> {
    func: &'a ProphecyFunction,
    specs: &'a BTreeMap<String, ProphecyFnSpec>,
    obligations: Vec<PendingObligation>,
    assumed_callees: BTreeSet<String>,
    refusals: Vec<String>,
    ob_counter: usize,
    path_count: usize,
}

impl<'a> SymbolicRunner<'a> {
    fn new(func: &'a ProphecyFunction, specs: &'a BTreeMap<String, ProphecyFnSpec>) -> Self {
        Self {
            func,
            specs,
            obligations: Vec::new(),
            assumed_callees: BTreeSet::new(),
            refusals: Vec::new(),
            ob_counter: 0,
            path_count: 1,
        }
    }

    fn emit_obligation(
        &mut self,
        st: &ExecState,
        kind: ProphecyObligationKind,
        description: impl Into<String>,
        claim: C,
    ) {
        self.ob_counter += 1;
        let id = format!("{}_ob_{}", self.func.name.replace("::", "_"), self.ob_counter);
        let goal = Goal::new(id, st.all_hyps(C::not(claim)));
        self.obligations.push(PendingObligation {
            kind,
            description: description.into(),
            goal,
        });
    }

    fn eval_val(&mut self, expr: &ProphecyValExpr, st: &mut ExecState) -> Result<E, String> {
        match expr {
            ProphecyValExpr::Const(v) => Ok(E::konst(*v)),
            ProphecyValExpr::Var(name) => {
                if let Some(e) = st.vals.get(name) {
                    return Ok(e.clone());
                }
                if st.borrows.contains_key(name) {
                    st.expire_children_of(name);
                    return Ok(st.borrows[name].cur.clone());
                }
                Err(format!("unknown natural variable `{name}`"))
            }
            ProphecyValExpr::Deref(target) => {
                if !st.borrows.contains_key(target) {
                    return Err(format!("cannot dereference unknown mutable borrow `{target}`"));
                }
                st.expire_children_of(target);
                let b = &st.borrows[target];
                if !b.alive {
                    return Err(format!("use of expired mutable borrow `{target}`"));
                }
                Ok(b.cur.clone())
            }
            ProphecyValExpr::Add(a, b) => {
                let la = self.eval_val(a, st)?;
                let lb = self.eval_val(b, st)?;
                Ok(E::add(la, lb))
            }
            ProphecyValExpr::Sub(a, b) => {
                let la = self.eval_val(a, st)?;
                let lb = self.eval_val(b, st)?;
                self.emit_obligation(
                    st,
                    ProphecyObligationKind::NoUnderflow,
                    "natural subtraction does not underflow (lhs >= rhs)",
                    C::le(lb.clone(), la.clone()),
                );
                Ok(E::sub(la, lb))
            }
            ProphecyValExpr::SaturatingSub(a, b) => {
                let la = self.eval_val(a, st)?;
                let lb = self.eval_val(b, st)?;
                Ok(E::sub(la, lb))
            }
            ProphecyValExpr::Mul(a, b) => {
                let la = self.eval_val(a, st)?;
                let lb = self.eval_val(b, st)?;
                Ok(match (&la, &lb) {
                    (E::Const { value }, rhs) => E::mul(*value, rhs.clone()),
                    (lhs, E::Const { value }) => E::mul(*value, lhs.clone()),
                    _ => E::prod(la, lb),
                })
            }
            ProphecyValExpr::Min(a, b) => {
                let la = self.eval_val(a, st)?;
                let lb = self.eval_val(b, st)?;
                Ok(E::min(la, lb))
            }
            ProphecyValExpr::Max(a, b) => {
                let la = self.eval_val(a, st)?;
                let lb = self.eval_val(b, st)?;
                Ok(E::max(la, lb))
            }
            ProphecyValExpr::Ite {
                cond,
                then_expr,
                else_expr,
            } => {
                let cc = self.eval_bool(cond, st)?;
                let te = self.eval_val(then_expr, st)?;
                let ee = self.eval_val(else_expr, st)?;
                Ok(E::ite(cc, te, ee))
            }
        }
    }

    fn eval_bool(&mut self, expr: &ProphecyBoolExpr, st: &mut ExecState) -> Result<C, String> {
        match expr {
            ProphecyBoolExpr::Const(true) => Ok(C::true_c()),
            ProphecyBoolExpr::Const(false) => Ok(C::false_c()),
            ProphecyBoolExpr::Var(name) => {
                if let Some(e) = st.bool_vals.get(name) {
                    return Ok(C::eq(e.clone(), E::konst(1)));
                }
                if st.borrows.contains_key(name) {
                    st.expire_children_of(name);
                    let b = &st.borrows[name];
                    if b.is_bool {
                        return Ok(C::eq(b.cur.clone(), E::konst(1)));
                    }
                }
                Err(format!("unknown boolean variable `{name}`"))
            }
            ProphecyBoolExpr::Deref(target) => {
                if !st.borrows.contains_key(target) {
                    return Err(format!("cannot dereference unknown boolean borrow `{target}`"));
                }
                st.expire_children_of(target);
                let b = &st.borrows[target];
                if !b.alive {
                    return Err(format!("use of expired mutable borrow `{target}`"));
                }
                Ok(C::eq(b.cur.clone(), E::konst(1)))
            }
            ProphecyBoolExpr::Lt(a, b) => {
                let la = self.eval_val(a, st)?;
                let lb = self.eval_val(b, st)?;
                Ok(C::lt(la, lb))
            }
            ProphecyBoolExpr::Le(a, b) => {
                let la = self.eval_val(a, st)?;
                let lb = self.eval_val(b, st)?;
                Ok(C::le(la, lb))
            }
            ProphecyBoolExpr::Gt(a, b) => {
                let la = self.eval_val(a, st)?;
                let lb = self.eval_val(b, st)?;
                Ok(C::lt(lb, la))
            }
            ProphecyBoolExpr::Ge(a, b) => {
                let la = self.eval_val(a, st)?;
                let lb = self.eval_val(b, st)?;
                Ok(C::le(lb, la))
            }
            ProphecyBoolExpr::Eq(a, b) => {
                let la = self.eval_val(a, st)?;
                let lb = self.eval_val(b, st)?;
                Ok(C::eq(la, lb))
            }
            ProphecyBoolExpr::Ne(a, b) => {
                let la = self.eval_val(a, st)?;
                let lb = self.eval_val(b, st)?;
                Ok(C::not(C::eq(la, lb)))
            }
            ProphecyBoolExpr::BoolEq(a, b) => {
                let ca = self.eval_bool(a, st)?;
                let cb = self.eval_bool(b, st)?;
                let ea = E::ite(ca, E::konst(1), E::konst(0));
                let eb = E::ite(cb, E::konst(1), E::konst(0));
                Ok(C::eq(ea, eb))
            }
            ProphecyBoolExpr::And(a, b) => {
                let ca = self.eval_bool(a, st)?;
                let cb = self.eval_bool(b, st)?;
                Ok(C::and(vec![ca, cb]))
            }
            ProphecyBoolExpr::Or(a, b) => {
                let ca = self.eval_bool(a, st)?;
                let cb = self.eval_bool(b, st)?;
                Ok(C::or(vec![ca, cb]))
            }
            ProphecyBoolExpr::Not(x) => Ok(C::not(self.eval_bool(x, st)?)),
        }
    }

    fn bind_ssa_val(st: &mut ExecState, hint: &str, expr: E) -> E {
        match &expr {
            E::Const { .. } | E::Var { .. } => expr,
            _ => {
                let ssa = st.fresh(hint);
                st.path_hyps.push(C::eq(E::var(&ssa), expr));
                E::var(ssa)
            }
        }
    }

    fn bind_ssa_bool(st: &mut ExecState, hint: &str, cond: C) -> E {
        let ssa = st.fresh(hint);
        st.domain_hyps.push(C::le(E::var(&ssa), E::konst(1)));
        st.path_hyps
            .push(C::eq(E::var(&ssa), E::ite(cond, E::konst(1), E::konst(0))));
        E::var(ssa)
    }

    fn run_stmts(&mut self, stmts: &[ProphecyStmt], st: &mut ExecState) -> Result<Vec<ExecState>, String> {
        let mut active = vec![st.clone()];
        for stmt in stmts {
            let mut next_states = Vec::new();
            for mut cur_st in active {
                if cur_st.terminated {
                    next_states.push(cur_st);
                    continue;
                }
                match stmt {
                    ProphecyStmt::LetVal {
                        name,
                        value,
                        mutable,
                    } => {
                        let e = self.eval_val(value, &mut cur_st)?;
                        let ssa = Self::bind_ssa_val(&mut cur_st, &format!("{name}$cur"), e);
                        if *mutable {
                            let local_fin = cur_st.fresh(&format!("{name}$local_fin"));
                            cur_st.add_borrow(name.clone(), ssa, local_fin, false, Vec::new());
                        } else {
                            cur_st.vals.insert(name.clone(), ssa);
                        }
                        next_states.push(cur_st);
                    }
                    ProphecyStmt::LetBool {
                        name,
                        value,
                        mutable,
                    } => {
                        let c = self.eval_bool(value, &mut cur_st)?;
                        let ssa = Self::bind_ssa_bool(&mut cur_st, &format!("{name}$b"), c);
                        if *mutable {
                            let local_fin = cur_st.fresh(&format!("{name}$local_fin"));
                            cur_st.add_borrow(name.clone(), ssa, local_fin, true, Vec::new());
                        } else {
                            cur_st.bool_vals.insert(name.clone(), ssa);
                        }
                        next_states.push(cur_st);
                    }
                    ProphecyStmt::Reborrow { name, target } => {
                        if !cur_st.borrows.contains_key(target) {
                            return Err(format!("cannot reborrow unknown mutable borrow `{target}`"));
                        }
                        cur_st.expire_children_of(target);
                        if !cur_st.borrows[target].alive {
                            return Err(format!("cannot reborrow expired borrow `{target}`"));
                        }
                        let cur_val = cur_st.borrows[target].cur.clone();
                        let is_bool = cur_st.borrows[target].is_bool;
                        let new_fin = cur_st.fresh(&format!("{name}$fin"));
                        cur_st.borrows.get_mut(target).unwrap().cur = E::var(&new_fin);
                        cur_st.add_borrow(
                            name.clone(),
                            cur_val,
                            new_fin,
                            is_bool,
                            vec![target.clone()],
                        );
                        next_states.push(cur_st);
                    }
                    ProphecyStmt::Write { target, value } => {
                        let val = self.eval_val(value, &mut cur_st)?;
                        if !cur_st.borrows.contains_key(target) {
                            return Err(format!("cannot write to unknown mutable borrow `{target}`"));
                        }
                        cur_st.expire_children_of(target);
                        if !cur_st.borrows[target].alive {
                            return Err(format!("cannot write through expired borrow `{target}`"));
                        }
                        let ssa = Self::bind_ssa_val(&mut cur_st, &format!("{target}$cur"), val);
                        cur_st.borrows.get_mut(target).unwrap().cur = ssa;
                        next_states.push(cur_st);
                    }
                    ProphecyStmt::WriteBool { target, value } => {
                        let c = self.eval_bool(value, &mut cur_st)?;
                        if !cur_st.borrows.contains_key(target) {
                            return Err(format!("cannot write to unknown boolean borrow `{target}`"));
                        }
                        cur_st.expire_children_of(target);
                        if !cur_st.borrows[target].alive {
                            return Err(format!("cannot write through expired borrow `{target}`"));
                        }
                        let ssa = Self::bind_ssa_bool(&mut cur_st, &format!("{target}$cur"), c);
                        cur_st.borrows.get_mut(target).unwrap().cur = ssa;
                        next_states.push(cur_st);
                    }
                    ProphecyStmt::AssignVal { name, value } => {
                        let val = self.eval_val(value, &mut cur_st)?;
                        let ssa = Self::bind_ssa_val(&mut cur_st, &format!("{name}$cur"), val);
                        if cur_st.borrows.contains_key(name) {
                            cur_st.expire_children_of(name);
                            cur_st.borrows.get_mut(name).unwrap().cur = ssa;
                        } else {
                            cur_st.vals.insert(name.clone(), ssa);
                        }
                        next_states.push(cur_st);
                    }
                    ProphecyStmt::AssignBool { name, value } => {
                        let c = self.eval_bool(value, &mut cur_st)?;
                        let ssa = Self::bind_ssa_bool(&mut cur_st, &format!("{name}$b"), c);
                        if cur_st.borrows.contains_key(name) {
                            cur_st.expire_children_of(name);
                            cur_st.borrows.get_mut(name).unwrap().cur = ssa;
                        } else {
                            cur_st.bool_vals.insert(name.clone(), ssa);
                        }
                        next_states.push(cur_st);
                    }
                    ProphecyStmt::Swap { a, b } => {
                        if a == b {
                            return Err(format!(
                                "aliased mutable borrows passed to swap(`{a}`, `{b}`)"
                            ));
                        }
                        if !cur_st.borrows.contains_key(a) || !cur_st.borrows.contains_key(b) {
                            return Err(format!("unknown mutable borrow in swap(`{a}`, `{b}`)"));
                        }
                        cur_st.expire_children_of(a);
                        cur_st.expire_children_of(b);
                        let va = cur_st.borrows[a].cur.clone();
                        let vb = cur_st.borrows[b].cur.clone();
                        cur_st.borrows.get_mut(a).unwrap().cur = vb;
                        cur_st.borrows.get_mut(b).unwrap().cur = va;
                        next_states.push(cur_st);
                    }
                    ProphecyStmt::Call {
                        callee,
                        args,
                        dest,
                        dest_is_bool,
                        dest_mutable,
                    } => {
                        self.exec_call(
                            callee,
                            args,
                            dest.as_deref(),
                            *dest_is_bool,
                            *dest_mutable,
                            false,
                            &mut cur_st,
                        )?;
                        next_states.push(cur_st);
                    }
                    ProphecyStmt::CallMut { callee, args, dest } => {
                        self.exec_call(callee, args, Some(dest.as_str()), false, false, true, &mut cur_st)?;
                        next_states.push(cur_st);
                    }
                    ProphecyStmt::Expire(name) => {
                        cur_st.expire_borrow(name);
                        next_states.push(cur_st);
                    }
                    ProphecyStmt::Assert(cond) => {
                        let c = self.eval_bool(cond, &mut cur_st)?;
                        self.emit_obligation(
                            &cur_st,
                            ProphecyObligationKind::Assertion,
                            "explicit assertion holds",
                            c.clone(),
                        );
                        cur_st.path_hyps.push(c);
                        next_states.push(cur_st);
                    }
                    ProphecyStmt::If {
                        cond,
                        then_body,
                        else_body,
                    } => {
                        let c = self.eval_bool(cond, &mut cur_st)?;
                        self.path_count += 1;
                        if self.path_count > MAX_EXEC_PATHS {
                            return Err(format!(
                                "symbolic execution path limit ({MAX_EXEC_PATHS}) exceeded in `{}`",
                                self.func.name
                            ));
                        }
                        let mut then_st = cur_st.clone();
                        then_st.path_hyps.push(c.clone());
                        let mut else_st = cur_st;
                        else_st.path_hyps.push(C::not(c));

                        let then_out = self.run_stmts(then_body, &mut then_st)?;
                        let else_out = self.run_stmts(else_body, &mut else_st)?;
                        next_states.extend(then_out);
                        next_states.extend(else_out);
                    }
                    ProphecyStmt::ReturnUnit => {
                        cur_st.expire_all_remaining();
                        self.emit_postcondition(&cur_st);
                        cur_st.terminated = true;
                        next_states.push(cur_st);
                    }
                    ProphecyStmt::ReturnVal(val) => {
                        let e = self.eval_val(val, &mut cur_st)?;
                        cur_st.expire_all_remaining();
                        cur_st.path_hyps.push(C::eq(E::var(RESULT_VAR), e));
                        self.emit_postcondition(&cur_st);
                        cur_st.terminated = true;
                        next_states.push(cur_st);
                    }
                    ProphecyStmt::ReturnBool(cond) => {
                        let c = self.eval_bool(cond, &mut cur_st)?;
                        cur_st.expire_all_remaining();
                        cur_st.domain_hyps.push(C::le(E::var(RESULT_VAR), E::konst(1)));
                        cur_st.path_hyps.push(C::eq(
                            E::var(RESULT_VAR),
                            E::ite(c, E::konst(1), E::konst(0)),
                        ));
                        self.emit_postcondition(&cur_st);
                        cur_st.terminated = true;
                        next_states.push(cur_st);
                    }
                    ProphecyStmt::ReturnMut(target) => {
                        if !cur_st.borrows.contains_key(target) {
                            return Err(format!("cannot return unknown mutable borrow `{target}`"));
                        }
                        cur_st.expire_children_of(target);
                        if !cur_st.borrows[target].alive {
                            return Err(format!("cannot return expired mutable borrow `{target}`"));
                        }
                        let ret_cur = cur_st.borrows[target].cur.clone();
                        let ret_fin = cur_st.borrows[target].fin_var.clone();
                        let is_bool = cur_st.borrows[target].is_bool;
                        if is_bool {
                            cur_st
                                .domain_hyps
                                .push(C::le(E::var(RESULT_NOW_VAR), E::konst(1)));
                            cur_st
                                .domain_hyps
                                .push(C::le(E::var(RESULT_FIN_VAR), E::konst(1)));
                        }
                        // Core RustHornBelt returned-&mut linkage:
                        //   result$now == cur[target]
                        //   fin[target] == result$fin
                        // And every other live borrow expires with fin[y] == cur[y]!
                        cur_st
                            .path_hyps
                            .push(C::eq(E::var(RESULT_NOW_VAR), ret_cur));
                        cur_st
                            .path_hyps
                            .push(C::eq(E::var(&ret_fin), E::var(RESULT_FIN_VAR)));
                        cur_st.borrows.get_mut(target).unwrap().alive = false;
                        cur_st.expire_all_remaining();
                        self.emit_postcondition(&cur_st);
                        cur_st.terminated = true;
                        next_states.push(cur_st);
                    }
                }
            }
            active = next_states;
        }
        Ok(active)
    }

    fn emit_postcondition(&mut self, st: &ExecState) {
        let ensures = conjoin(&self.func.contract.ensures);
        self.emit_obligation(
            st,
            ProphecyObligationKind::Postcondition,
            format!("postcondition of `{}` holds", self.func.name),
            ensures,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn exec_call(
        &mut self,
        callee_name: &str,
        args: &[ProphecyCallArg],
        dest: Option<&str>,
        dest_is_bool: bool,
        dest_mutable: bool,
        expect_mut_ret: bool,
        st: &mut ExecState,
    ) -> Result<(), String> {
        let spec = self.specs.get(callee_name).ok_or_else(|| {
            format!("call to unknown or unverified function `{callee_name}` (fail-closed refusal)")
        })?;
        if args.len() != spec.params.len() {
            return Err(format!(
                "call to `{callee_name}` expected {} arg(s), got {}",
                spec.params.len(),
                args.len()
            ));
        }
        if expect_mut_ret != spec.ret.is_mut() {
            return Err(format!(
                "call to `{callee_name}` return-kind mismatch (expected &mut return = {expect_mut_ret})"
            ));
        }

        self.assumed_callees.insert(callee_name.to_string());

        // 1. Collect and validate arguments, checking `&mut` exclusivity (no aliasing!).
        let mut used_borrows: BTreeSet<String> = BTreeSet::new();
        let mut subst_req: BTreeMap<String, E> = BTreeMap::new();
        let mut subst_ens: BTreeMap<String, E> = BTreeMap::new();
        // (caller_borrow_name, fresh_mid_var, is_bool)
        let mut mut_updates: Vec<(String, String, bool)> = Vec::new();
        let mut parent_borrows: Vec<String> = Vec::new();

        for (param, arg) in spec.params.iter().zip(args.iter()) {
            match (&param.kind, arg) {
                (ProphecyParamKind::Nat { .. }, ProphecyCallArg::Val(v)) => {
                    let e = self.eval_val(v, st)?;
                    subst_req.insert(param.name.clone(), e.clone());
                    subst_ens.insert(param.name.clone(), e);
                }
                (ProphecyParamKind::Bool, ProphecyCallArg::Bool(b)) => {
                    let c = self.eval_bool(b, st)?;
                    let e = Self::bind_ssa_bool(st, &format!("arg${}", param.name), c);
                    subst_req.insert(param.name.clone(), e.clone());
                    subst_ens.insert(param.name.clone(), e);
                }
                (ProphecyParamKind::MutNat { .. }, ProphecyCallArg::MutBorrow(target)) => {
                    if !st.borrows.contains_key(target) {
                        return Err(format!(
                            "unknown mutable borrow `{target}` passed to `{callee_name}`"
                        ));
                    }
                    if !used_borrows.insert(target.clone()) {
                        return Err(format!(
                            "aliased mutable borrow `{target}` passed multiple times to `{callee_name}`"
                        ));
                    }
                    st.expire_children_of(target);
                    if !st.borrows[target].alive {
                        return Err(format!(
                            "expired mutable borrow `{target}` passed to `{callee_name}`"
                        ));
                    }
                    let cur = st.borrows[target].cur.clone();
                    let mid = st.fresh(&format!("{target}$mid"));
                    subst_req.insert(now_var(&param.name), cur.clone());
                    subst_ens.insert(now_var(&param.name), cur);
                    subst_ens.insert(fin_var(&param.name), E::var(&mid));
                    mut_updates.push((target.clone(), mid, false));
                    parent_borrows.push(target.clone());
                }
                (ProphecyParamKind::MutBool, ProphecyCallArg::MutBorrow(target)) => {
                    if !st.borrows.contains_key(target) {
                        return Err(format!(
                            "unknown boolean mutable borrow `{target}` passed to `{callee_name}`"
                        ));
                    }
                    if !used_borrows.insert(target.clone()) {
                        return Err(format!(
                            "aliased mutable borrow `{target}` passed multiple times to `{callee_name}`"
                        ));
                    }
                    st.expire_children_of(target);
                    if !st.borrows[target].alive {
                        return Err(format!(
                            "expired mutable borrow `{target}` passed to `{callee_name}`"
                        ));
                    }
                    let cur = st.borrows[target].cur.clone();
                    let mid = st.fresh(&format!("{target}$mid"));
                    st.domain_hyps.push(C::le(E::var(&mid), E::konst(1)));
                    subst_req.insert(now_var(&param.name), cur.clone());
                    subst_ens.insert(now_var(&param.name), cur);
                    subst_ens.insert(fin_var(&param.name), E::var(&mid));
                    mut_updates.push((target.clone(), mid, true));
                    parent_borrows.push(target.clone());
                }
                (
                    ProphecyParamKind::MutStruct { fields, .. },
                    ProphecyCallArg::MutBorrow(struct_var),
                ) => {
                    let caller_fields = st.mut_struct_fields.get(struct_var).cloned().ok_or_else(|| {
                        format!(
                            "unknown `&mut` struct `{struct_var}` passed to `{callee_name}`"
                        )
                    })?;
                    for (fname, fkind) in fields {
                        let caller_borrow = format!("{struct_var}.{fname}");
                        if !caller_fields.contains(&caller_borrow) || !st.borrows.contains_key(&caller_borrow) {
                            return Err(format!(
                                "struct `{struct_var}` missing mutable field `{fname}` for `{callee_name}`"
                            ));
                        }
                        if !used_borrows.insert(caller_borrow.clone()) {
                            return Err(format!(
                                "aliased mutable struct field `{caller_borrow}` passed to `{callee_name}`"
                            ));
                        }
                        st.expire_children_of(&caller_borrow);
                        let cur = st.borrows[&caller_borrow].cur.clone();
                        let mid = st.fresh(&format!("{caller_borrow}$mid"));
                        let is_bool = matches!(fkind, ProphecyFieldKind::Bool);
                        if is_bool {
                            st.domain_hyps.push(C::le(E::var(&mid), E::konst(1)));
                        }
                        let param_field_path = format!("{}.{fname}", param.name);
                        subst_req.insert(now_var(&param_field_path), cur.clone());
                        subst_ens.insert(now_var(&param_field_path), cur);
                        subst_ens.insert(fin_var(&param_field_path), E::var(&mid));
                        mut_updates.push((caller_borrow.clone(), mid, is_bool));
                        parent_borrows.push(caller_borrow);
                    }
                }
                (
                    ProphecyParamKind::RefStruct { fields, .. },
                    ProphecyCallArg::RefStruct(struct_var),
                )
                | (
                    ProphecyParamKind::RefStruct { fields, .. },
                    ProphecyCallArg::MutBorrow(struct_var),
                ) => {
                    for (fname, _) in fields {
                        let caller_path = format!("{struct_var}.{fname}");
                        let val_e = if st.borrows.contains_key(&caller_path) {
                            st.expire_children_of(&caller_path);
                            st.borrows[&caller_path].cur.clone()
                        } else if let Some(v) = st.vals.get(&caller_path) {
                            v.clone()
                        } else if let Some(v) = st.bool_vals.get(&caller_path) {
                            v.clone()
                        } else {
                            return Err(format!(
                                "struct `{struct_var}` missing field `{fname}` for `{callee_name}`"
                            ));
                        };
                        let param_ir = format!("{}${fname}", param.name);
                        subst_req.insert(param_ir.clone(), val_e.clone());
                        subst_ens.insert(param_ir, val_e);
                    }
                }
                _ => {
                    return Err(format!(
                        "argument kind mismatch for parameter `{}` of `{callee_name}`",
                        param.name
                    ));
                }
            }
        }

        // 2. Check callee preconditions (`requires`) as kernel-verified proof obligations!
        if !spec.contract.requires.is_empty() {
            for (idx, req) in spec.contract.requires.iter().enumerate() {
                let inst_req = subst_c(req, &subst_req);
                self.emit_obligation(
                    st,
                    ProphecyObligationKind::CallPrecondition,
                    format!("precondition #{idx} of `{callee_name}` holds at call site"),
                    inst_req,
                );
            }
        }

        // 3. Allocate fresh return variable(s) (prophecy pair for `&mut` return).
        let mut ret_mut_pair: Option<(String, String, bool)> = None;
        let mut ret_val_var: Option<String> = None;
        match spec.ret {
            ProphecyReturn::Unit => {}
            ProphecyReturn::Nat => {
                let rv = st.fresh(&format!("{callee_name}$res"));
                subst_ens.insert(RESULT_VAR.to_string(), E::var(&rv));
                ret_val_var = Some(rv);
            }
            ProphecyReturn::Bool => {
                let rv = st.fresh(&format!("{callee_name}$res"));
                st.domain_hyps.push(C::le(E::var(&rv), E::konst(1)));
                subst_ens.insert(RESULT_VAR.to_string(), E::var(&rv));
                ret_val_var = Some(rv);
            }
            ProphecyReturn::MutNat => {
                let r_now = st.fresh(&format!("{callee_name}$ret_now"));
                let r_fin = st.fresh(&format!("{callee_name}$ret_fin"));
                subst_ens.insert(RESULT_NOW_VAR.to_string(), E::var(&r_now));
                subst_ens.insert(RESULT_FIN_VAR.to_string(), E::var(&r_fin));
                ret_mut_pair = Some((r_now, r_fin, false));
            }
            ProphecyReturn::MutBool => {
                let r_now = st.fresh(&format!("{callee_name}$ret_now"));
                let r_fin = st.fresh(&format!("{callee_name}$ret_fin"));
                st.domain_hyps.push(C::le(E::var(&r_now), E::konst(1)));
                st.domain_hyps.push(C::le(E::var(&r_fin), E::konst(1)));
                subst_ens.insert(RESULT_NOW_VAR.to_string(), E::var(&r_now));
                subst_ens.insert(RESULT_FIN_VAR.to_string(), E::var(&r_fin));
                ret_mut_pair = Some((r_now, r_fin, true));
            }
        }

        // 4. Assume callee postconditions (`ensures`)!
        for ens in &spec.contract.ensures {
            st.path_hyps.push(subst_c(ens, &subst_ens));
        }

        // 5. Advance each passed `&mut` argument to its fresh prophecy variable `x$mid`!
        for (target, mid, _) in mut_updates {
            st.borrows.get_mut(&target).unwrap().cur = E::var(mid);
        }

        // 6. Bind return value or returned `&mut` borrow in caller state.
        if let Some((r_now, r_fin, is_bool)) = ret_mut_pair {
            let d = dest.ok_or_else(|| {
                format!("`&mut`-returning call to `{callee_name}` must bind a borrow destination")
            })?;
            st.add_borrow(d.to_string(), E::var(r_now), r_fin, is_bool, parent_borrows);
        } else if let (Some(d), Some(rv)) = (dest, ret_val_var) {
            if dest_mutable {
                let local_fin = st.fresh(&format!("{d}$local_fin"));
                st.add_borrow(d.to_string(), E::var(rv), local_fin, dest_is_bool, Vec::new());
            } else if dest_is_bool {
                st.bool_vals.insert(d.to_string(), E::var(rv));
            } else {
                st.vals.insert(d.to_string(), E::var(rv));
            }
        }

        Ok(())
    }
}

/// Discharge a single `Goal` via `gdp_wired_solver::grow`, strictly verified by
/// `gdp_wired_kernel::check`. NEVER sets `kernel_checked = true` unless `check(&goal, &tree)`
/// actually returns `true`.
fn check_prophecy_goal(
    function: &str,
    pending: PendingObligation,
) -> ProphecyObligationResult {
    let PendingObligation {
        kind,
        description,
        goal,
    } = pending;
    let id = goal.name.clone();
    let mut opts = ProveOptions {
        budget: WorkBudget::new(DEFAULT_PROPHECY_BUDGET),
        ..ProveOptions::default()
    };

    match grow(&goal, &mut opts) {
        ProveOutcome::Proved { tree } => {
            if check(&goal, &tree) {
                let digest = serde_json::to_vec(&tree)
                    .ok()
                    .map(|bytes| sha256_hex(&bytes));
                ProphecyObligationResult {
                    id,
                    function: function.to_string(),
                    kind,
                    description,
                    status: ProphecyStatus::Proven,
                    kernel_checked: true,
                    goal,
                    witness: None,
                    proof_digest: digest,
                    detail: Some("proved and verified by gdp-wired-kernel::check".into()),
                }
            } else {
                ProphecyObligationResult {
                    id,
                    function: function.to_string(),
                    kind,
                    description,
                    status: ProphecyStatus::Unknown,
                    kernel_checked: false,
                    goal,
                    witness: None,
                    proof_digest: None,
                    detail: Some("gdp-wired-kernel::check rejected solver proof tree".into()),
                }
            }
        }
        ProveOutcome::Sat { witness } => {
            let cleaned: BTreeMap<String, i64> = witness
                .into_iter()
                .filter(|(k, _)| !k.starts_with('⟦'))
                .collect();
            ProphecyObligationResult {
                id,
                function: function.to_string(),
                kind,
                description,
                status: ProphecyStatus::Refuted,
                kernel_checked: false,
                goal,
                witness: Some(cleaned),
                proof_digest: None,
                detail: Some("counterexample witness violates obligation".into()),
            }
        }
        ProveOutcome::Unknown { why } => ProphecyObligationResult {
            id,
            function: function.to_string(),
            kind,
            description,
            status: ProphecyStatus::Unknown,
            kernel_checked: false,
            goal,
            witness: None,
            proof_digest: None,
            detail: Some(why),
        },
    }
}

/// Verify a single [`ProphecyFunction`] modularly against a map of known callee specifications.
pub fn verify_prophecy_function(
    func: &ProphecyFunction,
    callee_specs: &BTreeMap<String, ProphecyFnSpec>,
) -> ProphecyFnReport {
    let borrows = func.borrows();
    let returns_mut = func.ret.is_mut();

    let mut init = ExecState {
        domain_hyps: Vec::new(),
        path_hyps: Vec::new(),
        borrows: IndexMap::new(),
        vals: BTreeMap::new(),
        bool_vals: BTreeMap::new(),
        mut_struct_fields: BTreeMap::new(),
        ref_struct_fields: BTreeMap::new(),
        fresh_counter: 0,
        borrow_seq: 0,
        terminated: false,
    };

    // Initialize parameters into `(x$now, x$fin)` prophecy pairs or value bindings.
    for param in &func.params {
        match &param.kind {
            ProphecyParamKind::Nat { upper_bound } => {
                if let Some(ub) = upper_bound {
                    init.domain_hyps
                        .push(C::le(E::var(&param.name), E::konst(*ub)));
                }
                init.vals.insert(param.name.clone(), E::var(&param.name));
            }
            ProphecyParamKind::Bool => {
                init.domain_hyps
                    .push(C::le(E::var(&param.name), E::konst(1)));
                init.bool_vals
                    .insert(param.name.clone(), E::var(&param.name));
            }
            ProphecyParamKind::MutNat { upper_bound } => {
                let b = ProphecyBorrow::new(&param.name);
                if let Some(ub) = upper_bound {
                    init.domain_hyps.push(C::le(b.now(), E::konst(*ub)));
                }
                init.add_borrow(b.name, E::var(&b.now_var), b.fin_var, false, Vec::new());
            }
            ProphecyParamKind::MutBool => {
                let b = ProphecyBorrow::new(&param.name);
                init.domain_hyps.push(C::le(b.now(), E::konst(1)));
                init.add_borrow(b.name, E::var(&b.now_var), b.fin_var, true, Vec::new());
            }
            ProphecyParamKind::MutStruct { fields, .. } => {
                let mut fnames = Vec::new();
                for (fname, fkind) in fields {
                    let b = ProphecyBorrow::field(&param.name, fname);
                    let is_bool = matches!(fkind, ProphecyFieldKind::Bool);
                    match fkind {
                        ProphecyFieldKind::Nat {
                            upper_bound: Some(ub),
                        } => {
                            init.domain_hyps.push(C::le(b.now(), E::konst(*ub)));
                        }
                        ProphecyFieldKind::Bool => {
                            init.domain_hyps.push(C::le(b.now(), E::konst(1)));
                        }
                        ProphecyFieldKind::Nat { upper_bound: None } => {}
                    }
                    fnames.push(b.name.clone());
                    init.add_borrow(b.name, E::var(&b.now_var), b.fin_var, is_bool, Vec::new());
                }
                init.mut_struct_fields.insert(param.name.clone(), fnames);
            }
            ProphecyParamKind::RefStruct { fields, .. } => {
                let mut fnames = Vec::new();
                for (fname, fkind) in fields {
                    let path = format!("{}.{fname}", param.name);
                    let ir = format!("{}${fname}", param.name);
                    match fkind {
                        ProphecyFieldKind::Nat { upper_bound } => {
                            if let Some(ub) = upper_bound {
                                init.domain_hyps.push(C::le(E::var(&ir), E::konst(*ub)));
                            }
                            init.vals.insert(path.clone(), E::var(&ir));
                        }
                        ProphecyFieldKind::Bool => {
                            init.domain_hyps.push(C::le(E::var(&ir), E::konst(1)));
                            init.bool_vals.insert(path.clone(), E::var(&ir));
                        }
                    }
                    fnames.push(path);
                }
                init.ref_struct_fields.insert(param.name.clone(), fnames);
            }
        }
    }

    // Assume function preconditions (`requires`).
    for req in &func.contract.requires {
        init.path_hyps.push(req.clone());
    }

    let mut runner = SymbolicRunner::new(func, callee_specs);
    let exec_result = runner.run_stmts(&func.body, &mut init);

    match exec_result {
        Ok(end_states) => {
            for mut st in end_states {
                if !st.terminated {
                    if func.ret == ProphecyReturn::Unit {
                        st.expire_all_remaining();
                        runner.emit_postcondition(&st);
                    } else {
                        runner.refusals.push(format!(
                            "function `{}` has a control-flow path that exits without returning a value",
                            func.name
                        ));
                    }
                }
            }
        }
        Err(err) => {
            runner.refusals.push(err);
        }
    }

    let assumed_callees: Vec<String> = runner.assumed_callees.into_iter().collect();
    let refusals = runner.refusals;
    if !refusals.is_empty() {
        return ProphecyFnReport {
            name: func.name.clone(),
            borrows,
            returns_mut,
            status: ProphecyStatus::Refused,
            kernel_checked: false,
            obligations: Vec::new(),
            assumed_callees,
            refusals,
            counterexample: None,
        };
    }

    let mut checked_obligations = Vec::with_capacity(runner.obligations.len());
    for pending in runner.obligations {
        checked_obligations.push(check_prophecy_goal(&func.name, pending));
    }

    let counterexample = checked_obligations
        .iter()
        .find_map(|o| o.witness.clone());
    let any_refuted = checked_obligations
        .iter()
        .any(|o| o.status == ProphecyStatus::Refuted);
    let any_refused = checked_obligations
        .iter()
        .any(|o| o.status == ProphecyStatus::Refused);
    let any_unknown = checked_obligations
        .iter()
        .any(|o| o.status == ProphecyStatus::Unknown);
    let all_ok = !checked_obligations.is_empty()
        && checked_obligations
            .iter()
            .all(|o| o.status == ProphecyStatus::Proven && o.kernel_checked);

    let (status, kernel_checked) = if any_refused {
        (ProphecyStatus::Refused, false)
    } else if any_refuted {
        (ProphecyStatus::Refuted, false)
    } else if any_unknown || !all_ok {
        (ProphecyStatus::Unknown, false)
    } else {
        (ProphecyStatus::Proven, true)
    };

    ProphecyFnReport {
        name: func.name.clone(),
        borrows,
        returns_mut,
        status,
        kernel_checked,
        obligations: checked_obligations,
        assumed_callees,
        refusals: Vec::new(),
        counterexample,
    }
}

/// Detect direct or mutual recursion in a set of [`ProphecyFunction`]s (fail-closed refusal).
fn detect_recursion(functions: &[ProphecyFunction]) -> Vec<String> {
    let mut adj: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    let names: BTreeSet<&str> = functions.iter().map(|f| f.name.as_str()).collect();
    for f in functions {
        let mut callees = BTreeSet::new();
        for c in f.callees() {
            if let Some(&known) = names.get(c.as_str()) {
                callees.insert(known);
            }
        }
        adj.insert(f.name.as_str(), callees);
    }

    fn dfs<'a>(
        node: &'a str,
        adj: &BTreeMap<&'a str, BTreeSet<&'a str>>,
        state: &mut BTreeMap<&'a str, u8>,
        cycles: &mut BTreeSet<String>,
    ) {
        state.insert(node, 1);
        if let Some(nexts) = adj.get(node) {
            for &nxt in nexts {
                match state.get(nxt).copied().unwrap_or(0) {
                    1 => {
                        cycles.insert(format!(
                            "recursive call cycle involving `{node}` -> `{nxt}` (recursion without termination rank is refused fail-closed)"
                        ));
                    }
                    0 => dfs(nxt, adj, state, cycles),
                    _ => {}
                }
            }
        }
        state.insert(node, 2);
    }

    let mut state = BTreeMap::new();
    let mut cycles = BTreeSet::new();
    for f in functions {
        if state.get(f.name.as_str()).copied().unwrap_or(0) == 0 {
            dfs(f.name.as_str(), &adj, &mut state, &mut cycles);
        }
    }
    cycles.into_iter().collect()
}

/// Verify a collection of mutually-referencing [`ProphecyFunction`]s modularly.
pub fn verify_prophecy_module(functions: &[ProphecyFunction]) -> ProphecyReport {
    let assumptions = prophecy_assumptions();
    if functions.is_empty() {
        return ProphecyReport {
            functions: Vec::new(),
            refusals: vec!["no functions provided for prophecy verification".into()],
            assumptions,
            all_proven: false,
        };
    }

    let refusals = detect_recursion(functions);
    if !refusals.is_empty() {
        return ProphecyReport {
            functions: Vec::new(),
            refusals,
            assumptions,
            all_proven: false,
        };
    }

    let mut specs = BTreeMap::new();
    for f in functions {
        specs.insert(f.name.clone(), ProphecyFnSpec::from(f));
    }

    let mut fn_reports = Vec::with_capacity(functions.len());
    for f in functions {
        fn_reports.push(verify_prophecy_function(f, &specs));
    }

    let all_proven = !fn_reports.is_empty()
        && fn_reports
            .iter()
            .all(|r| r.status == ProphecyStatus::Proven && r.kernel_checked);

    ProphecyReport {
        functions: fn_reports,
        refusals: Vec::new(),
        assumptions,
        all_proven,
    }
}

// =================================================================================================
// Contract Expression Parser (`/// requires: ...`, `/// ensures: ...`)
// =================================================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Int(u64),
    Dot,
    Comma,
    LParen,
    RParen,
    Plus,
    Minus,
    Star,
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

fn tokenize_contract(input: &str) -> Result<Vec<Tok>, String> {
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
            out.push(Tok::Int(v));
            continue;
        }
        if ch.is_ascii_alphabetic() || ch == '_' {
            let start = i;
            while i < bytes.len()
                && ((bytes[i] as char).is_ascii_alphanumeric() || bytes[i] == b'_')
            {
                i += 1;
            }
            out.push(Tok::Ident(input[start..i].to_string()));
            continue;
        }
        if input[i..].starts_with("==>") {
            out.push(Tok::Implies);
            i += 3;
            continue;
        }
        if input[i..].starts_with("=>") {
            out.push(Tok::Implies);
            i += 2;
            continue;
        }
        if input[i..].starts_with("==") {
            out.push(Tok::EqEq);
            i += 2;
            continue;
        }
        if input[i..].starts_with("!=") {
            out.push(Tok::Ne);
            i += 2;
            continue;
        }
        if input[i..].starts_with("<=") {
            out.push(Tok::Le);
            i += 2;
            continue;
        }
        if input[i..].starts_with(">=") {
            out.push(Tok::Ge);
            i += 2;
            continue;
        }
        if input[i..].starts_with("&&") {
            out.push(Tok::AndAnd);
            i += 2;
            continue;
        }
        if input[i..].starts_with("||") {
            out.push(Tok::OrOr);
            i += 2;
            continue;
        }
        match ch {
            '.' => out.push(Tok::Dot),
            ',' => out.push(Tok::Comma),
            '(' => out.push(Tok::LParen),
            ')' => out.push(Tok::RParen),
            '+' => out.push(Tok::Plus),
            '-' => out.push(Tok::Minus),
            '*' => out.push(Tok::Star),
            '<' => out.push(Tok::Lt),
            '>' => out.push(Tok::Gt),
            '!' => out.push(Tok::Bang),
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

#[derive(Clone, Debug)]
enum CExpr {
    Int(u64),
    Bool(bool),
    Ident(String),
    Field(Box<CExpr>, String),
    Call(String, Vec<CExpr>),
    Not(Box<CExpr>),
    Add(Box<CExpr>, Box<CExpr>),
    Sub(Box<CExpr>, Box<CExpr>),
    Mul(Box<CExpr>, Box<CExpr>),
    Cmp(CmpOp, Box<CExpr>, Box<CExpr>),
    And(Box<CExpr>, Box<CExpr>),
    Or(Box<CExpr>, Box<CExpr>),
    Implies(Box<CExpr>, Box<CExpr>),
}

#[derive(Clone, Copy, Debug)]
enum CmpOp {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
}

struct ContractParser {
    toks: Vec<Tok>,
    pos: usize,
}

impl ContractParser {
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos)
    }

    fn next(&mut self) -> Option<Tok> {
        let t = self.toks.get(self.pos).cloned();
        if t.is_some() {
            self.pos += 1;
        }
        t
    }

    fn parse_implies(&mut self) -> Result<CExpr, String> {
        let lhs = self.parse_or()?;
        if matches!(self.peek(), Some(Tok::Implies)) {
            self.next();
            let rhs = self.parse_implies()?;
            Ok(CExpr::Implies(Box::new(lhs), Box::new(rhs)))
        } else {
            Ok(lhs)
        }
    }

    fn parse_or(&mut self) -> Result<CExpr, String> {
        let mut lhs = self.parse_and()?;
        while matches!(self.peek(), Some(Tok::OrOr)) {
            self.next();
            let rhs = self.parse_and()?;
            lhs = CExpr::Or(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<CExpr, String> {
        let mut lhs = self.parse_cmp()?;
        while matches!(self.peek(), Some(Tok::AndAnd)) {
            self.next();
            let rhs = self.parse_cmp()?;
            lhs = CExpr::And(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<CExpr, String> {
        let lhs = self.parse_add()?;
        let op = match self.peek() {
            Some(Tok::Lt) => Some(CmpOp::Lt),
            Some(Tok::Le) => Some(CmpOp::Le),
            Some(Tok::Gt) => Some(CmpOp::Gt),
            Some(Tok::Ge) => Some(CmpOp::Ge),
            Some(Tok::EqEq) => Some(CmpOp::Eq),
            Some(Tok::Ne) => Some(CmpOp::Ne),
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
                Some(Tok::Plus) => {
                    self.next();
                    let rhs = self.parse_mul()?;
                    lhs = CExpr::Add(Box::new(lhs), Box::new(rhs));
                }
                Some(Tok::Minus) => {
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
        while matches!(self.peek(), Some(Tok::Star)) {
            self.next();
            let rhs = self.parse_unary()?;
            lhs = CExpr::Mul(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<CExpr, String> {
        if matches!(self.peek(), Some(Tok::Bang)) {
            self.next();
            let inner = self.parse_unary()?;
            Ok(CExpr::Not(Box::new(inner)))
        } else {
            self.parse_postfix()
        }
    }

    fn parse_postfix(&mut self) -> Result<CExpr, String> {
        let mut base = self.parse_primary()?;
        while matches!(self.peek(), Some(Tok::Dot)) {
            self.next();
            match self.next() {
                Some(Tok::Ident(field)) => {
                    base = CExpr::Field(Box::new(base), field);
                }
                other => {
                    return Err(format!(
                        "expected field name after `.` in contract, found {other:?}"
                    ));
                }
            }
        }
        Ok(base)
    }

    fn parse_primary(&mut self) -> Result<CExpr, String> {
        match self.next() {
            Some(Tok::Int(v)) => Ok(CExpr::Int(v)),
            Some(Tok::Ident(id)) => {
                if id == "true" {
                    return Ok(CExpr::Bool(true));
                }
                if id == "false" {
                    return Ok(CExpr::Bool(false));
                }
                if matches!(self.peek(), Some(Tok::LParen)) {
                    self.next();
                    let mut args = Vec::new();
                    if !matches!(self.peek(), Some(Tok::RParen)) {
                        loop {
                            args.push(self.parse_implies()?);
                            if matches!(self.peek(), Some(Tok::Comma)) {
                                self.next();
                            } else {
                                break;
                            }
                        }
                    }
                    match self.next() {
                        Some(Tok::RParen) => Ok(CExpr::Call(id, args)),
                        other => Err(format!(
                            "expected `)` closing call `{id}(...)`, found {other:?}"
                        )),
                    }
                } else {
                    Ok(CExpr::Ident(id))
                }
            }
            Some(Tok::LParen) => {
                let inner = self.parse_implies()?;
                match self.next() {
                    Some(Tok::RParen) => Ok(inner),
                    other => Err(format!("expected `)` in contract, found {other:?}")),
                }
            }
            other => Err(format!("unexpected token {other:?} in contract expression")),
        }
    }
}

struct ContractScope<'a> {
    params: &'a [ProphecyParam],
    ret: ProphecyReturn,
    is_requires: bool,
}

impl<'a> ContractScope<'a> {
    fn param(&self, name: &str) -> Option<&ProphecyParam> {
        self.params.iter().find(|p| p.name == name)
    }

    fn extract_dotted_path(expr: &CExpr) -> Option<Vec<String>> {
        match expr {
            CExpr::Ident(id) => Some(vec![id.clone()]),
            CExpr::Field(base, field) => {
                let mut parts = Self::extract_dotted_path(base)?;
                parts.push(field.clone());
                Some(parts)
            }
            _ => None,
        }
    }

    /// Resolve a borrow target path (`x`, `result`, `s.field`) with prophecy suffix (`now` or `fin`).
    fn resolve_borrow_var(&self, parts: &[String], is_fin: bool) -> Result<(String, bool), String> {
        if self.is_requires && is_fin {
            return Err("`requires` contract cannot reference `.fin` / `fin(...)`".into());
        }
        match parts {
            [single] if single == "result" => {
                if self.is_requires {
                    return Err("`requires` contract cannot reference `result`".into());
                }
                match self.ret {
                    ProphecyReturn::MutNat => Ok((
                        if is_fin {
                            RESULT_FIN_VAR.to_string()
                        } else {
                            RESULT_NOW_VAR.to_string()
                        },
                        false,
                    )),
                    ProphecyReturn::MutBool => Ok((
                        if is_fin {
                            RESULT_FIN_VAR.to_string()
                        } else {
                            RESULT_NOW_VAR.to_string()
                        },
                        true,
                    )),
                    _ => Err(
                        "`.now`/`.fin` on `result` requires a `&mut`-returning function".into(),
                    ),
                }
            }
            [single] => {
                let p = self.param(single).ok_or_else(|| {
                    format!("unknown parameter `{single}` in contract")
                })?;
                match &p.kind {
                    ProphecyParamKind::MutNat { .. } => Ok((
                        if is_fin {
                            fin_var(single)
                        } else {
                            now_var(single)
                        },
                        false,
                    )),
                    ProphecyParamKind::MutBool => Ok((
                        if is_fin {
                            fin_var(single)
                        } else {
                            now_var(single)
                        },
                        true,
                    )),
                    ProphecyParamKind::Nat { .. } | ProphecyParamKind::Bool if !is_fin => {
                        Ok((single.clone(), matches!(p.kind, ProphecyParamKind::Bool)))
                    }
                    _ => Err(format!(
                        "parameter `{single}` is not a scalar mutable borrow for `.now`/`.fin`"
                    )),
                }
            }
            [owner, field] => {
                let p = self
                    .param(owner)
                    .ok_or_else(|| format!("unknown struct parameter `{owner}` in contract"))?;
                match &p.kind {
                    ProphecyParamKind::MutStruct { fields, .. } => {
                        let (_, fk) = fields
                            .iter()
                            .find(|(f, _)| f == field)
                            .ok_or_else(|| {
                                format!("struct parameter `{owner}` has no field `{field}`")
                            })?;
                        let path = format!("{owner}.{field}");
                        let var = if is_fin {
                            fin_var(&path)
                        } else {
                            now_var(&path)
                        };
                        Ok((var, matches!(fk, ProphecyFieldKind::Bool)))
                    }
                    ProphecyParamKind::RefStruct { fields, .. } if !is_fin => {
                        let (_, fk) = fields
                            .iter()
                            .find(|(f, _)| f == field)
                            .ok_or_else(|| {
                                format!("struct parameter `{owner}` has no field `{field}`")
                            })?;
                        Ok((
                            format!("{owner}${field}"),
                            matches!(fk, ProphecyFieldKind::Bool),
                        ))
                    }
                    _ => Err(format!(
                        "`{owner}.{field}` does not denote a mutable struct field"
                    )),
                }
            }
            _ => Err(format!(
                "unsupported nested borrow path `{}` in contract",
                parts.join(".")
            )),
        }
    }

    fn lower_val(&self, expr: &CExpr) -> Result<(E, bool), String> {
        match expr {
            CExpr::Int(v) => Ok((E::konst(*v), false)),
            CExpr::Bool(b) => Ok((E::konst(u64::from(*b)), true)),
            CExpr::Add(a, b) => {
                let (la, _) = self.lower_val(a)?;
                let (lb, _) = self.lower_val(b)?;
                Ok((E::add(la, lb), false))
            }
            CExpr::Sub(a, b) => {
                let (la, _) = self.lower_val(a)?;
                let (lb, _) = self.lower_val(b)?;
                Ok((E::sub(la, lb), false))
            }
            CExpr::Mul(a, b) => {
                let (la, _) = self.lower_val(a)?;
                let (lb, _) = self.lower_val(b)?;
                let prod = match (&la, &lb) {
                    (E::Const { value }, rhs) => E::mul(*value, rhs.clone()),
                    (lhs, E::Const { value }) => E::mul(*value, lhs.clone()),
                    _ => E::prod(la, lb),
                };
                Ok((prod, false))
            }
            CExpr::Call(name, args) => match name.as_str() {
                "now" | "old" => {
                    if args.len() != 1 {
                        return Err(format!("`{name}(...)` expects 1 argument"));
                    }
                    let parts = Self::extract_dotted_path(&args[0]).ok_or_else(|| {
                        format!("`{name}(...)` argument must be a borrow or struct field path")
                    })?;
                    let (v, is_b) = self.resolve_borrow_var(&parts, false)?;
                    Ok((E::var(v), is_b))
                }
                "fin" => {
                    if args.len() != 1 {
                        return Err("`fin(...)` expects 1 argument".into());
                    }
                    let parts = Self::extract_dotted_path(&args[0]).ok_or_else(|| {
                        "`fin(...)` argument must be a borrow or struct field path".to_string()
                    })?;
                    let (v, is_b) = self.resolve_borrow_var(&parts, true)?;
                    Ok((E::var(v), is_b))
                }
                "min" => {
                    if args.len() != 2 {
                        return Err("`min(a, b)` expects 2 arguments".into());
                    }
                    let (la, _) = self.lower_val(&args[0])?;
                    let (lb, _) = self.lower_val(&args[1])?;
                    Ok((E::min(la, lb), false))
                }
                "max" => {
                    if args.len() != 2 {
                        return Err("`max(a, b)` expects 2 arguments".into());
                    }
                    let (la, _) = self.lower_val(&args[0])?;
                    let (lb, _) = self.lower_val(&args[1])?;
                    Ok((E::max(la, lb), false))
                }
                other => Err(format!("unknown contract function `{other}(...)`")),
            },
            CExpr::Ident(_) | CExpr::Field(_, _) => {
                let parts = Self::extract_dotted_path(expr)
                    .ok_or_else(|| "unsupported field expression in contract".to_string())?;
                if parts.len() >= 2 {
                    match parts.last().unwrap().as_str() {
                        "now" | "old" => {
                            let (v, is_b) =
                                self.resolve_borrow_var(&parts[..parts.len() - 1], false)?;
                            return Ok((E::var(v), is_b));
                        }
                        "fin" => {
                            let (v, is_b) =
                                self.resolve_borrow_var(&parts[..parts.len() - 1], true)?;
                            return Ok((E::var(v), is_b));
                        }
                        _ => {}
                    }
                }
                match parts.as_slice() {
                    [single] if single == "result" => {
                        if self.is_requires {
                            return Err("`requires` contract cannot reference `result`".into());
                        }
                        match self.ret {
                            ProphecyReturn::Nat => Ok((E::var(RESULT_VAR), false)),
                            ProphecyReturn::Bool => Ok((E::var(RESULT_VAR), true)),
                            ProphecyReturn::MutNat | ProphecyReturn::MutBool => Err(
                                "`result` is a `&mut` borrow; specify `result.now` or `result.fin`".into(),
                            ),
                            ProphecyReturn::Unit => {
                                Err("function returning `()` has no `result`".into())
                            }
                        }
                    }
                    [single] => {
                        let p = self.param(single).ok_or_else(|| {
                            format!("unknown identifier `{single}` in contract")
                        })?;
                        match &p.kind {
                            ProphecyParamKind::Nat { .. } => Ok((E::var(single), false)),
                            ProphecyParamKind::Bool => Ok((E::var(single), true)),
                            ProphecyParamKind::MutNat { .. } | ProphecyParamKind::MutBool => {
                                Err(format!(
                                    "mutable borrow `{single}` must specify `{single}.now` or `{single}.fin` in contract"
                                ))
                            }
                            ProphecyParamKind::MutStruct { .. }
                            | ProphecyParamKind::RefStruct { .. } => Err(format!(
                                "struct parameter `{single}` must specify a field in contract"
                            )),
                        }
                    }
                    [owner, field] => {
                        let p = self.param(owner).ok_or_else(|| {
                            format!("unknown struct parameter `{owner}` in contract")
                        })?;
                        match &p.kind {
                            ProphecyParamKind::RefStruct { fields, .. } => {
                                let (_, fk) =
                                    fields.iter().find(|(f, _)| f == field).ok_or_else(|| {
                                        format!("struct `{owner}` has no field `{field}`")
                                    })?;
                                Ok((
                                    E::var(format!("{owner}${field}")),
                                    matches!(fk, ProphecyFieldKind::Bool),
                                ))
                            }
                            ProphecyParamKind::MutStruct { .. } => Err(format!(
                                "mutable struct field `{owner}.{field}` must specify `.now` or `.fin` in contract"
                            )),
                            _ => Err(format!(
                                "cannot access field `.{field}` on non-struct parameter `{owner}`"
                            )),
                        }
                    }
                    _ => Err(format!(
                        "unsupported contract path `{}`",
                        parts.join(".")
                    )),
                }
            }
            _ => Err("logical expression used where arithmetic value was expected in contract".into()),
        }
    }

    fn lower_cond(&self, expr: &CExpr) -> Result<C, String> {
        match expr {
            CExpr::Bool(true) => Ok(C::true_c()),
            CExpr::Bool(false) => Ok(C::false_c()),
            CExpr::Implies(a, b) => Ok(C::implies(self.lower_cond(a)?, self.lower_cond(b)?)),
            CExpr::Or(a, b) => Ok(C::or(vec![self.lower_cond(a)?, self.lower_cond(b)?])),
            CExpr::And(a, b) => Ok(C::and(vec![self.lower_cond(a)?, self.lower_cond(b)?])),
            CExpr::Not(x) => Ok(C::not(self.lower_cond(x)?)),
            CExpr::Cmp(op, a, b) => {
                let (la, _) = self.lower_val(a)?;
                let (lb, _) = self.lower_val(b)?;
                Ok(match op {
                    CmpOp::Lt => C::lt(la, lb),
                    CmpOp::Le => C::le(la, lb),
                    CmpOp::Gt => C::lt(lb, la),
                    CmpOp::Ge => C::le(lb, la),
                    CmpOp::Eq => C::eq(la, lb),
                    CmpOp::Ne => C::not(C::eq(la, lb)),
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

fn parse_contract_expr(
    text: &str,
    params: &[ProphecyParam],
    ret: ProphecyReturn,
    is_requires: bool,
) -> Result<C, String> {
    let toks = tokenize_contract(text)?;
    if toks.is_empty() {
        return Err("empty contract clause".into());
    }
    let mut parser = ContractParser { toks, pos: 0 };
    let ast = parser.parse_implies()?;
    if parser.pos != parser.toks.len() {
        return Err(format!(
            "trailing unexpected tokens in contract `{text}` starting at {:?}",
            parser.toks[parser.pos]
        ));
    }
    let scope = ContractScope {
        params,
        ret,
        is_requires,
    };
    scope.lower_cond(&ast)
}

/// Extract raw `requires:` and `ensures:` clause strings from `#[doc = "..."]` attributes.
fn extract_doc_contract_clauses(attrs: &[Attribute]) -> (Vec<String>, Vec<String>) {
    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    enum Active {
        None,
        Req,
        Ens,
    }
    let mut active = Active::None;

    let starts_continuation = |s: &str| -> bool {
        s.starts_with("&&")
            || s.starts_with("||")
            || s.starts_with("=>")
            || s.starts_with("==>")
            || s.starts_with('+')
            || s.starts_with('-')
            || s.starts_with('*')
            || s.starts_with("==")
            || s.starts_with("!=")
            || s.starts_with('<')
            || s.starts_with('>')
            || s.starts_with('(')
            || s.starts_with(')')
    };
    let ends_open = |s: &str| -> bool {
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
    };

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
            if let Some(rest) = line.strip_prefix("requires:") {
                requires.push(rest.trim().to_string());
                active = Active::Req;
            } else if let Some(rest) = line.strip_prefix("ensures:") {
                ensures.push(rest.trim().to_string());
                active = Active::Ens;
            } else {
                match active {
                    Active::Req => {
                        if let Some(last) = requires.last_mut() {
                            if starts_continuation(line) || ends_open(last) {
                                last.push(' ');
                                last.push_str(line);
                            } else {
                                active = Active::None;
                            }
                        }
                    }
                    Active::Ens => {
                        if let Some(last) = ensures.last_mut() {
                            if starts_continuation(line) || ends_open(last) {
                                last.push(' ');
                                last.push_str(line);
                            } else {
                                active = Active::None;
                            }
                        }
                    }
                    Active::None => {}
                }
            }
        }
    }

    (requires, ensures)
}

/// Promote standalone `// requires: ...` and `// ensures: ...` lines (plus their immediate
/// continuation comment lines like `//   && ...`) to `/// ...` doc comments while preserving
/// exact line count so `syn 2` attaches them to the item.
fn promote_comment_contracts(source: &str) -> String {
    let mut out = String::with_capacity(source.len() + 64);
    let mut active = false;
    let starts_continuation = |s: &str| -> bool {
        s.starts_with("&&")
            || s.starts_with("||")
            || s.starts_with("=>")
            || s.starts_with("==>")
            || s.starts_with('+')
            || s.starts_with('-')
            || s.starts_with('*')
            || s.starts_with("==")
            || s.starts_with("!=")
            || s.starts_with('<')
            || s.starts_with('>')
            || s.starts_with('(')
            || s.starts_with(')')
    };
    for line in source.split_inclusive('\n') {
        let trimmed = line.trim_start();
        if trimmed.starts_with("//") && !trimmed.starts_with("///") && !trimmed.starts_with("//!") {
            let body = trimmed[2..].trim_start();
            if body.starts_with("requires:")
                || body.starts_with("ensures:")
                || (active && !body.is_empty() && starts_continuation(body))
            {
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

// =================================================================================================
// Source-Level Rust `&mut` Extractor (`syn 2`)
// =================================================================================================

#[derive(Clone, Debug)]
struct StructDef {
    name: String,
    fields: Vec<(String, ProphecyFieldKind)>,
    unsupported_reason: Option<String>,
}

fn is_interior_mutability_name(name: &str) -> bool {
    matches!(
        name,
        "Cell"
            | "RefCell"
            | "UnsafeCell"
            | "SyncUnsafeCell"
            | "Mutex"
            | "RwLock"
            | "OnceCell"
            | "OnceLock"
            | "LazyCell"
            | "LazyLock"
    ) || name.starts_with("Atomic")
}

fn check_type_for_forbidden(ty: &Type) -> Option<String> {
    match ty {
        Type::Ptr(_) => Some("raw pointer types (`*const`/`*mut`) are refused fail-closed".into()),
        Type::Reference(tr) => check_type_for_forbidden(&tr.elem),
        Type::Slice(ts) => check_type_for_forbidden(&ts.elem),
        Type::Array(ta) => check_type_for_forbidden(&ta.elem),
        Type::Tuple(tt) => tt.elems.iter().find_map(check_type_for_forbidden),
        Type::Paren(tp) => check_type_for_forbidden(&tp.elem),
        Type::Group(tg) => check_type_for_forbidden(&tg.elem),
        Type::Path(tp) => {
            for seg in &tp.path.segments {
                let ident = seg.ident.to_string();
                if is_interior_mutability_name(&ident) {
                    return Some(format!(
                        "interior mutability type `{ident}` violates pure `&mut` prophecy exclusivity (refused fail-closed)"
                    ));
                }
                if ident == "f32" || ident == "f64" {
                    return Some(format!(
                        "floating-point type `{ident}` is outside natural prophecy arithmetic (refused fail-closed)"
                    ));
                }
                if let PathArguments::AngleBracketed(ab) = &seg.arguments {
                    for arg in &ab.args {
                        if let syn::GenericArgument::Type(inner) = arg {
                            if let Some(reason) = check_type_for_forbidden(inner) {
                                return Some(reason);
                            }
                        }
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn parse_unsigned_int_type(ident: &str) -> Option<Option<u64>> {
    match ident {
        "u8" => Some(Some(u8::MAX as u64)),
        "u16" => Some(Some(u16::MAX as u64)),
        "u32" => Some(Some(u32::MAX as u64)),
        "u64" | "usize" => Some(None),
        _ => None,
    }
}

fn classify_field_type(ty: &Type) -> Result<ProphecyFieldKind, String> {
    if let Some(reason) = check_type_for_forbidden(ty) {
        return Err(reason);
    }
    match ty {
        Type::Path(tp) => {
            let seg = tp
                .path
                .segments
                .last()
                .ok_or_else(|| "empty type path".to_string())?;
            let ident = seg.ident.to_string();
            if ident == "bool" {
                return Ok(ProphecyFieldKind::Bool);
            }
            if let Some(ub) = parse_unsigned_int_type(&ident) {
                return Ok(ProphecyFieldKind::Nat { upper_bound: ub });
            }
            Err(format!(
                "unsupported struct field type `{ident}` in prophecy verifier"
            ))
        }
        _ => Err("unsupported non-scalar struct field type in prophecy verifier".into()),
    }
}

fn classify_param_type(
    ty: &Type,
    structs: &BTreeMap<String, StructDef>,
    self_struct: Option<&str>,
) -> Result<ProphecyParamKind, String> {
    if let Some(reason) = check_type_for_forbidden(ty) {
        return Err(reason);
    }
    match ty {
        Type::Path(tp) => {
            let seg = tp
                .path
                .segments
                .last()
                .ok_or_else(|| "empty parameter type path".to_string())?;
            let ident = seg.ident.to_string();
            if ident == "bool" {
                return Ok(ProphecyParamKind::Bool);
            }
            if let Some(ub) = parse_unsigned_int_type(&ident) {
                return Ok(ProphecyParamKind::Nat { upper_bound: ub });
            }
            Err(format!("unsupported parameter type `{ident}` (refused fail-closed)"))
        }
        Type::Reference(tr) => {
            let is_mut = tr.mutability.is_some();
            match tr.elem.as_ref() {
                Type::Path(tp) => {
                    let seg = tp
                        .path
                        .segments
                        .last()
                        .ok_or_else(|| "empty reference target type".to_string())?;
                    let mut ident = seg.ident.to_string();
                    if ident == "Self" {
                        if let Some(s) = self_struct {
                            ident = s.to_string();
                        }
                    }
                    if ident == "bool" {
                        return Ok(if is_mut {
                            ProphecyParamKind::MutBool
                        } else {
                            ProphecyParamKind::Bool
                        });
                    }
                    if let Some(ub) = parse_unsigned_int_type(&ident) {
                        return Ok(if is_mut {
                            ProphecyParamKind::MutNat { upper_bound: ub }
                        } else {
                            ProphecyParamKind::Nat { upper_bound: ub }
                        });
                    }
                    if let Some(sdef) = structs.get(&ident) {
                        if let Some(reason) = &sdef.unsupported_reason {
                            return Err(format!("struct `{ident}` refused: {reason}"));
                        }
                        return Ok(if is_mut {
                            ProphecyParamKind::MutStruct {
                                struct_name: sdef.name.clone(),
                                fields: sdef.fields.clone(),
                            }
                        } else {
                            ProphecyParamKind::RefStruct {
                                struct_name: sdef.name.clone(),
                                fields: sdef.fields.clone(),
                            }
                        });
                    }
                    Err(format!(
                        "unsupported referenced parameter type `{ident}` (refused fail-closed)"
                    ))
                }
                _ => Err("unsupported reference parameter type (refused fail-closed)".into()),
            }
        }
        _ => Err("unsupported parameter type (refused fail-closed)".into()),
    }
}

fn classify_return_type(ret: &ReturnType) -> Result<ProphecyReturn, String> {
    match ret {
        ReturnType::Default => Ok(ProphecyReturn::Unit),
        ReturnType::Type(_, ty) => {
            if let Some(reason) = check_type_for_forbidden(ty) {
                return Err(reason);
            }
            match ty.as_ref() {
                Type::Tuple(tt) if tt.elems.is_empty() => Ok(ProphecyReturn::Unit),
                Type::Path(tp) => {
                    let seg = tp
                        .path
                        .segments
                        .last()
                        .ok_or_else(|| "empty return type".to_string())?;
                    let ident = seg.ident.to_string();
                    if ident == "bool" {
                        return Ok(ProphecyReturn::Bool);
                    }
                    if parse_unsigned_int_type(&ident).is_some() {
                        return Ok(ProphecyReturn::Nat);
                    }
                    Err(format!(
                        "unsupported return type `{ident}` (refused fail-closed)"
                    ))
                }
                Type::Reference(tr) if tr.mutability.is_some() => match tr.elem.as_ref() {
                    Type::Path(tp) => {
                        let seg = tp
                            .path
                            .segments
                            .last()
                            .ok_or_else(|| "empty `&mut` return target".to_string())?;
                        let ident = seg.ident.to_string();
                        if ident == "bool" {
                            return Ok(ProphecyReturn::MutBool);
                        }
                        if parse_unsigned_int_type(&ident).is_some() {
                            return Ok(ProphecyReturn::MutNat);
                        }
                        Err(format!(
                            "unsupported `&mut` return type `&mut {ident}` (refused fail-closed)"
                        ))
                    }
                    _ => Err("unsupported `&mut` return target type (refused fail-closed)".into()),
                },
                _ => Err("unsupported return type (refused fail-closed)".into()),
            }
        }
    }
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

fn expr_path_segments(p: &ExprPath) -> Vec<String> {
    p.path
        .segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect()
}

fn pat_ident_and_mut(pat: &Pat) -> Result<(String, bool), String> {
    match pat {
        Pat::Ident(pi) => Ok((pi.ident.to_string(), pi.mutability.is_some())),
        Pat::Type(pt) => {
            if let Some(reason) = check_type_for_forbidden(&pt.ty) {
                return Err(reason);
            }
            pat_ident_and_mut(&pt.pat)
        }
        _ => Err("unsupported binding pattern in prophecy verifier".into()),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LocalKind {
    ValNat,
    ValBool,
    MutNat,
    MutBool,
    MutStruct,
    RefStruct,
}

struct BodyLowerer<'a> {
    fn_name: String,
    ret: ProphecyReturn,
    specs: &'a BTreeMap<String, ProphecyFnSpec>,
    /// Variable kinds currently in scope (`x` -> `LocalKind`, plus `s.field` -> `MutNat`/`MutBool`/`ValNat`/`ValBool`).
    locals: BTreeMap<String, LocalKind>,
    /// For `&mut Struct` or `&Struct` variables, their owning struct name (for method resolution).
    struct_types: BTreeMap<String, String>,
    tmp_counter: usize,
}

impl<'a> BodyLowerer<'a> {
    fn fresh_tmp(&mut self) -> String {
        self.tmp_counter += 1;
        format!("$tmp{}", self.tmp_counter)
    }

    fn resolve_callee(&self, raw_segments: &[String]) -> Option<String> {
        let joined = raw_segments.join("::");
        if self.specs.contains_key(&joined) {
            return Some(joined);
        }
        if let Some(last) = raw_segments.last() {
            if self.specs.contains_key(last) {
                return Some(last.clone());
            }
        }
        None
    }

    fn resolve_method_callee(&self, receiver: &Expr, method: &str) -> Option<(String, String)> {
        if let Expr::Path(p) = strip_parens(receiver) {
            let segs = expr_path_segments(p);
            if segs.len() == 1 {
                let var = &segs[0];
                if let Some(st_name) = self.struct_types.get(var) {
                    let qualified = format!("{st_name}::{method}");
                    if self.specs.contains_key(&qualified) {
                        return Some((var.clone(), qualified));
                    }
                }
            }
        }
        None
    }

    fn check_expr_forbidden(&self, expr: &Expr) -> Result<(), String> {
        match expr {
            Expr::Unsafe(_) => Err("`unsafe` blocks are refused fail-closed by the prophecy borrow verifier".into()),
            Expr::While(_) | Expr::ForLoop(_) | Expr::Loop(_) => {
                Err("loops without explicit loop invariants are refused fail-closed".into())
            }
            Expr::Closure(_) => Err("closures are refused fail-closed".into()),
            Expr::Async(_) | Expr::Await(_) => Err("async/await is refused fail-closed".into()),
            Expr::Try(_) => Err("`?` error propagation is refused fail-closed".into()),
            Expr::Lit(ExprLit { lit: Lit::Float(_), .. }) => {
                Err("floating-point literals are refused fail-closed".into())
            }
            Expr::Cast(ExprCast { ty, .. }) => {
                if let Some(reason) = check_type_for_forbidden(ty) {
                    return Err(reason);
                }
                Ok(())
            }
            Expr::Path(p) => {
                for seg in &p.path.segments {
                    let id = seg.ident.to_string();
                    if is_interior_mutability_name(&id) {
                        return Err(format!(
                            "interior mutability `{id}` is refused fail-closed by the prophecy borrow verifier"
                        ));
                    }
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn is_mut_expr(&self, expr: &Expr) -> bool {
        match strip_parens(expr) {
            Expr::Reference(ExprReference {
                mutability: Some(_),
                ..
            }) => true,
            Expr::Path(p) => {
                let segs = expr_path_segments(p);
                segs.len() == 1
                    && matches!(
                        self.locals.get(&segs[0]),
                        Some(LocalKind::MutNat | LocalKind::MutBool)
                    )
            }
            Expr::Call(ExprCall { func, .. }) => {
                if let Expr::Path(p) = strip_parens(func) {
                    let segs = expr_path_segments(p);
                    if let Some(name) = self.resolve_callee(&segs) {
                        return self.specs[&name].ret.is_mut();
                    }
                }
                false
            }
            Expr::MethodCall(mc) => {
                let mname = mc.method.to_string();
                if let Some((_, qual)) = self.resolve_method_callee(&mc.receiver, &mname) {
                    return self.specs[&qual].ret.is_mut();
                }
                false
            }
            Expr::If(eif) => {
                eif.then_branch
                    .stmts
                    .last()
                    .is_some_and(|s| matches!(s, Stmt::Expr(e, None) if self.is_mut_expr(e)))
            }
            _ => false,
        }
    }

    fn is_bool_expr(&self, expr: &Expr) -> bool {
        match strip_parens(expr) {
            Expr::Lit(ExprLit { lit: Lit::Bool(_), .. }) => true,
            Expr::Unary(ExprUnary { op: UnOp::Not(_), .. }) => true,
            Expr::Unary(ExprUnary {
                op: UnOp::Deref(_),
                expr: inner,
                ..
            }) => match strip_parens(inner) {
                Expr::Path(p) => {
                    let segs = expr_path_segments(p);
                    segs.len() == 1 && matches!(self.locals.get(&segs[0]), Some(LocalKind::MutBool))
                }
                _ => false,
            },
            Expr::Binary(ExprBinary { op, .. }) => matches!(
                op,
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
                let segs = expr_path_segments(p);
                segs.len() == 1 && matches!(self.locals.get(&segs[0]), Some(LocalKind::ValBool))
            }
            Expr::Field(ef) => self
                .field_path(ef)
                .is_some_and(|fp| matches!(self.locals.get(&fp), Some(LocalKind::ValBool | LocalKind::MutBool))),
            Expr::Call(ExprCall { func, .. }) => {
                if let Expr::Path(p) = strip_parens(func) {
                    let segs = expr_path_segments(p);
                    if let Some(name) = self.resolve_callee(&segs) {
                        return self.specs[&name].ret == ProphecyReturn::Bool;
                    }
                }
                false
            }
            _ => false,
        }
    }

    fn field_path(&self, ef: &ExprField) -> Option<String> {
        let Member::Named(field_ident) = &ef.member else {
            return None;
        };
        let base_expr = match strip_parens(&ef.base) {
            Expr::Unary(ExprUnary {
                op: UnOp::Deref(_),
                expr: inner,
                ..
            }) => strip_parens(inner),
            other => other,
        };
        if let Expr::Path(p) = base_expr {
            let segs = expr_path_segments(p);
            if segs.len() == 1 {
                return Some(format!("{}.{}", segs[0], field_ident));
            }
        }
        None
    }

    /// Lower an expression producing a `&mut` borrow into `(borrow_name, is_temporary)`.
    fn lower_mut_place(
        &mut self,
        expr: &Expr,
        out: &mut Vec<ProphecyStmt>,
    ) -> Result<(String, bool), String> {
        self.check_expr_forbidden(expr)?;
        match strip_parens(expr) {
            Expr::Path(p) => {
                let segs = expr_path_segments(p);
                if segs.len() != 1 {
                    return Err(format!("unsupported borrow path `{}`", segs.join("::")));
                }
                let name = segs[0].clone();
                if matches!(
                    self.locals.get(&name),
                    Some(LocalKind::MutNat | LocalKind::MutBool | LocalKind::MutStruct)
                ) {
                    Ok((name, false))
                } else {
                    Err(format!("`{name}` is not a mutable borrow"))
                }
            }
            Expr::Field(ef) => {
                let fp = self
                    .field_path(ef)
                    .ok_or_else(|| "unsupported field borrow expression".to_string())?;
                if matches!(
                    self.locals.get(&fp),
                    Some(LocalKind::MutNat | LocalKind::MutBool)
                ) {
                    Ok((fp, false))
                } else {
                    Err(format!("field `{fp}` is not mutably borrowed"))
                }
            }
            Expr::Reference(ExprReference {
                mutability: Some(_),
                expr: inner,
                ..
            }) => match strip_parens(inner) {
                Expr::Unary(ExprUnary {
                    op: UnOp::Deref(_),
                    expr: deref_inner,
                    ..
                }) => self.lower_mut_place(deref_inner, out),
                other => self.lower_mut_place(other, out),
            },
            Expr::Call(call) => {
                let tmp = self.fresh_tmp();
                let is_bool = self.lower_call_mut(call, &tmp, out)?;
                self.locals.insert(
                    tmp.clone(),
                    if is_bool {
                        LocalKind::MutBool
                    } else {
                        LocalKind::MutNat
                    },
                );
                Ok((tmp, true))
            }
            Expr::MethodCall(mc) => {
                let tmp = self.fresh_tmp();
                let is_bool = self.lower_method_call_mut(mc, &tmp, out)?;
                self.locals.insert(
                    tmp.clone(),
                    if is_bool {
                        LocalKind::MutBool
                    } else {
                        LocalKind::MutNat
                    },
                );
                Ok((tmp, true))
            }
            Expr::If(eif) => {
                let tmp = self.fresh_tmp();
                let is_bool = self.lower_if_mut(eif, &tmp, out)?;
                self.locals.insert(
                    tmp.clone(),
                    if is_bool {
                        LocalKind::MutBool
                    } else {
                        LocalKind::MutNat
                    },
                );
                Ok((tmp, true))
            }
            _ => Err("unsupported mutable borrow expression (refused fail-closed)".into()),
        }
    }

    fn lower_call_args(
        &mut self,
        callee_name: &str,
        raw_args: &[&Expr],
        out: &mut Vec<ProphecyStmt>,
    ) -> Result<Vec<ProphecyCallArg>, String> {
        let spec = self.specs.get(callee_name).ok_or_else(|| {
            format!("call to unknown function `{callee_name}` (refused fail-closed)")
        })?;
        if raw_args.len() != spec.params.len() {
            return Err(format!(
                "call to `{callee_name}` expected {} argument(s), got {}",
                spec.params.len(),
                raw_args.len()
            ));
        }
        let mut lowered = Vec::with_capacity(raw_args.len());
        for (param, arg_expr) in spec.params.iter().zip(raw_args.iter()) {
            match &param.kind {
                ProphecyParamKind::Nat { .. } => {
                    let v = self.lower_val_expr(arg_expr, out)?;
                    lowered.push(ProphecyCallArg::Val(v));
                }
                ProphecyParamKind::Bool => {
                    let b = self.lower_bool_expr(arg_expr, out)?;
                    lowered.push(ProphecyCallArg::Bool(b));
                }
                ProphecyParamKind::MutNat { .. }
                | ProphecyParamKind::MutBool
                | ProphecyParamKind::MutStruct { .. } => {
                    let (target, _) = self.lower_mut_place(arg_expr, out)?;
                    lowered.push(ProphecyCallArg::MutBorrow(target));
                }
                ProphecyParamKind::RefStruct { .. } => {
                    let inner = match strip_parens(arg_expr) {
                        Expr::Reference(tr) => strip_parens(&tr.expr),
                        other => other,
                    };
                    if let Expr::Path(p) = inner {
                        let segs = expr_path_segments(p);
                        if segs.len() == 1 {
                            lowered.push(ProphecyCallArg::RefStruct(segs[0].clone()));
                            continue;
                        }
                    }
                    return Err(format!(
                        "unsupported `&Struct` argument to `{callee_name}`"
                    ));
                }
            }
        }
        Ok(lowered)
    }

    fn lower_call_mut(
        &mut self,
        call: &ExprCall,
        dest: &str,
        out: &mut Vec<ProphecyStmt>,
    ) -> Result<bool, String> {
        let Expr::Path(p) = strip_parens(&call.func) else {
            return Err("indirect function calls are refused fail-closed".into());
        };
        let segs = expr_path_segments(p);
        let callee = self.resolve_callee(&segs).ok_or_else(|| {
            format!(
                "call to unknown function `{}` (refused fail-closed)",
                segs.join("::")
            )
        })?;
        let ret = self.specs[&callee].ret;
        if !ret.is_mut() {
            return Err(format!(
                "function `{callee}` does not return `&mut`"
            ));
        }
        let raw_args: Vec<&Expr> = call.args.iter().collect();
        let args = self.lower_call_args(&callee, &raw_args, out)?;
        out.push(ProphecyStmt::CallMut {
            callee,
            args,
            dest: dest.to_string(),
        });
        Ok(ret == ProphecyReturn::MutBool)
    }

    fn lower_method_call_mut(
        &mut self,
        mc: &ExprMethodCall,
        dest: &str,
        out: &mut Vec<ProphecyStmt>,
    ) -> Result<bool, String> {
        let method = mc.method.to_string();
        let (_, callee) = self
            .resolve_method_callee(&mc.receiver, &method)
            .ok_or_else(|| format!("unknown method call `.{method}(...)` (refused fail-closed)"))?;
        let ret = self.specs[&callee].ret;
        if !ret.is_mut() {
            return Err(format!("method `{callee}` does not return `&mut`"));
        }
        let mut raw_args: Vec<&Expr> = vec![&mc.receiver];
        raw_args.extend(mc.args.iter());
        let args = self.lower_call_args(&callee, &raw_args, out)?;
        out.push(ProphecyStmt::CallMut {
            callee,
            args,
            dest: dest.to_string(),
        });
        Ok(ret == ProphecyReturn::MutBool)
    }

    fn lower_if_mut(
        &mut self,
        eif: &ExprIf,
        dest: &str,
        out: &mut Vec<ProphecyStmt>,
    ) -> Result<bool, String> {
        let cond = self.lower_bool_expr(&eif.cond, out)?;
        let Some((_, else_expr)) = &eif.else_branch else {
            return Err("`if` returning `&mut` must have an `else` branch".into());
        };
        let mut then_body = Vec::new();
        let mut else_body = Vec::new();
        let then_bool = self.lower_block_assign_mut(&eif.then_branch, dest, &mut then_body)?;
        let else_bool = match strip_parens(else_expr) {
            Expr::Block(eb) => self.lower_block_assign_mut(&eb.block, dest, &mut else_body)?,
            Expr::If(nested) => self.lower_if_mut(nested, dest, &mut else_body)?,
            _ => return Err("unsupported `else` branch in `&mut`-producing `if`".into()),
        };
        if then_bool != else_bool {
            return Err("mismatched `&mut` types between `if` branches".into());
        }
        out.push(ProphecyStmt::If {
            cond,
            then_body,
            else_body,
        });
        Ok(then_bool)
    }

    fn lower_block_assign_mut(
        &mut self,
        block: &Block,
        dest: &str,
        out: &mut Vec<ProphecyStmt>,
    ) -> Result<bool, String> {
        let saved = self.locals.clone();
        let Some((last, prefix)) = block.stmts.split_last() else {
            return Err("empty block where `&mut` borrow was expected".into());
        };
        for s in prefix {
            self.lower_stmt(s, out)?;
        }
        let is_bool = match last {
            Stmt::Expr(e, None) => {
                let (target, _is_tmp) = self.lower_mut_place(e, out)?;
                let b = matches!(self.locals.get(&target), Some(LocalKind::MutBool));
                out.push(ProphecyStmt::Reborrow {
                    name: dest.to_string(),
                    target,
                });
                b
            }
            _ => {
                self.locals = saved;
                return Err("block must end with a `&mut` expression".into());
            }
        };
        self.locals = saved;
        Ok(is_bool)
    }

    fn lower_val_expr(
        &mut self,
        expr: &Expr,
        out: &mut Vec<ProphecyStmt>,
    ) -> Result<ProphecyValExpr, String> {
        self.check_expr_forbidden(expr)?;
        match strip_parens(expr) {
            Expr::Lit(ExprLit {
                lit: Lit::Int(li), ..
            }) => {
                if !li.suffix().is_empty() && parse_unsigned_int_type(li.suffix()).is_none() {
                    return Err(format!(
                        "unsupported integer literal suffix `{}` (refused fail-closed)",
                        li.suffix()
                    ));
                }
                let v = li
                    .base10_parse::<u64>()
                    .map_err(|e| format!("invalid integer literal: {e}"))?;
                Ok(ProphecyValExpr::Const(v))
            }
            Expr::Path(p) => {
                let segs = expr_path_segments(p);
                if segs.len() != 1 {
                    return Err(format!(
                        "unsupported path expression `{}` (refused fail-closed)",
                        segs.join("::")
                    ));
                }
                let name = &segs[0];
                match self.locals.get(name) {
                    Some(LocalKind::ValNat) => Ok(ProphecyValExpr::Var(name.clone())),
                    Some(LocalKind::MutNat) => Ok(ProphecyValExpr::Deref(name.clone())),
                    _ => Err(format!("unknown or non-natural variable `{name}`")),
                }
            }
            Expr::Unary(ExprUnary {
                op: UnOp::Deref(_),
                expr: inner,
                ..
            }) => {
                // Support reading `*r` or `*helper(...)` (or immutable `&u64` param `*x`).
                if let Expr::Path(p) = strip_parens(inner) {
                    let segs = expr_path_segments(p);
                    if segs.len() == 1 && matches!(self.locals.get(&segs[0]), Some(LocalKind::ValNat))
                    {
                        return Ok(ProphecyValExpr::Var(segs[0].clone()));
                    }
                }
                let (target, is_tmp) = self.lower_mut_place(inner, out)?;
                if is_tmp {
                    let vtmp = self.fresh_tmp();
                    out.push(ProphecyStmt::LetVal {
                        name: vtmp.clone(),
                        value: ProphecyValExpr::Deref(target.clone()),
                        mutable: false,
                    });
                    out.push(ProphecyStmt::Expire(target));
                    self.locals.insert(vtmp.clone(), LocalKind::ValNat);
                    Ok(ProphecyValExpr::Var(vtmp))
                } else {
                    Ok(ProphecyValExpr::Deref(target))
                }
            }
            Expr::Field(ef) => {
                let fp = self
                    .field_path(ef)
                    .ok_or_else(|| "unsupported field access expression".to_string())?;
                match self.locals.get(&fp) {
                    Some(LocalKind::MutNat) => Ok(ProphecyValExpr::Deref(fp)),
                    Some(LocalKind::ValNat) => Ok(ProphecyValExpr::Var(fp)),
                    _ => Err(format!("unknown natural struct field `{fp}`")),
                }
            }
            Expr::Binary(b) => {
                let l = self.lower_val_expr(&b.left, out)?;
                let r = self.lower_val_expr(&b.right, out)?;
                match b.op {
                    BinOp::Add(_) => Ok(ProphecyValExpr::add(l, r)),
                    BinOp::Sub(_) => Ok(ProphecyValExpr::sub(l, r)),
                    BinOp::Mul(_) => Ok(ProphecyValExpr::mul(l, r)),
                    _ => Err("unsupported arithmetic binary operator (refused fail-closed)".into()),
                }
            }
            Expr::MethodCall(mc) => {
                let method = mc.method.to_string();
                match method.as_str() {
                    "min" if mc.args.len() == 1 => {
                        let a = self.lower_val_expr(&mc.receiver, out)?;
                        let b = self.lower_val_expr(&mc.args[0], out)?;
                        Ok(ProphecyValExpr::min(a, b))
                    }
                    "max" if mc.args.len() == 1 => {
                        let a = self.lower_val_expr(&mc.receiver, out)?;
                        let b = self.lower_val_expr(&mc.args[0], out)?;
                        Ok(ProphecyValExpr::max(a, b))
                    }
                    "saturating_sub" if mc.args.len() == 1 => {
                        let a = self.lower_val_expr(&mc.receiver, out)?;
                        let b = self.lower_val_expr(&mc.args[0], out)?;
                        Ok(ProphecyValExpr::saturating_sub(a, b))
                    }
                    _ => {
                        let (_, callee) = self
                            .resolve_method_callee(&mc.receiver, &method)
                            .ok_or_else(|| {
                                format!("unsupported method call `.{method}(...)` (refused fail-closed)")
                            })?;
                        if self.specs[&callee].ret != ProphecyReturn::Nat {
                            return Err(format!("method `{callee}` does not return a natural value"));
                        }
                        let mut raw_args: Vec<&Expr> = vec![&mc.receiver];
                        raw_args.extend(mc.args.iter());
                        let args = self.lower_call_args(&callee, &raw_args, out)?;
                        let tmp = self.fresh_tmp();
                        out.push(ProphecyStmt::Call {
                            callee,
                            args,
                            dest: Some(tmp.clone()),
                            dest_is_bool: false,
                            dest_mutable: false,
                        });
                        self.locals.insert(tmp.clone(), LocalKind::ValNat);
                        Ok(ProphecyValExpr::Var(tmp))
                    }
                }
            }
            Expr::Call(call) => {
                let Expr::Path(p) = strip_parens(&call.func) else {
                    return Err("indirect calls are refused fail-closed".into());
                };
                let segs = expr_path_segments(p);
                let last = segs.last().map(|s| s.as_str()).unwrap_or("");
                if (last == "min" || last == "max")
                    && call.args.len() == 2
                    && self.resolve_callee(&segs).is_none()
                {
                    let a = self.lower_val_expr(&call.args[0], out)?;
                    let b = self.lower_val_expr(&call.args[1], out)?;
                    return Ok(if last == "min" {
                        ProphecyValExpr::min(a, b)
                    } else {
                        ProphecyValExpr::max(a, b)
                    });
                }
                let callee = self.resolve_callee(&segs).ok_or_else(|| {
                    format!(
                        "call to unknown function `{}` (refused fail-closed)",
                        segs.join("::")
                    )
                })?;
                if self.specs[&callee].ret != ProphecyReturn::Nat {
                    return Err(format!(
                        "function `{callee}` does not return a natural value"
                    ));
                }
                let raw_args: Vec<&Expr> = call.args.iter().collect();
                let args = self.lower_call_args(&callee, &raw_args, out)?;
                let tmp = self.fresh_tmp();
                out.push(ProphecyStmt::Call {
                    callee,
                    args,
                    dest: Some(tmp.clone()),
                    dest_is_bool: false,
                    dest_mutable: false,
                });
                self.locals.insert(tmp.clone(), LocalKind::ValNat);
                Ok(ProphecyValExpr::Var(tmp))
            }
            Expr::If(eif) => {
                let cond = self.lower_bool_expr(&eif.cond, out)?;
                let Some((_, else_expr)) = &eif.else_branch else {
                    return Err("value `if` expression requires an `else` branch".into());
                };
                let te = match eif.then_branch.stmts.as_slice() {
                    [Stmt::Expr(e, None)] => self.lower_val_expr(e, out)?,
                    _ => return Err("complex statements inside value `if` expression: lift to statement-level `if`".into()),
                };
                let ee = match strip_parens(else_expr) {
                    Expr::Block(eb) => match eb.block.stmts.as_slice() {
                        [Stmt::Expr(e, None)] => self.lower_val_expr(e, out)?,
                        _ => return Err("complex statements inside value `else` expression".into()),
                    },
                    Expr::If(_) => self.lower_val_expr(else_expr, out)?,
                    _ => return Err("unsupported `else` in value `if`".into()),
                };
                Ok(ProphecyValExpr::Ite {
                    cond: Box::new(cond),
                    then_expr: Box::new(te),
                    else_expr: Box::new(ee),
                })
            }
            Expr::Cast(c) => {
                if let Type::Path(tp) = c.ty.as_ref() {
                    if let Some(seg) = tp.path.segments.last() {
                        if parse_unsigned_int_type(&seg.ident.to_string()).is_some() {
                            return self.lower_val_expr(&c.expr, out);
                        }
                    }
                }
                Err("unsupported cast expression (refused fail-closed)".into())
            }
            _ => Err("unsupported natural expression (refused fail-closed)".into()),
        }
    }

    fn lower_bool_expr(
        &mut self,
        expr: &Expr,
        out: &mut Vec<ProphecyStmt>,
    ) -> Result<ProphecyBoolExpr, String> {
        self.check_expr_forbidden(expr)?;
        match strip_parens(expr) {
            Expr::Lit(ExprLit {
                lit: Lit::Bool(lb), ..
            }) => Ok(ProphecyBoolExpr::Const(lb.value)),
            Expr::Path(p) => {
                let segs = expr_path_segments(p);
                if segs.len() != 1 {
                    return Err(format!("unsupported boolean path `{}`", segs.join("::")));
                }
                let name = &segs[0];
                match self.locals.get(name) {
                    Some(LocalKind::ValBool) => Ok(ProphecyBoolExpr::Var(name.clone())),
                    Some(LocalKind::MutBool) => Ok(ProphecyBoolExpr::Deref(name.clone())),
                    _ => Err(format!("unknown boolean variable `{name}`")),
                }
            }
            Expr::Unary(ExprUnary {
                op: UnOp::Not(_),
                expr: inner,
                ..
            }) => Ok(ProphecyBoolExpr::Not(Box::new(
                self.lower_bool_expr(inner, out)?,
            ))),
            Expr::Unary(ExprUnary {
                op: UnOp::Deref(_),
                expr: inner,
                ..
            }) => {
                if let Expr::Path(p) = strip_parens(inner) {
                    let segs = expr_path_segments(p);
                    if segs.len() == 1
                        && matches!(self.locals.get(&segs[0]), Some(LocalKind::ValBool))
                    {
                        return Ok(ProphecyBoolExpr::Var(segs[0].clone()));
                    }
                }
                let (target, is_tmp) = self.lower_mut_place(inner, out)?;
                if is_tmp {
                    let btmp = self.fresh_tmp();
                    out.push(ProphecyStmt::LetBool {
                        name: btmp.clone(),
                        value: ProphecyBoolExpr::Deref(target.clone()),
                        mutable: false,
                    });
                    out.push(ProphecyStmt::Expire(target));
                    self.locals.insert(btmp.clone(), LocalKind::ValBool);
                    Ok(ProphecyBoolExpr::Var(btmp))
                } else {
                    Ok(ProphecyBoolExpr::Deref(target))
                }
            }
            Expr::Field(ef) => {
                let fp = self
                    .field_path(ef)
                    .ok_or_else(|| "unsupported boolean field expression".to_string())?;
                match self.locals.get(&fp) {
                    Some(LocalKind::MutBool) => Ok(ProphecyBoolExpr::Deref(fp)),
                    Some(LocalKind::ValBool) => Ok(ProphecyBoolExpr::Var(fp)),
                    _ => Err(format!("unknown boolean struct field `{fp}`")),
                }
            }
            Expr::Binary(b) => match b.op {
                BinOp::And(_) => Ok(ProphecyBoolExpr::And(
                    Box::new(self.lower_bool_expr(&b.left, out)?),
                    Box::new(self.lower_bool_expr(&b.right, out)?),
                )),
                BinOp::Or(_) => Ok(ProphecyBoolExpr::Or(
                    Box::new(self.lower_bool_expr(&b.left, out)?),
                    Box::new(self.lower_bool_expr(&b.right, out)?),
                )),
                BinOp::Eq(_) if self.is_bool_expr(&b.left) || self.is_bool_expr(&b.right) => {
                    Ok(ProphecyBoolExpr::BoolEq(
                        Box::new(self.lower_bool_expr(&b.left, out)?),
                        Box::new(self.lower_bool_expr(&b.right, out)?),
                    ))
                }
                BinOp::Ne(_) if self.is_bool_expr(&b.left) || self.is_bool_expr(&b.right) => {
                    Ok(ProphecyBoolExpr::Not(Box::new(ProphecyBoolExpr::BoolEq(
                        Box::new(self.lower_bool_expr(&b.left, out)?),
                        Box::new(self.lower_bool_expr(&b.right, out)?),
                    ))))
                }
                BinOp::Lt(_)
                | BinOp::Le(_)
                | BinOp::Gt(_)
                | BinOp::Ge(_)
                | BinOp::Eq(_)
                | BinOp::Ne(_) => {
                    let l = self.lower_val_expr(&b.left, out)?;
                    let r = self.lower_val_expr(&b.right, out)?;
                    Ok(match b.op {
                        BinOp::Lt(_) => ProphecyBoolExpr::lt(l, r),
                        BinOp::Le(_) => ProphecyBoolExpr::le(l, r),
                        BinOp::Gt(_) => ProphecyBoolExpr::gt(l, r),
                        BinOp::Ge(_) => ProphecyBoolExpr::ge(l, r),
                        BinOp::Eq(_) => ProphecyBoolExpr::eq(l, r),
                        BinOp::Ne(_) => ProphecyBoolExpr::Ne(Box::new(l), Box::new(r)),
                        _ => unreachable!(),
                    })
                }
                _ => Err("unsupported boolean binary operator (refused fail-closed)".into()),
            },
            Expr::Call(call) => {
                let Expr::Path(p) = strip_parens(&call.func) else {
                    return Err("indirect calls are refused fail-closed".into());
                };
                let segs = expr_path_segments(p);
                let callee = self.resolve_callee(&segs).ok_or_else(|| {
                    format!(
                        "call to unknown function `{}` (refused fail-closed)",
                        segs.join("::")
                    )
                })?;
                if self.specs[&callee].ret != ProphecyReturn::Bool {
                    return Err(format!("function `{callee}` does not return `bool`"));
                }
                let raw_args: Vec<&Expr> = call.args.iter().collect();
                let args = self.lower_call_args(&callee, &raw_args, out)?;
                let tmp = self.fresh_tmp();
                out.push(ProphecyStmt::Call {
                    callee,
                    args,
                    dest: Some(tmp.clone()),
                    dest_is_bool: true,
                    dest_mutable: false,
                });
                self.locals.insert(tmp.clone(), LocalKind::ValBool);
                Ok(ProphecyBoolExpr::Var(tmp))
            }
            _ => Err("unsupported boolean expression (refused fail-closed)".into()),
        }
    }

    fn lower_block(
        &mut self,
        block: &Block,
        is_tail_return: bool,
        out: &mut Vec<ProphecyStmt>,
    ) -> Result<(), String> {
        let saved_locals = self.locals.clone();
        let len = block.stmts.len();
        for (i, stmt) in block.stmts.iter().enumerate() {
            let is_last = i + 1 == len;
            if is_last && is_tail_return {
                match stmt {
                    Stmt::Expr(expr, None) => {
                        self.lower_return_expr(Some(expr), out)?;
                    }
                    other => {
                        self.lower_stmt(other, out)?;
                    }
                }
            } else {
                self.lower_stmt(stmt, out)?;
            }
        }
        self.locals = saved_locals;
        Ok(())
    }

    fn lower_return_expr(
        &mut self,
        expr: Option<&Expr>,
        out: &mut Vec<ProphecyStmt>,
    ) -> Result<(), String> {
        match (self.ret, expr) {
            (ProphecyReturn::Unit, None) => {
                out.push(ProphecyStmt::ReturnUnit);
                Ok(())
            }
            (ProphecyReturn::Unit, Some(e)) => {
                self.lower_expr_stmt(e, out)?;
                out.push(ProphecyStmt::ReturnUnit);
                Ok(())
            }
            (ProphecyReturn::Nat, Some(e)) => {
                if let Expr::If(eif) = strip_parens(e) {
                    return self.lower_if_returning(eif, out);
                }
                let v = self.lower_val_expr(e, out)?;
                out.push(ProphecyStmt::ReturnVal(v));
                Ok(())
            }
            (ProphecyReturn::Bool, Some(e)) => {
                if let Expr::If(eif) = strip_parens(e) {
                    return self.lower_if_returning(eif, out);
                }
                let b = self.lower_bool_expr(e, out)?;
                out.push(ProphecyStmt::ReturnBool(b));
                Ok(())
            }
            (ProphecyReturn::MutNat | ProphecyReturn::MutBool, Some(e)) => {
                if let Expr::If(eif) = strip_parens(e) {
                    return self.lower_if_returning(eif, out);
                }
                let (target, _) = self.lower_mut_place(e, out)?;
                out.push(ProphecyStmt::ReturnMut(target));
                Ok(())
            }
            (_, None) => Err(format!(
                "missing return value in function `{}`",
                self.fn_name
            )),
        }
    }

    fn lower_if_returning(
        &mut self,
        eif: &ExprIf,
        out: &mut Vec<ProphecyStmt>,
    ) -> Result<(), String> {
        let cond = self.lower_bool_expr(&eif.cond, out)?;
        let mut then_body = Vec::new();
        self.lower_block(&eif.then_branch, true, &mut then_body)?;
        let mut else_body = Vec::new();
        match &eif.else_branch {
            Some((_, else_expr)) => match strip_parens(else_expr) {
                Expr::Block(eb) => self.lower_block(&eb.block, true, &mut else_body)?,
                Expr::If(nested) => self.lower_if_returning(nested, &mut else_body)?,
                other => self.lower_return_expr(Some(other), &mut else_body)?,
            },
            None => {
                return Err("returning `if` expression requires an `else` branch".into());
            }
        }
        out.push(ProphecyStmt::If {
            cond,
            then_body,
            else_body,
        });
        Ok(())
    }

    fn lower_stmt(&mut self, stmt: &Stmt, out: &mut Vec<ProphecyStmt>) -> Result<(), String> {
        match stmt {
            Stmt::Local(local) => {
                let (name, is_mut) = pat_ident_and_mut(&local.pat)?;
                let Some(init) = &local.init else {
                    return Err(format!("uninitialized local `{name}` is unsupported"));
                };
                if init.diverge.is_some() {
                    return Err("`let ... else` is unsupported in prophecy verifier".into());
                }
                let rhs = strip_parens(&init.expr);
                self.check_expr_forbidden(rhs)?;
                if self.is_mut_expr(rhs) {
                    match rhs {
                        Expr::Call(call) => {
                            let is_bool = self.lower_call_mut(call, &name, out)?;
                            self.locals.insert(
                                name,
                                if is_bool {
                                    LocalKind::MutBool
                                } else {
                                    LocalKind::MutNat
                                },
                            );
                        }
                        Expr::MethodCall(mc) => {
                            let is_bool = self.lower_method_call_mut(mc, &name, out)?;
                            self.locals.insert(
                                name,
                                if is_bool {
                                    LocalKind::MutBool
                                } else {
                                    LocalKind::MutNat
                                },
                            );
                        }
                        Expr::If(eif) => {
                            let is_bool = self.lower_if_mut(eif, &name, out)?;
                            self.locals.insert(
                                name,
                                if is_bool {
                                    LocalKind::MutBool
                                } else {
                                    LocalKind::MutNat
                                },
                            );
                        }
                        _ => {
                            let (target, _) = self.lower_mut_place(rhs, out)?;
                            let kind = self
                                .locals
                                .get(&target)
                                .copied()
                                .unwrap_or(LocalKind::MutNat);
                            out.push(ProphecyStmt::Reborrow {
                                name: name.clone(),
                                target,
                            });
                            self.locals.insert(name, kind);
                        }
                    }
                } else if self.is_bool_expr(rhs) {
                    let b = self.lower_bool_expr(rhs, out)?;
                    out.push(ProphecyStmt::LetBool {
                        name: name.clone(),
                        value: b,
                        mutable: is_mut,
                    });
                    self.locals.insert(
                        name,
                        if is_mut {
                            LocalKind::MutBool
                        } else {
                            LocalKind::ValBool
                        },
                    );
                } else {
                    let v = self.lower_val_expr(rhs, out)?;
                    out.push(ProphecyStmt::LetVal {
                        name: name.clone(),
                        value: v,
                        mutable: is_mut,
                    });
                    self.locals.insert(
                        name,
                        if is_mut {
                            LocalKind::MutNat
                        } else {
                            LocalKind::ValNat
                        },
                    );
                }
                Ok(())
            }
            Stmt::Expr(expr, _) => self.lower_expr_stmt(expr, out),
            Stmt::Macro(sm) => self.lower_macro(&sm.mac, out),
            Stmt::Item(_) => Err("nested items inside functions are refused fail-closed".into()),
        }
    }

    fn lower_macro(&mut self, mac: &syn::Macro, out: &mut Vec<ProphecyStmt>) -> Result<(), String> {
        let name = mac
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        match name.as_str() {
            "assert" => {
                let expr: Expr = syn::parse2(mac.tokens.clone())
                    .map_err(|e| format!("failed to parse `assert!(...)`: {e}"))?;
                let cond = self.lower_bool_expr(&expr, out)?;
                out.push(ProphecyStmt::Assert(cond));
                Ok(())
            }
            "assert_eq" | "assert_ne" => {
                let parser = syn::punctuated::Punctuated::<Expr, syn::Token![,]>::parse_terminated;
                let args = syn::parse::Parser::parse2(parser, mac.tokens.clone())
                    .map_err(|e| format!("failed to parse `{name}!(...)`: {e}"))?;
                if args.len() < 2 {
                    return Err(format!("`{name}!` expects at least 2 arguments"));
                }
                let lhs = self.lower_val_expr(&args[0], out)?;
                let rhs = self.lower_val_expr(&args[1], out)?;
                let cond = if name == "assert_eq" {
                    ProphecyBoolExpr::eq(lhs, rhs)
                } else {
                    ProphecyBoolExpr::Ne(Box::new(lhs), Box::new(rhs))
                };
                out.push(ProphecyStmt::Assert(cond));
                Ok(())
            }
            other => Err(format!(
                "unsupported macro `{other}!` inside verified function (refused fail-closed)"
            )),
        }
    }

    fn lower_assign_target(
        &mut self,
        lhs: &Expr,
        out: &mut Vec<ProphecyStmt>,
    ) -> Result<(String, bool, bool), String> {
        // Returns (target_name, is_borrow_write, is_temp_borrow)
        match strip_parens(lhs) {
            Expr::Unary(ExprUnary {
                op: UnOp::Deref(_),
                expr: inner,
                ..
            }) => {
                let (target, is_tmp) = self.lower_mut_place(inner, out)?;
                Ok((target, true, is_tmp))
            }
            Expr::Field(ef) => {
                let fp = self
                    .field_path(ef)
                    .ok_or_else(|| "unsupported field assignment target".to_string())?;
                if matches!(
                    self.locals.get(&fp),
                    Some(LocalKind::MutNat | LocalKind::MutBool)
                ) {
                    Ok((fp, true, false))
                } else {
                    Err(format!("cannot assign to non-mutable field `{fp}`"))
                }
            }
            Expr::Path(p) => {
                let segs = expr_path_segments(p);
                if segs.len() == 1 {
                    let name = segs[0].clone();
                    match self.locals.get(&name) {
                        Some(LocalKind::MutNat | LocalKind::MutBool) => Ok((name, false, false)),
                        _ => Err(format!("cannot assign to immutable variable `{name}`")),
                    }
                } else {
                    Err("unsupported assignment path".into())
                }
            }
            _ => Err("unsupported assignment left-hand side (refused fail-closed)".into()),
        }
    }

    fn lower_expr_stmt(&mut self, expr: &Expr, out: &mut Vec<ProphecyStmt>) -> Result<(), String> {
        self.check_expr_forbidden(expr)?;
        match strip_parens(expr) {
            Expr::Return(ExprReturn { expr: ret_e, .. }) => {
                self.lower_return_expr(ret_e.as_deref(), out)
            }
            Expr::Assign(ExprAssign { left, right, .. }) => {
                let (target, is_borrow, is_tmp) = self.lower_assign_target(left, out)?;
                let is_bool_target = matches!(self.locals.get(&target), Some(LocalKind::MutBool));
                if is_bool_target {
                    let b = self.lower_bool_expr(right, out)?;
                    if is_borrow {
                        out.push(ProphecyStmt::WriteBool {
                            target: target.clone(),
                            value: b,
                        });
                    } else {
                        out.push(ProphecyStmt::AssignBool {
                            name: target.clone(),
                            value: b,
                        });
                    }
                } else {
                    let v = self.lower_val_expr(right, out)?;
                    if is_borrow {
                        out.push(ProphecyStmt::Write {
                            target: target.clone(),
                            value: v,
                        });
                    } else {
                        out.push(ProphecyStmt::AssignVal {
                            name: target.clone(),
                            value: v,
                        });
                    }
                }
                if is_tmp {
                    out.push(ProphecyStmt::Expire(target));
                }
                Ok(())
            }
            Expr::Binary(ExprBinary {
                left, op, right, ..
            }) if matches!(
                op,
                BinOp::AddAssign(_) | BinOp::SubAssign(_) | BinOp::MulAssign(_)
            ) =>
            {
                let (target, is_borrow, is_tmp) = self.lower_assign_target(left, out)?;
                let rhs = self.lower_val_expr(right, out)?;
                let cur_read = if is_borrow {
                    ProphecyValExpr::Deref(target.clone())
                } else {
                    ProphecyValExpr::Var(target.clone())
                };
                let updated = match op {
                    BinOp::AddAssign(_) => ProphecyValExpr::add(cur_read, rhs),
                    BinOp::SubAssign(_) => ProphecyValExpr::sub(cur_read, rhs),
                    BinOp::MulAssign(_) => ProphecyValExpr::mul(cur_read, rhs),
                    _ => unreachable!(),
                };
                if is_borrow {
                    out.push(ProphecyStmt::Write {
                        target: target.clone(),
                        value: updated,
                    });
                } else {
                    out.push(ProphecyStmt::AssignVal {
                        name: target.clone(),
                        value: updated,
                    });
                }
                if is_tmp {
                    out.push(ProphecyStmt::Expire(target));
                }
                Ok(())
            }
            Expr::If(eif) => {
                let cond = self.lower_bool_expr(&eif.cond, out)?;
                let mut then_body = Vec::new();
                self.lower_block(&eif.then_branch, false, &mut then_body)?;
                let mut else_body = Vec::new();
                if let Some((_, else_expr)) = &eif.else_branch {
                    match strip_parens(else_expr) {
                        Expr::Block(eb) => self.lower_block(&eb.block, false, &mut else_body)?,
                        Expr::If(_) => self.lower_expr_stmt(else_expr, &mut else_body)?,
                        other => self.lower_expr_stmt(other, &mut else_body)?,
                    }
                }
                out.push(ProphecyStmt::If {
                    cond,
                    then_body,
                    else_body,
                });
                Ok(())
            }
            Expr::Block(eb) => self.lower_block(&eb.block, false, out),
            Expr::Call(call) => {
                let Expr::Path(p) = strip_parens(&call.func) else {
                    return Err("indirect calls are refused fail-closed".into());
                };
                let segs = expr_path_segments(p);
                // Built-in `std::mem::swap` / `core::mem::swap` / `mem::swap`
                let is_mem_swap = segs.len() >= 2
                    && segs.last().map(|s| s.as_str()) == Some("swap")
                    && segs[segs.len() - 2] == "mem"
                    && self.resolve_callee(&segs).is_none();
                if is_mem_swap && call.args.len() == 2 {
                    let (a, ta) = self.lower_mut_place(&call.args[0], out)?;
                    let (b, tb) = self.lower_mut_place(&call.args[1], out)?;
                    out.push(ProphecyStmt::Swap {
                        a: a.clone(),
                        b: b.clone(),
                    });
                    if tb {
                        out.push(ProphecyStmt::Expire(b));
                    }
                    if ta {
                        out.push(ProphecyStmt::Expire(a));
                    }
                    return Ok(());
                }
                let callee = self.resolve_callee(&segs).ok_or_else(|| {
                    format!(
                        "call to unknown function `{}` (refused fail-closed)",
                        segs.join("::")
                    )
                })?;
                let ret = self.specs[&callee].ret;
                let raw_args: Vec<&Expr> = call.args.iter().collect();
                let args = self.lower_call_args(&callee, &raw_args, out)?;
                if ret.is_mut() {
                    let tmp = self.fresh_tmp();
                    out.push(ProphecyStmt::CallMut {
                        callee,
                        args,
                        dest: tmp.clone(),
                    });
                    out.push(ProphecyStmt::Expire(tmp));
                } else {
                    out.push(ProphecyStmt::Call {
                        callee,
                        args,
                        dest: None,
                        dest_is_bool: ret == ProphecyReturn::Bool,
                        dest_mutable: false,
                    });
                }
                Ok(())
            }
            Expr::MethodCall(mc) => {
                let method = mc.method.to_string();
                let (_, callee) = self
                    .resolve_method_callee(&mc.receiver, &method)
                    .ok_or_else(|| {
                        format!("unsupported method call `.{method}(...)` (refused fail-closed)")
                    })?;
                let ret = self.specs[&callee].ret;
                let mut raw_args: Vec<&Expr> = vec![&mc.receiver];
                raw_args.extend(mc.args.iter());
                let args = self.lower_call_args(&callee, &raw_args, out)?;
                if ret.is_mut() {
                    let tmp = self.fresh_tmp();
                    out.push(ProphecyStmt::CallMut {
                        callee,
                        args,
                        dest: tmp.clone(),
                    });
                    out.push(ProphecyStmt::Expire(tmp));
                } else {
                    out.push(ProphecyStmt::Call {
                        callee,
                        args,
                        dest: None,
                        dest_is_bool: ret == ProphecyReturn::Bool,
                        dest_mutable: false,
                    });
                }
                Ok(())
            }
            Expr::Macro(ExprMacro { mac, .. }) => self.lower_macro(mac, out),
            _ => Err("unsupported statement expression in prophecy verifier (refused fail-closed)".into()),
        }
    }
}

struct ParsedFnItem {
    name: String,
    params: Vec<ProphecyParam>,
    ret: ProphecyReturn,
    contract: ProphecyContract,
    block: Block,
}

fn extract_fn_header(
    name: String,
    attrs: &[Attribute],
    sig: &syn::Signature,
    structs: &BTreeMap<String, StructDef>,
    self_struct: Option<&str>,
) -> Result<(Vec<ProphecyParam>, ProphecyReturn, ProphecyContract), String> {
    if sig.unsafety.is_some() {
        return Err(format!(
            "`unsafe fn {name}` is refused fail-closed by the prophecy borrow verifier"
        ));
    }
    if sig.asyncness.is_some() {
        return Err(format!("`async fn {name}` is refused fail-closed"));
    }
    if sig.abi.is_some() {
        return Err(format!("`extern fn {name}` is refused fail-closed"));
    }
    for gp in &sig.generics.params {
        if !matches!(gp, GenericParam::Lifetime(_)) {
            return Err(format!(
                "non-lifetime generic parameter on `{name}` is refused fail-closed"
            ));
        }
    }

    let mut params = Vec::new();
    for input in &sig.inputs {
        match input {
            FnArg::Receiver(rec) => {
                let sname = self_struct.ok_or_else(|| {
                    format!("`self` receiver outside `impl` on `{name}`")
                })?;
                let sdef = structs.get(sname).ok_or_else(|| {
                    format!("unknown `impl` struct `{sname}` for `{name}`")
                })?;
                if let Some(reason) = &sdef.unsupported_reason {
                    return Err(format!("struct `{sname}` refused: {reason}"));
                }
                if rec.reference.is_none() {
                    return Err(format!(
                        "by-value `self` on `{name}` is unsupported; use `&mut self` or `&self`"
                    ));
                }
                let kind = if rec.mutability.is_some() {
                    ProphecyParamKind::MutStruct {
                        struct_name: sdef.name.clone(),
                        fields: sdef.fields.clone(),
                    }
                } else {
                    ProphecyParamKind::RefStruct {
                        struct_name: sdef.name.clone(),
                        fields: sdef.fields.clone(),
                    }
                };
                params.push(ProphecyParam {
                    name: "self".to_string(),
                    kind,
                });
            }
            FnArg::Typed(pt) => {
                let (pname, _) = pat_ident_and_mut(&pt.pat)?;
                let pkind = classify_param_type(&pt.ty, structs, self_struct)?;
                params.push(ProphecyParam {
                    name: pname,
                    kind: pkind,
                });
            }
        }
    }

    let ret = classify_return_type(&sig.output)?;
    let (raw_reqs, raw_enss) = extract_doc_contract_clauses(attrs);

    let mut requires = Vec::with_capacity(raw_reqs.len());
    for r in &raw_reqs {
        requires.push(parse_contract_expr(r, &params, ret, true)?);
    }
    let mut ensures = Vec::with_capacity(raw_enss.len());
    for e in &raw_enss {
        ensures.push(parse_contract_expr(e, &params, ret, false)?);
    }

    Ok((params, ret, ProphecyContract { requires, ensures }))
}

/// Parse ordinary Rust source with `syn 2`, extract `&mut` prophecy contracts (`/// requires:` /
/// `/// ensures:`), encode all borrows via RustHornBelt `(now, fin)` prophecy variables, and
/// verify every obligation with `gdp_wired_solver::grow` + `gdp_wired_kernel::check`.
pub fn verify_prophecy_rust(source: &str) -> ProphecyReport {
    let assumptions = prophecy_assumptions();
    let preprocessed = promote_comment_contracts(source);
    let file = match syn::parse_file(&preprocessed) {
        Ok(f) => f,
        Err(err) => {
            return ProphecyReport {
                functions: Vec::new(),
                refusals: vec![format!("Rust syntax parse error: {err}")],
                assumptions,
                all_proven: false,
            };
        }
    };

    let mut structs: BTreeMap<String, StructDef> = BTreeMap::new();
    let mut global_refusals: Vec<String> = Vec::new();

    // Pass 0: register structs and reject top-level unsafe/FFI/union/static-mut items fail-closed.
    for item in &file.items {
        match item {
            Item::Struct(s) => {
                let sname = s.ident.to_string();
                let mut fields = Vec::new();
                let mut unsupported_reason = None;
                match &s.fields {
                    Fields::Named(named) => {
                        for f in &named.named {
                            let fname = f.ident.as_ref().map(|i| i.to_string()).unwrap_or_default();
                            match classify_field_type(&f.ty) {
                                Ok(fk) => fields.push((fname, fk)),
                                Err(reason) => {
                                    unsupported_reason = Some(format!("field `{fname}`: {reason}"));
                                    break;
                                }
                            }
                        }
                    }
                    _ => {
                        unsupported_reason = Some("only named structs are supported".into());
                    }
                }
                structs.insert(
                    sname.clone(),
                    StructDef {
                        name: sname,
                        fields,
                        unsupported_reason,
                    },
                );
            }
            Item::ForeignMod(_) => {
                global_refusals.push("`extern` FFI blocks are refused fail-closed".into());
            }
            Item::Union(u) => {
                global_refusals.push(format!("`union {}` is refused fail-closed", u.ident));
            }
            Item::Static(st) => {
                global_refusals.push(format!(
                    "`static {}` global state is refused fail-closed",
                    st.ident
                ));
            }
            Item::Impl(imp) if imp.unsafety.is_some() => {
                global_refusals.push("`unsafe impl` is refused fail-closed".into());
            }
            _ => {}
        }
    }

    // Pass 1: extract all function signatures & contracts so forward calls resolve cleanly.
    let mut parsed_fns: Vec<ParsedFnItem> = Vec::new();
    let mut refused_fn_reports: Vec<ProphecyFnReport> = Vec::new();

    for item in &file.items {
        match item {
            Item::Fn(f) => {
                let name = f.sig.ident.to_string();
                match extract_fn_header(name.clone(), &f.attrs, &f.sig, &structs, None) {
                    Ok((params, ret, contract)) => {
                        parsed_fns.push(ParsedFnItem {
                            name,
                            params,
                            ret,
                            contract,
                            block: (*f.block).clone(),
                        });
                    }
                    Err(reason) => {
                        refused_fn_reports.push(ProphecyFnReport {
                            name,
                            borrows: Vec::new(),
                            returns_mut: false,
                            status: ProphecyStatus::Refused,
                            kernel_checked: false,
                            obligations: Vec::new(),
                            assumed_callees: Vec::new(),
                            refusals: vec![reason],
                            counterexample: None,
                        });
                    }
                }
            }
            Item::Impl(imp) if imp.unsafety.is_none() => {
                if imp.trait_.is_some() {
                    global_refusals.push("trait `impl` blocks are refused fail-closed".into());
                    continue;
                }
                let self_name = match imp.self_ty.as_ref() {
                    Type::Path(tp) => tp
                        .path
                        .segments
                        .last()
                        .map(|s| s.ident.to_string()),
                    _ => None,
                };
                let Some(sname) = self_name else {
                    global_refusals.push("unsupported `impl` target type".into());
                    continue;
                };
                for ii in &imp.items {
                    if let ImplItem::Fn(mf) = ii {
                        let qname = format!("{sname}::{}", mf.sig.ident);
                        match extract_fn_header(
                            qname.clone(),
                            &mf.attrs,
                            &mf.sig,
                            &structs,
                            Some(&sname),
                        ) {
                            Ok((params, ret, contract)) => {
                                parsed_fns.push(ParsedFnItem {
                                    name: qname,
                                    params,
                                    ret,
                                    contract,
                                    block: mf.block.clone(),
                                });
                            }
                            Err(reason) => {
                                refused_fn_reports.push(ProphecyFnReport {
                                    name: qname,
                                    borrows: Vec::new(),
                                    returns_mut: false,
                                    status: ProphecyStatus::Refused,
                                    kernel_checked: false,
                                    obligations: Vec::new(),
                                    assumed_callees: Vec::new(),
                                    refusals: vec![reason],
                                    counterexample: None,
                                });
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    if parsed_fns.is_empty() && refused_fn_reports.is_empty() {
        if global_refusals.is_empty() {
            global_refusals.push("no Rust functions found to verify".into());
        }
        return ProphecyReport {
            functions: Vec::new(),
            refusals: global_refusals,
            assumptions,
            all_proven: false,
        };
    }

    // Build complete callee spec table.
    let mut specs: BTreeMap<String, ProphecyFnSpec> = BTreeMap::new();
    for pf in &parsed_fns {
        specs.insert(
            pf.name.clone(),
            ProphecyFnSpec {
                name: pf.name.clone(),
                params: pf.params.clone(),
                ret: pf.ret,
                contract: pf.contract.clone(),
            },
        );
    }

    // Pass 2: lower each function body into `ProphecyFunction`.
    let mut lowered_fns: Vec<ProphecyFunction> = Vec::new();
    for pf in parsed_fns {
        let mut locals = BTreeMap::new();
        let mut struct_types = BTreeMap::new();
        for p in &pf.params {
            match &p.kind {
                ProphecyParamKind::Nat { .. } => {
                    locals.insert(p.name.clone(), LocalKind::ValNat);
                }
                ProphecyParamKind::Bool => {
                    locals.insert(p.name.clone(), LocalKind::ValBool);
                }
                ProphecyParamKind::MutNat { .. } => {
                    locals.insert(p.name.clone(), LocalKind::MutNat);
                }
                ProphecyParamKind::MutBool => {
                    locals.insert(p.name.clone(), LocalKind::MutBool);
                }
                ProphecyParamKind::MutStruct {
                    struct_name,
                    fields,
                } => {
                    locals.insert(p.name.clone(), LocalKind::MutStruct);
                    struct_types.insert(p.name.clone(), struct_name.clone());
                    for (fname, fk) in fields {
                        locals.insert(
                            format!("{}.{fname}", p.name),
                            match fk {
                                ProphecyFieldKind::Nat { .. } => LocalKind::MutNat,
                                ProphecyFieldKind::Bool => LocalKind::MutBool,
                            },
                        );
                    }
                }
                ProphecyParamKind::RefStruct {
                    struct_name,
                    fields,
                } => {
                    locals.insert(p.name.clone(), LocalKind::RefStruct);
                    struct_types.insert(p.name.clone(), struct_name.clone());
                    for (fname, fk) in fields {
                        locals.insert(
                            format!("{}.{fname}", p.name),
                            match fk {
                                ProphecyFieldKind::Nat { .. } => LocalKind::ValNat,
                                ProphecyFieldKind::Bool => LocalKind::ValBool,
                            },
                        );
                    }
                }
            }
        }
        let mut lowerer = BodyLowerer {
            fn_name: pf.name.clone(),
            ret: pf.ret,
            specs: &specs,
            locals,
            struct_types,
            tmp_counter: 0,
        };
        let mut body = Vec::new();
        let is_tail_return = pf.ret != ProphecyReturn::Unit;
        match lowerer.lower_block(&pf.block, is_tail_return, &mut body) {
            Ok(()) => {
                lowered_fns.push(ProphecyFunction {
                    name: pf.name,
                    params: pf.params,
                    ret: pf.ret,
                    contract: pf.contract,
                    body,
                });
            }
            Err(reason) => {
                let dummy = ProphecyFunction {
                    name: pf.name.clone(),
                    params: pf.params,
                    ret: pf.ret,
                    contract: pf.contract,
                    body: Vec::new(),
                };
                refused_fn_reports.push(ProphecyFnReport {
                    name: pf.name,
                    borrows: dummy.borrows(),
                    returns_mut: pf.ret.is_mut(),
                    status: ProphecyStatus::Refused,
                    kernel_checked: false,
                    obligations: Vec::new(),
                    assumed_callees: Vec::new(),
                    refusals: vec![reason],
                    counterexample: None,
                });
            }
        }
    }

    // Pass 3: reject recursion fail-closed.
    let recursion_refusals = detect_recursion(&lowered_fns);
    global_refusals.extend(recursion_refusals);

    // Pass 4: verify every lowered function modularly through solver + trusted kernel.
    let mut fn_reports: Vec<ProphecyFnReport> = Vec::new();
    if global_refusals.is_empty() {
        for f in &lowered_fns {
            fn_reports.push(verify_prophecy_function(f, &specs));
        }
    } else {
        for f in &lowered_fns {
            fn_reports.push(ProphecyFnReport {
                name: f.name.clone(),
                borrows: f.borrows(),
                returns_mut: f.ret.is_mut(),
                status: ProphecyStatus::Refused,
                kernel_checked: false,
                obligations: Vec::new(),
                assumed_callees: Vec::new(),
                refusals: global_refusals.clone(),
                counterexample: None,
            });
        }
    }
    fn_reports.extend(refused_fn_reports);

    let all_proven = !fn_reports.is_empty()
        && global_refusals.is_empty()
        && fn_reports
            .iter()
            .all(|r| r.status == ProphecyStatus::Proven && r.kernel_checked);

    ProphecyReport {
        functions: fn_reports,
        refusals: global_refusals,
        assumptions,
        all_proven,
    }
}
