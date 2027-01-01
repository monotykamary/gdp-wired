//! Native C-ABI / Bun FFI / WASM bridge exposing the Rust `gdp-wired` core engine to TypeScript/JS.
//!
//! Exports three minimal, zero-dependency `extern "C"` symbols that work identically for both
//! native shared libraries (`cdylib` via `bun:ffi` `dlopen`) and standard WebAssembly
//! (`wasm32-unknown-unknown` via `WebAssembly.instantiate`):
//!
//! - [`gdp_wired_alloc`]: allocates a byte buffer with `align_of::<usize>()` alignment.
//! - [`gdp_wired_free`]: frees a buffer previously returned by `gdp_wired_alloc` or `gdp_wired_call`.
//! - [`gdp_wired_call`]: dispatches a UTF-8 JSON [`RpcRequest`] to the Rust core engine,
//!   returning a newly allocated UTF-8 JSON [`RpcResponse`] (panics are always caught and never
//!   unwind across FFI).

use gdp_wired_discover::{
    InferOptions, Inferred, find_rank, infer_laws, minimize_run, prove_k_induction_with_k,
};
use gdp_wired_interchange::{
    Certificate, GoalCert, Rank, check_document, from_interchange, to_interchange, try_goals_of,
};
use gdp_wired_ir::{
    C, Counterexample, E, Fold, KInduction, Law, LawsProof, Lin, Liveness, Loop, Machine, Step,
    StepLaw, StepProof, Tree, Verdict, WorkBudget, search,
};
use gdp_wired_kernel::{column_term, obligations};
use gdp_wired_solver::{
    BvCond, BvVerdict, ProveOptions, decision_goals, prove_bv_law, prove_decision, prove_fold,
    prove_laws, prove_liveness, prove_loop, prove_step_laws,
};
use gdp_wired_workflows::{
    AuditReport, BoundDirection, BoundsReport, BvSafetyReport, CheckConflictsOptions,
    ConflictReport, DepGraph, DiffOptions, DiffRulesResult, EffectPolicy, EmitCOptions,
    EmitCResult, EmitLeanHandoffOptions, EmitLeanOptions, EmitLeanResult, EmitRsOptions,
    EmitRsResult, InvalidationPlan, LeanHandoffBundle, LoopSafetyReport, MachineEntry,
    MigrationOptions, MigrationResult, MirEffectReport, MirSafetyReport, ProphecyReport,
    RustFnVerifyOptions, SafetyReport, SynthesizeGuardOptions, UnifiedRustReport,
    UnsafeStructReport, analyze_rust_effects_with_policy, audit_rule, bounds_of, check_conflicts,
    check_rust_bv_safety, check_rust_loop_safety, check_rust_mir_safety, check_rust_safety,
    compute_invalidation, diff_rules, emit_c_with_laws, emit_lean_certificate, emit_lean_handoff,
    emit_rust, prove_migration, synthesize_guard, verify_prophecy_rust,
    verify_rust_functions_with_options, verify_unsafe_struct_rust,
};
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::alloc::{Layout, alloc, dealloc};
use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};

const DEFAULT_RPC_BUDGET: u64 = 50_000_000;
const FFI_ALIGN: usize = std::mem::align_of::<usize>();

// =================================================================================================
// C-ABI / WASM Memory & Call Exports
// =================================================================================================

/// Allocates `len` bytes aligned to `align_of::<usize>()`.
/// Returns null if `len == 0` or allocation fails.
/// Every non-null pointer returned here must be released with [`gdp_wired_free`]`(ptr, len)`.
#[no_mangle]
pub extern "C" fn gdp_wired_alloc(len: usize) -> *mut u8 {
    if len == 0 {
        return std::ptr::null_mut();
    }
    let Ok(layout) = Layout::from_size_align(len, FFI_ALIGN) else {
        return std::ptr::null_mut();
    };
    // SAFETY: `len > 0` and `FFI_ALIGN` is a power of two (`align_of::<usize>()`).
    unsafe { alloc(layout) }
}

/// Frees a buffer previously allocated by [`gdp_wired_alloc`] or returned by [`gdp_wired_call`].
/// No-op when `ptr` is null or `len == 0`.
#[allow(clippy::not_unsafe_ptr_arg_deref)]
#[no_mangle]
pub extern "C" fn gdp_wired_free(ptr: *mut u8, len: usize) {
    if ptr.is_null() || len == 0 {
        return;
    }
    if let Ok(layout) = Layout::from_size_align(len, FFI_ALIGN) {
        // SAFETY: caller passes `(ptr, len)` matching the allocation from `gdp_wired_alloc`.
        unsafe { dealloc(ptr, layout) };
    }
}

fn write_response_bytes(bytes: &[u8], out_len: *mut usize) -> *mut u8 {
    let len = bytes.len();
    if len == 0 {
        // SAFETY: `out_len` checked non-null by caller.
        unsafe { std::ptr::write_unaligned(out_len, 0) };
        return std::ptr::null_mut();
    }
    let out_ptr = gdp_wired_alloc(len);
    if out_ptr.is_null() {
        // SAFETY: `out_len` checked non-null by caller.
        unsafe { std::ptr::write_unaligned(out_len, 0) };
        return std::ptr::null_mut();
    }
    // SAFETY: `out_ptr` is newly allocated with at least `len` writable bytes and does not
    // overlap `bytes`.
    unsafe {
        std::ptr::copy_nonoverlapping(bytes.as_ptr(), out_ptr, len);
        std::ptr::write_unaligned(out_len, len);
    }
    out_ptr
}

fn panic_payload_to_string(payload: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = payload.downcast_ref::<&str>() {
        (*s).to_string()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "unknown panic".to_string()
    }
}

/// Executes a single UTF-8 JSON RPC request and returns a newly allocated UTF-8 JSON response
/// buffer whose byte length is written to `*out_len`.
///
/// The caller MUST release the returned buffer with [`gdp_wired_free`]`(ret_ptr, *out_len)`.
/// Panics are caught internally and returned as `{"ok":false,"error":...}` so unwinding never
/// crosses the FFI boundary.
#[allow(clippy::not_unsafe_ptr_arg_deref)]
#[no_mangle]
pub extern "C" fn gdp_wired_call(
    req_ptr: *const u8,
    req_len: usize,
    out_len: *mut usize,
) -> *mut u8 {
    if out_len.is_null() {
        return std::ptr::null_mut();
    }
    // SAFETY: `out_len` is non-null.
    unsafe { std::ptr::write_unaligned(out_len, 0) };

    let resp_json = match catch_unwind(AssertUnwindSafe(|| {
        if req_len > 0 && req_ptr.is_null() {
            return serialize_response(&RpcResponse::err(
                "null request pointer with non-zero length",
            ));
        }
        let req_bytes: &[u8] = if req_len == 0 {
            &[]
        } else {
            // SAFETY: caller guarantees `req_ptr` points to `req_len` readable bytes.
            unsafe { std::slice::from_raw_parts(req_ptr, req_len) }
        };
        match std::str::from_utf8(req_bytes) {
            Ok(req_str) => dispatch_json(req_str),
            Err(e) => serialize_response(&RpcResponse::err(format!("invalid UTF-8 request: {e}"))),
        }
    })) {
        Ok(s) => s,
        Err(payload) => serialize_response(&RpcResponse::err(format!(
            "internal Rust panic: {}",
            panic_payload_to_string(payload)
        ))),
    };

    write_response_bytes(resp_json.as_bytes(), out_len)
}

// =================================================================================================
// RPC Protocol & DTO Types
// =================================================================================================

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct RpcResponse {
    pub ok: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub result: Option<Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

impl RpcResponse {
    pub fn ok_value(result: Value) -> Self {
        Self {
            ok: true,
            result: Some(result),
            error: None,
        }
    }

    pub fn ok<T: Serialize>(value: &T) -> Self {
        match serde_json::to_value(value) {
            Ok(v) => Self::ok_value(v),
            Err(e) => Self::err(format!("failed to serialize RPC response: {e}")),
        }
    }

    pub fn err(msg: impl Into<String>) -> Self {
        Self {
            ok: false,
            result: None,
            error: Some(msg.into()),
        }
    }
}

fn serialize_response(resp: &RpcResponse) -> String {
    serde_json::to_string(resp).unwrap_or_else(|e| {
        format!(
            "{{\"ok\":false,\"error\":\"serialization failure: {}\"}}",
            e.to_string().replace('"', "\\\"")
        )
    })
}

/// Accepts either a single expression `E` or a lexicographic `Vec<E>` for rank fields.
#[derive(Clone, Debug, Deserialize)]
#[serde(untagged)]
pub enum RankInput {
    Many(Vec<E>),
    One(E),
}

impl RankInput {
    fn into_vec_and_scalar(self) -> (Vec<E>, bool) {
        match self {
            RankInput::Many(v) => (v, false),
            RankInput::One(e) => (vec![e], true),
        }
    }

    fn into_rank(self) -> Rank {
        match self {
            RankInput::Many(v) => Rank::Many(v),
            RankInput::One(e) => Rank::One(e),
        }
    }
}

/// Deserialization DTO for `Liveness` accepting `rank` as either `E` or `Vec<E>` (matching TS).
#[derive(Clone, Debug, Deserialize)]
pub struct LivenessInput {
    pub name: String,
    pub from: C,
    pub to: C,
    pub rank: RankInput,
    #[serde(default)]
    pub request: Option<IndexMap<String, E>>,
    #[serde(default)]
    pub helpful: Option<Vec<gdp_wired_ir::Helpful>>,
    #[serde(default)]
    pub fairness: Option<gdp_wired_ir::Fairness>,
    #[serde(default)]
    pub levels: Option<Vec<usize>>,
}

impl LivenessInput {
    fn into_liveness(self) -> (Liveness, bool) {
        let (rank, rank_scalar) = self.rank.into_vec_and_scalar();
        (
            Liveness {
                name: self.name,
                from: self.from,
                to: self.to,
                rank,
                request: self.request,
                helpful: self.helpful,
                fairness: self.fairness,
                levels: self.levels,
            },
            rank_scalar,
        )
    }
}

/// Bound direction input accepting `"upper" | "lower" | "both"` (plus PascalCase aliases).
#[derive(Clone, Copy, Debug, Default, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum DirectionInput {
    #[serde(alias = "Upper")]
    Upper,
    #[serde(alias = "Lower")]
    Lower,
    #[default]
    #[serde(alias = "Both")]
    Both,
}

impl From<DirectionInput> for BoundDirection {
    fn from(d: DirectionInput) -> Self {
        match d {
            DirectionInput::Upper => BoundDirection::Upper,
            DirectionInput::Lower => BoundDirection::Lower,
            DirectionInput::Both => BoundDirection::Both,
        }
    }
}

/// Deserialization DTO for `MachineEntry` (which does not derive `Deserialize` in workflows).
#[derive(Clone, Debug, Deserialize)]
pub struct MachineEntryInput {
    pub name: String,
    pub machine: Machine,
    #[serde(default)]
    pub laws: Vec<Law>,
    #[serde(default)]
    pub step_laws: Vec<StepLaw>,
    #[serde(default)]
    pub bindings: IndexMap<String, String>,
}

impl From<MachineEntryInput> for MachineEntry {
    fn from(e: MachineEntryInput) -> Self {
        MachineEntry {
            name: e.name,
            machine: e.machine,
            laws: e.laws,
            step_laws: e.step_laws,
            bindings: e.bindings,
        }
    }
}

/// All 20 RPC operations supported by the Rust FFI / WASM bridge.
#[derive(Clone, Debug, Deserialize)]
#[serde(tag = "op")]
pub enum RpcRequest {
    #[serde(rename = "version")]
    Version,

    #[serde(rename = "check_document")]
    CheckDocument { doc: Value },

    #[serde(rename = "goals_of")]
    GoalsOf { doc: Value },

    #[serde(rename = "prove_laws")]
    ProveLaws {
        machine: Machine,
        laws: Vec<Law>,
        #[serde(default)]
        budget: Option<u64>,
        #[serde(default)]
        infer: Option<bool>,
    },

    #[serde(rename = "prove_decision")]
    ProveDecision {
        machine: Machine,
        laws: Vec<Law>,
        #[serde(default)]
        budget: Option<u64>,
    },

    #[serde(rename = "prove_step_laws")]
    ProveStepLaws {
        machine: Machine,
        laws: Vec<Law>,
        step_laws: Vec<StepLaw>,
        #[serde(default)]
        budget: Option<u64>,
    },

    #[serde(rename = "prove_liveness")]
    ProveLiveness {
        machine: Machine,
        laws: Vec<Law>,
        liveness: LivenessInput,
        #[serde(default)]
        budget: Option<u64>,
    },

    #[serde(rename = "prove_k_induction")]
    ProveKInduction {
        machine: Machine,
        laws: Vec<Law>,
        target: Law,
        #[serde(default)]
        max_k: Option<usize>,
        #[serde(default)]
        budget: Option<u64>,
    },

    #[serde(rename = "prove_loop")]
    ProveLoop {
        loop_def: Loop,
        laws: Vec<Law>,
        #[serde(default)]
        rank: Option<RankInput>,
        #[serde(default)]
        budget: Option<u64>,
    },

    #[serde(rename = "prove_fold")]
    ProveFold {
        fold: Fold,
        laws: Vec<Law>,
        #[serde(default)]
        budget: Option<u64>,
    },

    #[serde(rename = "infer_laws")]
    InferLaws {
        machine: Machine,
        laws: Vec<Law>,
        #[serde(default)]
        budget: Option<u64>,
    },

    #[serde(rename = "search_counterexample")]
    SearchCounterexample {
        machine: Machine,
        law: Law,
        #[serde(default)]
        max_steps: Option<usize>,
        #[serde(default)]
        max_runs: Option<usize>,
        #[serde(default)]
        minimize: Option<bool>,
    },

    #[serde(rename = "synthesize_guard")]
    SynthesizeGuard {
        machine: Machine,
        flag: String,
        laws: Vec<Law>,
        #[serde(default)]
        reads: Vec<String>,
        #[serde(default)]
        check_weakest: Option<bool>,
        #[serde(default)]
        budget: Option<u64>,
    },

    #[serde(rename = "audit_machine")]
    AuditMachine {
        machine: Machine,
        laws: Vec<Law>,
        #[serde(default)]
        step_laws: Vec<StepLaw>,
        #[serde(default)]
        budget: Option<u64>,
    },

    #[serde(rename = "bounds_of")]
    BoundsOf {
        machine: Machine,
        laws: Vec<Law>,
        target: E,
        basis_params: Vec<String>,
        #[serde(default)]
        direction: Option<DirectionInput>,
        #[serde(default)]
        budget: Option<u64>,
    },

    #[serde(rename = "diff_machines")]
    DiffMachines {
        old_machine: Machine,
        new_machine: Machine,
        compare_flag_old: String,
        compare_flag_new: String,
        #[serde(default)]
        old_laws: Vec<Law>,
        #[serde(default)]
        state_map: IndexMap<String, E>,
        #[serde(default)]
        budget: Option<u64>,
    },

    #[serde(rename = "prove_migration")]
    ProveMigration {
        v1: Machine,
        v2: Machine,
        v1_laws: Vec<Law>,
        v2_laws: Vec<Law>,
        migrate: IndexMap<String, E>,
        #[serde(default)]
        preserves: Option<C>,
        #[serde(default)]
        budget: Option<u64>,
    },

    #[serde(rename = "check_conflicts")]
    CheckConflicts {
        entries: Vec<MachineEntryInput>,
        #[serde(default)]
        compare_flags: Vec<String>,
    },

    #[serde(rename = "prove_bv")]
    ProveBv {
        name: String,
        claim: BvCond,
        #[serde(default)]
        check_traps: Option<bool>,
        #[serde(default)]
        budget: Option<u64>,
    },

    #[serde(rename = "check_rust_safety")]
    CheckRustSafety { source: String },

    #[serde(rename = "check_rust_bv_safety")]
    CheckRustBvSafety { source: String },

    #[serde(rename = "check_rust_loop_safety")]
    CheckRustLoopSafety { source: String },

    #[serde(rename = "verify_unsafe_struct")]
    VerifyUnsafeStruct { source: String },

    #[serde(rename = "check_rust_mir_safety")]
    CheckRustMirSafety { source: String },

    #[serde(rename = "verify_prophecy")]
    VerifyProphecy { source: String },

    #[serde(rename = "analyze_rust_effects")]
    AnalyzeRustEffects {
        source: String,
        #[serde(default)]
        policy: Option<EffectPolicy>,
    },

    #[serde(rename = "verify_rust_functions")]
    VerifyRustFunctions {
        source: String,
        #[serde(default)]
        options: Option<RustFnVerifyOptions>,
    },

    #[serde(rename = "compute_invalidation")]
    ComputeInvalidation { prev: DepGraph, next: DepGraph },

    #[serde(rename = "emit_rust")]
    EmitRust {
        machine: Machine,
        #[serde(default)]
        module_name: Option<String>,
        #[serde(default)]
        no_std: Option<bool>,
        #[serde(default)]
        provenance_laws: Vec<(String, bool, bool)>,
    },

    #[serde(rename = "emit_c")]
    EmitC {
        machine: Machine,
        #[serde(default)]
        laws: Vec<Law>,
        #[serde(default)]
        prefix: Option<String>,
        #[serde(default)]
        provenance_laws: Vec<(String, bool, bool)>,
        #[serde(default)]
        map_capacity: Option<usize>,
        #[serde(default)]
        allow_unproven: Option<bool>,
    },

    #[serde(rename = "emit_lean")]
    EmitLean {
        doc: Value,
        #[serde(default)]
        module_name: Option<String>,
        #[serde(default)]
        check_by: Option<String>,
    },

    #[serde(rename = "emit_lean_handoff")]
    EmitLeanHandoff {
        machine: Machine,
        id: String,
        #[serde(default)]
        defs: Option<String>,
        #[serde(default)]
        permitted_axioms: Option<Vec<String>>,
        #[serde(default)]
        enable_nanoda: Option<bool>,
        #[serde(default)]
        include_built_ins: Option<bool>,
    },
}

// =================================================================================================
// TS-Compatible Proof Serialization (matches `kernel/kernel.ts` & `core/solver.ts` 1:1)
// =================================================================================================

#[derive(Clone, Debug, Serialize)]
#[serde(tag = "kind")]
enum TsStep {
    #[serde(rename = "input")]
    Input { index: usize },
    #[serde(rename = "combine")]
    Combine {
        a: usize,
        b: usize,
        ma: i64,
        mb: i64,
    },
    #[serde(rename = "cut")]
    Cut { of: usize, g: i64 },
}

#[derive(Clone, Debug, Serialize)]
#[serde(untagged)]
enum TsTree {
    Split {
        split: IndexMap<String, i64>,
        yes: Box<TsTree>,
        no: Box<TsTree>,
    },
    Leaf {
        leaf: Vec<TsStep>,
        #[serde(skip_serializing_if = "Option::is_none")]
        squares: Option<Vec<IndexMap<String, i64>>>,
        #[serde(skip_serializing_if = "Option::is_none")]
        products: Option<Vec<(usize, usize)>>,
    },
}

#[derive(Clone, Debug, Serialize)]
struct TsLawsProof {
    instances: IndexMap<String, gdp_wired_ir::Instances>,
    trees: IndexMap<String, TsTree>,
}

#[derive(Clone, Debug, Serialize)]
struct TsStepProof {
    laws: TsLawsProof,
    instances: gdp_wired_ir::Instances,
    #[serde(rename = "perStep", skip_serializing_if = "Option::is_none")]
    per_step: Option<IndexMap<String, gdp_wired_ir::Instances>>,
    trees: IndexMap<String, TsTree>,
}

fn collect_columns_from_key(key: &str, cols: &mut IndexMap<String, E>) {
    let mut rest = key;
    while let Some(start) = rest.find('⟦') {
        let after = &rest[start..];
        let Some(end_rel) = after.find('⟧') else {
            break;
        };
        let end = end_rel + '⟧'.len_utf8();
        let token = &after[..end];
        if !cols.contains_key(token) {
            if let Some(term) = column_term(token) {
                cols.insert(token.to_string(), term);
            }
        }
        rest = &after[end..];
    }
}

fn to_ts_lin(lin: &Lin, cols: &mut IndexMap<String, E>) -> IndexMap<String, i64> {
    let mut out = IndexMap::new();
    for (k, c) in lin.iter_js_order() {
        collect_columns_from_key(k, cols);
        out.insert(k.to_string(), c);
    }
    out
}

fn to_ts_step(step: &Step) -> TsStep {
    match *step {
        Step::Input { index } => TsStep::Input { index },
        Step::Combine { a, b, ma, mb } => TsStep::Combine { a, b, ma, mb },
        Step::Cut { of, g } => TsStep::Cut { of, g },
    }
}

fn to_ts_tree(tree: &Tree, cols: &mut IndexMap<String, E>) -> TsTree {
    match tree {
        Tree::Split { split, yes, no } => TsTree::Split {
            split: to_ts_lin(split, cols),
            yes: Box::new(to_ts_tree(yes, cols)),
            no: Box::new(to_ts_tree(no, cols)),
        },
        Tree::Leaf {
            leaf,
            squares,
            products,
        } => TsTree::Leaf {
            leaf: leaf.iter().map(to_ts_step).collect(),
            squares: squares
                .as_ref()
                .map(|sq| sq.iter().map(|l| to_ts_lin(l, cols)).collect()),
            products: products.clone(),
        },
    }
}

fn to_ts_laws_proof(proof: &LawsProof, cols: &mut IndexMap<String, E>) -> TsLawsProof {
    TsLawsProof {
        instances: proof.instances.clone(),
        trees: proof
            .trees
            .iter()
            .map(|(k, t)| (k.clone(), to_ts_tree(t, cols)))
            .collect(),
    }
}

fn to_ts_step_proof(proof: &StepProof, cols: &mut IndexMap<String, E>) -> TsStepProof {
    TsStepProof {
        laws: to_ts_laws_proof(&proof.laws, cols),
        instances: proof.instances.clone(),
        per_step: proof.per_step.clone(),
        trees: proof
            .trees
            .iter()
            .map(|(k, t)| (k.clone(), to_ts_tree(t, cols)))
            .collect(),
    }
}

#[derive(Clone, Debug, Serialize)]
struct VerdictDto {
    proven: bool,
    checked: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    goal: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    stuck: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    witness: Option<BTreeMap<String, i64>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    why: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    assumes: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    proof: Option<TsLawsProof>,
    #[serde(skip_serializing_if = "Option::is_none")]
    step_proof: Option<TsStepProof>,
    #[serde(skip_serializing_if = "IndexMap::is_empty")]
    columns: IndexMap<String, E>,
    #[serde(skip_serializing_if = "Option::is_none")]
    certificate: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    inferred_laws: Option<Vec<Law>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    k: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    rank: Option<Vec<E>>,
}

impl VerdictDto {
    fn from_verdict(v: &Verdict, certificate: Option<Value>) -> Self {
        let mut columns = IndexMap::new();
        let proof = v
            .proof
            .as_ref()
            .map(|p| to_ts_laws_proof(p, &mut columns));
        let step_proof = v
            .step_proof
            .as_ref()
            .map(|sp| to_ts_step_proof(sp, &mut columns));
        Self {
            proven: v.proven,
            checked: v.checked,
            goal: v.goal.clone(),
            stuck: v.stuck.clone(),
            witness: v.witness.clone(),
            why: v.why.clone(),
            assumes: v.assumes.clone(),
            proof,
            step_proof,
            columns,
            certificate,
            inferred_laws: None,
            k: None,
            rank: None,
        }
    }
}

#[derive(Clone, Debug, Serialize)]
struct InferredLawDto {
    law: Law,
    text: String,
}

#[derive(Clone, Debug, Serialize)]
struct InferredDto {
    laws: Vec<Law>,
    detailed: Vec<InferredLawDto>,
    proven: bool,
    checked: bool,
    verdict: VerdictDto,
}

impl InferredDto {
    fn from_inferred(m: &Machine, target: &[Law], inf: &Inferred) -> Self {
        let detailed = inf
            .detailed()
            .into_iter()
            .map(|d| InferredLawDto {
                law: d.law,
                text: d.text,
            })
            .collect();
        let cert = if inf.proven && inf.checked {
            inf.verdict.proof.as_ref().and_then(|proof| {
                let mut combined = target.to_vec();
                combined.extend(inf.laws.iter().cloned());
                to_interchange(
                    &Certificate::Laws {
                        machine: m.clone(),
                        laws: combined,
                        proof: proof.clone(),
                    },
                    None,
                )
                .ok()
            })
        } else {
            None
        };
        Self {
            laws: inf.laws.clone(),
            detailed,
            proven: inf.proven,
            checked: inf.checked,
            verdict: VerdictDto::from_verdict(&inf.verdict, cert),
        }
    }
}

#[derive(Clone, Debug, Serialize)]
struct SynthesizeGuardDto {
    proven: bool,
    checked: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    guard: Option<C>,
    #[serde(skip_serializing_if = "Option::is_none")]
    guard_source: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    repaired: Option<Machine>,
    weakest: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    tight_witness: Option<BTreeMap<String, i64>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    why: Option<String>,
}

// =================================================================================================
// Pure-Rust JSON RPC Dispatcher
// =================================================================================================

fn prove_opts_for(budget: Option<u64>) -> ProveOptions {
    ProveOptions {
        budget: WorkBudget::new(budget.unwrap_or(DEFAULT_RPC_BUDGET)),
        ..ProveOptions::default()
    }
}

/// Encode a proven `Laws` certificate into Interchange JSON.
/// When the machine uses extended fields not representable in Interchange 1.2 `laws`
/// (such as `sums`, `counts`, `leasts`, or `relations`), lower to `Certificate::Goals`
/// so pure-C23 `gdp_wired_kernel.c` can still re-verify every proof tree directly.
fn cert_for_laws(
    machine: &Machine,
    laws: &[Law],
    proof: &gdp_wired_ir::LawsProof,
) -> Option<Value> {
    if let Ok(v) = to_interchange(
        &Certificate::Laws {
            machine: machine.clone(),
            laws: laws.to_vec(),
            proof: proof.clone(),
        },
        None,
    ) {
        return Some(v);
    }
    let goals = obligations(machine, laws, &proof.instances, None).ok()?;
    let goal_certs: Vec<GoalCert> = goals
        .into_iter()
        .filter_map(|goal| {
            proof
                .trees
                .get(&goal.name)
                .cloned()
                .map(|tree| GoalCert { goal, tree })
        })
        .collect();
    if goal_certs.is_empty() {
        return None;
    }
    to_interchange(&Certificate::Goals { goals: goal_certs }, None).ok()
}

/// Pure-Rust JSON RPC dispatcher suitable for both FFI and direct unit testing without raw pointers.
pub fn dispatch_json(req_json: &str) -> String {
    let req: RpcRequest = match serde_json::from_str(req_json) {
        Ok(r) => r,
        Err(e) => {
            return serialize_response(&RpcResponse::err(format!("invalid RPC request JSON: {e}")));
        }
    };
    let resp = dispatch_request(req);
    serialize_response(&resp)
}

/// Strongly-typed RPC request dispatcher.
pub fn dispatch_request(req: RpcRequest) -> RpcResponse {
    match req {
        RpcRequest::Version => RpcResponse::ok_value(json!({
            "version": env!("CARGO_PKG_VERSION"),
            "engine": "rust",
            "features": [
                "interchange-1.1",
                "kernel",
                "simplex",
                "cdcl-t",
                "epr",
                "k-induction",
                "invariant-inference",
                "counterexample-minimization",
                "guard-synthesis",
                "audit",
                "bounds",
                "diff",
                "migration",
                "conflicts",
                "bitvector-rup",
                "rust-unsafe-safety",
                "prophecy-borrow-verification",
                "mir-effect-inference",
                "rust-fn-verify",
                "fast-domain-prepass",
                "incremental-proof-cache",
                "decision-proving",
                "emit-rust",
                "emit-c",
                "emit-lean",
                "emit-lean-handoff"
            ]
        })),

        RpcRequest::CheckDocument { doc } => {
            let report = check_document(&doc);
            RpcResponse::ok(&report)
        }

        RpcRequest::GoalsOf { doc } => match from_interchange(&doc) {
            Ok((cert, _, _)) => match try_goals_of(&cert) {
                Ok(goals_cert) => match to_interchange(&goals_cert, None) {
                    Ok(out_doc) => RpcResponse::ok_value(out_doc),
                    Err(e) => RpcResponse::err(e.to_string()),
                },
                Err(e) => RpcResponse::err(e),
            },
            Err(e) => RpcResponse::err(e.to_string()),
        },

        RpcRequest::ProveLaws {
            machine,
            laws,
            budget,
            infer,
        } => {
            let mut opts = prove_opts_for(budget);
            let direct = prove_laws(&machine, &laws, &mut opts);
            if direct.proven && direct.checked {
                let cert = direct
                    .proof
                    .as_ref()
                    .and_then(|proof| cert_for_laws(&machine, &laws, proof));
                let mut dto = VerdictDto::from_verdict(&direct, cert);
                if infer == Some(true) {
                    dto.inferred_laws = Some(Vec::new());
                }
                return RpcResponse::ok(&dto);
            }
            if infer == Some(true) {
                let inf_opts = InferOptions {
                    prove_opts: prove_opts_for(budget),
                    ..InferOptions::default()
                };
                let inferred = infer_laws(&machine, &laws, &inf_opts);
                let cert = if inferred.proven && inferred.checked {
                    inferred.verdict.proof.as_ref().and_then(|proof| {
                        let mut combined = laws.clone();
                        combined.extend(inferred.laws.iter().cloned());
                        cert_for_laws(&machine, &combined, proof)
                    })
                } else {
                    None
                };
                let mut dto = VerdictDto::from_verdict(&inferred.verdict, cert);
                dto.inferred_laws = Some(inferred.laws);
                return RpcResponse::ok(&dto);
            }
            RpcResponse::ok(&VerdictDto::from_verdict(&direct, None))
        }

        RpcRequest::ProveDecision {
            machine,
            laws,
            budget,
        } => {
            let mut opts = prove_opts_for(budget);
            let verdict = prove_decision(&machine, &laws, &mut opts);
            let cert = if verdict.proven && verdict.checked {
                if let Some(sp) = verdict.step_proof.as_ref() {
                    let sls: Vec<StepLaw> = laws
                        .iter()
                        .map(|l| StepLaw {
                            name: l.name.clone(),
                            when: None,
                            then: l.holds.clone(),
                            forall: l.forall.clone(),
                            keys: l.keys.clone(),
                            steps: Some(1),
                        })
                        .collect();
                    to_interchange(
                        &Certificate::StepLaws {
                            machine: machine.clone(),
                            laws: Vec::new(),
                            step_laws: sls,
                            proof: sp.clone(),
                        },
                        None,
                    )
                    .ok()
                } else if let Some(proof) = verdict.proof.as_ref() {
                    if obligations(&machine, &laws, &IndexMap::new(), None).is_ok() {
                        cert_for_laws(&machine, &laws, proof)
                    } else if let Some(goals) = decision_goals(&machine, &laws, opts.max_instances)
                    {
                        let goal_certs: Option<Vec<GoalCert>> = goals
                            .into_iter()
                            .map(|goal| {
                                proof.trees.get(&goal.name).cloned().map(|tree| GoalCert {
                                    goal,
                                    tree,
                                })
                            })
                            .collect();
                        goal_certs.and_then(|gc| {
                            to_interchange(&Certificate::Goals { goals: gc }, None).ok()
                        })
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            };
            RpcResponse::ok(&VerdictDto::from_verdict(&verdict, cert))
        }

        RpcRequest::ProveStepLaws {
            machine,
            laws,
            step_laws,
            budget,
        } => {
            let mut opts = prove_opts_for(budget);
            let verdict = prove_step_laws(&machine, &laws, &step_laws, &mut opts);
            let cert = if verdict.proven && verdict.checked {
                verdict.step_proof.as_ref().and_then(|sp| {
                    to_interchange(
                        &Certificate::StepLaws {
                            machine: machine.clone(),
                            laws: laws.clone(),
                            step_laws: step_laws.clone(),
                            proof: sp.clone(),
                        },
                        None,
                    )
                    .ok()
                })
            } else {
                None
            };
            RpcResponse::ok(&VerdictDto::from_verdict(&verdict, cert))
        }

        RpcRequest::ProveLiveness {
            machine,
            laws,
            liveness,
            budget,
        } => {
            let (live, rank_scalar) = liveness.into_liveness();
            let mut opts = prove_opts_for(budget);
            let verdict = prove_liveness(&machine, &laws, &live, &mut opts);
            let cert = if verdict.proven && verdict.checked {
                verdict.step_proof.as_ref().and_then(|sp| {
                    to_interchange(
                        &Certificate::Liveness {
                            machine: machine.clone(),
                            laws: laws.clone(),
                            liveness: live.clone(),
                            proof: sp.clone(),
                            rank_scalar,
                        },
                        None,
                    )
                    .ok()
                })
            } else {
                None
            };
            RpcResponse::ok(&VerdictDto::from_verdict(&verdict, cert))
        }

        RpcRequest::ProveKInduction {
            machine,
            laws,
            target,
            max_k,
            budget,
        } => {
            let mut opts = prove_opts_for(budget);
            let (verdict, used_k) =
                prove_k_induction_with_k(&machine, &laws, &target, max_k.unwrap_or(16), &mut opts);
            let cert = if verdict.proven && verdict.checked {
                match (&verdict.step_proof, used_k) {
                    (Some(sp), Some(k)) => to_interchange(
                        &Certificate::KInduction {
                            machine: machine.clone(),
                            laws: laws.clone(),
                            k_induction: KInduction {
                                law: target.clone(),
                                k,
                            },
                            proof: sp.clone(),
                        },
                        None,
                    )
                    .ok(),
                    _ => None,
                }
            } else {
                None
            };
            let mut dto = VerdictDto::from_verdict(&verdict, cert);
            dto.k = used_k;
            RpcResponse::ok(&dto)
        }

        RpcRequest::ProveLoop {
            loop_def,
            laws,
            rank,
            budget,
        } => {
            let mut opts = prove_opts_for(budget);
            let (chosen_rank, verdict) = match rank {
                Some(r) => {
                    let rank_obj = r.into_rank();
                    let v = prove_loop(&loop_def, &laws, rank_obj.as_slice(), &mut opts);
                    (Some(rank_obj), v)
                }
                None => match find_rank(&loop_def, &laws, &mut opts) {
                    Some(found) => {
                        let v = prove_loop(&loop_def, &laws, &found, &mut opts);
                        (Some(Rank::Many(found)), v)
                    }
                    None => (
                        None,
                        Verdict::failed(
                            Some(loop_def.name.clone()),
                            "unknown",
                            Some("could not synthesize a ranking function".into()),
                            None,
                        ),
                    ),
                },
            };
            let cert = if verdict.proven && verdict.checked {
                match (&verdict.proof, &chosen_rank) {
                    (Some(lp), Some(r)) => to_interchange(
                        &Certificate::Loop {
                            loop_def: loop_def.clone(),
                            laws: laws.clone(),
                            rank: r.clone(),
                            trees: lp.trees.clone(),
                        },
                        None,
                    )
                    .ok(),
                    _ => None,
                }
            } else {
                None
            };
            let mut dto = VerdictDto::from_verdict(&verdict, cert);
            dto.rank = chosen_rank.map(|r| r.to_vec());
            RpcResponse::ok(&dto)
        }

        RpcRequest::ProveFold { fold, laws, budget } => {
            let mut opts = prove_opts_for(budget);
            let verdict = prove_fold(&fold, &laws, &mut opts);
            let cert = if verdict.proven && verdict.checked {
                verdict.proof.as_ref().and_then(|lp| {
                    to_interchange(
                        &Certificate::Fold {
                            fold: fold.clone(),
                            laws: laws.clone(),
                            trees: lp.trees.clone(),
                        },
                        None,
                    )
                    .ok()
                })
            } else {
                None
            };
            RpcResponse::ok(&VerdictDto::from_verdict(&verdict, cert))
        }

        RpcRequest::InferLaws {
            machine,
            laws,
            budget,
        } => {
            let opts = InferOptions {
                prove_opts: prove_opts_for(budget),
                ..InferOptions::default()
            };
            let inferred = infer_laws(&machine, &laws, &opts);
            RpcResponse::ok(&InferredDto::from_inferred(&machine, &laws, &inferred))
        }

        RpcRequest::SearchCounterexample {
            machine,
            law,
            max_steps,
            max_runs,
            minimize,
        } => {
            let cex: Option<Counterexample> =
                search(&machine, &law, max_steps.unwrap_or(8), max_runs.unwrap_or(200)).map(
                    |found| {
                        if minimize == Some(true) {
                            minimize_run(&machine, &law, &found)
                        } else {
                            found
                        }
                    },
                );
            RpcResponse::ok(&cex)
        }

        RpcRequest::SynthesizeGuard {
            machine,
            flag,
            laws,
            reads,
            check_weakest,
            budget,
        } => {
            let opts = SynthesizeGuardOptions {
                reads,
                check_weakest: check_weakest.unwrap_or(true),
                prove_opts: prove_opts_for(budget),
            };
            let res = synthesize_guard(&machine, &flag, &laws, &opts);
            let dto = SynthesizeGuardDto {
                proven: res.proven,
                checked: res.checked,
                guard: res.guard,
                guard_source: res.guard_source,
                repaired: res.repaired,
                weakest: res.weakest,
                tight_witness: res.tight_witness,
                why: res.why,
            };
            RpcResponse::ok(&dto)
        }

        RpcRequest::AuditMachine {
            machine,
            laws,
            step_laws,
            budget,
        } => {
            let mut opts = prove_opts_for(budget);
            let report: AuditReport = audit_rule(&machine, &laws, &step_laws, &mut opts);
            RpcResponse::ok(&report)
        }

        RpcRequest::BoundsOf {
            machine,
            laws,
            target,
            basis_params,
            direction,
            budget,
        } => {
            let mut opts = prove_opts_for(budget);
            let dir: BoundDirection = direction.unwrap_or_default().into();
            let report: BoundsReport =
                bounds_of(&machine, &laws, &target, &basis_params, dir, &mut opts);
            RpcResponse::ok(&report)
        }

        RpcRequest::DiffMachines {
            old_machine,
            new_machine,
            compare_flag_old,
            compare_flag_new,
            old_laws,
            state_map,
            budget,
        } => {
            let opts = DiffOptions {
                compare_flag_old,
                compare_flag_new,
                old_laws,
                state_map,
                prove_opts: prove_opts_for(budget),
            };
            let res: DiffRulesResult = diff_rules(&old_machine, &new_machine, &opts);
            RpcResponse::ok(&res)
        }

        RpcRequest::ProveMigration {
            v1,
            v2,
            v1_laws,
            v2_laws,
            migrate,
            preserves,
            budget,
        } => {
            let opts = MigrationOptions {
                v1_laws,
                v2_laws,
                migrate,
                preserves,
                prove_opts: prove_opts_for(budget),
            };
            let res: MigrationResult = prove_migration(&v1, &v2, &opts);
            RpcResponse::ok(&res)
        }

        RpcRequest::CheckConflicts {
            entries,
            compare_flags,
        } => {
            let mapped: Vec<MachineEntry> = entries.into_iter().map(Into::into).collect();
            let opts = CheckConflictsOptions {
                compare_flags,
                ..CheckConflictsOptions::default()
            };
            let report: ConflictReport = check_conflicts(&mapped, &opts);
            RpcResponse::ok(&report)
        }

        RpcRequest::ProveBv {
            name,
            claim,
            check_traps,
            budget,
        } => {
            let mut wb = match budget {
                Some(b) => WorkBudget::new(b),
                None => WorkBudget::unlimited(),
            };
            let verdict: BvVerdict =
                prove_bv_law(&name, &claim, check_traps.unwrap_or(true), &mut wb);
            RpcResponse::ok(&verdict)
        }

        RpcRequest::CheckRustSafety { source } => {
            let report: SafetyReport = check_rust_safety(&source);
            RpcResponse::ok(&report)
        }

        RpcRequest::CheckRustBvSafety { source } => {
            let report: BvSafetyReport = check_rust_bv_safety(&source);
            RpcResponse::ok(&report)
        }

        RpcRequest::CheckRustLoopSafety { source } => {
            let report: LoopSafetyReport = check_rust_loop_safety(&source);
            RpcResponse::ok(&report)
        }

        RpcRequest::VerifyUnsafeStruct { source } => {
            let report: UnsafeStructReport = verify_unsafe_struct_rust(&source);
            RpcResponse::ok(&report)
        }

        RpcRequest::CheckRustMirSafety { source } => {
            let report: MirSafetyReport = check_rust_mir_safety(&source);
            RpcResponse::ok(&report)
        }

        RpcRequest::VerifyProphecy { source } => {
            let report: ProphecyReport = verify_prophecy_rust(&source);
            RpcResponse::ok(&report)
        }

        RpcRequest::AnalyzeRustEffects { source, policy } => {
            let pol = policy.unwrap_or_default();
            let report: MirEffectReport = analyze_rust_effects_with_policy(&source, &pol);
            RpcResponse::ok(&report)
        }

        RpcRequest::VerifyRustFunctions { source, options } => {
            let opts = options.unwrap_or_default();
            let report: UnifiedRustReport = verify_rust_functions_with_options(&source, &opts);
            RpcResponse::ok(&report)
        }

        RpcRequest::ComputeInvalidation { prev, next } => {
            let plan: InvalidationPlan = compute_invalidation(&prev, &next);
            RpcResponse::ok(&plan)
        }

        RpcRequest::EmitRust {
            machine,
            module_name,
            no_std,
            provenance_laws,
        } => {
            let opts = EmitRsOptions {
                module_name,
                provenance_laws,
                no_std: no_std.unwrap_or(false),
            };
            match emit_rust(&machine, &opts) {
                Ok(res) => {
                    let res: EmitRsResult = res;
                    RpcResponse::ok(&res)
                }
                Err(e) => RpcResponse::err(e),
            }
        }

        RpcRequest::EmitC {
            machine,
            laws,
            prefix,
            provenance_laws,
            map_capacity,
            allow_unproven,
        } => {
            let mut opts = EmitCOptions {
                prefix,
                provenance_laws,
                allow_unproven: allow_unproven.unwrap_or(false),
                ..EmitCOptions::default()
            };
            if let Some(cap) = map_capacity {
                opts.map_capacity = cap.max(1);
            }
            match emit_c_with_laws(&machine, &laws, &opts) {
                Ok(res) => {
                    let res: EmitCResult = res;
                    RpcResponse::ok(&res)
                }
                Err(e) => RpcResponse::err(e),
            }
        }

        RpcRequest::EmitLean {
            doc,
            module_name,
            check_by,
        } => match from_interchange(&doc) {
            Ok((cert, _, _)) => {
                let opts = EmitLeanOptions {
                    module_name,
                    check_by,
                };
                match emit_lean_certificate(&cert, &opts) {
                    Ok(res) => {
                        let res: EmitLeanResult = res;
                        RpcResponse::ok(&res)
                    }
                    Err(e) => RpcResponse::err(e),
                }
            }
            Err(e) => RpcResponse::err(e.to_string()),
        },

        RpcRequest::EmitLeanHandoff {
            machine,
            id,
            defs,
            permitted_axioms,
            enable_nanoda,
            include_built_ins,
        } => {
            let opts = EmitLeanHandoffOptions {
                id,
                defs,
                permitted_axioms,
                enable_nanoda: enable_nanoda.unwrap_or(false),
                include_built_ins: include_built_ins.unwrap_or(false),
            };
            match emit_lean_handoff(&machine, &opts) {
                Ok(bundle) => {
                    let bundle: LeanHandoffBundle = bundle;
                    RpcResponse::ok(&bundle)
                }
                Err(e) => RpcResponse::err(e),
            }
        }
    }
}

// =================================================================================================
// Unit Tests
// =================================================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use gdp_wired_ir::{RuleBuilder, StepDef, min, when};
    use gdp_wired_solver::BvExpr;

    fn call_abi(req: &str) -> RpcResponse {
        let bytes = req.as_bytes();
        let mut out_len: usize = 0;
        let out_ptr = gdp_wired_call(bytes.as_ptr(), bytes.len(), &mut out_len as *mut usize);
        assert!(!out_ptr.is_null(), "gdp_wired_call returned null");
        assert!(out_len > 0, "gdp_wired_call wrote zero out_len");
        // SAFETY: `out_ptr` has `out_len` readable UTF-8 bytes allocated by `gdp_wired_alloc`.
        let text = unsafe {
            let slice = std::slice::from_raw_parts(out_ptr, out_len);
            std::str::from_utf8(slice).expect("valid utf-8").to_string()
        };
        gdp_wired_free(out_ptr, out_len);
        serde_json::from_str(&text).expect("valid RpcResponse JSON")
    }

    fn call_val(req: Value) -> RpcResponse {
        let raw = dispatch_json(&req.to_string());
        serde_json::from_str(&raw).expect("valid RpcResponse JSON")
    }

    fn budget_machine_and_law() -> (Machine, Law) {
        let mut r = RuleBuilder::new("budget");
        let b = r.param("b");
        let m = r.param("m");
        let c = r.input("c");
        let s = r.state("s", 0);
        r.set_state(&s, when(s.lt(&b), s.clone() + min(c, m.clone()), s.clone()));
        let law = r.law("bounded", s.at_most(b + m));
        (r.build(), law)
    }

    #[test]
    fn ffi_abi_alloc_free_call_and_error_guards() {
        // Alloc & free zero-length and non-zero buffers cleanly
        assert!(gdp_wired_alloc(0).is_null());
        gdp_wired_free(std::ptr::null_mut(), 0);
        let buf = gdp_wired_alloc(64);
        assert!(!buf.is_null());
        gdp_wired_free(buf, 64);

        // Null out_len returns null safely
        assert!(gdp_wired_call(std::ptr::null(), 0, std::ptr::null_mut()).is_null());

        // Null req_ptr with non-zero len returns JSON error safely
        let mut out_len = 0usize;
        let p = gdp_wired_call(std::ptr::null(), 5, &mut out_len);
        assert!(!p.is_null() && out_len > 0);
        let msg = unsafe { std::str::from_utf8(std::slice::from_raw_parts(p, out_len)).unwrap().to_string() };
        gdp_wired_free(p, out_len);
        let resp: RpcResponse = serde_json::from_str(&msg).unwrap();
        assert!(!resp.ok);
        assert!(resp.error.unwrap().contains("null request pointer"));

        // Invalid UTF-8 returns JSON error safely
        let bad_utf8 = [0xffu8, 0xfeu8];
        let p2 = gdp_wired_call(bad_utf8.as_ptr(), bad_utf8.len(), &mut out_len);
        let msg2 = unsafe { std::str::from_utf8(std::slice::from_raw_parts(p2, out_len)).unwrap().to_string() };
        gdp_wired_free(p2, out_len);
        let resp2: RpcResponse = serde_json::from_str(&msg2).unwrap();
        assert!(!resp2.ok);
        assert!(resp2.error.unwrap().contains("UTF-8"));

        // Version round-trip via raw C ABI
        let v = call_abi(r#"{"op":"version"}"#);
        assert!(v.ok);
        let res = v.result.unwrap();
        assert_eq!(res["version"], env!("CARGO_PKG_VERSION"));
        assert_eq!(res["version"], gdp_wired_workflows::GDP_WIRED_VERSION);
        assert_eq!(res["engine"], "rust");
        assert!(res["features"].as_array().unwrap().len() >= 10);
    }

    #[test]
    fn rpc_prove_laws_check_document_and_goals_of() {
        let (machine, law) = budget_machine_and_law();
        let resp = call_val(json!({
            "op": "prove_laws",
            "machine": machine,
            "laws": [law],
        }));
        assert!(resp.ok, "error: {:?}", resp.error);
        let res = resp.result.unwrap();
        assert_eq!(res["proven"], true);
        assert_eq!(res["checked"], true);
        let cert = res["certificate"].clone();
        assert_eq!(cert["kind"], "laws");

        // Verify certificate via check_document
        let chk = call_val(json!({ "op": "check_document", "doc": cert }));
        assert!(chk.ok);
        let rep = chk.result.unwrap();
        assert_eq!(rep["accepted"], true);
        assert_eq!(rep["kind"], "laws");

        // Extract goals_of and verify those goals via check_document too
        let goals = call_val(json!({ "op": "goals_of", "doc": cert }));
        assert!(goals.ok, "goals_of failed: {:?}", goals.error);
        let gdoc = goals.result.unwrap();
        assert_eq!(gdoc["kind"], "goals");
        let chk_goals = call_val(json!({ "op": "check_document", "doc": gdoc }));
        assert!(chk_goals.ok);
        assert_eq!(chk_goals.result.unwrap()["accepted"], true);
    }

    #[test]
    fn rpc_step_laws_k_induction_liveness_loop_and_fold() {
        let (machine, law) = budget_machine_and_law();
        // Step law: s never decreases
        let sl = StepLaw {
            name: "monotonic".into(),
            when: None,
            then: C::le(E::var("s"), E::var("s'")),
            forall: None,
            keys: None,
            steps: None,
        };
        let sr = call_val(json!({
            "op": "prove_step_laws",
            "machine": machine,
            "laws": [law],
            "step_laws": [sl],
        }));
        assert!(sr.ok);
        let sres = sr.result.unwrap();
        assert_eq!(sres["proven"], true);
        assert_eq!(sres["checked"], true);
        assert_eq!(sres["certificate"]["kind"], "stepLaws");

        // k-induction on a 2-phase toggle machine
        let mut kt = RuleBuilder::new("toggle2");
        let x = kt.state("x", 0);
        let y = kt.state("y", 0);
        kt.set_state(&x, when(x.eq_to(0), 1, 0));
        kt.set_state(&y, x.clone());
        let km = kt.build();
        let target = Law::new("bounded_y", C::le(E::var("y"), E::konst(1)));
        let kr = call_val(json!({
            "op": "prove_k_induction",
            "machine": km,
            "laws": [],
            "target": target,
            "max_k": 4,
        }));
        assert!(kr.ok);
        let kres = kr.result.unwrap();
        assert_eq!(kres["proven"], true);
        assert_eq!(kres["checked"], true);

        // Liveness: countdown x > 0 ~> x == 0
        let mut lr = RuleBuilder::new("countdown");
        let p = lr.param("p");
        let d = lr.input("d");
        let cnt = lr.state("cnt", p);
        lr.set_state(&cnt, when(d.gt(0), cnt.clone() - 1, cnt.clone()));
        let lm = lr.build();
        let mut req_map = IndexMap::new();
        req_map.insert("d".to_string(), E::konst(1));
        let lres = call_val(json!({
            "op": "prove_liveness",
            "machine": lm,
            "laws": [],
            "liveness": {
                "name": "reaches_zero",
                "from": C::le(E::konst(0), E::var("cnt")),
                "to": C::eq(E::var("cnt"), E::konst(0)),
                "rank": E::var("cnt"),
                "request": req_map,
            }
        }));
        assert!(lres.ok, "liveness err: {:?}", lres.error);
        assert_eq!(lres.result.unwrap()["proven"], true);

        // Loop without explicit rank (synthesizes via find_rank!)
        let mut state = IndexMap::new();
        state.insert("i".to_string(), E::var("n"));
        let mut body = IndexMap::new();
        body.insert("i".to_string(), E::sub(E::var("i"), E::konst(1)));
        let lp = Loop {
            name: "down".into(),
            params: vec!["n".into()],
            inputs: vec![],
            state,
            cond: C::lt(E::konst(0), E::var("i")),
            body,
            pre: None,
            assume: None,
        };
        let loop_res = call_val(json!({
            "op": "prove_loop",
            "loop_def": lp,
            "laws": [],
        }));
        assert!(loop_res.ok);
        let lval = loop_res.result.unwrap();
        assert_eq!(lval["proven"], true);
        assert!(lval["rank"].as_array().is_some_and(|a| !a.is_empty()));

        // Fold
        let mut leaf = IndexMap::new();
        leaf.insert("s".to_string(), E::konst(1));
        let mut node = IndexMap::new();
        node.insert(
            "s".to_string(),
            E::add(E::add(E::var("l_s"), E::var("r_s")), E::konst(1)),
        );
        let fold = Fold {
            name: "size".into(),
            params: vec![],
            inputs: vec![],
            leaf,
            node,
            pre: None,
            assume: None,
        };
        let fold_res = call_val(json!({
            "op": "prove_fold",
            "fold": fold,
            "laws": [Law::new("pos", C::le(E::konst(1), E::var("s")))],
        }));
        assert!(fold_res.ok);
        assert_eq!(fold_res.result.unwrap()["proven"], true);
    }

    #[test]
    fn rpc_workflows_infer_search_synth_audit_bounds_diff_migrate_conflicts_bv_safety_emit() {
        // 1. Infer laws on a machine needing helper `a == b` to prove `a <= cap`
        let mut ir = RuleBuilder::new("paired");
        let cap = ir.param("cap");
        let a = ir.state("a", 0);
        let b = ir.state("b", 0);
        ir.set_state(&a, when(b.lt(&cap), a.clone() + 1, a.clone()));
        ir.set_state(&b, when(b.lt(&cap), b.clone() + 1, b.clone()));
        let im = ir.build();
        let target = Law::new("a_le_cap", C::le(E::var("a"), E::var("cap")));
        let inf = call_val(json!({
            "op": "infer_laws",
            "machine": im,
            "laws": [target.clone()],
        }));
        assert!(inf.ok);
        let inf_v = inf.result.unwrap();
        assert_eq!(inf_v["proven"], true);
        assert!(!inf_v["laws"].as_array().unwrap().is_empty());

        // prove_laws with infer: true
        let pinf = call_val(json!({
            "op": "prove_laws",
            "machine": im,
            "laws": [target],
            "infer": true,
        }));
        assert!(pinf.ok);
        assert_eq!(pinf.result.unwrap()["proven"], true);

        // 2. Search + minimize on uncapped budget
        let mut ur = RuleBuilder::new("uncapped");
        let ub = ur.param("b");
        let um = ur.param("m");
        let uc = ur.input("c");
        let us = ur.state("s", 0);
        ur.set_state(&us, when(us.lt(&ub), us.clone() + uc, us.clone()));
        let ulaw = ur.law("bounded", us.at_most(ub + um));
        let umach = ur.build();
        let cex = call_val(json!({
            "op": "search_counterexample",
            "machine": umach,
            "law": ulaw,
            "minimize": true,
        }));
        assert!(cex.ok);
        assert!(cex.result.unwrap().is_object());

        // 3. Synthesize guard
        let mut dr = RuleBuilder::new("draft_budget");
        let db = dr.param("b");
        let dm = dr.param("m");
        let dc = dr.input("c");
        let ds = dr.state("s", 0);
        let allow = dr.flag("allow", gdp_wired_ir::Cond::yes());
        dr.set_state(&ds, when(allow, ds.clone() + min(dc, dm.clone()), ds.clone()));
        let dlaw = dr.law("bounded", ds.at_most(db + dm));
        let dm_built = dr.build();
        let syn = call_val(json!({
            "op": "synthesize_guard",
            "machine": dm_built,
            "flag": "allow",
            "laws": [dlaw],
            "reads": ["s", "b"],
            "check_weakest": true,
        }));
        assert!(syn.ok);
        let sv = syn.result.unwrap();
        assert_eq!(sv["proven"], true);
        assert_eq!(sv["weakest"], true);

        // 4. Audit + Bounds + Emit Rust
        let (bm, blaw) = budget_machine_and_law();
        let aud = call_val(json!({
            "op": "audit_machine",
            "machine": bm,
            "laws": [blaw.clone()],
        }));
        assert!(aud.ok);
        assert_eq!(aud.result.unwrap()["clean"], true);

        let bnd = call_val(json!({
            "op": "bounds_of",
            "machine": bm,
            "laws": [blaw.clone()],
            "target": E::var("s"),
            "basis_params": ["b", "m"],
            "direction": "upper",
        }));
        assert!(bnd.ok);
        let bv_rep = bnd.result.unwrap();
        assert_eq!(bv_rep["upper"]["proven"], true);
        assert_eq!(bv_rep["upper"]["tight"], true);

        let em = call_val(json!({
            "op": "emit_rust",
            "machine": bm,
            "module_name": "budget_mod",
            "no_std": true,
        }));
        assert!(em.ok);
        let ev = em.result.unwrap();
        let src = ev["source"].as_str().unwrap();
        assert!(src.contains("pub struct BudgetMod"));
        assert!(!src.contains("use std::"));
        assert!(ev["digest"].as_str().unwrap().starts_with("sha256:"));

        // 5. Diff machines
        let mk_gate = |name: &str, strict: bool| -> Machine {
            let mut st = IndexMap::new();
            st.insert("s".to_string(), E::konst(0));
            let mut flags = IndexMap::new();
            flags.insert(
                "ok".to_string(),
                if strict {
                    C::lt(E::var("s"), E::var("b"))
                } else {
                    C::le(E::var("s"), E::var("b"))
                },
            );
            let mut step_st = IndexMap::new();
            step_st.insert(
                "s".to_string(),
                E::ite(C::flag("ok"), E::add(E::var("s"), E::konst(1)), E::var("s")),
            );
            Machine {
                name: name.into(),
                params: vec!["b".into()],
                inputs: vec![],
                state: st,
                step: StepDef {
                    flags: Some(flags),
                    state: Some(step_st),
                    maps: None,
                },
                ..Machine::default()
            }
        };
        let diff = call_val(json!({
            "op": "diff_machines",
            "old_machine": mk_gate("old_g", false),
            "new_machine": mk_gate("new_g", true),
            "compare_flag_old": "ok",
            "compare_flag_new": "ok",
            "state_map": { "s": E::var("s") },
        }));
        assert!(diff.ok);
        assert_eq!(diff.result.unwrap()["classification"], "StrictlyTighter");

        // 6. Prove migration: used <= cap -> remaining = cap - used
        let v1 = mk_gate("v1_used", true);
        let mut v2_st = IndexMap::new();
        v2_st.insert("rem".to_string(), E::var("b"));
        let mut v2_step = IndexMap::new();
        v2_step.insert(
            "rem".to_string(),
            E::ite(
                C::lt(E::konst(0), E::var("rem")),
                E::sub(E::var("rem"), E::konst(1)),
                E::var("rem"),
            ),
        );
        let v2 = Machine {
            name: "v2_rem".into(),
            params: vec!["b".into()],
            inputs: vec![],
            state: v2_st,
            step: StepDef {
                flags: None,
                state: Some(v2_step),
                maps: None,
            },
            ..Machine::default()
        };
        let mig = call_val(json!({
            "op": "prove_migration",
            "v1": v1,
            "v2": v2,
            "v1_laws": [Law::new("v1_ok", C::le(E::var("s"), E::var("b")))],
            "v2_laws": [Law::new("v2_ok", C::le(E::var("rem"), E::var("b")))],
            "migrate": { "rem": E::sub(E::var("b"), E::var("s")) },
        }));
        assert!(mig.ok);
        assert_eq!(mig.result.unwrap()["proven"], true);

        // 7. Check conflicts
        let conf = call_val(json!({
            "op": "check_conflicts",
            "entries": [
                {
                    "name": "r1",
                    "machine": bm,
                    "laws": [blaw.clone()],
                },
                {
                    "name": "r2",
                    "machine": bm,
                    "laws": [blaw],
                }
            ]
        }));
        assert!(conf.ok);
        assert_eq!(conf.result.unwrap()["conflict_free"], true);

        // 8. Bit-vector RUP proof
        let x = BvExpr::u8_var("x");
        let y = BvExpr::u8_var("y");
        let claim = BvCond::eq(
            BvExpr::add(BvExpr::bit_and(x.clone(), y.clone()), BvExpr::bit_or(x.clone(), y.clone())),
            BvExpr::add(x, y),
        );
        let bvr = call_val(json!({
            "op": "prove_bv",
            "name": "bitwise_u8",
            "claim": claim,
            "check_traps": true,
        }));
        assert!(bvr.ok);
        assert_eq!(bvr.result.unwrap()["Proven"]["checked"], true);

        // 9. Rust unsafe safety check
        let safe_src = r#"
            fn peek(xs: &[u64], i: usize) -> u64 {
                if i < xs.len() {
                    unsafe { *xs.get_unchecked(i) }
                } else {
                    0
                }
            }
        "#;
        let srep = call_val(json!({
            "op": "check_rust_safety",
            "source": safe_src,
        }));
        assert!(srep.ok);
        assert_eq!(srep.result.unwrap()["all_proven"], true);

        // 10. RustHornBelt (now, fin) prophecy `&mut` borrow verification
        let prophecy_src = r#"
            /// ensures: (a.now >= b.now => result.now == a.now && a.fin == result.fin && b.fin == b.now)
            ///       && (a.now < b.now  => result.now == b.now && b.fin == result.fin && a.fin == a.now)
            pub fn pick_max<'a>(a: &'a mut u64, b: &'a mut u64) -> &'a mut u64 {
                if *a >= *b { a } else { b }
            }

            /// ensures: a.fin + b.fin == a.now + b.now + 1
            pub fn bump_max(a: &mut u64, b: &mut u64) {
                *pick_max(a, b) += 1;
            }
        "#;
        let prep = call_val(json!({
            "op": "verify_prophecy",
            "source": prophecy_src,
        }));
        assert!(prep.ok, "verify_prophecy failed: {:?}", prep.error);
        let pval = prep.result.unwrap();
        assert_eq!(pval["all_proven"], true);
        assert_eq!(pval["functions"].as_array().unwrap().len(), 2);

        // 11. Transitive MIR effect inference
        let eff_src = r#"
            /// effects: pure
            pub fn pure_add(a: u64, b: u64) -> u64 {
                a.saturating_add(b)
            }
        "#;
        let erep = call_val(json!({
            "op": "analyze_rust_effects",
            "source": eff_src,
        }));
        assert!(erep.ok, "analyze_rust_effects failed: {:?}", erep.error);
        assert_eq!(erep.result.unwrap()["all_clean"], true);

        // 12. Unified ordinary Rust function verification
        let fn_src = r#"
            /// requires: lo <= hi
            /// ensures: result >= lo && result <= hi
            pub fn clamp(x: u64, lo: u64, hi: u64) -> u64 {
                if x < lo { lo } else if x > hi { hi } else { x }
            }
        "#;
        let frep = call_val(json!({
            "op": "verify_rust_functions",
            "source": fn_src,
        }));
        assert!(frep.ok, "verify_rust_functions failed: {:?}", frep.error);
        assert_eq!(frep.result.unwrap()["all_proven"], true);

        // 13. Incremental dependency early cutoff
        let inv = call_val(json!({
            "op": "compute_invalidation",
            "prev": {
                "defs": {
                    "leaf": { "def_id": "leaf", "body_hash": "b1", "contract_hash": "c1", "effect_hash": "e1", "callees": [] },
                    "caller": { "def_id": "caller", "body_hash": "cb1", "contract_hash": "cc1", "effect_hash": "ce1", "callees": ["leaf"] }
                }
            },
            "next": {
                "defs": {
                    "leaf": { "def_id": "leaf", "body_hash": "b2", "contract_hash": "c1", "effect_hash": "e1", "callees": [] },
                    "caller": { "def_id": "caller", "body_hash": "cb1", "contract_hash": "cc1", "effect_hash": "ce1", "callees": ["leaf"] }
                }
            }
        }));
        assert!(inv.ok, "compute_invalidation failed: {:?}", inv.error);
        let iv = inv.result.unwrap();
        assert_eq!(iv["dirty_defs"], json!(["leaf"]));
        assert_eq!(iv["cutoff_defs"], json!(["leaf"]));
        assert_eq!(iv["clean_defs"], json!(["caller"]));
    }

    #[test]
    fn ffi_prove_decision_and_emit_c() {
        use gdp_wired_ir::{DirectFn, FnDef};

        // 1. Stateless decision with inputs & flags (returns Interchange `goals` certificate)
        let mut flags = IndexMap::new();
        flags.insert(
            "allow".to_string(),
            C::and(vec![
                C::le(E::var("role"), E::konst(2)),
                C::eq(E::var("role"), E::konst(2)),
            ]),
        );
        let m_flags = Machine {
            name: "role_gate".to_string(),
            params: vec![],
            inputs: vec!["role".to_string()],
            state: IndexMap::new(),
            step: StepDef {
                flags: Some(flags),
                state: None,
                maps: None,
            },
            assume: Some(C::le(E::var("role"), E::konst(2))),
            ..Machine::default()
        };
        let l_flags = vec![Law::new(
            "only_admin_allowed",
            C::implies(C::flag("allow"), C::eq(E::var("role"), E::konst(2))),
        )];
        let r1 = call_val(json!({
            "op": "prove_decision",
            "machine": m_flags,
            "laws": l_flags,
        }));
        assert!(r1.ok, "prove_decision (flags) failed: {:?}", r1.error);
        let v1 = r1.result.unwrap();
        assert_eq!(v1["proven"], true);
        assert_eq!(v1["checked"], true);
        let cert1 = v1["certificate"].clone();
        assert_eq!(cert1["kind"], "goals");
        let chk1 = call_val(json!({ "op": "check_document", "doc": cert1 }));
        assert!(chk1.ok && chk1.result.unwrap()["accepted"] == true);

        // 2. gdp_fun!-style decision with DirectFn::Div + DirectFn::Mod (returns `laws` cert)
        let mut fns = IndexMap::new();
        fns.insert(
            "__div_4".to_string(),
            FnDef {
                js: "(x) => Math.floor(x / 4)".to_string(),
                lean: None,
                recur: None,
                arity: Some(1),
                call: None,
                direct: Some(Box::new(DirectFn::Div { divisor: 4 })),
            },
        );
        fns.insert(
            "__mod_4".to_string(),
            FnDef {
                js: "(x) => x % 4".to_string(),
                lean: None,
                recur: None,
                arity: Some(1),
                call: None,
                direct: Some(Box::new(DirectFn::Mod { divisor: 4 })),
            },
        );
        let mut state = IndexMap::new();
        state.insert("q".to_string(), E::get("__div_4", E::var("x")));
        state.insert("r".to_string(), E::get("__mod_4", E::var("x")));
        let facts = vec![
            Law::forall(
                "__mod_4: euclid",
                "x$m",
                C::eq(
                    E::var("x$m"),
                    E::add(
                        E::mul(4, E::get("__div_4", E::var("x$m"))),
                        E::get("__mod_4", E::var("x$m")),
                    ),
                ),
            ),
            Law::forall(
                "__mod_4: bound",
                "x$m",
                C::lt(E::get("__mod_4", E::var("x$m")), E::konst(4)),
            ),
        ];
        let m_divmod = Machine {
            name: "divmod4".to_string(),
            params: vec!["x".to_string()],
            inputs: vec![],
            state,
            fns: Some(fns),
            facts: Some(facts),
            ..Machine::default()
        };
        let l_divmod = vec![
            Law::new(
                "reconstruct",
                C::eq(E::add(E::mul(4, E::var("q")), E::var("r")), E::var("x")),
            ),
            Law::new("rem_lt_4", C::lt(E::var("r"), E::konst(4))),
        ];
        let r2 = call_val(json!({
            "op": "prove_decision",
            "machine": m_divmod,
            "laws": l_divmod,
        }));
        assert!(r2.ok, "prove_decision (div/mod) failed: {:?}", r2.error);
        let v2 = r2.result.unwrap();
        assert_eq!(v2["proven"], true);
        assert_eq!(v2["checked"], true);
        let cert2 = v2["certificate"].clone();
        assert!(
            cert2["kind"] == "laws" || cert2["kind"] == "goals",
            "expected laws or goals cert, got {:?}",
            cert2["kind"]
        );
        let lowered = call_val(json!({ "op": "goals_of", "doc": cert2 }));
        assert!(lowered.ok, "goals_of(divmod) failed: {:?}", lowered.error);
        let lowered_doc = lowered.result.unwrap();
        assert_eq!(lowered_doc["kind"], "goals");
        let chk2 = call_val(json!({ "op": "check_document", "doc": lowered_doc }));
        assert!(chk2.ok && chk2.result.unwrap()["accepted"] == true);

        // 3. Refuted decision returns sat + witness
        let bad_law = vec![Law::new("bad_rem", C::lt(E::var("r"), E::konst(3)))];
        let r3 = call_val(json!({
            "op": "prove_decision",
            "machine": m_divmod,
            "laws": bad_law,
        }));
        assert!(r3.ok);
        let v3 = r3.result.unwrap();
        assert_eq!(v3["proven"], false);
        assert_eq!(v3["stuck"], "sat");
        assert!(v3["witness"].is_object());

        // 4. emit_c RPC (proven succeeds; unproven refused unless allow_unproven)
        let (m_budget, l_budget) = budget_machine_and_law();
        let ec_ok = call_val(json!({
            "op": "emit_c",
            "machine": m_budget,
            "laws": [l_budget.clone()],
            "prefix": "ffi_budget",
            "provenance_laws": [["bounded", true, true]],
        }));
        assert!(ec_ok.ok, "emit_c failed: {:?}", ec_ok.error);
        let ec_val = ec_ok.result.unwrap();
        assert_eq!(ec_val["all_proven"], true);
        assert_eq!(ec_val["prefix"], "ffi_budget");
        assert!(ec_val["source"].as_str().unwrap().contains("ffi_budget_step"));

        let ec_refused = call_val(json!({
            "op": "emit_c",
            "machine": m_budget,
            "laws": [l_budget],
            "provenance_laws": [["bounded", false, false]],
        }));
        assert!(!ec_refused.ok);
        assert!(ec_refused.error.unwrap().contains("refusing to emit unproven"));

        // 5. emit_lean RPC from verified certificate
        let el = call_val(json!({
            "op": "emit_lean",
            "doc": cert2,
            "module_name": "DivMod4Lean",
        }));
        assert!(el.ok, "emit_lean failed: {:?}", el.error);
        let elv = el.result.unwrap();
        assert_eq!(elv["all_proven"], true);
        assert_eq!(elv["module_name"], "DivMod4Lean");
        assert!(elv["source"].as_str().unwrap().contains("by decide +kernel"));

        // 6. emit_lean_handoff RPC for custom fn fact
        let mut hfns = IndexMap::new();
        hfns.insert(
            "fee".to_string(),
            FnDef {
                js: "(x) => Math.floor(x / 10)".to_string(),
                lean: Some("fun x => x / 10".to_string()),
                recur: None,
                arity: Some(1),
                call: None,
                direct: None,
            },
        );
        let hm = Machine {
            name: "fee_handoff_m".to_string(),
            fns: Some(hfns),
            facts: Some(vec![Law::forall(
                "fee_le_x",
                "x",
                C::le(E::get("fee", E::var("x")), E::var("x")),
            )]),
            ..Machine::default()
        };
        let eh = call_val(json!({
            "op": "emit_lean_handoff",
            "machine": hm,
            "id": "fee_ffi",
        }));
        assert!(eh.ok, "emit_lean_handoff failed: {:?}", eh.error);
        let ehv = eh.result.unwrap();
        assert_eq!(ehv["schema"], "gdp-wired/lean-handoff/v1");
        assert!(ehv["spec_lean"].as_str().unwrap().contains("GdpHandoffSpec"));
    }
}
