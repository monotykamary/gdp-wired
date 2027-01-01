//! Top-level Rust facade crate for `gdp-wired`.
//!
//! `gdp-wired` combines an untrusted arithmetic/BV/discovery prover stack with a small,
//! independently auditable trusted proof checker (`gdp-wired-kernel`), native Rust proc-macro
//! DSLs (`gdp_rule!`, `gdp_fun!`, `gdp_chart!`, `#[derive(GdpChoice)]`), zero-cost lifetime-branded
//! Ghosts of Departed Proofs (`Guard`, `Gate`, `Proof`, `Named`), runtime `PolicyShield`s,
//! beyond-Cedar authorization & unsafe-Rust safety verification, and unified `TrustReport`s.
//!
//! # Quick start
//!
//! Import [`prelude`] for the ergonomic essentials and default prover-wired helpers:
//!
//! ```no_run
//! use gdp_wired::prelude::*;
//! ```

#![allow(clippy::result_large_err)]

// =================================================================================================
// Sub-crate re-exports
// =================================================================================================

pub use gdp_wired_discover as discover;
pub use gdp_wired_gdp as gdp;
pub use gdp_wired_interchange as interchange;
pub use gdp_wired_ir as ir;
pub use gdp_wired_kernel as kernel;
pub use gdp_wired_macros as macros;
pub use gdp_wired_solver as solver;
pub use gdp_wired_workflows as workflows;

// =================================================================================================
// Core IR, builder, evaluator, and search re-exports
// =================================================================================================

pub use gdp_wired_ir::{
    all, allowed, any, eval_c, eval_e, eval_law, init_state, max, min, not, search, step_state,
    when, when_dec, when_int, when_variant, C, Cond, Counterexample, DecimalTerm, E, Env,
    Fairness, FixedWordTerm, Helpful, IntTerm, Law, Liveness, Loop, Machine, MapRef, OverflowMode,
    Recur, Request, RoundingMode, RuleBuilder, State, StepLaw, Term, VariantTerm, Verdict,
    WorkBudget,
};

// =================================================================================================
// Native Rust proc-macro DSL re-exports
// =================================================================================================

pub use gdp_wired_macros::{gdp_chart, gdp_fun, gdp_rule, GdpChoice, GdpVariant};

// =================================================================================================
// Zero-cost Ghosts of Departed Proofs (GDP) re-exports
// =================================================================================================

pub use gdp_wired_gdp::{
    define_proof, name, name2, name3, Brand, Gate, GhostCell, GhostToken, Guard, Named, Proof,
    ProofTag, Prover, Unproven,
};

// =================================================================================================
// Kernel, interchange, solver, discover, and workflow re-exports
// =================================================================================================

pub use gdp_wired_discover::{
    find_bounded_run, find_never_ends, find_rank, infer_laws, machine_to_cyclic, minimize_run,
    prove_cyclic, prove_k_induction, prove_k_induction_with_k, prove_with_inference, BmcOptions,
    BoundedRun, InferOptions, Inferred,
};
pub use gdp_wired_interchange::{check_document, from_interchange, to_interchange, Certificate};
pub use gdp_wired_kernel::{check_laws, check_rup, check_step_laws, refuse_cyclic};
pub use gdp_wired_solver::{BvCond, BvExpr, BvVerdict, ProveOptions};
pub use gdp_wired_workflows::{
    agree_laws, agreement, always_allows_obligation, analyze_mir_effects, analyze_rust_effects,
    analyze_rust_effects_with_policy, arc_refcount_protocol, audit_rule, bounds_of,
    bv_safety_assumptions, check_conflicts, check_law_mutations, check_mir_text,
    check_mir_text_with_options, check_policy_obligation_at, check_rust_bv_safety,
    check_rust_bv_safety_with_budget, check_rust_loop_safety, check_rust_mir_safety,
    check_rust_mir_safety_with_options, check_rust_safety, check_rust_safety_with,
    compute_invalidation, concurrent_protocol_assumptions, conform_trace, derive_machine_mutants,
    diff_rules, disjointness_obligation, effect_mir_assumptions, emit_c, emit_c_with_laws,
    emit_lean_certificate, emit_lean_goals, emit_lean_handoff, emit_lean_machine,
    emit_mir_for_rust_source, emit_rust, equivalence_obligation, extract_rust_bv_obligations,
    extract_rust_fn_metadata, extract_rust_safety_obligations, fin_var, format_trace_report,
    hash_bv_claim, hash_goal, hash_machine_laws, hash_machine_step_laws, hash_str,
    init_slot_machine, interleave, isolation, loop_safety_assumptions, mir_safety_assumptions,
    never_allows_obligation, noninterference, now_var, once_lock_protocol,
    power_of_two_mask_bv_claim, product, prophecy_assumptions, prove_contract,
    prove_leads_to_for_all, prove_machine_laws, prove_machine_steps, prove_migration,
    prove_qf_goal, prove_qf_goal_fast, prove_refinement, prove_two_runs, prove_with_contracts,
    red_team, refinement, repair_rule, replace_flag, ring_buffer_machine,
    rust_fn_verify_assumptions, rwlock_protocol, side, side_law, slab_machine,
    slice_bounds_machine, small_vec_machine, spsc_ring_protocol, steps, struct_safety_assumptions,
    subsumption_obligation, synthesize_guard, synthesize_guard_with_steps, try_fast_discharge_goal,
    two_request_noninterference_obligation, two_runs, verify_concurrent_protocol,
    verify_policy_obligation, verify_power_of_two_mask_bv, verify_prophecy_function,
    verify_prophecy_module, verify_prophecy_rust, verify_rust_file, verify_rust_files,
    verify_rust_functions, verify_rust_functions_incremental, verify_rust_functions_with_options,
    verify_slab_machine, verify_small_vec_machine, verify_unsafe_struct_rust, AuditReport,
    BoundDirection, BoundsReport, BvSafetyExtraction, BvSafetyKind, BvSafetyReport, BvSafetySite,
    BvSiteCheckResult, BvSiteStatus, CacheMode, CacheStats, CachedBvOutcome, CachedGoalOutcome,
    CachedKind, CachedObligation, CachedVerdictOutcome, CheckConflictsOptions, CheckedSlice,
    ClaimBoundary, ConcurrentProtocolReport, ConcurrentProtocolSpec, ConflictReport, Contract,
    ContractCertificate, DefRecord, DepGraph, DiffKind, DiffOptions, DiffRulesResult, EffectKind,
    EffectPolicy, EffectViolation, EffectWitness, EmitCOptions, EmitCResult,
    EmitLeanHandoffOptions, EmitLeanOptions, EmitLeanResult, EmitRsOptions, EmitRsResult,
    EntityDag, EntitySchema, ExtractedFnMeta, ExtremalBound, FastDischargeKind, FastDomainResult,
    FastRingBuffer, FnEffectSummary, FnVerificationSummary, HasSpace, InBounds,
    IncrementalRustReport, InitSlot, InterleaveOptions, InvalidationPlan, KeyedLivenessSpec,
    LeanHandoffBundle, LoopObligationResult, LoopSafetyReport, LoopSiteKind, MachineEntry, MachineMutant,
    MigrationOptions, MigrationResult, MirCheckOptions, MirEffectReport, MirSafetyReport,
    MirSafetySite, MirSiteKind, MirSiteResult, MutableHierarchyBuilder, MutableHierarchySpec,
    MutantKind, MutantOutcome, MutateOptions, MutationReport, NonEmpty, ObligationStatus,
    ObligationTier, PolicyRule, PolicyShield, PolicySpec, PowerOfTwoRingBuffer, ProductOptions,
    ProofCache, ProphecyBoolExpr, ProphecyBorrow, ProphecyCallArg, ProphecyContract,
    ProphecyFieldKind, ProphecyFnReport, ProphecyFnSpec, ProphecyFunction, ProphecyObligationKind,
    ProphecyObligationResult, ProphecyParam, ProphecyParamKind, ProphecyReport, ProphecyReturn,
    ProphecyStatus, ProphecyStmt, ProphecyValExpr, RedTeamAttack, RedTeamReport, RefinementOptions,
    RefinementSpec, RefusalPolicy, RingBuffer, RustFnVerifyOptions, SafetyReport, SafetySiteKind,
    ShieldDenied, ShieldError, ShieldInitError, ShieldSnapshot, SiteStatus, SliceInBounds,
    SlotInitialized, SlotPhase, StructObligationKind, StructObligationResult,
    SynthesizeGuardOptions, SynthesizeGuardResult, ThreatSummary, TraceConformanceReport,
    TraceEntry, TreeError, TreeHierarchy, TreeIndex, TrustEntry, TrustReport, TwoRunSpec,
    TwoRunsOptions, UnifiedObligation, UnifiedRustReport, UnsafeStructReport, VerifiedSlab,
    VerifiedSmallVec, PROOF_CACHE_SCHEMA_VERSION, RESULT_FIN_VAR, RESULT_NOW_VAR, RESULT_VAR,
};

// =================================================================================================
// Default prover-wired convenience functions
// =================================================================================================

/// Prove inductive invariant `laws` on `m` using default [`ProveOptions`] and verify the proof
/// inside `gdp-wired-kernel`.
pub fn prove_rule(m: &Machine, laws: &[Law]) -> Verdict {
    let mut opts = ProveOptions::default();
    gdp_wired_solver::prove_laws(m, laws, &mut opts)
}

/// Prove invariant `laws` on `m`, trying direct 1-induction first and automatically falling back
/// to Houdini helper-invariant inference (`infer_laws`) if stuck.
///
/// Every `proven && checked` verdict is verified by `gdp-wired-kernel`.
pub fn prove_rule_auto(m: &Machine, laws: &[Law]) -> Verdict {
    let opts = InferOptions::default();
    gdp_wired_discover::prove_with_inference(m, laws, &opts)
}

/// Prove inductive `laws` together with 1-step or k-step `step_laws` on `m`, verified by
/// `gdp-wired-kernel`.
pub fn prove_steps(m: &Machine, laws: &[Law], step_laws: &[StepLaw]) -> Verdict {
    let mut opts = ProveOptions::default();
    gdp_wired_solver::prove_step_laws(m, laws, step_laws, &mut opts)
}

/// Prove stateless decision laws on `m` (supporting both `gdp_fun!` machines and stateless
/// flag/input decision machines), verified by `gdp-wired-kernel`.
pub fn prove_decision(m: &Machine, laws: &[Law]) -> Verdict {
    let mut opts = ProveOptions::default();
    gdp_wired_solver::prove_decision(m, laws, &mut opts)
}

/// Prove a weak- or strong-fairness [`Liveness`] property on `m`, verified by `gdp-wired-kernel`.
pub fn prove_liveness(m: &Machine, laws: &[Law], liveness: &Liveness) -> Verdict {
    let mut opts = ProveOptions::default();
    gdp_wired_solver::prove_liveness(m, laws, liveness, &mut opts)
}

/// Synthesize and kernel-verify (`gdp_wired_kernel::check_recur`) a recurrent-set nontermination
/// certificate [`Recur`] proving loop `lp` can run forever.
pub fn prove_never_ends(lp: &Loop) -> Option<Recur> {
    let mut opts = ProveOptions::default();
    gdp_wired_discover::find_never_ends(lp, &mut opts)
}

/// Prove a fixed-width bit-vector claim [`BvCond`] via Tseitin bit-blasting and RUP-certifying
/// CDCL SAT, independently verified by `gdp_wired_kernel::rup::check_rup`.
pub fn prove_bv(name: &str, claim: &BvCond, check_traps: bool) -> BvVerdict {
    let mut budget = ProveOptions::default().budget;
    gdp_wired_solver::prove_bv_law(name, claim, check_traps, &mut budget)
}

/// Prove `laws` for a stateless decision machine and construct a zero-cost [`Guard<Tag>`] wired
/// directly to `gdp-wired-solver` + `gdp-wired-kernel`.
///
/// Delegates to `gdp_wired_solver::prove_decision`, which runs `prove_laws` directly for standard
/// machines and also handles stateless flag/input decision guards.
pub fn guard<Tag: ProofTag>(
    prover: Prover<Tag>,
    m: Machine,
    flag: impl Into<String>,
    params: Env,
    laws: Vec<Law>,
) -> Result<Guard<Tag>, Unproven> {
    Guard::new(prover, m, flag, params, laws, |machine, ls| {
        let mut opts = ProveOptions::default();
        gdp_wired_solver::prove_decision(machine, ls, &mut opts)
    })
}

/// Prove `laws` and `step_laws` for a stateful machine and construct a zero-cost [`Gate<Tag>`]
/// wired directly to `gdp_wired_solver::prove_step_laws` + `gdp-wired-kernel`.
#[allow(clippy::too_many_arguments)]
pub fn gate<Tag: ProofTag>(
    prover: Prover<Tag>,
    m: Machine,
    flag: impl Into<String>,
    params: Env,
    laws: Vec<Law>,
    step_laws: Vec<StepLaw>,
    initial_state: Option<State>,
) -> Result<Gate<Tag>, Unproven> {
    Gate::new(
        prover,
        m,
        flag,
        params,
        laws,
        step_laws,
        initial_state,
        |machine, ls, sls| {
            let mut opts = ProveOptions::default();
            gdp_wired_solver::prove_step_laws(machine, ls, sls, &mut opts)
        },
    )
}

/// Prove `laws` and `step_laws` and construct a fail-closed runtime [`PolicyShield`] wired
/// directly to `gdp_wired_solver::prove_step_laws` + `gdp-wired-kernel`.
pub fn shield(
    m: Machine,
    params: Env,
    laws: Vec<Law>,
    step_laws: Vec<StepLaw>,
) -> Result<PolicyShield, ShieldInitError> {
    PolicyShield::new(m, params, laws, step_laws, |machine, ls, sls| {
        let mut opts = ProveOptions::default();
        gdp_wired_solver::prove_step_laws(machine, ls, sls, &mut opts)
    })
}

// =================================================================================================
// Ergonomic prelude
// =================================================================================================

/// Batteries-included prelude importing the core IR, DSL macros, zero-cost GDP primitives,
/// default prover-wired convenience functions, workflows, and verification types.
pub mod prelude {
    pub use crate::{
        // Core IR & builders
        all, allowed, any, eval_c, eval_e, eval_law, init_state, max, min, not, search,
        step_state, when, when_dec, when_int, when_variant, C, Cond, Counterexample, DecimalTerm,
        E, Env, Fairness, FixedWordTerm, Helpful, IntTerm, Law, Liveness, Loop, Machine, MapRef,
        OverflowMode, Recur, Request, RoundingMode, RuleBuilder, State, StepLaw, Term,
        VariantTerm, Verdict, WorkBudget,
        // Proc-macro DSLs
        gdp_chart, gdp_fun, gdp_rule, GdpChoice, GdpVariant,
        // Zero-cost GDP
        define_proof, gate, guard, name, name2, name3, Brand, Gate, GhostCell, GhostToken, Guard,
        Named, Proof, ProofTag, Prover, Unproven,
        // Default prover-wired entry points
        prove_bv, prove_decision, prove_liveness, prove_never_ends, prove_rule, prove_rule_auto,
        prove_steps, shield,
        // Solver & BV types
        BvCond, BvExpr, BvVerdict, ProveOptions,
        // Kernel & interchange
        check_document, check_laws, check_rup, check_step_laws, from_interchange, refuse_cyclic,
        to_interchange, Certificate,
        // Discovery
        find_bounded_run, find_never_ends, find_rank, infer_laws, machine_to_cyclic, minimize_run,
        prove_cyclic, prove_k_induction, prove_k_induction_with_k, prove_with_inference,
        BmcOptions, BoundedRun, InferOptions, Inferred,
        // Runtime PolicyShield & TrustReport
        red_team, ClaimBoundary, PolicyShield, RedTeamAttack, RedTeamReport, ShieldDenied,
        ShieldError, ShieldInitError, ShieldSnapshot, ThreatSummary, TraceEntry, TrustEntry,
        TrustReport,
        // RustHornBelt (now, fin) prophecy-variable `&mut` borrow verification
        fin_var, now_var, prophecy_assumptions, verify_prophecy_function, verify_prophecy_module,
        verify_prophecy_rust, ProphecyBoolExpr, ProphecyBorrow, ProphecyCallArg, ProphecyContract,
        ProphecyFieldKind, ProphecyFnReport, ProphecyFnSpec, ProphecyFunction,
        ProphecyObligationKind, ProphecyObligationResult, ProphecyParam, ProphecyParamKind,
        ProphecyReport, ProphecyReturn, ProphecyStatus, ProphecyStmt, ProphecyValExpr,
        RESULT_FIN_VAR, RESULT_NOW_VAR, RESULT_VAR,
        // Synthesis, evolution, contracts, conflicts, inspection, liveness, traces, codegen,
        // relational hyperproperties, composition, and mutation testing
        agree_laws, agreement, audit_rule, bounds_of, check_conflicts, check_law_mutations,
        conform_trace, derive_machine_mutants, diff_rules, emit_c, emit_c_with_laws,
        emit_lean_certificate, emit_lean_goals, emit_lean_handoff, emit_lean_machine, emit_rust,
        format_trace_report, interleave, isolation, noninterference, product, prove_contract,
        prove_leads_to_for_all, prove_migration, prove_refinement, prove_two_runs,
        prove_with_contracts, refinement, repair_rule, replace_flag, side, side_law,
        steps, synthesize_guard, synthesize_guard_with_steps, two_runs, AuditReport,
        BoundDirection, BoundsReport, CheckConflictsOptions, ConflictReport, Contract,
        ContractCertificate, DiffKind, DiffOptions, DiffRulesResult, EmitCOptions, EmitCResult,
        EmitLeanHandoffOptions, EmitLeanOptions, EmitLeanResult, EmitRsOptions, EmitRsResult,
        ExtremalBound, InterleaveOptions, KeyedLivenessSpec, LeanHandoffBundle, MachineEntry, MachineMutant, MigrationOptions, MigrationResult, MutantKind, MutantOutcome,
        MutateOptions, MutationReport, ProductOptions, RefinementOptions, RefinementSpec,
        RefusalPolicy, SynthesizeGuardOptions, SynthesizeGuardResult, TraceConformanceReport,
        TwoRunSpec, TwoRunsOptions,
        // Beyond-Cedar hierarchies & authorization
        always_allows_obligation, check_policy_obligation_at, disjointness_obligation,
        equivalence_obligation, never_allows_obligation, prove_machine_laws, prove_machine_steps,
        prove_qf_goal, subsumption_obligation, two_request_noninterference_obligation,
        verify_policy_obligation, EntityDag, EntitySchema, MutableHierarchyBuilder,
        MutableHierarchySpec, PolicyRule, PolicySpec, TreeError, TreeHierarchy, TreeIndex,
        // Proof-carrying unsafe Rust, Stage-1/Stage-2 MIR, BV+RUP, Loops, Structs & Concurrency
        arc_refcount_protocol, bv_safety_assumptions, check_mir_text, check_mir_text_with_options,
        check_rust_bv_safety, check_rust_bv_safety_with_budget, check_rust_loop_safety,
        check_rust_mir_safety, check_rust_mir_safety_with_options, check_rust_safety,
        check_rust_safety_with, concurrent_protocol_assumptions, emit_mir_for_rust_source,
        extract_rust_bv_obligations, extract_rust_safety_obligations, init_slot_machine,
        loop_safety_assumptions, mir_safety_assumptions, once_lock_protocol,
        power_of_two_mask_bv_claim, ring_buffer_machine, rwlock_protocol, slab_machine,
        slice_bounds_machine, small_vec_machine, spsc_ring_protocol, struct_safety_assumptions,
        verify_concurrent_protocol, verify_power_of_two_mask_bv, verify_slab_machine,
        verify_small_vec_machine, verify_unsafe_struct_rust, BvSafetyExtraction, BvSafetyKind,
        BvSafetyReport, BvSafetySite, BvSiteCheckResult, BvSiteStatus, CheckedSlice,
        ConcurrentProtocolReport, ConcurrentProtocolSpec, FastRingBuffer, HasSpace, InBounds,
        InitSlot, LoopObligationResult, LoopSafetyReport, LoopSiteKind, MirCheckOptions,
        MirSafetyReport, MirSafetySite, MirSiteKind, MirSiteResult, NonEmpty,
        PowerOfTwoRingBuffer, RingBuffer, SafetyReport, SafetySiteKind, SiteStatus, SliceInBounds,
        SlotInitialized, SlotPhase, StructObligationKind, StructObligationResult,
        UnsafeStructReport, VerifiedSlab, VerifiedSmallVec,
        // Unified Proof-Aware Ordinary Rust Functions, MIR Effect Inference, Fast Domain & Proof Cache
        analyze_mir_effects, analyze_rust_effects, analyze_rust_effects_with_policy,
        compute_invalidation, effect_mir_assumptions, extract_rust_fn_metadata, hash_bv_claim,
        hash_goal, hash_machine_laws, hash_machine_step_laws, hash_str, prove_qf_goal_fast,
        rust_fn_verify_assumptions, try_fast_discharge_goal, verify_rust_file, verify_rust_files,
        verify_rust_functions, verify_rust_functions_incremental,
        verify_rust_functions_with_options, CacheMode, CacheStats, CachedBvOutcome,
        CachedGoalOutcome, CachedKind, CachedObligation, CachedVerdictOutcome, DefRecord, DepGraph,
        EffectKind, EffectPolicy, EffectViolation, EffectWitness, ExtractedFnMeta,
        FastDischargeKind, FastDomainResult, FnEffectSummary, FnVerificationSummary,
        IncrementalRustReport, InvalidationPlan, MirEffectReport, ObligationStatus, ObligationTier,
        ProofCache, RustFnVerifyOptions, UnifiedObligation, UnifiedRustReport,
        PROOF_CACHE_SCHEMA_VERSION,
    };
}
