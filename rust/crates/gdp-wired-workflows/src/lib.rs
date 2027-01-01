//! High-level workflows: standalone Rust emitter (`emit_rs`), runtime policy shield (`shield`),
//! offline JSONL trace conformance (`trace`), hierarchical statecharts (`chart`), relational
//! tables (`tables`), quorum & BFT pigeonhole theories (`quorum`), beyond-Cedar entity
//! hierarchies & stateful authorization (`authz`), proof-carrying `unsafe` Rust boundaries &
//! Stage-1 safety extraction (`unsafe_safety`), and Wave 2 extensions (`synth`, `evolve`,
//! `contracts`, `conflicts`, `inspect`, `keyed_live`).

pub use gdp_wired_discover::*;

pub mod authz;
pub mod chart;
pub mod compose;
pub mod conflicts;
pub mod contracts;
pub mod effect_ftlc;
pub mod effect_mir;
pub mod emit_c;
pub mod emit_lean;
pub mod emit_rs;
pub mod evolve;
pub mod fast_domain;
pub mod fast_primitives;
pub mod inspect;
pub mod keyed_live;
pub mod mutate;
pub mod ordered_book;
pub mod proof_cache;
pub mod prophecy;
pub mod quorum;
pub mod relational;
pub mod rust_fn_verify;
pub mod shield;
pub mod synth;
pub mod tables;
pub mod trace;
pub mod trust_report;
pub mod unsafe_bv;
pub mod unsafe_concurrency;
pub mod unsafe_loops_and_structs;
pub mod unsafe_mir;
pub mod unsafe_safety;

pub use authz::{
    EntityDag, EntitySchema, MutableHierarchyBuilder, MutableHierarchyMode, MutableHierarchySpec,
    OP_ADD_EDGE, OP_GRANT, OP_REVOKE, OP_SPEND, PolicyRule, PolicySpec, QuotaConfig, TreeError,
    TreeHierarchy, TreeIndex, always_allows_obligation, check_policy_obligation_at,
    disjointness_obligation, equivalence_obligation, never_allows_obligation, prove_machine_laws,
    prove_machine_steps, prove_qf_goal, subsumption_obligation,
    two_request_noninterference_obligation, verify_policy_obligation,
};
pub use chart::{ChartBuilder, ChartInfo};
pub use compose::{
    InterleaveOptions, ProductOptions, RefinementOptions, RefinementSpec, agree_laws, interleave,
    product, prove_refinement, refinement, rename_c, rename_e, side, side_law, steps,
};
pub use conflicts::{
    CheckConflictsOptions, ConflictReport, CrossDeadFlagConflict, DecisionConflict,
    InterferenceConflict, MachineEntry, SatisfiabilityConflict, SatisfiabilityConflictKind,
    SchemaConflict, SchemaConflictKind, check_conflicts,
};
pub use contracts::{Contract, ContractCertificate, prove_contract, prove_with_contracts};
pub use effect_ftlc::{
    FtlcAnalyzeOptions, FtlcEffectKind, FtlcEffectPolicy, FtlcEffectReport, FtlcEffectViolation,
    FtlcEffectWitness, FtlcFactCall, FtlcFactFunction, FtlcFactInlined, FtlcFactSite,
    FtlcFactsDocument, FtlcFnEffectSummary, analyze_c_effects_with_ftlc, analyze_ftlc_facts_doc,
    analyze_ftlc_facts_json, analyze_ftlc_facts_json_with_policy, effect_ftlc_assumptions,
    parse_ftlc_facts_json,
};
pub use effect_mir::{
    EffectKind, EffectPolicy, EffectViolation, EffectWitness, FnEffectSummary, MirEffectReport,
    analyze_mir_effects, analyze_rust_effects, analyze_rust_effects_with_policy,
    effect_mir_assumptions,
};
pub use emit_c::{EmitCOptions, EmitCResult, emit_c, emit_c_with_laws};
pub use emit_lean::{
    EmitLeanHandoffOptions, EmitLeanOptions, EmitLeanResult, LEAN_HANDOFF_SCHEMA, LEAN_VERSION,
    LeanHandoffBundle, STANDARD_PERMITTED_AXIOMS, emit_lean_certificate, emit_lean_goals,
    emit_lean_handoff, emit_lean_machine,
};
pub use emit_rs::{
    EmitRsOptions, EmitRsResult, GDP_WIRED_VERSION, emit_rust, machine_digest, sha256_hex,
};
pub use evolve::{
    DeltaCheck, DiffKind, DiffOptions, DiffRulesResult, MigrationOptions, MigrationResult,
    diff_rules, prove_migration,
};
pub use inspect::{
    AuditReport, BoundDirection, BoundsReport, ExtremalBound, ShadowedArm, audit_rule, bounds_of,
};
pub use keyed_live::{KeyedLivenessSpec, prove_leads_to_for_all};
pub use mutate::{
    MachineMutant, MutantKind, MutantOutcome, MutateOptions, MutationReport, check_law_mutations,
    derive_machine_mutants,
};
pub use ordered_book::{
    DecodedOrderBookStep, Order, OrderBookCounterexample, OrderBookOp, OrderBookVariant,
    OrderedBookModel, OrderedBookSpec, OrderedBookVerification, ViolationKind, ask_le, best_order,
    bid_le, books_cross, export_ordered_book_lean, insert_ask, insert_bid, insert_sorted,
    is_sorted, ordered_book, pop_best, remove_first,
};
pub use prophecy::{
    ProphecyBoolExpr, ProphecyBorrow, ProphecyCallArg, ProphecyContract, ProphecyFieldKind,
    ProphecyFnReport, ProphecyFnSpec, ProphecyFunction, ProphecyObligationKind,
    ProphecyObligationResult, ProphecyParam, ProphecyParamKind, ProphecyReport, ProphecyReturn,
    ProphecyStatus, ProphecyStmt, ProphecyValExpr, RESULT_FIN_VAR, RESULT_NOW_VAR, RESULT_VAR,
    fin_var, now_var, prophecy_assumptions, verify_prophecy_function, verify_prophecy_module,
    verify_prophecy_rust,
};
pub use quorum::{
    QuorumSpec, QuorumTheory, bft_quorum_theory, pigeonhole_goal, quorum_pigeonhole_laws,
    quorum_theory,
};
pub use relational::{
    RefusalPolicy, TwoRunSpec, TwoRunsOptions, agreement, isolation, noninterference,
    prove_two_runs, two_runs,
};
pub use rust_fn_verify::{
    ExtractedFnMeta, FnVerificationSummary, IncrementalRustReport, ObligationStatus,
    ObligationTier, RustFnVerifyOptions, UnifiedObligation, UnifiedRustReport,
    extract_rust_fn_metadata, rust_fn_verify_assumptions, verify_rust_file, verify_rust_files,
    verify_rust_functions, verify_rust_functions_incremental, verify_rust_functions_with_options,
};
pub use shield::{
    PolicyShield, RedTeamAttack, RedTeamReport, ShieldDenied, ShieldError, ShieldInitError,
    ShieldSnapshot, TraceEntry, red_team,
};
pub use synth::{
    SynthesizeGuardOptions, SynthesizeGuardResult, repair_rule, replace_flag, synthesize_guard,
    synthesize_guard_with_steps,
};
pub use tables::{
    CountSpec, ForeignKey, RelationalRuleBuilder, RowView, SumSpec, TableDef, TableHandle,
    col_map_name, count_by, has_map_name, relational_rule, sum_by, table,
};
pub use trace::{
    TraceConformanceReport, TraceFailure, TraceFailureKind, conform_trace, format_trace_report,
};
pub use fast_domain::{
    FastDischargeKind, FastDomainResult, prove_qf_goal_fast, try_fast_discharge_goal,
};
pub use fast_primitives::{
    FastRingBuffer, PowerOfTwoRingBuffer, VerifiedSlab, VerifiedSmallVec,
    power_of_two_mask_bv_claim, slab_machine, small_vec_machine, verify_power_of_two_mask_bv,
    verify_slab_machine, verify_small_vec_machine,
};
pub use proof_cache::{
    CacheMode, CacheStats, CachedBvOutcome, CachedGoalOutcome, CachedKind, CachedObligation,
    CachedVerdictOutcome, DefRecord, DepGraph, InvalidationPlan, PROOF_CACHE_SCHEMA_VERSION,
    ProofCache, compute_invalidation, hash_bv_claim, hash_goal, hash_machine_laws,
    hash_machine_step_laws, hash_str,
};
pub use trust_report::*;
pub use unsafe_bv::{
    BvSafetyExtraction, BvSafetyKind, BvSafetyReport, BvSafetySite, BvSiteCheckResult,
    BvSiteStatus, bv_safety_assumptions, check_rust_bv_safety, check_rust_bv_safety_with_budget,
    extract_rust_bv_obligations,
};
pub use unsafe_concurrency::{
    ConcurrentProtocolReport, ConcurrentProtocolSpec, arc_refcount_protocol,
    concurrent_protocol_assumptions, once_lock_protocol, rwlock_protocol, spsc_ring_protocol,
    verify_concurrent_protocol,
};
pub use unsafe_loops_and_structs::{
    LoopObligationResult, LoopSafetyReport, LoopSiteKind, StructObligationKind,
    StructObligationResult, UnsafeStructReport, check_rust_loop_safety, loop_safety_assumptions,
    struct_safety_assumptions, verify_unsafe_struct_rust,
};
pub use unsafe_mir::{
    MirCheckOptions, MirSafetyReport, MirSafetySite, MirSiteKind, MirSiteResult, check_mir_text,
    check_mir_text_with_options, check_rust_mir_safety, check_rust_mir_safety_with_options,
    emit_mir_for_rust_source, mir_safety_assumptions,
};
pub use unsafe_safety::{
    CheckedSlice, HasSpace, InBounds, InitSlot, MiriReplayOutcome, MiriReplayPlan, NonEmpty,
    RingBuffer, SafetyExtraction, SafetyReport, SafetySite, SafetySiteKind, SiteCheckResult,
    SiteStatus, SliceInBounds, SlotDropped, SlotInitialized, SlotPhase, SlotUninit,
    check_rust_safety, check_rust_safety_with, extract_rust_safety_obligations, init_slot_machine,
    prove_safety_goal, ring_buffer_machine, slice_bounds_machine, stage1_rust_assumptions,
};
