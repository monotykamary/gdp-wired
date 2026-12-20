//! High-level workflows: standalone Rust emitter (`emit_rs`), runtime policy shield (`shield`),
//! offline JSONL trace conformance (`trace`), hierarchical statecharts (`chart`), relational
//! tables (`tables`), quorum & BFT pigeonhole theories (`quorum`), beyond-Cedar entity
//! hierarchies & stateful authorization (`authz`), proof-carrying `unsafe` Rust boundaries &
//! Stage-1 safety extraction (`unsafe_safety`), and Wave 2 extensions (`synth`, `evolve`,
//! `contracts`, `conflicts`, `inspect`, `keyed_live`).

pub use gdp_wired_discover::*;

pub mod authz;
pub mod chart;
pub mod conflicts;
pub mod contracts;
pub mod emit_rs;
pub mod evolve;
pub mod inspect;
pub mod keyed_live;
pub mod prophecy;
pub mod quorum;
pub mod shield;
pub mod synth;
pub mod tables;
pub mod trace;
pub mod trust_report;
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
pub use conflicts::{
    CheckConflictsOptions, ConflictReport, CrossDeadFlagConflict, DecisionConflict,
    InterferenceConflict, MachineEntry, SatisfiabilityConflict, SatisfiabilityConflictKind,
    SchemaConflict, SchemaConflictKind, check_conflicts,
};
pub use contracts::{Contract, ContractCertificate, prove_contract, prove_with_contracts};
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
pub use trust_report::*;
pub use unsafe_safety::{
    CheckedSlice, HasSpace, InBounds, InitSlot, MiriReplayOutcome, MiriReplayPlan, NonEmpty,
    RingBuffer, SafetyExtraction, SafetyReport, SafetySite, SafetySiteKind, SiteCheckResult,
    SiteStatus, SliceInBounds, SlotDropped, SlotInitialized, SlotPhase, SlotUninit,
    check_rust_safety, check_rust_safety_with, extract_rust_safety_obligations, init_slot_machine,
    prove_safety_goal, ring_buffer_machine, slice_bounds_machine, stage1_rust_assumptions,
};
