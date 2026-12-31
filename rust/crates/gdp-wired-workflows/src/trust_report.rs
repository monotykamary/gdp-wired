//! Unified per-build Trust Report (`gdp-wired/trust_report`).
//!
//! Aggregates every verification signal produced during a `gdp-wired` build into a single,
//! auditable, zero-handwaving ledger separated into five transparent categories:
//! - `proved`: kernel-checked invariants, step laws, bit-vector RUP proofs, safety sites, hygiene
//!   audits, and conflict-freedom proofs (NEVER accepts unchecked verdicts).
//! - `runtime_checked`: fail-closed runtime boundaries (`PolicyShield`, `Guard`/`Gate` `assume`
//!   checks, `SAFE_MAX` bounds checks).
//! - `tested_only`: non-exhaustive validation (differential sampling, red-team runs, trace
//!   conformance).
//! - `trusted`: explicit Trusted Computing Base (TCB) components and stated `unsafe` assumptions.
//! - `unproved`: any failed/unchecked verdict, counterexample, broken/refused safety site, dirty
//!   audit finding, or detected multi-rule conflict (`is_clean()` is `true` iff `unproved` is empty).

use crate::conflicts::ConflictReport;
use crate::effect_mir::MirEffectReport;
use crate::emit_rs::{machine_digest, sha256_hex};
use crate::inspect::AuditReport;
use crate::proof_cache::{CacheMode, CacheStats};
use crate::prophecy::{ProphecyReport, ProphecyStatus};
use crate::rust_fn_verify::{ObligationStatus, UnifiedRustReport};
use crate::shield::PolicyShield;
use crate::trace::TraceConformanceReport;
use crate::unsafe_bv::{BvSafetyReport, BvSiteStatus};
use crate::unsafe_concurrency::ConcurrentProtocolReport;
use crate::unsafe_loops_and_structs::{LoopSafetyReport, UnsafeStructReport};
use crate::unsafe_mir::MirSafetyReport;
use crate::unsafe_safety::{SafetyReport, SiteStatus};
use gdp_wired_ir::{Step, Tree, Verdict};
use gdp_wired_solver::BvVerdict;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Standard foundational Lean 4 axioms permitted by default in `lake comparator` and handoff audits.
pub const STANDARD_LEAN_AXIOMS: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];

/// Schema identifier for machine-readable Lean handoff assumption ledgers.
pub const HANDOFF_ASSUMPTIONS_SCHEMA: &str = "gdp-wired/handoff-assumptions/v1";

/// Returns `true` if an axiom name represents a soundness bypass (`sorry`, `sorryAx`, `admit`,
/// `Lean.ofReduceBool`, `Lean.trustCompiler`, or `native_decide.ax_*`) that must ALWAYS be refused
/// fail-closed, even if listed in `permitted_axioms` or `megatheorems`.
pub fn is_forbidden_lean_axiom(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    if lower.contains("native_decide.ax_") {
        return true;
    }
    let last = lower.rsplit('.').next().unwrap_or(&lower);
    matches!(
        last,
        "sorryax" | "sorry" | "admit" | "ofreducebool" | "trustcompiler"
    )
}

/// External Lean library dependency (e.g., `Mathlib`, `PaperLib`, `cslib`, `cslib-frontier`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExternalLeanLib {
    pub name: String,
    #[serde(default, alias = "lakePackage")]
    pub lake_package: String,
    #[serde(default)]
    pub imports: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub git: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rev: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub path: Option<String>,
}

/// Explicitly tracked `@[megatheorem]` or external Lean axiom declaration.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MegatheoremSpec {
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub library: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub citation: Option<String>,
    #[serde(default = "default_megatheorem_kind")]
    pub kind: String,
    #[serde(default)]
    pub axioms: Vec<String>,
}

fn default_megatheorem_kind() -> String {
    "megatheorem".to_string()
}

/// Single entry inside a [`HandoffAssumptionLedger`], mapping 1:1 to a `verdict.assumes` string.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct HandoffAssumptionEntry {
    pub id: String,
    pub kind: String,
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub library: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub citation: Option<String>,
    #[serde(default)]
    pub axioms: Vec<String>,
    #[serde(alias = "verdictAssume")]
    pub verdict_assume: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub used: Option<bool>,
}

/// Machine-readable assumption ledger emitted by TypeScript `lean-kernel/handoff-spec.ts`
/// (`gdp-wired/handoff-assumptions/v1`), mapping 1:1 onto `verdict.assumes` and Rust [`TrustReport`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct HandoffAssumptionLedger {
    pub schema: String,
    pub id: String,
    #[serde(alias = "leanVersion")]
    pub lean_version: String,
    #[serde(alias = "challengeModule")]
    pub challenge_module: String,
    #[serde(alias = "solutionModule")]
    pub solution_module: String,
    #[serde(default, alias = "permittedAxioms")]
    pub permitted_axioms: Vec<String>,
    #[serde(default, alias = "standardAxiomsOnly")]
    pub standard_axioms_only: bool,
    #[serde(default, alias = "externalLibs")]
    pub external_libs: Vec<ExternalLeanLib>,
    #[serde(default)]
    pub megatheorems: Vec<MegatheoremSpec>,
    #[serde(default)]
    pub entries: Vec<HandoffAssumptionEntry>,
    #[serde(default, alias = "verdictAssumes")]
    pub verdict_assumes: Vec<String>,
    #[serde(default, alias = "noExternalAxioms")]
    pub no_external_axioms: bool,
}

/// Receipt from Lean 4.37.1's `lake comparator` (or `leanchecker-fallback`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ComparatorReceipt {
    pub mode: String,
    pub passed: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sandboxed: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub paranoid: Option<bool>,
    #[serde(alias = "challengeModule")]
    pub challenge_module: String,
    #[serde(alias = "solutionModule")]
    pub solution_module: String,
    #[serde(default, alias = "permittedAxioms")]
    pub permitted_axioms: Vec<String>,
    #[serde(default, alias = "kernelReports", skip_serializing_if = "BTreeMap::is_empty")]
    pub kernel_reports: BTreeMap<String, String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

/// Receipt from an independent extra proof checker (`lean4lean`, `con-leche`, `con-ron`, or pluggable binary).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExtraCheckerReceipt {
    pub name: String,
    pub binary: String,
    pub status: String,
    #[serde(default, alias = "durationMs")]
    pub duration_ms: u64,
    #[serde(default)]
    pub output: String,
}

/// Deserializable mirror of TypeScript's `FactHandoffReceipt` (`gdp-wired/lean-handoff/v1`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanHandoffReceipt {
    pub schema: String,
    pub id: String,
    #[serde(alias = "specSha256")]
    pub spec_sha256: String,
    #[serde(default, alias = "challengeSha256", skip_serializing_if = "Option::is_none")]
    pub challenge_sha256: Option<String>,
    #[serde(default, alias = "comparatorJsonSha256", skip_serializing_if = "Option::is_none")]
    pub comparator_json_sha256: Option<String>,
    #[serde(alias = "proofSha256")]
    pub proof_sha256: String,
    #[serde(alias = "oleanSha256")]
    pub olean_sha256: String,
    pub leanchecker: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub comparator: Option<ComparatorReceipt>,
    #[serde(default, alias = "extraCheckers")]
    pub extra_checkers: Vec<ExtraCheckerReceipt>,
    #[serde(default, alias = "assumptionLedger", skip_serializing_if = "Option::is_none")]
    pub assumption_ledger: Option<HandoffAssumptionLedger>,
    #[serde(default, alias = "usedExternalAxioms")]
    pub used_external_axioms: Vec<String>,
    #[serde(default, alias = "standardAxiomsOnly", skip_serializing_if = "Option::is_none")]
    pub standard_axioms_only: Option<bool>,
    pub version: String,
    #[serde(default, alias = "dischargedFns")]
    pub discharged_fns: Vec<String>,
    #[serde(default)]
    pub theorems: Vec<String>,
    #[serde(default)]
    pub axioms: BTreeMap<String, Vec<String>>,
}

/// Reviewer-readable "anti-leanslop" proof summary metadata attachable to a [`TrustReport`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofSummaryReceipt {
    #[serde(alias = "ruleName")]
    pub rule_name: String,
    #[serde(alias = "kernelChecked")]
    pub kernel_checked: bool,
    #[serde(alias = "totalObligations")]
    pub total_obligations: usize,
    #[serde(alias = "originalNodes")]
    pub original_nodes: usize,
    #[serde(alias = "compressedNodes")]
    pub compressed_nodes: usize,
    #[serde(alias = "originalLeaves")]
    pub original_leaves: usize,
    #[serde(alias = "compressedLeaves")]
    pub compressed_leaves: usize,
    #[serde(alias = "originalSteps")]
    pub original_steps: usize,
    #[serde(alias = "compressedSteps")]
    pub compressed_steps: usize,
    #[serde(default, alias = "prunedBranches")]
    pub pruned_branches: usize,
    #[serde(default, alias = "farkasCoreRows")]
    pub farkas_core_rows: usize,
    #[serde(default)]
    pub cuts: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub invariants: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub markdown: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub digest: Option<String>,
}

/// Compute a concise reviewer-readable [`ProofSummaryReceipt`] directly from a Rust [`Verdict`],
/// analyzing split-tree shape, reachable Farkas core steps vs dead steps, and integer cuts.
pub fn summarize_verdict_rust(name: impl Into<String>, verdict: &Verdict) -> ProofSummaryReceipt {
    let rule_name = name.into();
    let kernel_checked = verdict.proven && verdict.checked;

    #[derive(Default)]
    struct Acc {
        obligations: usize,
        nodes: usize,
        leaves: usize,
        steps: usize,
        reachable_steps: usize,
        farkas_core_rows: usize,
        cuts: usize,
    }

    fn walk_tree(tree: &Tree, acc: &mut Acc) {
        acc.nodes += 1;
        match tree {
            Tree::Split { yes, no, .. } => {
                walk_tree(yes, acc);
                walk_tree(no, acc);
            }
            Tree::Leaf { leaf, .. } => {
                acc.leaves += 1;
                acc.steps += leaf.len();
                if leaf.is_empty() {
                    return;
                }
                let mut live = BTreeSet::new();
                let mut stack = vec![leaf.len() - 1];
                while let Some(idx) = stack.pop() {
                    if !live.insert(idx) {
                        continue;
                    }
                    if let Some(step) = leaf.get(idx) {
                        match step {
                            Step::Input { .. } => {}
                            Step::Combine { a, b, .. } => {
                                stack.push(*a);
                                stack.push(*b);
                            }
                            Step::Cut { of, .. } => {
                                stack.push(*of);
                            }
                        }
                    }
                }
                acc.reachable_steps += live.len();
                let mut used_rows = BTreeSet::new();
                for idx in live {
                    if let Some(step) = leaf.get(idx) {
                        match step {
                            Step::Input { index } => {
                                used_rows.insert(*index);
                            }
                            Step::Cut { .. } => {
                                acc.cuts += 1;
                            }
                            Step::Combine { .. } => {}
                        }
                    }
                }
                acc.farkas_core_rows += used_rows.len();
            }
        }
    }

    let mut acc = Acc::default();
    let mut invariants = Vec::new();
    if let Some(p) = &verdict.proof {
        for (goal_name, tree) in &p.trees {
            acc.obligations += 1;
            invariants.push(goal_name.clone());
            walk_tree(tree, &mut acc);
        }
    }
    if let Some(sp) = &verdict.step_proof {
        for (goal_name, tree) in &sp.laws.trees {
            acc.obligations += 1;
            invariants.push(goal_name.clone());
            walk_tree(tree, &mut acc);
        }
        for (goal_name, tree) in &sp.trees {
            acc.obligations += 1;
            invariants.push(goal_name.clone());
            walk_tree(tree, &mut acc);
        }
    }

    let badge = if kernel_checked { "CHECKED" } else { "UNCHECKED" };
    let mut md = String::new();
    let _ = writeln!(md, "# Proof Audit Summary: `{rule_name}` [{badge}]");
    let _ = writeln!(
        md,
        "- Obligations: {} | Tree: {} node(s), {} leaf/leaves | Steps: {} total ({} reachable core steps, {} integer cut(s)) | Core rows: {}",
        acc.obligations, acc.nodes, acc.leaves, acc.steps, acc.reachable_steps, acc.cuts, acc.farkas_core_rows
    );
    if !verdict.assumes.is_empty() {
        let _ = writeln!(md, "- Assumptions ({}): {}", verdict.assumes.len(), verdict.assumes.join("; "));
    }
    let digest = verdict
        .proof
        .as_ref()
        .and_then(digest_json)
        .or_else(|| verdict.step_proof.as_ref().and_then(digest_json));

    ProofSummaryReceipt {
        rule_name,
        kernel_checked,
        total_obligations: acc.obligations,
        original_nodes: acc.nodes,
        compressed_nodes: acc.nodes,
        original_leaves: acc.leaves,
        compressed_leaves: acc.leaves,
        original_steps: acc.steps,
        compressed_steps: acc.reachable_steps,
        pruned_branches: 0,
        farkas_core_rows: acc.farkas_core_rows,
        cuts: acc.cuts,
        invariants,
        markdown: Some(md),
        digest,
    }
}

/// Explicit Rattle-style per-layer claim & threat-model boundary specification.
///
/// Mirrors `rust/THREAT_MODEL.md` in machine-readable form so CI pipelines and audit reports can
/// inspect exactly which layers are inside the Trusted Computing Base or statement-faithfulness
/// boundary (`trusted == true`) vs strictly untrusted (`trusted == false`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClaimBoundary {
    pub layer: String,
    pub trusted: bool,
    pub claim: String,
    pub assumptions: Vec<String>,
    pub non_goals: Vec<String>,
}

/// Structured summary of per-layer [`ClaimBoundary`] entries partitioned by trust role.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ThreatSummary {
    pub total_layers: usize,
    pub trusted_layers: Vec<String>,
    pub untrusted_layers: Vec<String>,
    pub boundaries: Vec<ClaimBoundary>,
}

impl ThreatSummary {
    pub fn from_boundaries(boundaries: Vec<ClaimBoundary>) -> Self {
        let trusted_layers = boundaries
            .iter()
            .filter(|b| b.trusted)
            .map(|b| b.layer.clone())
            .collect();
        let untrusted_layers = boundaries
            .iter()
            .filter(|b| !b.trusted)
            .map(|b| b.layer.clone())
            .collect();
        Self {
            total_layers: boundaries.len(),
            trusted_layers,
            untrusted_layers,
            boundaries,
        }
    }
}

/// A single audited entry in a [`TrustReport`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TrustEntry {
    pub name: String,
    pub scope: String,
    pub detail: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub digest: Option<String>,
}

impl TrustEntry {
    pub fn new(
        name: impl Into<String>,
        scope: impl Into<String>,
        detail: impl Into<String>,
        digest: Option<String>,
    ) -> Self {
        Self {
            name: name.into(),
            scope: scope.into(),
            detail: detail.into(),
            digest,
        }
    }
}

/// Unified per-build trust ledger distinguishing kernel-proved claims, runtime checks,
/// test-only evidence, explicit TCB assumptions, and any unproved/failed findings.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TrustReport {
    pub proved: Vec<TrustEntry>,
    pub runtime_checked: Vec<TrustEntry>,
    pub tested_only: Vec<TrustEntry>,
    pub trusted: Vec<TrustEntry>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unproved: Vec<TrustEntry>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub assumption_ledgers: Vec<HandoffAssumptionLedger>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub comparator_receipts: Vec<ComparatorReceipt>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub proof_summaries: Vec<ProofSummaryReceipt>,
}

impl Default for TrustReport {
    fn default() -> Self {
        Self::new()
    }
}

fn digest_json<T: Serialize>(value: &T) -> Option<String> {
    serde_json::to_vec(value).ok().map(|bytes| sha256_hex(&bytes))
}

impl TrustReport {
    /// Construct a new `TrustReport` pre-populated with the default `gdp-wired` TCB entries.
    pub fn new() -> Self {
        Self {
            proved: Vec::new(),
            runtime_checked: Vec::new(),
            tested_only: Vec::new(),
            trusted: vec![
                TrustEntry::new(
                    "gdp-wired-kernel",
                    "tcb:kernel",
                    "Trusted linear/rational/cyclic/k-induction proof checker",
                    None,
                ),
                TrustEntry::new(
                    "gdp-wired-kernel::rup",
                    "tcb:rup",
                    "Trusted RUP/DRAT propositional refutation & SAT model checker",
                    None,
                ),
                TrustEntry::new(
                    "rustc / target ABI",
                    "tcb:compiler",
                    "Rust compiler codegen, borrow checker, and target platform ABI",
                    None,
                ),
            ],
            unproved: Vec::new(),
            assumption_ledgers: Vec::new(),
            comparator_receipts: Vec::new(),
            proof_summaries: Vec::new(),
        }
    }

    /// Default Rattle-style per-layer [`ClaimBoundary`] specifications matching `rust/THREAT_MODEL.md`.
    pub fn default_claim_boundaries() -> Vec<ClaimBoundary> {
        vec![
            ClaimBoundary {
                layer: "gdp-wired-ir".into(),
                trusted: true,
                claim: "Exact arbitrary-precision integer/rational arithmetic (`BigInt`, `BigRat`, `Lin`, `BigLin`), canonical AST (`E`, `C`, `Machine`, `Law`, `StepLaw`, `Goal`, `Tree`), and deterministic reference evaluator.".into(),
                assumptions: vec![
                    "Rust compiler (`rustc`) codegen and target platform ABI.".into(),
                ],
                non_goals: vec![
                    "Hardware/CPU/OS memory corruption or forged cargo caches.".into(),
                ],
            },
            ClaimBoundary {
                layer: "gdp-wired-kernel".into(),
                trusted: true,
                claim: "Zero-solver-trust proof verification (`check`, `kernel`, `obligations`, `big_kernel`, `qkernel`, `cyclic`, `counts_ghost`, `word_division`, `rup`): rejects any invalid refutation, missing case split, unsound cut, cyclic descent failure, or malformed RUP/SAT proof.".into(),
                assumptions: vec![
                    "Correctness of `gdp-wired-ir` exact arithmetic and AST definitions.".into(),
                    "Rust compiler (`rustc`) and target ABI.".into(),
                ],
                non_goals: vec![
                    "Proof search, invariant discovery, or solver completeness.".into(),
                    "Builds executed without invoking kernel verification.".into(),
                ],
            },
            ClaimBoundary {
                layer: "gdp-wired-interchange".into(),
                trusted: true,
                claim: "Faithful JSON v1.0/v1.1 certificate decoding with canonical `same_json` round-trip guard; delegates all proof validity checks to `gdp-wired-kernel`.".into(),
                assumptions: vec![
                    "`gdp-wired-ir` and `gdp-wired-kernel` soundness.".into(),
                ],
                non_goals: vec![
                    "Trusting external JSON producers without `check_document`.".into(),
                ],
            },
            ClaimBoundary {
                layer: "gdp-wired-gdp".into(),
                trusted: true,
                claim: "Zero-cost lifetime-branded proof tokens (`Brand`, `Named`, `Proof`) and fail-closed runtime `Guard`/`Gate` constructors refusing unverified or assumption-tainted verdicts.".into(),
                assumptions: vec![
                    "`rustc` invariant lifetime checking and module privacy enforcement.".into(),
                    "Attached verdicts verified by `gdp-wired-kernel`.".into(),
                ],
                non_goals: vec![
                    "Bypassing private constructors via external `unsafe` transmutation.".into(),
                ],
            },
            ClaimBoundary {
                layer: "gdp-wired-macros".into(),
                trusted: true,
                claim: "Statement-faithfulness boundary between compiled Rust code and symbolic `gdp-wired-ir` emitted by `gdp_rule!`, `gdp_fun!`, `gdp_chart!`, and `#[derive(GdpChoice)]`.".into(),
                assumptions: vec![
                    "Compiled-vs-IR semantic equivalence held to differential testing against `gdp-wired-ir::step_state`.".into(),
                ],
                non_goals: vec![
                    "Hostile proc-macro inputs or arbitrary Rust outside the DSL grammar.".into(),
                ],
            },
            ClaimBoundary {
                layer: "gdp-wired-workflows::unsafe_safety".into(),
                trusted: true,
                claim: "Statement-faithfulness boundary for Stage-1 `syn 2` Rust bounds/overflow/div-zero extraction, exact 64-bit BV+RUP safety (`unsafe_bv`), inductive loops & struct/unwind init-bitmap checks (`unsafe_loops_and_structs`), and Tier-1 proof-carrying `unsafe` primitives (`RingBuffer`, `FastRingBuffer`, `PowerOfTwoRingBuffer`, `CheckedSlice`, `InitSlot`, `VerifiedSmallVec`, `VerifiedSlab`), with fail-closed refusals.".into(),
                assumptions: vec![
                    "Closed-world AST scope and safe Rust slice/array non-aliasing.".into(),
                    "Miri dynamic UB validation on Tier-1 primitives and counterexample replays.".into(),
                ],
                non_goals: vec![
                    "Arbitrary raw-pointer aliasing/provenance, non-POD `transmute`, inline `asm!`, or FFI (all refused fail-closed).".into(),
                ],
            },
            ClaimBoundary {
                layer: "gdp-wired-workflows::unsafe_mir".into(),
                trusted: true,
                claim: "Statement-faithfulness boundary for Stage-2 stable `rustc --emit=mir` single-allocation raw-pointer verification (`ptr::add`/`sub`, deref, `copy_nonoverlapping` bounds + same-allocation disjointness, `from_raw_parts`, `get_unchecked`); every obligation is checked by `gdp-wired-kernel`.".into(),
                assumptions: vec![
                    "`rustc` type-checking, borrow-checking (disjointness of distinct safe slice/array allocations), and MIR fidelity.".into(),
                    "Single-allocation pointer model `(alloc_id, offset, alloc_len)` without exposed provenance.".into(),
                ],
                non_goals: vec![
                    "Tree/Stacked Borrows provenance across raw-pointer parameters, integer-to-pointer casts, cyclic pointer graphs, `asm!`, or FFI (refused fail-closed).".into(),
                ],
            },
            ClaimBoundary {
                layer: "gdp-wired-workflows::unsafe_concurrency".into(),
                trusted: true,
                claim: "Protocol-level concurrent `unsafe` verification (SPSC ring, `Arc` refcount, `RwLock`, `OnceLock`) proving state-machine invariants + Owicki-Gries interference freedom via `gdp-wired-kernel`.".into(),
                assumptions: vec![
                    "Correct `Acquire`/`Release`/`SeqCst` atomic synchronization matching the protocol state transitions.".into(),
                ],
                non_goals: vec![
                    "Weak-memory `Ordering::Relaxed` axiomatic/promising-semantics proofs or hardware memory-model verification.".into(),
                ],
            },
            ClaimBoundary {
                layer: "gdp-wired-workflows::prophecy".into(),
                trusted: true,
                claim: "Statement-faithfulness boundary for RustHornBelt `(now, fin)` prophecy-variable `&mut` borrow verification; every proof obligation is independently verified by `gdp-wired-kernel::check`.".into(),
                assumptions: vec![
                    "`rustc`'s borrow checker guarantees exclusivity (uniqueness) and lifetime validity of every `&mut` reference.".into(),
                    "Unsigned arithmetic modeled in mathematical naturals `N` with explicit underflow checks on `-`/`-=`.".into(),
                ],
                non_goals: vec![
                    "Interior mutability (`Cell`/`RefCell`/`UnsafeCell`/`Mutex`/`Atomic*`), raw pointers, `unsafe` blocks, floats, signed integers, recursion, or loops without invariants (all refused fail-closed).".into(),
                    "Machine-word upper-bound overflow (pair with `prove_bv` or `unsafe_safety`).".into(),
                ],
            },
            ClaimBoundary {
                layer: "gdp-wired-workflows::effect_mir".into(),
                trusted: true,
                claim: "Statement-faithfulness boundary for stable `rustc --emit=mir` transitive effect inference (`Fs`, `Net`, `Alloc`, `Nondet`, `Ffi`, `UnsafeOp`, `GlobalState`, `Panic`, `IoStd`, `UnknownCall`) and doc-comment/policy budget enforcement.".into(),
                assumptions: vec![
                    "`rustc` MIR fidelity and curated pure `core`/`std` symbol classification; unrecognized symbols and indirect/`dyn Trait` calls fail closed as `UnknownCall`.".into(),
                ],
                non_goals: vec![
                    "Dynamic foreign-library behavior beyond `Ffi` tagging or OS-level sandboxing.".into(),
                ],
            },
            ClaimBoundary {
                layer: "gdp-wired-workflows::rust_fn_verify".into(),
                trusted: true,
                claim: "Statement-faithfulness boundary for unified ordinary Rust function verification (`PureContract`, `ImplicitAssert`, and multi-tier routing to Stage-1, BV+RUP, loops, structs, prophecy, and Stage-2 MIR); every `Proven` obligation is strictly verified by `gdp-wired-kernel`.".into(),
                assumptions: vec![
                    "Closed-world AST/MIR lowering for supported pure/unsafe subsets; unsupported constructs fail closed into refusals.".into(),
                ],
                non_goals: vec![
                    "Unbounded recursion, arbitrary closures, or unmodeled external crate bodies (refused fail-closed).".into(),
                ],
            },
            ClaimBoundary {
                layer: "gdp-wired-workflows::fast_domain".into(),
                trusted: false,
                claim: "Untrusted deterministic interval and difference-bound pre-pass: zero soundness impact because every discharged refutation emits a `Tree` independently verified by `gdp-wired-kernel::check`.".into(),
                assumptions: vec![
                    "No soundness assumptions; a bug can only return `NotDischarged` or a tree rejected by `gdp-wired-kernel`.".into(),
                ],
                non_goals: vec![
                    "Complete linear/integer decision procedure (falls back to Simplex/CDCL/BV).".into(),
                ],
            },
            ClaimBoundary {
                layer: "gdp-wired-workflows::proof_cache".into(),
                trusted: false,
                claim: "Untrusted incremental proof invalidation and content-addressed certificate store: in `ZeroTrustReplay` mode, every cached certificate is independently re-verified by `gdp-wired-kernel` (`check`, `check_laws`, `check_step_laws`, `rup::check_rup`), rejecting tampered or stale entries fail-closed.".into(),
                assumptions: vec![
                    "In `ZeroTrustReplay` mode: zero soundness assumptions on cache contents. In `FastSkip` mode: cache hits are recorded honestly as `checked == false` (not kernel-replayed).".into(),
                ],
                non_goals: vec![
                    "Treating un-replayed `FastSkip` cache hits as kernel-checked CI proofs.".into(),
                ],
            },
            ClaimBoundary {
                layer: "gdp-wired-solver".into(),
                trusted: false,
                claim: "Untrusted proof search (Simplex, Fourier-Motzkin, CDCL(T), EPR, bit-vector RUP SAT): zero soundness impact because every produced proof is independently checked by `gdp-wired-kernel`.".into(),
                assumptions: vec![
                    "No soundness assumptions; solver bugs can only yield `Unknown` or rejected proofs.".into(),
                ],
                non_goals: vec![
                    "Being part of the Trusted Computing Base.".into(),
                ],
            },
            ClaimBoundary {
                layer: "gdp-wired-discover".into(),
                trusted: false,
                claim: "Untrusted invariant inference, k-induction, BMC, Craig interpolation, cyclic proof search, rank synthesis, and counterexample minimization: zero soundness impact.".into(),
                assumptions: vec![
                    "All proofs re-checked by `gdp-wired-kernel`; all counterexamples replayed by `gdp-wired-ir::eval`.".into(),
                ],
                non_goals: vec![
                    "Being part of the Trusted Computing Base.".into(),
                ],
            },
            ClaimBoundary {
                layer: "gdp-wired-workflows (search/synthesis)".into(),
                trusted: false,
                claim: "Untrusted synthesis, diff/migration, conflict analysis, hygiene audit, contracts, and policy workflows: all proof claims are checked by `gdp-wired-kernel`.".into(),
                assumptions: vec![
                    "Zero soundness assumptions for proof search; `PolicyShield`/`emit_rs` runtime checks are audited separately.".into(),
                ],
                non_goals: vec![
                    "Silent acceptance of unchecked solver verdicts.".into(),
                ],
            },
            ClaimBoundary {
                layer: "gdp-wired-ffi".into(),
                trusted: false,
                claim: "Untrusted C-ABI / WASM JSON RPC transport with panic-catching boundary; returned interchange certificates can be independently re-verified by `gdp-wired-check` or TypeScript `kernel/kernel.ts`.".into(),
                assumptions: vec![
                    "Callers obey the 3-symbol buffer ownership contract (`alloc`/`call`/`free`).".into(),
                ],
                non_goals: vec![
                    "Eliminating the need to verify certificates when crossing untrusted host boundaries.".into(),
                ],
            },
        ]
    }

    /// Summarize the default Rattle-style claim boundaries partitioned into trusted vs untrusted layers.
    pub fn default_threat_summary() -> ThreatSummary {
        ThreatSummary::from_boundaries(Self::default_claim_boundaries())
    }

    /// Record a RustHornBelt `(now, fin)` [`ProphecyReport`] from `verify_prophecy_rust` or
    /// `verify_prophecy_module`.
    ///
    /// Every stated assumption enters `trusted`; only functions where
    /// `status == ProphecyStatus::Proven && kernel_checked` AND every individual obligation is
    /// `Proven && kernel_checked` enter `proved` (under scope `"kernel:prophecy"`). Any refuted,
    /// unknown, refused, unchecked, or empty report enters `unproved`.
    pub fn record_prophecy(&mut self, report: &ProphecyReport) -> &mut Self {
        for (i, assumption) in report.assumptions.iter().enumerate() {
            self.record_trusted(
                format!("prophecy:assumption[{i}]"),
                "tcb:prophecy_assumption",
                assumption.clone(),
            );
        }
        if report.functions.is_empty() && report.refusals.is_empty() {
            self.unproved.push(TrustEntry::new(
                "prophecy:empty",
                "prophecy:refused",
                "empty prophecy report (no functions verified)",
                None,
            ));
            return self;
        }
        for f in &report.functions {
            let all_obs_checked = !f.obligations.is_empty()
                && f.obligations
                    .iter()
                    .all(|o| o.status == ProphecyStatus::Proven && o.kernel_checked);
            match f.status {
                ProphecyStatus::Proven if f.kernel_checked && all_obs_checked => {
                    let ob_digests: Vec<Option<&str>> = f
                        .obligations
                        .iter()
                        .map(|o| o.proof_digest.as_deref())
                        .collect();
                    let digest = digest_json(&ob_digests);
                    let callees = if f.assumed_callees.is_empty() {
                        String::new()
                    } else {
                        format!(", modular callees={:?}", f.assumed_callees)
                    };
                    self.proved.push(TrustEntry::new(
                        format!("prophecy::{}", f.name),
                        "kernel:prophecy",
                        format!(
                            "verified {} `&mut` borrow(s), {} kernel-checked obligation(s){}",
                            f.borrows.len(),
                            f.obligations.len(),
                            callees
                        ),
                        digest,
                    ));
                }
                ProphecyStatus::Proven => {
                    self.unproved.push(TrustEntry::new(
                        format!("prophecy::{}", f.name),
                        "prophecy:unchecked",
                        "refused function marked Proven without kernel_checked obligations",
                        None,
                    ));
                }
                ProphecyStatus::Refuted => {
                    let detail = match &f.counterexample {
                        Some(w) => format!("contract refuted (counterexample={w:?})"),
                        None => "contract refuted".to_string(),
                    };
                    self.unproved.push(TrustEntry::new(
                        format!("prophecy::{}", f.name),
                        "prophecy:refuted",
                        detail,
                        None,
                    ));
                }
                ProphecyStatus::Unknown => {
                    self.unproved.push(TrustEntry::new(
                        format!("prophecy::{}", f.name),
                        "prophecy:unknown",
                        "prophecy solver returned Unknown",
                        None,
                    ));
                }
                ProphecyStatus::Refused => {
                    let reason = if f.refusals.is_empty() {
                        "refused fail-closed".to_string()
                    } else {
                        f.refusals.join("; ")
                    };
                    self.unproved.push(TrustEntry::new(
                        format!("prophecy::{}", f.name),
                        "prophecy:refused",
                        reason,
                        None,
                    ));
                }
            }
        }
        for (i, refusal) in report.refusals.iter().enumerate() {
            self.unproved.push(TrustEntry::new(
                format!("prophecy:refusal[{i}]"),
                "prophecy:refused",
                refusal.clone(),
                None,
            ));
        }
        self
    }

    /// Add an explicit TCB component or assumption (deduplicated by `(name, scope, detail)`).
    pub fn record_trusted(
        &mut self,
        name: impl Into<String>,
        scope: impl Into<String>,
        detail: impl Into<String>,
    ) -> &mut Self {
        let entry = TrustEntry::new(name, scope, detail, None);
        if !self.trusted.contains(&entry) {
            self.trusted.push(entry);
        }
        self
    }

    /// Record a standard linear/state-machine [`Verdict`] (e.g. `method = "kernel:check_laws"`,
    /// `"kernel:check_step_laws"`, or `"lean4"`).
    ///
    /// Only verdicts with `verdict.proven && verdict.checked` enter `proved`; anything else is
    /// recorded in `unproved`. Any `verdict.assumes` items are transparently added to `trusted`.
    pub fn record_verdict(
        &mut self,
        name: impl Into<String>,
        method: impl Into<String>,
        verdict: &Verdict,
    ) -> &mut Self {
        let name = name.into();
        let method = method.into();
        for (i, assumption) in verdict.assumes.iter().enumerate() {
            self.record_trusted(
                format!("{name}:assumption[{i}]"),
                "assumption",
                assumption.clone(),
            );
        }
        if verdict.proven && verdict.checked {
            let digest = verdict
                .proof
                .as_ref()
                .and_then(digest_json)
                .or_else(|| verdict.step_proof.as_ref().and_then(digest_json));
            let detail = match (&verdict.proof, &verdict.step_proof) {
                (Some(p), _) => format!(
                    "kernel-checked ({} goal tree(s))",
                    p.trees.len()
                ),
                (_, Some(sp)) => format!(
                    "kernel-checked step proof ({} step tree(s))",
                    sp.trees.len()
                ),
                (None, None) => "verified and checked".to_string(),
            };
            self.proved.push(TrustEntry::new(name, method, detail, digest));
        } else {
            let stuck = verdict.stuck.as_deref().unwrap_or("unverified");
            let reason = verdict
                .why
                .as_deref()
                .or(verdict.goal.as_deref())
                .unwrap_or("verdict was not both proven and checked");
            let detail = if let Some(w) = &verdict.witness {
                format!("{stuck}: {reason} (witness={w:?})")
            } else {
                format!("{stuck}: {reason}")
            };
            self.unproved
                .push(TrustEntry::new(name, format!("{method}:failed"), detail, None));
        }
        self
    }

    /// Record a bit-vector [`BvVerdict`] from `gdp_wired_solver::prove_bv_law`.
    ///
    /// Only `BvVerdict::Proven { checked: true, .. }` enters `proved` (under scope `"kernel:rup"`).
    pub fn record_bv_verdict(&mut self, name: impl Into<String>, verdict: &BvVerdict) -> &mut Self {
        let name = name.into();
        match verdict {
            BvVerdict::Proven {
                checked: true,
                clauses,
                rup_steps,
                proof,
            } => {
                let digest = digest_json(proof);
                self.proved.push(TrustEntry::new(
                    name,
                    "kernel:rup",
                    format!(
                        "RUP proof verified by gdp-wired-kernel::rup ({clauses} CNF clauses, {rup_steps} RUP steps)"
                    ),
                    digest,
                ));
            }
            BvVerdict::Proven { checked: false, .. } => {
                self.unproved.push(TrustEntry::new(
                    name,
                    "bv:unchecked",
                    "refused unchecked BV proof (checked == false)",
                    None,
                ));
            }
            BvVerdict::Counterexample {
                inputs,
                trapped,
                reason,
            } => {
                let kind = if *trapped { "TRAP" } else { "VIOLATION" };
                self.unproved.push(TrustEntry::new(
                    name,
                    "bv:counterexample",
                    format!("{kind}: {reason} (inputs={inputs:?})"),
                    None,
                ));
            }
            BvVerdict::Unknown { why } => {
                self.unproved
                    .push(TrustEntry::new(name, "bv:unknown", why.clone(), None));
            }
        }
        self
    }

    /// Record a hygiene [`AuditReport`] from `audit_rule`.
    pub fn record_audit(&mut self, report: &AuditReport) -> &mut Self {
        if report.clean {
            self.proved.push(TrustEntry::new(
                "hygiene_audit",
                "kernel:audit",
                "clean (pre/assume satisfiable, no dead or always-true flags, no vacuous step laws, no shadowed arms)",
                None,
            ));
            return self;
        }
        if report.pre_unsatisfiable {
            self.unproved.push(TrustEntry::new(
                "hygiene_audit:pre",
                "audit:finding",
                "precondition `pre` is proven unsatisfiable",
                None,
            ));
        }
        if report.assume_unsatisfiable {
            self.unproved.push(TrustEntry::new(
                "hygiene_audit:assume",
                "audit:finding",
                "input assumption `assume` is proven unsatisfiable",
                None,
            ));
        }
        for flag in &report.dead_flags {
            self.unproved.push(TrustEntry::new(
                format!("hygiene_audit:dead_flag:{flag}"),
                "audit:finding",
                format!("flag `{flag}` is proven unreachable (always false)"),
                None,
            ));
        }
        for flag in &report.always_true_flags {
            self.unproved.push(TrustEntry::new(
                format!("hygiene_audit:always_true_flag:{flag}"),
                "audit:finding",
                format!("flag `{flag}` is proven tautological (always true)"),
                None,
            ));
        }
        for sl in &report.vacuous_step_laws {
            self.unproved.push(TrustEntry::new(
                format!("hygiene_audit:vacuous_step_law:{sl}"),
                "audit:finding",
                format!("step law `{sl}` has an unsatisfiable `when` trigger"),
                None,
            ));
        }
        for arm in &report.shadowed_arms {
            self.unproved.push(TrustEntry::new(
                format!("hygiene_audit:shadowed_arm:{}@{}", arm.state_field, arm.depth),
                "audit:finding",
                format!(
                    "nested `if` arm on `{}` at depth {} is unreachable",
                    arm.state_field, arm.depth
                ),
                None,
            ));
        }
        self
    }

    /// Record a Rust `unsafe` Stage-1 [`SafetyReport`] from `check_rust_safety`.
    pub fn record_safety(&mut self, report: &SafetyReport) -> &mut Self {
        for (i, assumption) in report.assumptions.iter().enumerate() {
            self.record_trusted(
                format!("unsafe_safety:assumption[{i}]"),
                "tcb:unsafe_assumption",
                assumption.clone(),
            );
        }
        for res in &report.results {
            let loc = format!("{} (line {}): {}", res.site.function, res.site.span_line, res.site.description);
            match res.status {
                SiteStatus::Proven => {
                    if let Some(v) = &res.verdict {
                        if v.proven && v.checked {
                            let digest = v.proof.as_ref().and_then(digest_json);
                            self.proved.push(TrustEntry::new(
                                res.site.id.clone(),
                                "kernel:unsafe_safety",
                                loc,
                                digest,
                            ));
                        } else {
                            self.unproved.push(TrustEntry::new(
                                res.site.id.clone(),
                                "unsafe_safety:unchecked",
                                format!("site marked Proven without checked kernel verdict: {loc}"),
                                None,
                            ));
                        }
                    } else {
                        self.unproved.push(TrustEntry::new(
                            res.site.id.clone(),
                            "unsafe_safety:unchecked",
                            format!("site marked Proven without attached verdict: {loc}"),
                            None,
                        ));
                    }
                }
                SiteStatus::Broken => {
                    let witness = res
                        .miri_plan
                        .as_ref()
                        .map(|m| format!(" (counterexample={:?})", m.counterexample))
                        .unwrap_or_default();
                    self.unproved.push(TrustEntry::new(
                        res.site.id.clone(),
                        "unsafe_safety:broken",
                        format!("{loc}{witness}"),
                        None,
                    ));
                }
                SiteStatus::Unproven => {
                    self.unproved.push(TrustEntry::new(
                        res.site.id.clone(),
                        "unsafe_safety:unproven",
                        loc,
                        None,
                    ));
                }
                SiteStatus::Refused => {
                    self.unproved.push(TrustEntry::new(
                        res.site.id.clone(),
                        "unsafe_safety:refused",
                        loc,
                        None,
                    ));
                }
            }
        }
        for (i, refusal) in report.refusals.iter().enumerate() {
            self.unproved.push(TrustEntry::new(
                format!("unsafe_safety:refusal[{i}]"),
                "unsafe_safety:refused",
                refusal.clone(),
                None,
            ));
        }
        self
    }

    /// Record an exact fixed-width BV+RUP Rust safety report from [`crate::unsafe_bv::check_rust_bv_safety`].
    pub fn record_bv_safety(&mut self, report: &BvSafetyReport) -> &mut Self {
        for (i, assumption) in report.assumptions.iter().enumerate() {
            self.record_trusted(
                format!("unsafe_bv:assumption[{i}]"),
                "tcb:unsafe_bv_assumption",
                assumption.clone(),
            );
        }
        for res in &report.results {
            let loc = format!(
                "{} (line {}): {}",
                res.site.function, res.site.span_line, res.site.description
            );
            match res.status {
                BvSiteStatus::Proven if res.kernel_checked => {
                    let digest = digest_json(&res.verdict);
                    self.proved.push(TrustEntry::new(
                        res.site.id.clone(),
                        "kernel:rup:unsafe_bv",
                        format!("{loc} (rup_steps={})", res.rup_steps),
                        digest,
                    ));
                }
                BvSiteStatus::Proven => {
                    self.unproved.push(TrustEntry::new(
                        res.site.id.clone(),
                        "unsafe_bv:unchecked",
                        format!("BV site marked Proven without RUP kernel check: {loc}"),
                        None,
                    ));
                }
                BvSiteStatus::Broken => {
                    self.unproved.push(TrustEntry::new(
                        res.site.id.clone(),
                        "unsafe_bv:broken",
                        format!("{loc} (counterexample={:?})", res.counterexample),
                        None,
                    ));
                }
                BvSiteStatus::Unproven => {
                    self.unproved.push(TrustEntry::new(
                        res.site.id.clone(),
                        "unsafe_bv:unproven",
                        loc,
                        None,
                    ));
                }
                BvSiteStatus::Refused => {
                    self.unproved.push(TrustEntry::new(
                        res.site.id.clone(),
                        "unsafe_bv:refused",
                        loc,
                        None,
                    ));
                }
            }
        }
        for (i, refusal) in report.refusals.iter().enumerate() {
            self.unproved.push(TrustEntry::new(
                format!("unsafe_bv:refusal[{i}]"),
                "unsafe_bv:refused",
                refusal.clone(),
                None,
            ));
        }
        self
    }

    /// Record an inductive `while`/`loop` `unsafe` safety report from [`crate::unsafe_loops_and_structs::check_rust_loop_safety`].
    pub fn record_loop_safety(&mut self, report: &LoopSafetyReport) -> &mut Self {
        for (i, assumption) in report.assumptions.iter().enumerate() {
            self.record_trusted(
                format!("unsafe_loop:assumption[{i}]"),
                "tcb:unsafe_loop_assumption",
                assumption.clone(),
            );
        }
        for res in &report.results {
            let loc = format!(
                "{} (line {}): {}",
                res.function, res.span_line, res.description
            );
            match res.status {
                SiteStatus::Proven => {
                    if let Some(v) = &res.verdict {
                        if v.proven && v.checked {
                            let digest = v.proof.as_ref().and_then(digest_json);
                            self.proved.push(TrustEntry::new(
                                res.id.clone(),
                                "kernel:unsafe_loop",
                                loc,
                                digest,
                            ));
                        } else {
                            self.unproved.push(TrustEntry::new(
                                res.id.clone(),
                                "unsafe_loop:unchecked",
                                format!("loop site marked Proven without checked verdict: {loc}"),
                                None,
                            ));
                        }
                    } else {
                        self.unproved.push(TrustEntry::new(
                            res.id.clone(),
                            "unsafe_loop:unchecked",
                            format!("loop site marked Proven without attached verdict: {loc}"),
                            None,
                        ));
                    }
                }
                SiteStatus::Broken => {
                    self.unproved.push(TrustEntry::new(
                        res.id.clone(),
                        "unsafe_loop:broken",
                        loc,
                        None,
                    ));
                }
                SiteStatus::Unproven => {
                    self.unproved.push(TrustEntry::new(
                        res.id.clone(),
                        "unsafe_loop:unproven",
                        loc,
                        None,
                    ));
                }
                SiteStatus::Refused => {
                    self.unproved.push(TrustEntry::new(
                        res.id.clone(),
                        "unsafe_loop:refused",
                        loc,
                        None,
                    ));
                }
            }
        }
        for (i, refusal) in report.refusals.iter().enumerate() {
            self.unproved.push(TrustEntry::new(
                format!("unsafe_loop:refusal[{i}]"),
                "unsafe_loop:refused",
                refusal.clone(),
                None,
            ));
        }
        self
    }

    /// Record a struct-level invariant, `MaybeUninit` init-bitmap & unwind-safety report from
    /// [`crate::unsafe_loops_and_structs::verify_unsafe_struct_rust`].
    pub fn record_unsafe_struct(&mut self, report: &UnsafeStructReport) -> &mut Self {
        for (i, assumption) in report.assumptions.iter().enumerate() {
            self.record_trusted(
                format!("unsafe_struct:assumption[{i}]"),
                "tcb:unsafe_struct_assumption",
                assumption.clone(),
            );
        }
        for res in &report.results {
            let loc = format!(
                "{} (line {}): {}",
                res.struct_name, res.span_line, res.description
            );
            match res.status {
                SiteStatus::Proven => {
                    if let Some(v) = &res.verdict {
                        if v.proven && v.checked {
                            let digest = v.proof.as_ref().and_then(digest_json);
                            self.proved.push(TrustEntry::new(
                                res.id.clone(),
                                "kernel:unsafe_struct",
                                loc,
                                digest,
                            ));
                        } else {
                            self.unproved.push(TrustEntry::new(
                                res.id.clone(),
                                "unsafe_struct:unchecked",
                                format!("struct obligation marked Proven without checked verdict: {loc}"),
                                None,
                            ));
                        }
                    } else {
                        self.unproved.push(TrustEntry::new(
                            res.id.clone(),
                            "unsafe_struct:unchecked",
                            format!("struct obligation marked Proven without attached verdict: {loc}"),
                            None,
                        ));
                    }
                }
                SiteStatus::Broken => {
                    self.unproved.push(TrustEntry::new(
                        res.id.clone(),
                        "unsafe_struct:broken",
                        loc,
                        None,
                    ));
                }
                SiteStatus::Unproven => {
                    self.unproved.push(TrustEntry::new(
                        res.id.clone(),
                        "unsafe_struct:unproven",
                        loc,
                        None,
                    ));
                }
                SiteStatus::Refused => {
                    self.unproved.push(TrustEntry::new(
                        res.id.clone(),
                        "unsafe_struct:refused",
                        loc,
                        None,
                    ));
                }
            }
        }
        for (i, refusal) in report.refusals.iter().enumerate() {
            self.unproved.push(TrustEntry::new(
                format!("unsafe_struct:refusal[{i}]"),
                "unsafe_struct:refused",
                refusal.clone(),
                None,
            ));
        }
        self
    }

    /// Record a Stage-2 stable `rustc --emit=mir` safety report from [`crate::unsafe_mir::check_rust_mir_safety`].
    pub fn record_mir_safety(&mut self, report: &MirSafetyReport) -> &mut Self {
        for (i, assumption) in report.assumptions.iter().enumerate() {
            self.record_trusted(
                format!("unsafe_mir:assumption[{i}]"),
                "tcb:unsafe_mir_assumption",
                assumption.clone(),
            );
        }
        for (i, err) in report.compile_errors.iter().enumerate() {
            self.unproved.push(TrustEntry::new(
                format!("unsafe_mir:compile_error[{i}]"),
                "unsafe_mir:compile_error",
                err.clone(),
                None,
            ));
        }
        for res in &report.results {
            let loc = format!(
                "{} ({}): {}",
                res.site.function, res.site.block, res.site.description
            );
            match res.status {
                SiteStatus::Proven => {
                    if let Some(v) = &res.verdict {
                        if v.proven && v.checked {
                            let digest = v.proof.as_ref().and_then(digest_json);
                            self.proved.push(TrustEntry::new(
                                res.site.id.clone(),
                                "kernel:unsafe_mir",
                                loc,
                                digest,
                            ));
                        } else {
                            self.unproved.push(TrustEntry::new(
                                res.site.id.clone(),
                                "unsafe_mir:unchecked",
                                format!("MIR site marked Proven without checked verdict: {loc}"),
                                None,
                            ));
                        }
                    } else {
                        self.unproved.push(TrustEntry::new(
                            res.site.id.clone(),
                            "unsafe_mir:unchecked",
                            format!("MIR site marked Proven without attached verdict: {loc}"),
                            None,
                        ));
                    }
                }
                SiteStatus::Broken => {
                    self.unproved.push(TrustEntry::new(
                        res.site.id.clone(),
                        "unsafe_mir:broken",
                        loc,
                        None,
                    ));
                }
                SiteStatus::Unproven => {
                    self.unproved.push(TrustEntry::new(
                        res.site.id.clone(),
                        "unsafe_mir:unproven",
                        loc,
                        None,
                    ));
                }
                SiteStatus::Refused => {
                    self.unproved.push(TrustEntry::new(
                        res.site.id.clone(),
                        "unsafe_mir:refused",
                        loc,
                        None,
                    ));
                }
            }
        }
        for (i, refusal) in report.refusals.iter().enumerate() {
            self.unproved.push(TrustEntry::new(
                format!("unsafe_mir:refusal[{i}]"),
                "unsafe_mir:refused",
                refusal.clone(),
                None,
            ));
        }
        self
    }

    /// Record a concurrent `unsafe` protocol report from [`crate::unsafe_concurrency::verify_concurrent_protocol`].
    pub fn record_concurrent_protocol(
        &mut self,
        report: &ConcurrentProtocolReport,
    ) -> &mut Self {
        for (i, assumption) in report.assumptions.iter().enumerate() {
            self.record_trusted(
                format!("unsafe_concurrency:{}:assumption[{i}]", report.name),
                "tcb:unsafe_concurrency_assumption",
                assumption.clone(),
            );
        }
        if report.all_proven
            && report.machine_proven
            && report.machine_checked
            && report.owicki_gries_conflict_free
            && report.owicki_gries_checked
        {
            let digest = report.verdict.proof.as_ref().and_then(digest_json);
            self.proved.push(TrustEntry::new(
                format!("concurrent_protocol:{}", report.name),
                "kernel:unsafe_concurrency",
                format!(
                    "protocol `{}` (roles: {}) kernel-proven + Owicki-Gries interference-free",
                    report.name,
                    report.roles.join(", ")
                ),
                digest,
            ));
        } else {
            self.unproved.push(TrustEntry::new(
                format!("concurrent_protocol:{}", report.name),
                "unsafe_concurrency:unproved",
                format!(
                    "protocol `{}` failed verification (machine_proven={}, machine_checked={}, og_free={}, og_checked={})",
                    report.name,
                    report.machine_proven,
                    report.machine_checked,
                    report.owicki_gries_conflict_free,
                    report.owicki_gries_checked,
                ),
                None,
            ));
        }
        self
    }

    /// Record a MIR transitive effect inference report from [`crate::effect_mir::analyze_rust_effects`].
    pub fn record_mir_effects(&mut self, report: &MirEffectReport) -> &mut Self {
        for (i, assumption) in report.assumptions.iter().enumerate() {
            self.record_trusted(
                format!("effect_mir:assumption[{i}]"),
                "tcb:effect_mir_assumption",
                assumption.clone(),
            );
        }
        for (i, err) in report.compile_errors.iter().enumerate() {
            self.unproved.push(TrustEntry::new(
                format!("effect_mir:compile_error[{i}]"),
                "effect_mir:compile_error",
                err.clone(),
                None,
            ));
        }
        for (name, summary) in &report.functions {
            let eff_list: Vec<&str> = summary
                .transitive_effects
                .iter()
                .map(|e| e.as_str())
                .collect();
            let detail = if eff_list.is_empty() {
                format!("function `{name}` inferred strictly pure (0 effects)")
            } else {
                format!(
                    "function `{name}` transitive effects: [{}] (no_alloc={}, deterministic={})",
                    eff_list.join(", "),
                    summary.is_no_alloc,
                    summary.is_deterministic
                )
            };
            let has_violation = report.violations.iter().any(|v| v.function == *name);
            if !has_violation && report.compile_errors.is_empty() {
                self.proved.push(TrustEntry::new(
                    format!("effect_mir:{name}"),
                    "mir:effects",
                    detail,
                    Some(summary.effect_digest.clone()),
                ));
            }
        }
        for (i, v) in report.violations.iter().enumerate() {
            self.unproved.push(TrustEntry::new(
                format!("effect_mir:violation[{i}]:{}", v.function),
                "effect_mir:violation",
                v.message.clone(),
                None,
            ));
        }
        self
    }

    /// Record a unified ordinary-function verification report from [`crate::rust_fn_verify::verify_rust_functions`].
    pub fn record_rust_fn_verify(&mut self, report: &UnifiedRustReport) -> &mut Self {
        for (i, assumption) in report.assumptions.iter().enumerate() {
            self.record_trusted(
                format!("rust_fn_verify:assumption[{i}]"),
                "tcb:rust_fn_verify_assumption",
                assumption.clone(),
            );
        }
        for ob in &report.obligations {
            let detail = format!("{} ({:?}): {}", ob.function, ob.tier, ob.description);
            match ob.status {
                ObligationStatus::Proven if ob.checked => {
                    self.proved.push(TrustEntry::new(
                        ob.id.clone(),
                        "kernel:rust_fn_verify",
                        detail,
                        None,
                    ));
                }
                ObligationStatus::Proven => {
                    self.unproved.push(TrustEntry::new(
                        ob.id.clone(),
                        "rust_fn_verify:unchecked",
                        format!("obligation marked Proven without kernel check: {detail}"),
                        None,
                    ));
                }
                ObligationStatus::Broken => {
                    self.unproved.push(TrustEntry::new(
                        ob.id.clone(),
                        "rust_fn_verify:broken",
                        detail,
                        None,
                    ));
                }
                ObligationStatus::Unproven => {
                    self.unproved.push(TrustEntry::new(
                        ob.id.clone(),
                        "rust_fn_verify:unproven",
                        detail,
                        None,
                    ));
                }
                ObligationStatus::Refused => {
                    self.unproved.push(TrustEntry::new(
                        ob.id.clone(),
                        "rust_fn_verify:refused",
                        detail,
                        None,
                    ));
                }
            }
        }
        for (i, refusal) in report.refusals.iter().enumerate() {
            self.unproved.push(TrustEntry::new(
                format!("rust_fn_verify:refusal[{i}]"),
                "rust_fn_verify:refused",
                refusal.clone(),
                None,
            ));
        }
        self
    }

    /// Record incremental proof-cache telemetry and flag any tampered replay detections.
    pub fn record_proof_cache(&mut self, stats: &CacheStats, mode: CacheMode) -> &mut Self {
        let detail = format!(
            "mode={mode:?}, hits={}, misses={}, replay_verified={}, cutoffs={}, fast_domain={}",
            stats.hits,
            stats.misses,
            stats.replay_verified,
            stats.cutoffs,
            stats.fast_domain_discharges,
        );
        match mode {
            CacheMode::ZeroTrustReplay => {
                self.runtime_checked.push(TrustEntry::new(
                    "proof_cache",
                    "cache:zero_trust_replay",
                    detail,
                    None,
                ));
            }
            CacheMode::FastSkip => {
                self.tested_only.push(TrustEntry::new(
                    "proof_cache",
                    "cache:fast_skip",
                    format!("{detail} (not kernel-replayed on hits)"),
                    None,
                ));
            }
        }
        if stats.replay_rejected_tampered > 0 {
            self.unproved.push(TrustEntry::new(
                "proof_cache:tampered",
                "cache:tampered_entry_rejected",
                format!(
                    "{} cached proof entry/entries failed kernel replay and were rejected",
                    stats.replay_rejected_tampered
                ),
                None,
            ));
        }
        self
    }

    /// Record a multi-rule [`ConflictReport`] from `check_conflicts`.
    pub fn record_conflicts(&mut self, report: &ConflictReport) -> &mut Self {
        if report.conflict_free && report.proven_conflict_free && report.checked {
            self.proved.push(TrustEntry::new(
                "multi_rule_conflicts",
                "kernel:conflicts",
                "proven conflict-free (schema, satisfiability, Owicki-Gries interference, decisions, cross-dead flags)",
                None,
            ));
            return self;
        }
        if report.conflict_free {
            self.unproved.push(TrustEntry::new(
                "multi_rule_conflicts",
                "conflicts:unproven",
                "no concrete conflict found, but conflict-freedom was not fully kernel-proven",
                None,
            ));
            return self;
        }
        for c in &report.schema_conflicts {
            self.unproved.push(TrustEntry::new(
                format!("conflict:schema:{}", c.symbol),
                "conflicts:schema",
                format!("{} vs {}: {}", c.rules.0, c.rules.1, c.detail),
                None,
            ));
        }
        for c in &report.satisfiability_conflicts {
            self.unproved.push(TrustEntry::new(
                format!("conflict:sat:{}", c.rules.join("+")),
                "conflicts:satisfiability",
                c.detail.clone(),
                None,
            ));
        }
        for c in &report.interference_conflicts {
            self.unproved.push(TrustEntry::new(
                format!("conflict:interference:{}->{}::{}", c.writer, c.target, c.law),
                "conflicts:interference",
                c.detail.clone(),
                None,
            ));
        }
        for c in &report.decision_conflicts {
            self.unproved.push(TrustEntry::new(
                format!("conflict:decision:{}:{}vs{}", c.flag, c.rules.0, c.rules.1),
                "conflicts:decision",
                format!("decision disagreement on flag `{}`", c.flag),
                None,
            ));
        }
        for c in &report.dead_transition_conflicts {
            self.unproved.push(TrustEntry::new(
                format!("conflict:dead_flag:{}::{}", c.disabled_rule, c.flag),
                "conflicts:dead_transition",
                format!(
                    "flag `{}` in `{}` permanently disabled by `{}`",
                    c.flag, c.disabled_rule, c.disabled_by
                ),
                None,
            ));
        }
        self
    }

    /// Record an active runtime enforcement boundary (e.g. `PolicyShield`, `Guard`/`Gate`
    /// `assume` check, `SAFE_MAX` bounds guard).
    pub fn record_runtime_check(
        &mut self,
        name: impl Into<String>,
        detail: impl Into<String>,
    ) -> &mut Self {
        self.runtime_checked
            .push(TrustEntry::new(name, "runtime", detail, None));
        self
    }

    /// Convenience helper recording a live [`PolicyShield`] as a runtime enforcement check
    /// (with its canonical machine digest).
    pub fn record_policy_shield(
        &mut self,
        shield: &PolicyShield,
        detail: impl Into<String>,
    ) -> &mut Self {
        let digest = Some(machine_digest(shield.machine()));
        self.runtime_checked.push(TrustEntry::new(
            format!("PolicyShield({})", shield.machine().name),
            "runtime:policy_shield",
            detail,
            digest,
        ));
        self
    }

    /// Record test-only evidence (differential sampling, red-team runs, trace conformance).
    pub fn record_tested(
        &mut self,
        name: impl Into<String>,
        detail: impl Into<String>,
    ) -> &mut Self {
        self.tested_only
            .push(TrustEntry::new(name, "tested", detail, None));
        self
    }

    /// Convenience helper recording an offline [`TraceConformanceReport`].
    pub fn record_trace_conformance(
        &mut self,
        name: impl Into<String>,
        report: &TraceConformanceReport,
    ) -> &mut Self {
        let name = name.into();
        if report.ok {
            self.tested_only.push(TrustEntry::new(
                name,
                "tested:trace_conformance",
                format!("trace conformed across {} step(s)", report.steps),
                None,
            ));
        } else {
            let msg = report
                .failure
                .as_ref()
                .map(|f| format!("step {}: {}", f.step, f.message))
                .unwrap_or_else(|| "trace conformance failed".to_string());
            self.unproved.push(TrustEntry::new(
                name,
                "trace_conformance:failed",
                msg,
                None,
            ));
        }
        self
    }

    /// Record a machine-readable [`HandoffAssumptionLedger`] (`gdp-wired/handoff-assumptions/v1`),
    /// mapping every `externalLibs` / `@[megatheorem]` / external axiom entry 1:1 into `trusted`
    /// and refusing any forbidden soundness-bypass axiom (`sorryAx`, `Lean.ofReduceBool`, etc.)
    /// fail-closed into `unproved`.
    pub fn record_assumption_ledger(&mut self, ledger: &HandoffAssumptionLedger) -> &mut Self {
        let mut forbidden_found = Vec::new();
        for ax in &ledger.permitted_axioms {
            if is_forbidden_lean_axiom(ax) {
                forbidden_found.push(ax.clone());
            }
        }
        for m in &ledger.megatheorems {
            if is_forbidden_lean_axiom(&m.name) {
                forbidden_found.push(m.name.clone());
            }
            for ax in &m.axioms {
                if is_forbidden_lean_axiom(ax) {
                    forbidden_found.push(ax.clone());
                }
            }
        }
        if !forbidden_found.is_empty() {
            forbidden_found.sort();
            forbidden_found.dedup();
            self.unproved.push(TrustEntry::new(
                format!("lean_assumptions:{}", ledger.id),
                "lean4:forbidden_axiom",
                format!(
                    "assumption ledger '{}' attempted to permit forbidden axiom(s): {}",
                    ledger.id,
                    forbidden_found.join(", ")
                ),
                None,
            ));
            return self;
        }

        if !ledger.entries.is_empty() {
            for entry in &ledger.entries {
                let scope = match entry.kind.as_str() {
                    "megatheorem" => "tcb:lean_megatheorem",
                    "external-axiom" => "tcb:lean_external_axiom",
                    "external-lib" => "tcb:lean_external_lib",
                    _ => "tcb:lean_assumption",
                };
                self.record_trusted(
                    format!("lean:{}:{}", ledger.id, entry.id),
                    scope,
                    entry.verdict_assume.clone(),
                );
            }
        } else {
            for (i, assume) in ledger.verdict_assumes.iter().enumerate() {
                self.record_trusted(
                    format!("lean:{}:assume[{i}]", ledger.id),
                    "tcb:lean_assumption",
                    assume.clone(),
                );
            }
        }

        if !self.assumption_ledgers.contains(ledger) {
            self.assumption_ledgers.push(ledger.clone());
        }
        self
    }

    /// Record a Lean 4.37.1 statement-pinned handoff receipt (`lake comparator` + `leanchecker` +
    /// optional multi-checker + assumption ledger).
    ///
    /// Strictly fail-closed:
    /// - Refuses `leanchecker == false`, empty theorem list, or missing theorem axiom coverage.
    /// - Refuses ANY forbidden axiom (`sorryAx`, `sorry`, `admit`, `Lean.ofReduceBool`,
    ///   `Lean.trustCompiler`, `*native_decide.ax_*`), even if forged into `permitted_axioms`.
    /// - Refuses ANY axiom outside `STANDARD_LEAN_AXIOMS` + explicitly declared megatheorems/axioms.
    /// - Refuses a failed `lake comparator` receipt (`passed == false`) or failed extra checker.
    pub fn record_lean_handoff(&mut self, receipt: &LeanHandoffReceipt) -> &mut Self {
        let mut errors: Vec<String> = Vec::new();
        let mut allowed: BTreeSet<String> = STANDARD_LEAN_AXIOMS
            .iter()
            .map(|s| (*s).to_string())
            .collect();

        if let Some(ledger) = &receipt.assumption_ledger {
            let before_unproved = self.unproved.len();
            self.record_assumption_ledger(ledger);
            if self.unproved.len() > before_unproved {
                errors.push("assumption ledger contained forbidden axiom(s)".into());
            } else {
                for m in &ledger.megatheorems {
                    let axs = if m.axioms.is_empty() {
                        vec![m.name.clone()]
                    } else {
                        m.axioms.clone()
                    };
                    for ax in axs {
                        if is_forbidden_lean_axiom(&ax) {
                            errors.push(format!("forbidden axiom '{ax}' in megatheorem '{}'", m.name));
                        } else {
                            allowed.insert(ax);
                        }
                    }
                }
            }
        }

        if !receipt.leanchecker {
            errors.push("leanchecker --fresh was not confirmed (leanchecker == false)".into());
        }
        if receipt.theorems.is_empty() {
            errors.push("receipt lists zero required theorems".into());
        }

        // Audit every theorem's axioms fail-closed.
        let mut observed_external: BTreeSet<String> = BTreeSet::new();
        for thm in &receipt.theorems {
            match receipt.axioms.get(thm) {
                None => errors.push(format!("missing axiom report for required theorem '{thm}'")),
                Some(axs) => {
                    for ax in axs {
                        if is_forbidden_lean_axiom(ax) {
                            errors.push(format!("theorem '{thm}' depends on forbidden axiom '{ax}'"));
                        } else if !allowed.contains(ax) {
                            errors.push(format!("theorem '{thm}' depends on undeclared axiom '{ax}'"));
                        } else if !STANDARD_LEAN_AXIOMS.contains(&ax.as_str()) {
                            observed_external.insert(ax.clone());
                        }
                    }
                }
            }
        }

        // Validate comparator receipt if present.
        let mut comparator_mode = "leanchecker".to_string();
        if let Some(comp) = &receipt.comparator {
            for ax in &comp.permitted_axioms {
                if is_forbidden_lean_axiom(ax) {
                    errors.push(format!("comparator permitted forbidden axiom '{ax}'"));
                }
            }
            for (k_name, k_judgement) in &comp.kernel_reports {
                if k_judgement != "success" {
                    errors.push(format!(
                        "comparator kernel '{k_name}' did not succeed (judgement={k_judgement})"
                    ));
                }
            }
            if comp.mode != "disabled" && !comp.passed {
                errors.push(format!(
                    "comparator ({}) did not pass{}",
                    comp.mode,
                    comp.detail
                        .as_deref()
                        .map(|d| format!(": {d}"))
                        .unwrap_or_default()
                ));
            } else if comp.mode != "disabled" {
                comparator_mode = comp.mode.clone();
                self.comparator_receipts.push(comp.clone());
            }
        }

        // Validate extra multi-checker receipts fail-closed.
        let mut passed_checkers: Vec<String> = Vec::new();
        for chk in &receipt.extra_checkers {
            match chk.status.as_str() {
                "passed" => passed_checkers.push(chk.name.clone()),
                "unavailable" => {}
                other => errors.push(format!(
                    "extra checker '{}' ({}) did not pass (status={other})",
                    chk.name, chk.binary
                )),
            }
        }

        if !errors.is_empty() {
            self.unproved.push(TrustEntry::new(
                format!("lean_handoff:{}", receipt.id),
                "lean4:handoff_refused",
                errors.join("; "),
                Some(receipt.olean_sha256.clone()),
            ));
            return self;
        }

        let scope = if comparator_mode == "lake-comparator" {
            "lean4:comparator"
        } else {
            "lean4:handoff"
        };
        let mut checkers = vec!["leanchecker --fresh".to_string()];
        if comparator_mode == "lake-comparator" {
            checkers.insert(0, "lake comparator".to_string());
        }
        checkers.extend(passed_checkers);
        let axiom_note = if observed_external.is_empty() {
            "standard axioms only".to_string()
        } else {
            let list: Vec<String> = observed_external.into_iter().collect();
            format!("declared external axioms: [{}]", list.join(", "))
        };
        self.proved.push(TrustEntry::new(
            format!("lean_handoff:{}", receipt.id),
            scope,
            format!(
                "discharged {} fn(s), {} theorem(s) via [{}] ({})",
                receipt.discharged_fns.len(),
                receipt.theorems.len(),
                checkers.join(", "),
                axiom_note
            ),
            Some(receipt.olean_sha256.clone()),
        ));
        self
    }

    /// Record an anti-leanslop [`ProofSummaryReceipt`], refusing unchecked summaries fail-closed.
    pub fn record_proof_summary(&mut self, summary: &ProofSummaryReceipt) -> &mut Self {
        if !summary.kernel_checked {
            self.unproved.push(TrustEntry::new(
                format!("proof_summary:{}", summary.rule_name),
                "proof_summary:unchecked",
                "refused proof summary without kernel_checked == true",
                summary.digest.clone(),
            ));
            return self;
        }
        self.proof_summaries.push(summary.clone());
        self
    }

    /// Return the exact deterministic 1:1 `verdict.assumes` list across all recorded Lean
    /// assumption ledgers and `verdict.assumes` entries.
    pub fn verdict_assumes(&self) -> Vec<String> {
        let mut out = Vec::new();
        for ledger in &self.assumption_ledgers {
            for a in &ledger.verdict_assumes {
                if !out.contains(a) {
                    out.push(a.clone());
                }
            }
        }
        for t in &self.trusted {
            if t.scope == "assumption" && !out.contains(&t.detail) {
                out.push(t.detail.clone());
            }
        }
        out
    }

    /// Returns `true` iff no unproved, unchecked, broken, refused, dirty, or conflicting findings
    /// have been recorded.
    pub fn is_clean(&self) -> bool {
        self.unproved.is_empty()
    }

    /// Serialize the full trust report as a structured `serde_json::Value`.
    pub fn to_json(&self) -> serde_json::Value {
        let mut map = serde_json::Map::new();
        map.insert("clean".into(), serde_json::json!(self.is_clean()));
        map.insert(
            "summary".into(),
            serde_json::json!({
                "proved": self.proved.len(),
                "runtime_checked": self.runtime_checked.len(),
                "tested_only": self.tested_only.len(),
                "trusted": self.trusted.len(),
                "unproved": self.unproved.len(),
                "assumption_ledgers": self.assumption_ledgers.len(),
                "comparator_receipts": self.comparator_receipts.len(),
                "proof_summaries": self.proof_summaries.len(),
            }),
        );
        map.insert("proved".into(), serde_json::json!(self.proved));
        map.insert("runtime_checked".into(), serde_json::json!(self.runtime_checked));
        map.insert("tested_only".into(), serde_json::json!(self.tested_only));
        map.insert("trusted".into(), serde_json::json!(self.trusted));
        map.insert("unproved".into(), serde_json::json!(self.unproved));
        if !self.assumption_ledgers.is_empty() {
            map.insert(
                "assumption_ledgers".into(),
                serde_json::json!(self.assumption_ledgers),
            );
            map.insert(
                "verdict_assumes".into(),
                serde_json::json!(self.verdict_assumes()),
            );
        }
        if !self.comparator_receipts.is_empty() {
            map.insert(
                "comparator_receipts".into(),
                serde_json::json!(self.comparator_receipts),
            );
        }
        if !self.proof_summaries.is_empty() {
            map.insert(
                "proof_summaries".into(),
                serde_json::json!(self.proof_summaries),
            );
        }
        serde_json::Value::Object(map)
    }

    /// Render a crisp, scannable CLI/CI ledger summarizing every section of the trust report.
    pub fn render_text(&self) -> String {
        let mut out = String::new();
        let status = if self.is_clean() { "CLEAN" } else { "UNCLEAN" };
        let _ = writeln!(out, "=== gdp-wired Build Trust Report [{status}] ===");
        let _ = writeln!(
            out,
            "Summary: {} proved | {} runtime-checked | {} tested-only | {} trusted (TCB) | {} unproved",
            self.proved.len(),
            self.runtime_checked.len(),
            self.tested_only.len(),
            self.trusted.len(),
            self.unproved.len(),
        );

        fn render_section(out: &mut String, title: &str, entries: &[TrustEntry]) {
            let _ = writeln!(out, "\n[{title}] ({})", entries.len());
            if entries.is_empty() {
                let _ = writeln!(out, "  (none)");
                return;
            }
            for e in entries {
                let dig = match &e.digest {
                    Some(d) => {
                        let short: String = d.chars().take(12).collect();
                        format!(" [sha256:{short}]")
                    }
                    None => String::new(),
                };
                let _ = writeln!(out, "  - [{}] {} — {}{}", e.scope, e.name, e.detail, dig);
            }
        }

        render_section(&mut out, "PROVED (kernel-checked)", &self.proved);
        render_section(&mut out, "RUNTIME-CHECKED", &self.runtime_checked);
        render_section(&mut out, "TESTED-ONLY", &self.tested_only);
        if !self.unproved.is_empty() {
            render_section(&mut out, "UNPROVED / FINDINGS", &self.unproved);
        }
        render_section(&mut out, "TRUSTED (TCB & explicit assumptions)", &self.trusted);
        if !self.comparator_receipts.is_empty() {
            let _ = writeln!(out, "\n[LEAN COMPARATOR] ({})", self.comparator_receipts.len());
            for c in &self.comparator_receipts {
                let _ = writeln!(
                    out,
                    "  - [{}] {} -> {} (passed={}, permitted_axioms={})",
                    c.mode,
                    c.challenge_module,
                    c.solution_module,
                    c.passed,
                    c.permitted_axioms.len()
                );
            }
        }
        if !self.proof_summaries.is_empty() {
            let _ = writeln!(out, "\n[PROOF SUMMARIES] ({})", self.proof_summaries.len());
            for s in &self.proof_summaries {
                let _ = writeln!(
                    out,
                    "  - {} — {} obligation(s), {}→{} nodes, {}→{} steps, {} core row(s)",
                    s.rule_name,
                    s.total_obligations,
                    s.original_nodes,
                    s.compressed_nodes,
                    s.original_steps,
                    s.compressed_steps,
                    s.farkas_core_rows
                );
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::conflicts::{CheckConflictsOptions, MachineEntry, check_conflicts};
    use crate::inspect::audit_rule;
    use crate::unsafe_safety::check_rust_safety;
    use gdp_wired_ir::{Env, RuleBuilder, WorkBudget, when};
    use gdp_wired_solver::{BvCond, BvExpr, ProveOptions, prove_bv_law, prove_laws};
    use indexmap::IndexMap;

    #[test]
    fn full_build_trust_report_combines_all_signals_json_and_text() {
        // 1. Standard proven Verdict + Hygiene Audit + PolicyShield runtime check
        let mut rb = RuleBuilder::new("rate_cap");
        let cap = rb.param("cap");
        rb.pre(cap.at_least(1));
        let amt = rb.input("amt");
        rb.assume(amt.at_least(1));
        let used = rb.state("used", 0);
        let allow = rb.flag("allow", (used.clone() + amt.clone()).at_most(&cap));
        rb.set_state(&used, when(allow, used.clone() + amt, used.clone()));
        let law = rb.law("used_le_cap", used.at_most(&cap));
        let mach = rb.build();
        let laws = vec![law];

        let mut opts = ProveOptions::default();
        let verdict = prove_laws(&mach, &laws, &mut opts);
        assert!(verdict.proven && verdict.checked);

        let audit = audit_rule(&mach, &laws, &[], &mut opts);
        assert!(audit.clean);

        let mut params = Env::new();
        params.insert("cap".into(), 100);
        let shield = PolicyShield::from_verified(mach.clone(), params, verdict.clone())
            .expect("verified shield");

        // 2. Proven bit-vector RUP Verdict (u32 safe average)
        let a = BvExpr::u32_var("a");
        let b = BvExpr::u32_var("b");
        let avg = BvExpr::checked_add(
            a.clone(),
            BvExpr::udiv(BvExpr::checked_sub(b.clone(), a.clone()), BvExpr::konst(2, 32)),
        );
        let bv_claim = BvCond::implies(
            BvCond::ule(a.clone(), b.clone()),
            BvCond::and(BvCond::ule(a, avg.clone()), BvCond::ule(avg, b)),
        );
        let mut bv_budget = WorkBudget::unlimited();
        let bv_verdict = prove_bv_law("safe_average_u32", &bv_claim, true, &mut bv_budget);
        assert!(matches!(bv_verdict, BvVerdict::Proven { checked: true, .. }));

        // 3. Stage-1 Rust unsafe SafetyReport
        let rust_src = r#"
            pub fn safe_get(xs: &[u64], i: usize) -> u64 {
                if i < xs.len() {
                    unsafe { *xs.get_unchecked(i) }
                } else {
                    0
                }
            }
        "#;
        let safety_report = check_rust_safety(rust_src);
        assert!(safety_report.all_proven, "expected safe_get to prove cleanly: {safety_report:?}");

        // 4. Multi-rule ConflictReport (conflict-free pair)
        let mut rb2 = RuleBuilder::new("observer");
        let cap2 = rb2.param("cap");
        rb2.pre(cap2.at_least(1));
        let used2 = rb2.state("used", 0);
        rb2.set_state(&used2, used2.clone());
        let law2 = rb2.law("obs_le_cap", used2.at_most(&cap2));
        let mach2 = rb2.build();

        let entries = vec![
            MachineEntry {
                name: "rate_cap".into(),
                machine: mach,
                laws,
                step_laws: Vec::new(),
                bindings: IndexMap::new(),
            },
            MachineEntry {
                name: "observer".into(),
                machine: mach2,
                laws: vec![law2],
                step_laws: Vec::new(),
                bindings: IndexMap::new(),
            },
        ];
        let conflict_report = check_conflicts(&entries, &CheckConflictsOptions::default());
        assert!(
            conflict_report.conflict_free && conflict_report.proven_conflict_free && conflict_report.checked,
            "expected conflict-free report, got {conflict_report:?}"
        );

        // Assemble unified TrustReport
        let mut report = TrustReport::new();
        report
            .record_verdict("rate_cap::used_le_cap", "kernel:check_laws", &verdict)
            .record_bv_verdict("safe_average_u32", &bv_verdict)
            .record_audit(&audit)
            .record_safety(&safety_report)
            .record_conflicts(&conflict_report)
            .record_policy_shield(&shield, "runtime fail-closed flag gating & assume/SAFE_MAX enforcement")
            .record_runtime_check("SAFE_MAX_guard", "runtime 2^53 - 1 integer overflow boundary check")
            .record_tested("differential_sampling", "1,000 seeded random trace steps matched reference semantics");

        assert!(report.is_clean(), "expected clean report, got:\n{}", report.render_text());
        assert!(report.proved.len() >= 5);
        assert_eq!(report.runtime_checked.len(), 2);
        assert_eq!(report.tested_only.len(), 1);
        // Default TCB (3) + Stage-1 unsafe safety assumptions
        assert!(report.trusted.len() >= 3);

        // Verify JSON serialization & structure
        let json = report.to_json();
        assert_eq!(json["clean"], true);
        assert_eq!(json["summary"]["unproved"], 0);
        assert!(json["summary"]["proved"].as_u64().unwrap() >= 5);
        assert!(json["proved"].as_array().unwrap().iter().any(|e| e["scope"] == "kernel:rup"));
        assert!(json["proved"].as_array().unwrap().iter().any(|e| e["scope"] == "kernel:check_laws"));
        assert!(json["proved"].as_array().unwrap().iter().any(|e| e["scope"] == "kernel:unsafe_safety"));
        assert!(json["proved"].as_array().unwrap().iter().any(|e| e["scope"] == "kernel:conflicts"));
        assert!(json["trusted"].as_array().unwrap().iter().any(|e| e["name"] == "gdp-wired-kernel::rup"));

        // Verify readable text rendering
        let text = report.render_text();
        assert!(text.contains("Build Trust Report [CLEAN]"));
        assert!(text.contains("PROVED (kernel-checked)"));
        assert!(text.contains("kernel:rup"));
        assert!(text.contains("safe_average_u32"));
        assert!(text.contains("RUNTIME-CHECKED"));
        assert!(text.contains("PolicyShield(rate_cap)"));
        assert!(text.contains("TESTED-ONLY"));
        assert!(text.contains("TRUSTED (TCB & explicit assumptions)"));
        assert!(text.contains("gdp-wired-kernel::rup"));
    }

    #[test]
    fn dirty_bv_counterexample_or_unchecked_verdict_marks_report_unclean() {
        let a = BvExpr::u8_var("a");
        let b = BvExpr::u8_var("b");
        let broken = BvCond::no_overflow(BvExpr::checked_add(a, b));
        let mut budget = WorkBudget::unlimited();
        let bv_v = prove_bv_law("u8_add_never_overflows", &broken, true, &mut budget);

        let mut report = TrustReport::new();
        report.record_bv_verdict("u8_add_never_overflows", &bv_v);
        assert!(!report.is_clean());
        assert_eq!(report.unproved.len(), 1);
        assert!(report.render_text().contains("Build Trust Report [UNCLEAN]"));
        assert!(report.render_text().contains("UNPROVED / FINDINGS"));
        assert_eq!(report.to_json()["clean"], false);

        // Unchecked verdict (proven=true, checked=false) MUST be refused into unproved
        let mut fake_v = Verdict::proven_checked(None);
        fake_v.checked = false;
        report.record_verdict("tampered_verdict", "kernel:check_laws", &fake_v);
        assert_eq!(report.proved.len(), 0);
        assert_eq!(report.unproved.len(), 2);

        // Broken & refused Rust safety report + dirty audit report + JSON serde round-trip
        let broken_src = r#"
            pub fn bad_get(xs: &[u64], i: usize) -> u64 {
                unsafe { *xs.get_unchecked(i) }
            }
        "#;
        let bad_safety = check_rust_safety(broken_src);
        assert!(!bad_safety.all_proven);
        report.record_safety(&bad_safety);
        assert!(report.unproved.iter().any(|e| e.scope == "unsafe_safety:broken"));

        let dirty_audit = AuditReport {
            clean: false,
            pre_unsatisfiable: false,
            assume_unsatisfiable: false,
            dead_flags: vec!["never_fires".into()],
            always_true_flags: Vec::new(),
            vacuous_step_laws: Vec::new(),
            shadowed_arms: Vec::new(),
        };
        report.record_audit(&dirty_audit);
        assert!(report.unproved.iter().any(|e| e.name.contains("never_fires")));

        let raw = serde_json::to_string(&report).expect("serialize TrustReport");
        let roundtrip: TrustReport = serde_json::from_str(&raw).expect("deserialize TrustReport");
        assert_eq!(roundtrip, report);
    }

    #[test]
    fn lean_handoff_comparator_megatheorem_ledger_and_fail_closed_axiom_audits() {
        // Deserialize TypeScript camelCase FactHandoffReceipt + HandoffAssumptionLedger JSON directly!
        let ts_json = serde_json::json!({
            "schema": "gdp-wired/lean-handoff/v1",
            "id": "handshakes",
            "specSha256": "aaaa",
            "challengeSha256": "bbbb",
            "comparatorJsonSha256": "cccc",
            "proofSha256": "dddd",
            "oleanSha256": "eeee1234567890",
            "leanchecker": true,
            "comparator": {
                "mode": "lake-comparator",
                "passed": true,
                "challengeModule": "Challenge",
                "solutionModule": "Verifier",
                "permittedAxioms": ["propext", "Quot.sound", "Classical.choice", "PaperLib.Handshake.thm"]
            },
            "extraCheckers": [
                {"name": "lean4lean", "binary": "lean4lean", "status": "passed", "durationMs": 42, "output": "ok"}
            ],
            "assumptionLedger": {
                "schema": "gdp-wired/handoff-assumptions/v1",
                "id": "handshakes",
                "leanVersion": "4.37.1",
                "challengeModule": "Challenge",
                "solutionModule": "Verifier",
                "permittedAxioms": ["propext", "Quot.sound", "Classical.choice", "PaperLib.Handshake.thm"],
                "standardAxiomsOnly": false,
                "externalLibs": [{"name": "PaperLib", "lakePackage": "PaperLib", "imports": ["PaperLib"]}],
                "megatheorems": [{
                    "name": "PaperLib.Handshake.thm",
                    "library": "PaperLib",
                    "citation": "arXiv:2601.00001",
                    "kind": "megatheorem",
                    "axioms": ["PaperLib.Handshake.thm"]
                }],
                "entries": [
                    {
                        "id": "external-lib:PaperLib",
                        "kind": "external-lib",
                        "name": "PaperLib",
                        "library": "PaperLib",
                        "axioms": [],
                        "verdictAssume": "lean:external-lib:PaperLib"
                    },
                    {
                        "id": "megatheorem:PaperLib.Handshake.thm",
                        "kind": "megatheorem",
                        "name": "PaperLib.Handshake.thm",
                        "library": "PaperLib",
                        "citation": "arXiv:2601.00001",
                        "axioms": ["PaperLib.Handshake.thm"],
                        "verdictAssume": "lean:megatheorem:PaperLib.Handshake.thm (library=PaperLib, citation=arXiv:2601.00001)",
                        "used": true
                    }
                ],
                "verdictAssumes": [
                    "lean:external-lib:PaperLib",
                    "lean:megatheorem:PaperLib.Handshake.thm (library=PaperLib, citation=arXiv:2601.00001)"
                ],
                "noExternalAxioms": false
            },
            "usedExternalAxioms": ["PaperLib.Handshake.thm"],
            "standardAxiomsOnly": false,
            "version": "Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)",
            "dischargedFns": ["pairs"],
            "theorems": ["verified_handshakes_fact_0", "verified_handshakes_handoff_facts"],
            "axioms": {
                "verified_handshakes_fact_0": ["propext", "PaperLib.Handshake.thm"],
                "verified_handshakes_handoff_facts": ["propext", "Quot.sound"]
            }
        });

        let receipt: LeanHandoffReceipt =
            serde_json::from_value(ts_json).expect("deserialize TS handoff receipt");

        let mut report = TrustReport::new();
        report.record_lean_handoff(&receipt);
        assert!(report.is_clean(), "expected clean report, got:\n{}", report.render_text());
        assert_eq!(report.proved.len(), 1);
        assert_eq!(report.proved[0].scope, "lean4:comparator");
        assert!(report.proved[0].detail.contains("lake comparator"));
        assert!(report.proved[0].detail.contains("lean4lean"));
        assert_eq!(report.comparator_receipts.len(), 1);
        assert_eq!(report.assumption_ledgers.len(), 1);
        assert_eq!(
            report.verdict_assumes(),
            vec![
                "lean:external-lib:PaperLib".to_string(),
                "lean:megatheorem:PaperLib.Handshake.thm (library=PaperLib, citation=arXiv:2601.00001)".to_string(),
            ]
        );
        assert!(report.render_text().contains("[LEAN COMPARATOR]"));

        // Fail-closed: undeclared custom axiom MUST be refused into unproved!
        let mut undeclared = receipt.clone();
        undeclared.axioms.insert(
            "verified_handshakes_fact_0".into(),
            vec!["Evil.undeclared".into()],
        );
        let mut r_undeclared = TrustReport::new();
        r_undeclared.record_lean_handoff(&undeclared);
        assert!(!r_undeclared.is_clean());
        assert!(r_undeclared.proved.is_empty());
        assert!(r_undeclared.unproved[0].detail.contains("undeclared axiom 'Evil.undeclared'"));

        // Fail-closed: sorryAx MUST be refused even if forged into megatheorems & permitted_axioms!
        let mut forged_sorry = receipt.clone();
        forged_sorry.axioms.insert(
            "verified_handshakes_fact_0".into(),
            vec!["sorryAx".into()],
        );
        if let Some(ref mut l) = forged_sorry.assumption_ledger {
            l.permitted_axioms.push("sorryAx".into());
            l.megatheorems.push(MegatheoremSpec {
                name: "sorryAx".into(),
                library: None,
                citation: None,
                kind: "external-axiom".into(),
                axioms: vec!["sorryAx".into()],
            });
        }
        let mut r_sorry = TrustReport::new();
        r_sorry.record_lean_handoff(&forged_sorry);
        assert!(!r_sorry.is_clean());
        assert!(r_sorry.proved.is_empty());

        // Fail-closed: failed comparator OR failed extra checker MUST be refused!
        let mut failed_comp = receipt.clone();
        failed_comp.comparator.as_mut().unwrap().passed = false;
        let mut r_comp = TrustReport::new();
        r_comp.record_lean_handoff(&failed_comp);
        assert!(!r_comp.is_clean());
        assert!(r_comp.proved.is_empty());

        let mut failed_extra = receipt.clone();
        failed_extra.extra_checkers[0].status = "failed".into();
        let mut r_extra = TrustReport::new();
        r_extra.record_lean_handoff(&failed_extra);
        assert!(!r_extra.is_clean());
        assert!(r_extra.proved.is_empty());

        // Proof summary helper on a real proven Verdict + fail-closed unchecked refusal
        let mut rb = RuleBuilder::new("summary_cap");
        let cap = rb.param("cap");
        rb.pre(cap.at_least(1));
        let amt = rb.input("amt");
        let used = rb.state("used", 0);
        let allow = rb.flag("allow", (used.clone() + amt.clone()).at_most(&cap));
        rb.set_state(&used, when(allow, used.clone() + amt, used.clone()));
        let law = rb.law("used_le_cap", used.at_most(&cap));
        let mach = rb.build();
        let mut opts = ProveOptions::default();
        let verdict = prove_laws(&mach, &[law], &mut opts);
        assert!(verdict.proven && verdict.checked);

        let summary = summarize_verdict_rust("summary_cap", &verdict);
        assert!(summary.kernel_checked);
        assert!(summary.total_obligations >= 2);
        assert!(summary.farkas_core_rows > 0);
        assert!(summary.markdown.as_deref().unwrap().contains("[CHECKED]"));

        report.record_proof_summary(&summary);
        assert!(report.is_clean());
        assert!(report.render_text().contains("[PROOF SUMMARIES]"));
        assert_eq!(report.to_json()["summary"]["proof_summaries"], 1);

        // Serde round-trip with all new fields populated
        let raw = serde_json::to_string(&report).expect("serialize full TrustReport");
        let roundtrip: TrustReport = serde_json::from_str(&raw).expect("deserialize full TrustReport");
        assert_eq!(roundtrip, report);

        // Unchecked proof summary MUST be refused fail-closed
        let mut bad_summary = summary;
        bad_summary.kernel_checked = false;
        let mut r_bad_sum = TrustReport::new();
        r_bad_sum.record_proof_summary(&bad_summary);
        assert!(!r_bad_sum.is_clean());
    }
}
