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
use gdp_wired_ir::Verdict;
use gdp_wired_solver::BvVerdict;
use serde::{Deserialize, Serialize};
use std::fmt::Write as _;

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

    /// Returns `true` iff no unproved, unchecked, broken, refused, dirty, or conflicting findings
    /// have been recorded.
    pub fn is_clean(&self) -> bool {
        self.unproved.is_empty()
    }

    /// Serialize the full trust report as a structured `serde_json::Value`.
    pub fn to_json(&self) -> serde_json::Value {
        serde_json::json!({
            "clean": self.is_clean(),
            "summary": {
                "proved": self.proved.len(),
                "runtime_checked": self.runtime_checked.len(),
                "tested_only": self.tested_only.len(),
                "trusted": self.trusted.len(),
                "unproved": self.unproved.len(),
            },
            "proved": self.proved,
            "runtime_checked": self.runtime_checked,
            "tested_only": self.tested_only,
            "trusted": self.trusted,
            "unproved": self.unproved,
        })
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
}
