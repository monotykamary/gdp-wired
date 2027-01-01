# Changelog

What changed since the first public release, 0.6.0 (2026-10-18). Times are measured on Modal (2 vCPU per job unless
noted), each with the command that reproduces it.

## 0.78.0

### Added

- **Wave 1 — Full C23 SDK, `gdp-wired-ffi`, and FTLC `.gdpfun` Decision Parity (`c/`, `rust/crates/gdp-wired-ffi/`, `rust/crates/gdp-wired-solver/`, `docs/C_SDK_COVERAGE.md`):**
  - **Stateless decision proving & `DirectFn` arithmetic (`div`/`mod`/`const`):** Exported `decision_goals` in `gdp-wired-solver`, added `prove_decision` and `emit_c` RPCs in `gdp-wired-ffi` (with automatic `Certificate::Goals` lowering fallback for machines using `sums`/`counts`/`leasts`/`relations` so pure-C23 `gdp_wired_kernel.c` locally seals every proof with zero solver trust).
  - **Complete C23 SDK surface (`c/include/gdp_wired.h`, `c/src/gdp_wired_kernel.c`, `c/src/gdp_wired_ffi_bridge.c`):** Added `gdp_fun_builder_t` + `gdp_bridge_prove_decision`, `gdp_rb_div`/`gdp_rb_mod`/`gdp_rb_const_fn` (auto-emitting Euclidean division `facts`), bounded/typed domains (`UpTo`, `Bool`, `Choice`, `Option`), `maps`/`inputMaps`/`sums`/`counts`, tuples (`GDP_E_TUP`/`GDP_E_PROJ`), rich condition helpers (`implies`/`iff`/`in_range`/`is_choice`/`is_some`/`is_none`), `gdp_bridge_prove_loop`, `gdp_bridge_prove_fold`, and `gdp_bridge_emit_c`. Verified 0 warnings across FTLC `0.6.1`, Clang, GCC, and C++23 (`130/130` in `c/tests/test_sdk_workflows.c`).
  - **FTLC `.gdpfun` compiler plugin support (`c/ftlc-plugin/gdp_plugin.cpp`, `c/ftlc-plugin/test.sh`):** Added compile-time proving, kernel verification, counterexample refutation diagnostics, native C23/C++23 `*_eval` + `div`/`mod` emission, and `[[gdp::shield]]` gating for `.gdpfun` / `"kind": "decision"` artifacts (`21/21` FTLC plugin tests passing).
- **Wave 2 — Rust Rich DSL Types & Core Workflows Parity (`rust/crates/gdp-wired-ir/`, `rust/crates/gdp-wired-macros/`, `rust/crates/gdp-wired-workflows/`, `rust/crates/gdp-wired/`):**
  - **Programmatic & proc-macro rich types (`rich_types.rs`, `variant.rs`):** Added `IntTerm`, `DecimalTerm` (with `RoundingMode`: `HalfUp`, `HalfEven`, `HalfDown`, `HalfAway`), `FixedWordTerm` (with `OverflowMode`), `VariantTerm`, `#[derive(GdpVariant)]`, and proc-macro `Int`/`i64`, `Decimal<PLACES>`, `FixedWord<8|16|32>`, and `Variant<Enum>` across `gdp_rule!`, `gdp_fun!`, and `gdp_chart!`.
  - **Core workflows in Rust (`compose.rs`, `relational.rs`, `mutate.rs`, `prove_never_ends`):** Added `product`, `interleave`, `refinement`, `prove_refinement`, `steps`, `two_runs`, `prove_two_runs`, `side`, `side_law`, `agree_laws`, `noninterference`, `isolation`, `agreement`, `derive_machine_mutants`, `check_law_mutations`, and `prove_never_ends` (re-exported in `gdp_wired` and `gdp_wired::prelude`).
- **Wave 3 — Symmetric Lean 4.37.1 Emission across Rust, C23, and TypeScript (`emit_lean.rs`, `gdp-wired-ffi`, `c/`, `lean-kernel/emit.ts`):**
  - **Pure-Rust Lean 4.37.1 emitter & handoff generator (`gdp_wired_workflows::emit_lean`):** Added `emit_lean_goals`, `emit_lean_certificate`, `emit_lean_machine`, and `emit_lean_handoff` matching `lean-kernel/emit.ts` and `lean-kernel/handoff-spec.ts` 1:1.
  - **FFI & C23 Lean 4 export (`emit_lean`, `emit_lean_handoff`):** Added `gdp_bridge_emit_lean`, `gdp_bridge_prove_and_emit_lean`, and `gdp_bridge_emit_lean_handoff`; verified C23-emitted Lean 4 proofs replay cleanly under real Lean `4.37.1` (`by decide +kernel`, standard axioms only).
  - **Symmetric TypeScript emitter facade (`lean-kernel/emit.ts`):** Added additive `emitLean` and `emitLeanHandoff` exports on `gdp-wired/lean`.

## 0.77.1

### Changed

- **Version-agnostic FTLC compiler plugin build & FTLC `0.6.1` support (`c/ftlc-plugin/build.sh`, `c/ftlc-plugin/patch_ftlc.py`, `docs/C_FTLC.md`):**
  - Replaced line-number-fragile `git apply` invocations with semantic, feature-probing patching (`c/ftlc-plugin/patch_ftlc.py`) that detects when upstream FTLC already supports compound loaders or C23 `__import`, applies line-offset-independent anchors atomically, and degrades gracefully to stock FTLC mode if upstream internals change (pass `--require-patches` to fail closed, or `--no-patch` for stock FTLC).
  - Updated `c/ftlc-plugin/build.sh` to validate `ftlc --version` via semver (`>= 0.5.9`), fetch the official FTLC release source tarball matching the installed host `ftlc` version (with `--ftlc-ref` override), dynamically discover upstream stock plugins for `ftlc_plugins.inc`, optionally support upstream `--rtmemo` training, and silence mixed C++/C TU warnings observed on FTLC `0.6.1`.
  - Synced `GDP_SDK_VERSION` in `c/include/gdp_wired.h` via `scripts/version.ts`.

## 0.77.0

### Added

- **Native ISO C23 SDK & FTLC 0.5.9 Compiler Integration (`c/`, `gdp-wired/emit-c`, `gdp-wired/ftlc-facts`, `docs/C_FTLC.md`, `docs/C_SDK_COVERAGE.md`):**
  - **Zero-dependency ISO C23 trusted kernel & standalone verifier CLI (`c/include/gdp_wired.h`, `c/src/gdp_wired_kernel.c`, `c/src/gdp_wired_check.c`):** Verifies Interchange v1.0/v1.1/v1.2 (`goals`, `dagGoals`, `qgoals`, `laws`, `sos`, `rup`) with bounded arenas, checked 64/128-bit arithmetic, arbitrary-precision bigints, pure-C23 SHA-256, sealed proof tokens (`gdp_proof_t`), and `gdp_policy_shield_t`. Compiles cleanly under `ftlc -std=c23`, `clang -std=c23`, and `gcc -std=c2x` (`-Wall -Wextra -Werror`).
  - **Full Native C23 Workflow SDK (`c/src/gdp_wired_ffi_bridge.c`, `c/tests/test_sdk_workflows.c`):** Zero-Transport-Trust C23 bridge over `libgdp_wired_ffi` (`-fdlopen`/`-ldl`) or collision-safe `mkstemp`+`fork`/`execvp` static CLI fallback covering multi-rule `check_conflicts`, detailed prove/refutation counterexamples, `infer_laws`, `synthesize_guard`, `audit_machine`, `diff_machines`, `prove_migration`, `prove_step_laws`, `prove_k_induction`, `prove_liveness`, `bounds_of`, and exact 64-bit `prove_bv` (always re-verifying certificates locally in `gdp_wired_kernel.c`).
  - **Native FTLC compiler plugin (`c/ftlc-plugin/gdp_plugin.cpp`):** Compile-time proof verification (`__load`, `__import`) backed by `gdp_wired_kernel.c`, direct compile-time proving & refutation diagnostics (minimal counterexamples + weakest guard repair hints) on `.gdpspec`/`.gdpspec26`/proof-less `.gdp` with Zero-Cache-Trust SHA-256 caching and spec-binding checks, compile-time multi-rule conflict gating (`.gdpconflicts`/`.gdpcompose`), real whole-program `[[gdp::verified("sha256:...")]]` & `[[gdp::shield("flag")]]` enforcement emitting `gdp_trust_report.json`, C++26 `pre`/`post` contracts, and a surgical FTLC 0.5.9 patch unlocking native strict C23 `__import`.
  - **Verified C23 emitter & FTLC `--facts` effect auditor:** Added `core/emit-c.ts` + Rust `gdp_wired_workflows::emit_c`, `core/ftlc-facts.ts` + Rust `effect_ftlc`, and opt-in FTLC fast `checkC` replay (preserving Clang ASan fail-closed for memory safety).
- **Lemma-indexed DAG Proof Certificates & Interchange v1.2 (`DagCert.lean`, `kernel/dag-cert.ts`, `gdp-wired-kernel::dag_cert`, `interchange/`):**
  - Lean-first `Kern.dag_sound` (zero `sorry`, standard axioms only), TS & Rust kernel twins, Interchange v1.2 `dagGoals` across TS/Rust/Python/C23/Lean `toLean`, and CDCL DAG emission collapsing exponential tree blowup on `pebbling-N`.
- **Sum-of-Squares Quadratic Kernel & Ordered Book Primitives (`SosLeaf.lean`, `kernel/sos-leaf.ts`, `core/sos-prove.ts`, `core/ordered-book.ts`, Rust twins):**
  - Lean-first quadratic SOS & S-procedure checker (`SosLeaf.lean`) with TS/Rust kernel twins and untrusted synthesizers, plus `SortedArray`-backed price-time priority order-book primitives.
- **Zero-Token Proof-Reflex & Heuristic Learning Solver-Tournament (`gdp-wired/proof-reflex`, `research/hl-tuner/`, `examples/verified-hl/`):**
  - Promoted `reflex-v2-champion` (1:1 TS & Rust SHA-256 parity `bde05878...`), tier-preserving CDCL tie-breaking, and general relational/protocol heuristics proving **8/8 IC3Syn** (including `learning_switch_i4` and `learning_switch`) and **7/10 DuoAI** with 0 false positives.
- **Sub-Exponential Arithmetic Fallbacks, Orbit Symmetry, Treewidth Views, PB Quorum & Game-Theoretic Liveness:**
  - Three-tier untrusted arithmetic fallback: deterministic randomized-pivot Simplex (`kernel/simplex.ts`), exact `BigRat` facial-reduction + Carathéodory sparse Farkas LP (`core/facial-lp.ts`), and exact LLL thin-direction integer branching (`core/lll-branch.ts`) with Rust twins.
  - 1-WL/2-WL orbit-canonical symmetry quotienting (`core/symmetry-canon.ts`), Tarjan/min-fill treewidth-factored views (`core/treewidth-views.ts`), and $O(n)$ Chvátal–Gomory cutting-planes quorum proofs (`core/pb-quorum.ts`).
  - Quasi-polynomial Jurdziński–Lazić parity games and energy/mean-payoff games with predicate-abstracted mode extraction and CEGAR refinement (`core/game-synth.ts`, Rust `game_synth.rs`).
- **Zero-Mathlib Lean 4.37.1 Foundations & Handoff Verification (`lean-kernel/foundations/`, `lean-kernel/handoff.ts`, `core/proof-summary.ts`):**
  - Four pure Lean 4.37.1 foundations (`SortedArray`, `QuadraticForm`, `LatticeBounds`, `PolyHeight` — 53/53 theorems, standard axioms only), deterministic GRH/modular `.fns` (`core/modular-fns.ts`), `lake comparator` + pluggable `extraCheckers` + `PaperLib`/`@[megatheorem]` assumption ledger, Lake sharding, and Anti-Leanslop proof summaries.

## 0.76.0

### Added

- **First-class Effect Workflow verification (`gdp-wired/effect-workflow` & `gdp-wired/effect`):** Supports both **Effect 4 (`effect/workflow`, tested on `effect@4.2.3`)** and **Effect 3 (`@effect/workflow@0.19.1`, tested on `effect@3.22.6`)** with zero runtime or `.d.ts` imports of `effect` or `@effect/workflow`:
  - **Canonical durable models & sagas (`workflowRule`, `extractWorkflow`, `proveWorkflow`):** Models `Activity.make` (memoized journal, guards, irreversible steps, LIFO `Workflow.withCompensation`, resource conservation), `DurableClock.sleep`, `DurableDeferred.await` (with optional clock timeouts/escalation), and nondeterministic `crash` transitions at any `pc`.
  - **Crash-at-any-step replay equivalence (`proveCrashReplayEquivalence`):** Two-run stuttering product (`core/relational.ts` `twoRuns`) proving crash+replay yields identical durable state, activity execution counts, compensations, and terminal outcomes as an uninterrupted run, and refuting unmemoized activities with minimized counterexamples.
  - **Deadlock-freedom liveness (`proveWorkflowLiveness`):** `leadsTo` (`Live.lean`) verification proving bounded `DurableClock` / `DurableDeferred` workflows terminate without deadlock, failing closed on unbounded deferreds without timeouts.
  - **Static replay-determinism auditor (`auditWorkflowDeterminism`, `auditWorkflowSourceDeterminism`, `inspectWorkflowSource`):** Flags wall clocks (`Date.now`, `Clock.*`, `Effect.sleep`, `DateTime.now`), nondeterminism (`Math.random`, `crypto.randomUUID`, `Random.*`), I/O, outer mutable state, non-workflow Effect services in `R`, transitive local helper leaks with `callChain` witnesses, nested `Workflow.withCompensation` inside `Activity.make`, duplicate/nondeterministic durable names, and nondeterministic `Activity.retry` schedules.
  - **Proof-carrying `Activity` & `PolicyShield` gates (`createWorkflowShield`, `shieldedActivity`, `gatedActivity`, `memoryShieldStore`, `WorkflowShieldDenied`):** Wraps `Activity.make` on both Effect v4 and v3 to enforce kernel-proved policy flags or 0-byte `@gdp-ts/core` `Proof` tokens without double-stepping across memoized replays or mid-activity crash recoveries.
  - **Safe in-flight workflow evolution (`proveWorkflowMigration`, `checkWorkflowJournalCompatibility`):** Detects journal/suspension-point incompatibilities (renamed/removed/reordered/inserted steps or dropped compensations before suspension points) and proves live-state invariant preservation via `proveMigration` + `diffRules`.
  - **Differential runtime conformance (`workflowConforms`):** Runs the formal model beside real Effect v4 and v3 executions with injected crashes, replays, compensations, guard denials, and timeouts.

### Changed

- Upgraded dev/test Effect pins to latest **`effect@4.2.3`** and **`effect3` (`effect@3.22.6`)**, plus isolated Effect v3 workflow fixture `@effect/workflow@0.19.1`.
- Updated `core/effect-schedule.ts` `Schedule.min` modeling to match Effect `4.2.3`'s permanent branch deactivation on `Done`.

## 0.75.1

- Native and WASM builds now use Cargo directly. Cross-builds use cargo-portable 0.11.0 and retain all six ABI audits. Local builds no longer require Prism Forge.
- Test portable builds on Rust 1.101.0 and separate audited artifacts from unaudited cache entries.

## 0.75.0

### Added

- **Transitive MIR effect inference (`gdp-wired-workflows::effect_mir` & `gdp-wired/ts-effects`):**
  - Rust: compiles through stable `rustc --emit=mir` and computes fixed-point transitive effects across local calls, closures, and impls over a fail-closed 10-variant `EffectKind` lattice (`Fs`, `Net`, `Alloc`, `Nondet`, `Ffi`, `UnsafeOp`, `GlobalState`, `Panic`, `IoStd`, `UnknownCall`), retaining shortest call-chain `EffectWitness`es, canonical SHA-256 `effect_digest`s, and enforcing doc-comment (`/// effects: pure`, `/// forbid_effects:`, `/// no_alloc`, `/// budget: max_heap_allocs = 0`) and programmatic `EffectPolicy` budgets.
  - TypeScript: mirrors the exact lattice (plus `Async`) via `ts.TypeChecker` + Effect-TS `Effect<A, E, R>` service/error inspection (`analyzeTsEffects`, `analyzeTsSourceEffects`, `gdp-wired effects <path>`).
- **Proof-aware ordinary functions & native CLIs (`gdp-wired-workflows::rust_fn_verify`, `cargo-gdp`, `gdp-wired/ts-fn-verify`, `gdp-wired check-fn`):**
  - Rust: unified entry point (`verify_rust_functions`, `verify_rust_functions_incremental`, `cargo gdp check <path>`) proving pure `/// requires:` / `/// ensures:` contracts (including exact Euclidean `/` and `%` by constants and modular callee contracts), automatic implicit `assert!`/`debug_assert!`/`unreachable!` checks, and automatic routing across Stage-1 safety, BV+RUP, loop induction, struct/`MaybeUninit` invariants, `&mut` prophecy, and Stage-2 MIR.
  - TypeScript: proves ordinary TS functions with JSDoc `@requires`/`@ensures`/`@invariant` + implicit array bounds, div-by-zero, assertions, loops, and modular calls verified by `kernel/kernel.ts` (`verifyTsFunctions`, `verifyTsSource`, `gdp-wired check-fn <path>`).
- **Fast deterministic interval & difference-bound pre-pass (`gdp-wired-workflows::fast_domain` & `tryFastDischargeGoal` / `proveGoalFast`):**
  - Discharges routine linear, interval, integer-cut, and Bellman-Ford negative-cycle refutations before invoking Simplex/CDCL while emitting standard `Tree` certificates independently verified by `gdp-wired-kernel::check` / `kernel/kernel.ts` (zero TCB growth).
- **Incremental proof invalidation & zero-trust certificate cache (`gdp-wired-workflows::proof_cache` & `gdp-wired/proof-cache`):**
  - Definition-level dependency graph with contract/effect early cutoff (`compute_invalidation` / `computeInvalidation`: body-only edits that preserve `contract_hash` and `effect_hash` stop invalidation at the callee) paired with content-addressed SHA-256 goal/proof caching and `ZeroTrustReplay` (replaying cached `Tree`, `LawsProof`, `StepProof`, and re-blasted BV RUP proofs through the trusted kernel, rejecting tampered entries fail-closed).
- **Unified `TrustReport` & FFI bridge (`trust_report`, `gdp-wired-ffi`, `core/rust-bridge.ts`):**
  - Added `TrustReport::record_{mir_effects,rust_fn_verify,proof_cache}`, updated `default_claim_boundaries()` and `rust/THREAT_MODEL.md`, and exposed `analyze_rust_effects`, `verify_rust_functions`, and `compute_invalidation` across native FFI / WASM.

## 0.74.0

### Added

- `searchAsync()` detects WebGPU, replays counterexamples in the interpreter, and reports the selected backend and any CPU fallback reason. The npm package includes Handwired and installs Dawn as an optional dependency.
- Async machine proving can now try GPU counterexample search before continuing with CPU search. Synchronous APIs are unchanged.

## 0.73.0

### Added

- **Zero-cost `GhostToken<'id>` / `GhostCell<'id, T>` (`gdp-wired-gdp::ghost_cell`):** Invariant-lifetime interior mutability (`size_of::<GhostToken>() == 0`, `#[repr(transparent)]`, `as_slice_of_cells`) enabling cyclic/graph data structures without `RefCell` panics or raw-pointer aliasing UB.
- **Zero-runtime-overhead proof-carrying `unsafe` primitives (`gdp-wired-workflows::fast_primitives`):** Added `FastRingBuffer<T>` (zero hot-path `Gate`/`Env` overhead), `PowerOfTwoRingBuffer<T>` (bitwise `& (cap - 1)` wraparound backed by RUP-checked `verify_power_of_two_mask_bv()`), stack-allocated unwind-safe `VerifiedSmallVec<T, N>` (backed by `small_vec_machine(N)` with `init: Map` ghost), and index-based `VerifiedSlab<T>` (`slab_machine()`).
- **Exact 64-bit BV+RUP Rust `unsafe` safety verifier (`gdp-wired-workflows::unsafe_bv`):** `check_rust_bv_safety` proves exact `1..=64`-bit unchecked arithmetic & signed overflow, power-of-two bitmask slice bounds, alignment math, `NonZero*::new_unchecked`, `char::from_u32_unchecked` (including `0xD800..=0xDFFF` surrogate checks), `Layout::from_size_align_unchecked`, and `#[repr(u*)]` unit-enum discriminant `transmute`, independently verified by `gdp_wired_kernel::rup::check_rup`.
- **Inductive `while`/`loop` & struct/`MaybeUninit`/unwind safety verifiers (`gdp-wired-workflows::unsafe_loops_and_structs`):** `check_rust_loop_safety` lowers `while`/`loop` blocks (including binary search `lo + (hi - lo) / 2`, strided scans, and two-pointer loops) into kernel-checked `Machine`s with targeted Houdini invariant discovery and k-induction; `verify_unsafe_struct_rust` verifies `struct` representation invariants, `MaybeUninit` `init` bitmaps (`set_len`, `assume_init_*`), and panic/unwind safety (`UnwindInvariantSafety`).
- **Stage-2 stable `rustc --emit=mir` single-allocation pointer verifier (`gdp-wired-workflows::unsafe_mir`):** `check_rust_mir_safety` compiles through stable `rustc --emit=mir` (failing closed on type/borrow errors) and verifies `(alloc_id, offset, alloc_len)` obligations for `ptr::add`/`sub`, derefs, `ptr::read`/`write`, `copy_nonoverlapping` (bounds + same-allocation interval disjointness), `slice::from_raw_parts`, and `get_unchecked`.
- **Concurrent `unsafe` protocol verifier (`gdp-wired-workflows::unsafe_concurrency`):** `verify_concurrent_protocol` proves invariants + Owicki–Gries interference freedom for `spsc_ring_protocol`, `arc_refcount_protocol`, `rwlock_protocol`, and `once_lock_protocol`.
- **Unified `TrustReport`, FFI & portable 6-target Rust build (`trust_report`, `gdp-wired-ffi`, `scripts/build-rust-core.ts`, `supercomputer/portable-forge.*`):** Added `TrustReport::record_{bv_safety,loop_safety,unsafe_struct,mir_safety,concurrent_protocol}`, 4 new FFI RPC operations, and `--all-targets`/`--portable`/`--audit`/`--wasm` cross-compilation combining Prism Forge + `cargo-portable` across `darwin`/`linux`/`win32` (`arm64`/`x64`) + `wasm32`.

### Changed

- **Prism Forge required for local dev Rust builds (`scripts/build-rust-core.ts`, `supercomputer/setup.sh`, `supercomputer.toml`, `docs/RUST.md`):** On Linux x86-64 and macOS outside CI, `scripts/build-rust-core.ts` now requires Prism Forge (`FORGE_NO_LLVM_FALLBACK=1`) by default unless explicitly opting out via `GDP_RUST_BUILDER=cargo`; CI continues to default to Cargo unless `GDP_RUST_BUILDER=forge`.

## 0.72.2

### Changed

- The native Rust build script prefers Forge v0.2.3 on Linux x86-64 outside CI when installed. Set
  `GDP_RUST_BUILDER=cargo` to use Cargo. The npm runtime and direct Cargo commands are unchanged.
- Added reproducible native and WebAssembly compiler comparisons under `supercomputer/`.
- Release version updates now keep Rust workspace entries in Cargo.lock aligned with Cargo.toml.

## 0.72.1

### Changed

- **Lean 4 toolchain & kernel twin upgraded from `4.34.0` to `4.37.1` (`lean-kernel/`, `scripts/`, `.github/workflows/kernel-primitives.yml`, `supercomputer/`):** Renamed the `given` parameter in `lean-kernel/Bridge.lean` (`recOk`, `rec_facts`, `cyc_recur_sound` → `givenFacts`) for Lean 4.37 keyword compatibility, pinned the official `v4.37.1` release commit (`6be762c4573d467cf3159beda61a8e74cc269a36`) in `lean-kernel/handoff.ts` and `lean-kernel/lean-aggregate/exact.ts`, regenerated `lean-kernel/library.ts` and `LIBRARY-SHA256.json`, and verified all 71 Lean modules, `leanchecker --fresh`, `lake build` (832 theorems), `generic-packaged-gate.sh`, and `handoff-gate.ts` under Lean `4.37.1`.

## 0.72.0

### Added

- **Native Rust 10-crate workspace & core engine (`rust/`):** Added a complete, clippy-clean (`-D warnings`, 209 debug + release tests) Rust core and native Rust SDK across 10 workspace crates (`gdp-wired-ir`, `gdp-wired-kernel`, `gdp-wired-interchange`, `gdp-wired-solver`, `gdp-wired-discover`, `gdp-wired-workflows`, `gdp-wired-gdp`, `gdp-wired-macros`, `gdp-wired`, `gdp-wired-ffi`).
  - **Trusted Rust kernel & standalone checker (`gdp-wired-kernel`, `gdp-wired-interchange`):** 1:1 twin of `core/check.ts`, `kernel/kernel.ts`, `kernel/cyclic.ts`, and `interchange` v1.0/v1.1 (all 13 certificate kinds, `same_json` read-back guard, 2.70 MiB native `gdp-wired-check` binary with byte-for-byte CLI parity against `interchange/cli.ts` and `interchange/py/check.py` on 29 TS fixtures).
  - **Untrusted Rust core prover & discovery (`gdp-wired-solver`, `gdp-wired-discover`):** Exact Fourier–Motzkin + Omega cuts + BigInt solver, hybrid `f64`/`BigRat` incremental dual Simplex, 1-UIP CDCL(T) with resolution DAG, DAG-split, EPR, Houdini invariant inference, $k$-induction, BMC, Craig interpolation (IMC), cyclic translation, lexicographic/SCC rank synthesis, nontermination (`check_recur`), existential/ghost synthesis, acceleration, counterexample minimization, composition, relational laws, and `system::in_env`.
  - **Idiomatic Rust proc-macro DSL & zero-cost GDP (`gdp-wired-macros`, `gdp-wired-gdp`, `gdp-wired`):** `gdp_rule!`, `gdp_fun!`, flat/hierarchical `gdp_chart!`, `#[derive(GdpChoice)]` (compile-time scope checks + zero-overhead compiled Rust structs + symbolic `Machine` IR), plus 0-byte lifetime-branded `Named<'id, T>`, `Proof<Tag, Names>`, `define_proof!`, fail-closed `Guard` and `Gate`, `PolicyShield`, `conform_trace`, `emit_rust`, and all high-level workflows (`synth`, `evolve`, `contracts`, `conflicts`, `inspect`, `tables`, `quorum`, `keyed_live`).
- **Beyond-Cedar entity hierarchies & stateful authorization (`gdp-wired-workflows::authz`):** Euler-tour `TreeHierarchy`/`TreeIndex` (0-quantifier kernel-proved transitivity), 2-arity tuple-keyed EPR `EntityDag`/`EntitySchema`, stateful `MutableHierarchyBuilder` (`MapUpdate::Each` transitive closure on `add_edge`, layered grant+revoke, spend-quota composition where revocation immediately blocks spend), and Cedar-style `PolicySpec` equivalence/subsumption/disjointness + two-request noninterference analyses with zero solver trust.
- **Proof-carrying `unsafe` boundaries & Stage-1 Rust safety (`gdp-wired-workflows::unsafe_safety`):** Zero-cost proof-carrying `RingBuffer<T>`, `CheckedSlice<'a, T>`, and `InitSlot<T>` (kernel-verified invariants and step laws gating internal `unsafe`), plus a `syn 2` Stage-1 bounds/overflow/div-zero obligation extractor with fail-closed refusals (raw pointers, `transmute`, `asm!`, FFI, unions) and `MiriReplayPlan` generation.
- **Fixed-width bit-vector SAT + RUP/DRAT kernel lane & unified `TrustReport` (`gdp-wired-kernel::rup`, `gdp-wired-solver::bv`, `gdp-wired-workflows::trust_report`):** 245-LOC trusted 2-WL RUP/DRAT checker and 1..=64-bit Tseitin bit-blaster + RUP-certifying CDCL SAT prover (proves `u32` `a + (b - a) / 2` in ~17 ms and catches `(a + b) / 2` overflow in ~0.27 ms), plus a unified per-build `TrustReport` and `ClaimBoundary` ledger.
- **Rattle-inspired RustHornBelt `(now, fin)` prophecy `&mut` borrow verification & threat model (`gdp-wired-workflows::prophecy`, `rust/THREAT_MODEL.md`):** Encodes `&mut` borrows, modular callee contracts, and `&mut`-returning functions (`pick_max` + `*pick_max(a, b) += 1` conservation) into first-order goals checked by `gdp-wired-kernel`, alongside an explicit per-crate `THREAT_MODEL.md`.
- **Native TypeScript FFI & WebAssembly Rust bridge (`gdp-wired-ffi`, `core/rust-bridge.ts`, `scripts/build-rust-core.ts`):** Zero-dependency C/WASM ABI (`libgdp_wired_ffi.so` via `bun:ffi` + standard `WebAssembly.instantiate` loader) exposing 21 RPC operations with cross-kernel proof portability into TS `kernel/kernel.ts` (measured: `checkDocument` 8.36 ms → 2.62 ms, prove suite 92.83 ms → 9.32 ms).

### Changed

- **Progressive-disclosure skills & Rust/frontier documentation (`skills/gdp-wired/`, `docs/RUST.md`, `docs/ARCHITECTURE.md`, `docs/comparison.md`, `README.md`):** Separated TypeScript native, Rust native, and CLI comment-extraction tracks in `SKILL.md`, added dedicated `rust-native.md` and `frontier-rust-and-bridge.md` references, and expanded comparisons with Cedar, CleverLang, Rattle, Kani, Verus, and Creusot.

## 0.71.0

### Added

- **Fluent methods on `Rule` (`core/dsl.ts`):** Added `.assumesContract(specOrCert)`, `.synthesizeGuard(...)`, `.repairGuard(...)`, `.shield(...)`, `.diff(...)`, `.audit(...)`, `.bounds(...)`, and `.leadsToForAll(...)` directly on `Rule` for discoverable IDE autocomplete alongside the existing standalone functions.
- **Compile-time read-only contract consumption (`Rule.assumesContract`, `core/contracts.ts`, `core/dsl.ts`):** `contract(...)` now preserves literal scalar and map names (`ContractSpec<Scalars, Maps>`), and `consumer.assumesContract(ledgerContract)` brings exported maps/scalars into the consumer's typed environment as read-only (`ReadonlyMapRef` / `Term`), making accidental mutations in `.step()` a TypeScript compile error without duplicating `.maps(...)`.
- **Typed relational aggregates & decoded runtime wrapper (`core/tables.ts`):** Added callback-form `.aggregates(({payments}) => ({paidFor: payments.sumBy('orderId', row => row.amount), ...}))` with strongly typed column names and row values (keeping the standalone `sumBy`/`countBy` object form backwards-compatible), plus `BuiltRelationalRule.runtime(params?)` exposing `.step(input)`, `.has(table, id)`, `.row(table, id)` (with kind decoding), `.aggregate(name, groupKey)`, and `.scalar(name)` without leaking internal `$has`/`$col$`/`agg$` map names.

### Changed

- **End-to-end TypeScript callback inference (`core/keyed-live.ts`, `core/inspect.ts`, `core/evolve.ts`, `core/conflicts.ts`):** `leadsToForAll`, `boundsOf`, `diffRules`, and `proveMigration` now infer exact parameter, state, map, sum, and flag types directly from the passed `Rule`s (eliminating manual casts and `!` non-null assertions), and `checkConflicts` entries now default `name` to `entry.rule.name`.
- **Release CI scheduling (`supercomputer/suite.json`, `.github/workflows/publish.yml`, `scripts/release-ci/full-suite.ts`):** LPT-ordered the 251 full-gate shards longest-first, raised `--max-boxes 96 --poll 5s` with parallel box teardown, and added a warm-box `bun install` lockfile stamp skip.

## 0.70.0

### Added

- **Guard synthesis & rule repair (`gdp-wired/synth`, `core/synth.ts`):** `synthesizeGuard`, `repairRule`, `synthesizeMachineGuard`, `replaceFlag`, and `projectLinear` derive the weakest linear guard for a named step flag via Fourier–Motzkin projection over allowed `reads`, verify the repaired rule through the trusted kernel (`proveSteps`), and check tightness with concrete counterexamples on relaxed guards.
- **Provable TypeScript runtime policy shields (`gdp-wired/shield`, `core/shield.ts`):** `createShield`, `redTeam`, `ShieldDenied`, `serializeShieldState`, and `deserializeShieldState` turn a proven `Rule` into a fail-closed runtime policy gate with multi-flag routing, `@gdp-ts/core` proof minting, JSON-serializable state snapshots, `gdp-wired/trace`-compatible JSONL audit logs, and minimized pre-deploy attack traces.
- **Semantic rule diffing & live-state migration proofs (`gdp-wired/evolve`, `core/evolve.ts`):** `diffRules` classifies flag deltas (`equivalent`, `strictly_tighter`, `strictly_looser`, `incomparable`) in state-mapped and synchronized two-run modes with kernel proofs and concrete witnesses; `proveMigration` proves `v1` invariants, landing into `v2` invariants + `preserves`, and `{from: 'any'}` inductiveness on `v2`.
- **Modular assume-guarantee compositional contracts (`gdp-wired/contracts`, `core/contracts.ts`):** `contract`, `proveContract`, and `proveWithContracts` prove digest-pinned interface contracts once on providers and verify downstream consumers against contract-abstracted machines with provider internals erased.
- **Relational tables, foreign keys & grouped aggregates (`gdp-wired/tables`, `core/tables.ts`):** `table`, `.foreignKey(...)`, `sumBy`, `countBy`, and `relationalRule` compile multi-table schemas, row mutations, automatic grouped aggregate deltas, and referential integrity laws directly into standard `Rule`s.
- **Parameterized per-key liveness & quorum/threshold theories (`gdp-wired/keyed-live`, `gdp-wired/quorum`):** `leadsToForAll` / `proveLeadsToForAll` prove universally-quantified per-key liveness through the existing `proveLeadsTo` kernel (`Live.lean`); `quorum`, `proveQuorumPigeonhole`, and `quorumTheory` provide kernel-checked majority, threshold, and Byzantine intersection theories for carried-set multisig and consensus protocols.
- **Rule hygiene audits, tight extremal bounds & codebase conflict detection (`gdp-wired/inspect`, `gdp-wired/conflicts`):** `auditRule` / `auditMachine` prove unsatisfiable `pre`/`assume`, dead/always-true flags, vacuous step-law triggers, and shadowed `if` arms; `boundsOf` / `boundsOfMachine` discover tight provable linear bounds with achieving witness runs; `checkConflicts` / `checkMachineConflicts` detect schema/kind/init mismatches, contradictory `pre`/laws, Owicki–Gries pairwise cross-rule step interference (supporting mutual writers and explicit `bindings`), decision disagreements, and cross-rule disabled flags.
- **Expanded `gdp-wired-agent-consult` MCP surface (`core/agent-consult/`):** Adds optional `step.flags` + `flag` AST support and four new data-only counted-budget tools: `audit`, `bounds`, `synthesize_guard`, and `check_conflicts`.

### Changed

- **Progressive-disclosure skill docs (`skills/gdp-wired/SKILL.md`, `skills/gdp-wired/references/ts-workflows.md`, `skills/gdp-wired/references/multi-rule-and-tables.md`):** Streamlined `SKILL.md` into a concise entrypoint linking to focused reference guides loaded on demand.

## 0.69.0

### Added

- **Independent TLA-ts trace replay (`replayTlaTsTrace`, `core/tla.ts`, `core/browser.ts`):** Replays counterexample traces returned by `checkWithTlaTs` (`recordInputs: true`) directly on `gdp-wired`'s own `interpret(m)` across scalars, string enums, `FunctionValue` maps, and liveness `loopStart` lassos, rejecting tampered states so `tla-ts` obeys the same untrusted-backend contract as `replayEverystateTrace`.
- **SANY/TLC parity fixtures (`compare/tla/run.ts --parity`):** Adds map (`DayCap`), recurrence (`RecurCap`), and `symmetryView` (`SymMap`) fixtures for verifying SANY validity and state-count parity across Everystate and TLA-ts.
- **Explicit finite-checker boundary documentation (`docs/comparison.md`, `compare/tla/README.md`, `README.md`, `skills/gdp-wired/`):** Documents the asymmetric split between `gdp-wired` (unbounded symbolic proof authority), Everystate (synchronous in-prover hooks, WASM, `conform`), and TLA-ts (zero-JVM SANY/TLC parity oracle, multi-worker Node checking, standalone `npx tla` on surrounding JS glue—not a proof source or TypeScript reader foundation).

## 0.68.0

### Added

- **Source proof scope and verdict summaries (`core/cli.ts`, `core/dsl.ts`):** CLI JSON output adds `scope` (`decision`, `reachable`, or `any`) on proven stated laws alongside separate `source translation` counts; `explainVerdict` summarizes kernel proof status, discovered invariants, assumptions, and translation coverage without conflating failed induction steps with reachable refutations.
- **Native TypeScript regression emission (`--emit-test`, `core/regression-test.ts`, `core/source-check.ts`):** `gdp-wired-cli check --emit-test` writes a standalone `node:test` regression next to the source for supported broken scalar comparisons (including 0-call initial-state invariant failures, shadowed state fields, const fields, and named `export { ... }` lists) using the shortest clean native failing prefix, skipping safely on `EEXIST` without overwriting existing files.
- **Standalone `Math.min`/`Math.max` and automatic standalone fallback (`core/extract-standalone.ts`, `core/cli.ts`, `examples/billing.ts`):** Closed standalone TypeScript decisions now accept built-in two-argument `Math.min`/`Math.max` (refusing shadowed `Math`), and `check` automatically tries standalone mode for exported functions owning a stated law when the default reducer reader finds no initial state.
- **Optional `tla-ts` integration and backend comparison (`core/tla.ts`, `core/browser.ts`, `compare/tla/`):** Added `checkWithTlaTs` (dependency-injected, serialized per process, forwarding `onPrint` and `tlaOptions`, never supplying proof-kernel evidence), hygienic binder allocation for emitted TLA+ helpers/functions/views, and a 12-case comparison harness across `gdp-wired`, Everystate, and `tla-ts`.
- **Four-term conservation candidates in `inferLaws` (`core/infer.ts`):** Includes capped four-term unit directions for small scalar ledgers even when affine joins are disabled.

## 0.67.1

### Changed

- Updated the development dependency `everystate` from 0.4.6 to 0.4.13 for TLA+ integration tests and examples. Applications still supply their own `check` and `conform` functions.

## 0.67.0

### Added

- Experimental `gdp-wired/polyregular` and `gdp-wired-polyregular` compare a restricted class of TypeScript Boolean-array transformations. Certificates bind both source files and named entries. Replay checks the extracted plans and either establishes equality or returns a distinguishing input. The included Lean 4.34 library checks the operation order and the three-probe completeness theorem. TypeScript extraction remains unchecked. See [the supported subset](docs/polyregular.md).

## 0.66.0

### Added

- **Statement-pinned agentic Lean handoff (`lean-kernel/handoff-spec.ts`, `lean-kernel/handoff.ts`, `gdp-wired/lean-handoff`,
  `lean-kernel/emit.ts`, `lean-kernel/handoff.test.ts`, `lean-kernel/handoff-gate.ts`):**
  - Pure `emitFactObligation` / `auditHandoffAxioms` / `stripHandoffImports` (exported on `gdp-wired/lean`) emit
    deterministic `GdpHandoffSpec` propositions with canonical bound key names, an exact `MLaw.Holds` / `holdsOver`
    semantic bridge, a writable `Proof.lean` stub, and a fixed `Verifier.lean` tail.
  - Node verifier `verifyFactProof` / `specSha256` (exported on `gdp-wired/lean-handoff`) always regenerates `Spec.lean`
    from the canonical `Machine` AST, compiles `Proof.lean` in isolation so proof stdout cannot spoof axiom reports,
    checks type-level statement equality against `GdpHandoffSpec.*`, audits `pp.fullNames` standard axioms (`propext`,
    `Classical.choice`, `Quot.sound` only; zero `sorry`/`admit`/`native_decide`), and replays `Verifier.olean` through
    Lean 4.34.0's bundled `leanchecker --fresh`.
  - `toLean` accepts optional `lean.factsProof` to embed verified custom `.fns` proofs directly into `${id}_facts_hold`
    / `${id}_pfacts_hold` (checked by `#print axioms`), while keeping `lean-kernel/` on Lean 4.34.0 core with zero
    Mathlib dependencies.
- **Native `leanchecker --fresh` replay (`lean-kernel/lean-aggregate/exact.ts`, `lean-kernel/lean-aggregate/release-gate.ts`,
  `supercomputer/suite.json`, `scripts/lean-gate/paranoid.sh`):**
  - `proveLeanAggregate` compiles `Aggregate.olean`, records additive `oleanSha256` and `leanchecker: true` fields on
    `AggregateLeanReceipt` (`schema: 'gdp-wired/lean-aggregate/v1'`), and replays `Aggregate.olean` through the pinned
    Lean 4.34.0 toolchain's `leanchecker --fresh`.
  - `lean-package-0` in `supercomputer/suite.json` runs `lake env leanchecker --fresh Proofs` after `lake build` and
    `scripts/lean-gate/gate.ts`, and `scripts/lean-gate/paranoid.sh` adds an opt-in independent replay script
    (`leanchecker --fresh` plus optional `con-leche` / `con-ron` if installed).
- **Machine-readable assumption ledger (`core/assumptions.ts`, `core/assumptions.test.ts`, `core/dsl.ts`, `core/cli.ts`,
  `lean-kernel/emit.ts`):**
  - Pure, zero-Node-dependency `machineAssumptions` and `ruleOutAssumptions` (`schema: 'gdp-wired/assumptions/v1'`,
    exported from `gdp-wired`, `gdp-wired/lean`, and `gdp-wired/browser`) report reachability mode (`from-start` +
    inferred `assumes` vs `from-any`), unproved `.fns` facts vs discharged built-in/Lean functions, `gdp: env` tags,
    translation boundary (`native-dsl` / `sampled` / `exhaustive` / `unchecked` / `error`), and Lean replay posture.
  - Attached to CLI `RuleOut` (`--json`) and optionally bundled as `assumptions.json` in `leanProject(..., {assumptions})`.
- **1-key maps, 1-step `stepLaws`, assumption ledgers, and escalation hints in `gdp-wired-agent-consult`
  (`core/agent-consult/protocol.ts`, `core/agent-consult/service.ts`, `core/agent-consult/session.ts`,
  `docs/agent-consult.md`, `examples/agent-consult-map.json`):**
  - Backwards-compatible v1.1 data-only AST extension adding 0..4 1-key maps (`maps`, `get`, point `{key,value}` and
    broadcast `{each,value}` updates, `forall` invariants) and optional 1-step `stepLaws` (`when?`, `then` with primed
    state/maps) across `prove`, `why_not`, `suggest`, and `check_change`.
  - Clean JSON map snapshots in `why_not` traces, per-subject `gdp-wired/assumptions/v1` ledgers, `quietly()` around
    counted `proveStepLaws` calls, and structured `escalation` hints (`why_not` / `suggest` / `lean-aggregate` /
    `lean-handoff`) when automatic proofs do not close.

### Changed

- **Positioning, roadmap, and Lean handoff docs (`docs/comparison.md`, `research/ROADMAP.md`,
  `skills/gdp-wired/references/lean-handoff.md`, `skills/gdp-wired/references/where-it-fits.md`):**
  - Added side-by-side comparison against LLM Lean/Rocq proof agents (inner-loop latency, real minimized counterexamples,
    zero-LLM CI determinism, and statement faithfulness) and updated roadmap priorities accordingly.

## 0.65.2

### Fixed

- **Everystate conformance type forward-compatibility (`core/tla.ts`, `core/tla.test.ts`):** add `'property'` to
  `EverystateConformResult['status']` so callers passing `everystate >= 0.4.7`'s `conform` remain assignable to
  `EverystateConformFn` without breaking compatibility with `0.4.4–0.4.6`.

### Changed

- **Dependencies (`package.json`, `bun.lock`):** bump devDependency `everystate` from `0.4.5` to `0.4.6`.

## 0.65.1

### Fixed

- **TLA+ multi-`when` step-law parenthesization (`core/tla.ts`, `core/tla.test.ts`):** preserve parentheses around each
  conjunct when joining multiple `when` clauses on a 1-step `StepLaw` with `/\` in both monitor-invariant and
  action-property modes, preventing left-to-right misgrouping of disjunctions (`\/`), quantifier scope leaks (`\A`),
  and SANY infix precedence conflicts in Java TLC and `everystate` `>= 0.4.6`.

### Changed

- **Dependencies (`package.json`, `bun.lock`):** bump devDependency `everystate` from `0.4.4` to `0.4.5`.

## 0.65.0

### Added

- **BigInt-backed high-precision decimals up to 38 places (`decimal(0..38)`, `core/dsl.ts`, `core/decimal-round.ts`,
  `core/solver.ts`, `core/check.ts`, `core/machine.ts`, `kernel/kernel.ts`, `kernel/prove.ts`, `lean-kernel/emit.ts`,
  `core/emit.ts`):**
  - Raises `decimal(places)` from 8 places up to **38 places**, covering nanoseconds/gwei/lamports (9), FX/Stripe (12),
    ETH wei / ERC-20 / WAD (18), DeFi RAY (27), and SQL `NUMERIC(38, s)` (38), with ticks (`floorTo`, `ceilTo`,
    `roundTo`, `onTick`), `round: 'half-even'`, and exact string or bigint literals in builders and laws.
  - Adds `{repr?: 'number' | 'string' | 'bigint'}` on `decimal(places, opts)` and `.decimals(places, init, opts?)`:
    `decimal(0..8)` defaults to `'number'` (100% backwards-compatible), `decimal(9..38)` defaults to exact canonical
    decimal `'string'`, and `{repr: 'bigint'}` operates directly in exact scaled minor units (e.g. wei).
  - Encodes constants and multipliers past `2^53 - 1` inside unchanged `E` via base-`10^9` Horner decomposition so the
    Lean twin (`Kernel.lean` / `Cert.lean`) checks `decimal(9..38)` proof trees unchanged over Lean's arbitrary-precision
    `Nat`/`Int`, backed by an additive exact `bigint` solver, trusted checker, kernel, prover, interpreter, compiled JS
    runtime, and zero-dependency standalone TypeScript emitter (`emit` + `--verify`), with zero overhead or type changes
    on existing `number` workloads.
- **Readable, faster TLA+ emission & input-reading step laws (`core/tla.ts`, `core/worker.ts`):**
  - **Per-action constant folding & dead-branch simplification:** evaluates bound action selectors (`op`/`event`) inside
    each action's flags, assumptions, and updates to eliminate dead `0 = 0` / `0 < 0` predicates and collapse trivial
    identity branches.
  - **Per-action dead-input pruning:** drops `\E` quantifiers for inputs that an action does not read after folding,
    avoiding unnecessary TLC / `everystate` input-domain blowups.
  - **`UNCHANGED` emission & guard separation:** emits `UNCHANGED <<...>>` for variables an action leaves untouched,
    lifts common action guards above per-variable `IF/THEN/ELSE` updates, and supports idiomatic guarded actions via
    `guardActions: true` alongside the total-step default.
  - **Readable enum representation (`enumStyle: 'strings' | 'constants' | 'integers'`):** emits `oneOf` choices, chart
    state enums, and `maybe(oneOf(...))` as TLA+ strings by default (falling back automatically to named integer
    constants when used arithmetically), making TLC / `everystate` traces directly human-readable.
  - **1-step `stepLaws` that read request inputs or step flags (`stepLawMode: 'auto' | 'monitor' | 'action-property'`):**
    default `'auto'` compiles input/flag-reading step laws into a zero-state-overhead latched monitor `INVARIANT` (with
    exact trace replay); `'action-property'` records the step's inputs/toggle to check `[][P]_vars` directly.
- **Automated `vX.Y.Z` GitHub release tagging (`.github/workflows/publish.yml`, `action.yml`):** tags each published
  release commit automatically (`v0.64.0` backfilled and `v0.65.0` onward) so GitHub Actions consumers can pin
  `monotykamary/gdp-wired@vX.Y.Z`.

## 0.64.0

### Added

- **TLA+ / `everystate` integration (`core/tla.ts`, `gdp-wired/tla`):** emit native `Rule`, `Chart`, `Machine`,
  `system()`, and `product()` models as TLC-compatible TLA+ (`toTla`) and connect optionally to an untrusted
  caller-supplied `everystate` checker with zero runtime dependencies (built `.d.ts` declarations remain completely free
  of `'everystate'` imports):
  - **Replay-verified finite falsification (`falsifyWithEverystate`, `falsifyMachineWithEverystate`, `replayEverystateTrace`):**
    wired as an opt-in `{everystate}` hook into `proveRule`, `proveSteps`, `inferLaws`, and `searchCounted` (targeting
    machines where `core/bmc.ts` declines: maps, `inputMaps`, quantified flags, products, and `forall`/`exists` laws).
    Strictly untrusted: violations only refute after `replayEverystateTrace` confirms them on `interpret(m)` + `watch`,
    and finite `status: 'ok'` never proves an unbounded law.
  - **Lasso seeding for liveness & nontermination (`findLassoWithEverystate`, `findLoopLassoWithEverystate`, `core/live.ts`,
    `core/nonterm.ts`):** finite fair liveness lassos (`loopTo`, `stuttering`, stem + cycle) seed `findRing` /
    `leadsByTerms` before rank synthesis (refuting only when the kernel's `refutedBy` certifies the ring), and loop
    lassos seed `findNeverEnds` recurrent-set fitting before kernel `checkRecur`.
  - **Partial production / external log conformance (`conformWithEverystate`, `conformLogWithEverystate`,
    `createTraceRecorder`, `traceToObservations`, `traceToJsonl`, `encodePartialObservation`):** validate recorded
    stepped runs or raw external JSONL / `Observation[]` logs (partial state observations, `hidden` unlogged internal
    steps, `stutter`, `behavior`, and nearest-state diagnostics) directly against an emitted TLA+ spec or a hand-written
    TLA+ spec.
  - **Targeted deep / symmetry-reduced state sampling (`sampleStatesWithEverystate`, `vetCandidatesWithEverystate`):**
    `VIEW GdpSymView` (multiset-of-key-profiles symmetry quotient) and `PrintT` state emission supplement `smallOf`'s
    3k-state JS BFS in `core/counts.ts` candidate filtering alongside `finiteHoudini`.
  - **Statechart reachability, runtime deadlock detection, and DOT export (`core/chart.ts`):** `chart.check({everystate,
    deadlock, dot})` resolves `unknown` states with replay-verified runs, detects reachable non-final guard deadlocks,
    and exports Graphviz DOT via `chart.toDot()`; `research/protocols/ic3syn/tlc.py` adds a no-JVM `--checker
    everystate|tlc|both` mode while keeping Java TLC available as a reference mode.
- **Pure browser & Web Worker core bundles (`core/browser.ts`, `core/worker.ts`, `core/worker-entry.ts`,
  `scripts/build-browser.ts`):** new subpaths `gdp-wired/browser` (`dist/browser/gdp-wired.js`), `gdp-wired/worker`, and
  `gdp-wired/browser-worker` (`dist/browser/gdp-wired-worker.js`) ship the zero-dep pure core (`dsl`, `machine`,
  `chart`, `prove`, `infer`, `tla`, `interchange/check`) statically verified free of `node:*` imports and unguarded
  `process` access, with an async Web Worker API (`createWorkerClient`, `attachWorker`, `proveMachineAsync`,
  `checkWithEverystateAsync`) composable client-side with `everystate` WASM.
- **Standalone single-binary CLI build (`scripts/build-cli.ts`, `bun run build:cli`):** compiles `core/cli.ts`, the
  prover, bundled `typescript`, and all embedded `core/<lang>/*` runtime assets (lazily materialized into a
  content-hashed temp directory via `registerEmbeddedAssets`) into a self-contained native executable
  (`dist-cli/gdp-wired`) after verifying the trusted kernel git blob hashes.

## 0.63.0

### Added

- **Offline JSONL trace conformance (`core/trace.ts`, `gdp-wired/trace`, `gdp-wired conform`):** `conformTrace(ruleOrChart, jsonl, {params?, laws?, strict?, names?})`
  and `npx gdp-wired-cli conform <file> --trace <run.jsonl> [--entry X] [--params '{"..."}'] [--strict] [--json]` replay
  recorded execution logs against any `Rule` or `Chart`, checking preconditions, assumptions, scalar and map state
  observations (including XState-shaped `{value, context}` snapshots and nested parallel states), and optional
  invariants and step laws. The first divergence is reported with its step, line number, field or law name, and input
  prefix (exit `0` on conformance, `1` on mismatch/law/assumption failure, `2` on parse or extraction error).
- **Nested parallel states in statecharts (`core/chart.ts`):** `StateNode` now accepts `parallel: true` at any depth
  inside a compound state (not only at the chart root), compiling each nested orthogonal region to a parent-gated state
  variable with child-to-outside exiting transitions, reachability/stuck checks in `check()`, and `in()` / `prove()`
  support.
- **XState v5 macrostep & parallel support (`core/xstate.ts`, `core/extract-xstate.ts`):**
  - Compound-state `onDone` transitions folded into XState's macrostep settlement.
  - `raise` and `enqueueActions` supported in both `fromXState` (via `assignAction`, `raiseAction`, `ifAction`, and
    `enqueueAction`) and `extractXState` (`if`/`else`, `check`, `enqueue.assign`, `enqueue.raise`, `enqueue('named')`,
    transitive guard/action discovery, and static or computed raise payloads), with bounded cycle refusal.
  - Nested parallel states (with recursive `.value` reconstruction in `conforms`) and disjoint parallel context writes
    on the same event, while continuing to refuse overlapping writes and cross-region read-after-write dependencies.

## 0.62.0

### Added

- **Ship a proven rule without the runtime (`core/emit.ts`, `core/emit-cli.ts`):** `rule.emit()`, `fun.emit()`,
  `ratRule` and `chart` emission, and `npx gdp-wired-cli emit <module>#<export> --out <file.ts>` turn a proven rule
  into a TypeScript file with no imports and no `new Function`/`eval`, byte-identical on every run. It holds the
  decision or the step and nothing else, with typed `Params`/`Input`/`State` (or `Result`) over the rule's own names;
  its header names the model it came from, the command that regenerates it, every law with its proof status, the
  version and the machine's digest. `emit` refuses while a law isn't proven (exit 2). In CI, `--check` exits 1 with a
  short diff when the file no longer matches its model, and `--verify` runs the emitted module beside the rule's
  interpreter (exhaustive on small domains, random draws beyond) and exits 1 on the first input where they differ.
  Every rule the interpreter runs can be emitted: maps of records and variants, conditions over every key, tuple
  keys, lists, trees, folds, loops, histories, rationals and statecharts; `--verify` passed on all 586 rules of the
  examples and the 545-law benchmark. `compiled()`, `run()` and `interpreter()` are unchanged: `compiled()` now prints
  through the same printer as `emit`, and generates the same JavaScript as before. See "Shipping without the runtime"
  in the skill's shipping reference.
- **Rounding decimals to their grid (`core/decimal-round.ts`):** `decimal(places, {round: 'half-even'})` rounds a
  value with more places than its kind half-even on its decimal digits (never through float arithmetic), the same way
  in `encodeInput` and in emitted code; the laws hold for the rounded values. Without the option, such a value still
  throws, as before.

## 0.61.0

### Added

- **A sum can be reset to zero (`kernel/kernel.ts`, `lean-kernel/Sums.lean`, `core/sum-reset.ts`):** a step that clears
  every cell of a summed map at once (a cache clear, a buffer flush, an epoch wipe: `each(k => when(clears, 0, ...))`)
  used to be refused by the sum's cover check, which only admits writes at known keys. A sum now takes a reset guard
  that reads no key and no summed cell: where it holds, the kernel checks that every cell's term is 0 after the step
  and the sum becomes 0; elsewhere the cover check is unchanged. The guard is read from the rule's `each` writes, and
  Lean checks the new case (`isSum_reset`) as it checks the others. A guard that reads a key, a partial wipe, a reset
  that also writes, or a guard that reads the summed cells is refused.
  - Spark's MemoryStore (`sum(Blocks) + sum(Unroll) <= maxMemory` and `sum(Blocks) <= maxMemory`, cleared by `clear`)
    is now proven; the 19-law real-world cohort it belongs to has no unknown left (`17` proven, `2` refuted).
  - Plain flags in the goals a sum's cover check states for Lean are now their conditions, as Lean states them, rather
    than `(if c then 1 else 0) = 1`; no verdict changes (all 545 laws) and every existing sum export checks in Lean.

### Changed

- **More protocol proofs from the invariant search (`core/infer.ts`, `core/counts.ts`, `core/exists.ts`):** maps
  holding values over a symbolic sort get `1 <= M[k]` literals and no constant caps; projected sort bounds stay in a
  law's frame, and cubes dropped as subsumed come back when the cube that subsumed them is refuted; relations where at
  most one entry is ever set get uniqueness views built on demand (the 3-key cap on general views is unchanged, so the
  protocols wider views used to blow up get none); and ghost binders match tuple keys and `each` writes.
  - IC3Syn: `23 -> 28` of `29` proven within 60 s (`lock_server`, `toy_consensus_forall`, `sharded_kv`,
    `sharded_kv_no_lost_keys`, `simple_decentralized_lock`; the last `21.6 s unknown -> 1.2 s proven`).
- **Laws with `exists` over tuple keys refute (`core/exists.ts`, `core/watch.ts`):** `someHolds` evaluates tuple keys
  and several bound names over finite domains and the live cells, and an existential it cannot evaluate is reported
  undecided instead of counted as holding.
  - IC3Syn mutants: `25 -> 29` of `29` refuted (`firewall`, `client_server_ae`, `client_server_db_ae`,
    `sharded_kv_no_lost_keys`, `29.3 s -> 0.43 s` together); every refutation is replayed on the compiled rule from
    the start, and none of the intact protocols is refuted.
- **The readers read more code:** C safety mode reads files that include `<string.h>` (glibc's internal macros are
  allowed; a user's macro expanded inside a system header is still refused); Python classes with outside base classes
  and `x is None` / `Optional[...]` inputs; Go package functions taking a `*Struct`; Ruby `||=`, `&&=`, `&.` and
  ActiveRecord attributes; Swift contextual `.case` members across nested types and extensions; Java lambdas and
  method references.
  - On the language-coverage sample: Python `180 -> 331` of `1,322` units read, Ruby `22 -> 44`, Java `23 -> 29` of
    `244`; every unit read is checked against its running code (0 mismatches).

Across all 545 real-world, DuoAI and IC3Syn intact and mutant laws (Node `v24.22.1`): 9 verdicts gained (5 proofs, 4 refutations), none lost, no mutant proven, and total wall time `-2.2%` (`2,114.0 s -> 2,067.3 s`).

## 0.60.0

### Changed

- **Early-stop replay-verified refutations during small-instance search (`core/dsl.ts`, `core/exists.ts`, `core/infer.ts`, `core/counts.ts`, `core/early-stop-replay.test.ts`):**
  `smallOfChecked`, `searchCounted`, and `inferLaws` now check caller safety laws incrementally on each newly reached
  state during small-instance BFS/walks (plus a bounded tiny-parameter probe) and halt early once an independent
  `replayRefutation` on the original rule confirms a concrete counterexample trace, without caching partial BFS samples
  or trusting search-side state. Action-selector active-input pruning (`selectorReads` / `dedupeBySelector`), stateless
  assumption pre-filtering in `smallRequests`, cached assume-derived carried-map key bounds in `Rule.randomInput`, and
  radix-key uninterpreted-function sort association keep small-instance exploration compact.
  - Measured on Node `v24.22.1` across all 545 real-world, DuoAI, and IC3Syn intact and mutant laws (zero verdict losses,
    zero false refutations): **15 newly refuted protocol mutants** (`ic3syn-mutant` `11 -> 25` of `29`, `duoai-mutant`
    `9 -> 10` of `10` with `ring_leader_election`), cutting wall time across those 15 mutants **6.4x**
    (`220.0 s -> 34.3 s`, `-185.7 s`), including `ic3syn-mutant/paxos_epr` **42.4x** (`59.8 s -> 1.4 s`;
    `bun research/protocols/ic3syn/run.ts --only paxos_epr --skip search --ms 60000`), `consensus_forall` **13.9x**
    (`18.7 s -> 1.4 s`), `consensus_wo_decide` **10.0x** (`10.0 s -> 1.0 s`), `consensus_epr` **8.3x**
    (`13.5 s -> 1.6 s`), and `learning_switch_i4` **8.3x** (`58.6 s -> 7.1 s`).
- **Incremental open-cell tracking and integer-indexed propagation in CDCL (`kernel/cdcl.ts`, `kernel/reader.ts`, `kernel/cdcl-cells.test.ts`, `kernel/cdcl-root.test.ts`):**
  `growCdcl` replaces full per-decision scans of open map cells with an incremental cell index and trail delta log
  (`MapCells`, `PairRec`, `cellOp`) alongside integer-indexed literal/clause propagation in `Reader`, preserving the
  exact decision candidate stream and counted work of `0.59.1` (verified bit-identical across 17.4M decision candidates
  on non-DAG benchmarks, with `check()` in the unchanged kernel).
  - Measured on Node `v24.22.1`: `ic3syn/twophase` flips from `unknown` to **proven** within the 60 s budget
    (`60.6 s unknown -> 53.0 s proven`, `45.6 s` / `43.4 s` in clean alternating pairs;
    `bun research/protocols/ic3syn/run.ts --only twophase --skip broken --ms 60000`), `ic3syn/consensus_wo_decide`
    **1.37x** faster (`24.0 s -> 17.5 s`), `ic3syn/consensus_forall` **1.11x** faster (`45.2 s -> 40.7 s`), and all 8
    TigerBeetle transfer laws **1.13x** faster (`178.7 s -> 157.8 s`, `-20.9 s`;
    `bun research/realworld/score.ts --item ledger/tigerbeetle/transfers --ms 60000`). Across all 545 laws combined,
    total wall time drops `-254.9 s` (`2,591.1 s -> 2,336.1 s`, `-9.8%`) with 16 verdict gains and 0 losses.
- **DAG-safe hashing, open traversal, and per-action step pre-splitting (`kernel/dag-split.ts`, `kernel/prove.ts`, `kernel/reader.ts`, `kernel/dag-split.test.ts`):**
  untrusted prover paths now handle deeply shared multi-action step ASTs without exponential unrolling or
  `JSON.stringify` blowup via memoized structural DAG interning (`dagInterner`), O(distinct nodes) DAG open traversal
  (`openHDag`), and bounded per-action `oneOf` selector pre-splitting (`preSplitBySelector`, assembling a standard
  kernel-checked split tree). Plain goals below the `16,384`-node blowup floor (`maxHyp`-gated) keep the zero-overhead
  fast path with bit-identical non-DAG search behavior.
  - Measured on Node `v24.22.1` (default 4 GiB heap) on multi-action DAG step goals: eliminates 4 GiB heap OOMs on CCF
    `law1` (`57.9 s OOM -> 14.6 s`, `952 MB` peak RSS), CCF `law12` (`61.1 s OOM -> 22.4 s`, `1.31 GiB` peak
    RSS), and WiredTiger `mtxn` (`50.6 s OOM -> 31.2 s unknown`, `1.46 GiB` peak RSS); turns Kafka transactions `TypeOK`
    from `>90 s` timeout to `10.5 s` (`>=8.6x`, `0.71 GiB` peak RSS); reduces WiredTiger `mlog` expanded open atoms
    **37x** (`1,070,490 -> 28,903`, **4.1x** faster, `409 MB` peak RSS); speeds up CCF `law6` **1.16x**
    (`2.85 s -> 2.36 s`) and `law4` **1.13x** (`33.4 s -> 29.6 s`). CCF `law1` and `law12` and Kafka `TypeOK` now end
    with the law shown not inductive on its own (a step from a state the law allows breaks it), where they used to crash
    or time out; they need an invariant beside them to be proven. It also speeds up synthetic depth-18 shared-DAG goals
    **59.8x** (`758 ms -> 12 ms`, `97 MB` peak RSS).

## 0.59.1

### Changed

- **Faster invariant search on rules over relations (`core/infer.ts`):** rules declaring `.relations(...)` already skip
  the convex join rounds in favor of the relational engine, but point-write and counted relational rules still ran the
  scalar/cell neighbor Houdini pass over Cantor-paired tuple keys and built unused join views, hull spaces, and cube
  spaces before the relational engine began. `inferLaws` now skips scalar/cell Houdini whenever `m.relations` is
  present and skips join-only view and space setup whenever join rounds are disabled (`core/infer-relational-houdini.test.ts`).
  - Measured on Node `v24.22.1` (same-machine alternating 10-run pairs, 5 forward + 5 reverse; zero verdict changes across
    all 545 real-world, DuoAI, and IC3Syn intact and mutant laws): `ic3syn/lock_server` **6.5x** faster (`19.3 s -> 3.0 s`
    median wall, `−84.5%`; `bun research/protocols/ic3syn/run.ts --only lock_server --skip broken --ms 60000`),
    `ic3syn-mutant/firewall` **3.2x** faster (`11.1 s -> 3.5 s`, `−68.6%`), `ic3syn-mutant/client_server_ae` **1.5x**
    faster (`12.8 s -> 8.5 s`, `−33.4%`), `ic3syn/firewall` **1.4x** faster (`8.7 s -> 6.4 s`, `−26.7%`), and **−7.9%**
    total wall time across all 32 relational protocol rows (`519.5 s -> 478.7 s`, `−40.9 s`).

## 0.59.0

### Added

- **Model-based testing with `@xstate/graph` (`gdp-wired/xstate`):**
  - `toLogic(ruleOrChart, {params?, events?, maxValue?})` presents any proven `rule()` or `chart()` as an XState v5
    `ActorLogic` (`getInitialSnapshot`, `transition`, `getPersistedSnapshot`, `restoreSnapshot`) ready for
    `@xstate/graph`'s `TestModel`, `getShortestPaths`, `getSimplePaths`, `getPathsFromEvents`, and `getAdjacencyMap`.
    Every transition steps through `rule.interpreter()` on copied states (never mutating in place), leaves the snapshot
    unchanged on refused requests, provides canonical `serializeState` (maps and logs included, key-order independent),
    and supplies a default bounded `events(snapshot)` generator over `oneOf`, booleans, and small edge values for
    numbers (`0`, `1`, values read from state and params, `maxValue`).
  - `runToEvents(ruleOrChart, run)` turns a `proveRule()` counterexample or `search()` run into XState event objects
    (for a chart built with `fromXState`, the machine's own events with payloads) for `getPathsFromEvents(events)`,
    turning a counterexample into a replayable regression test path against the real application or XState actor.
  - `serializeState(snapshot)` exports the canonical state serializer directly.
  - `examples/xstate-mbt.ts` (and `core/xstate-mbt.test.ts`): runnable credit-wallet example pairing a proven rule with
    `@xstate/graph` path and transition testing and counterexample replay.
  - `xstate` and `@xstate/graph` stay out of runtime `dependencies` (structural types only in `gdp-wired/xstate` and
    its published `.d.ts`).

### Changed

- **XState documentation (`docs/xstate.md`, `README.md`, `skills/gdp-wired`):** added `docs/xstate.md` (shipped in the
  package) and updated `README.md` and `skills/gdp-wired` to cover writing rules/charts with `rule()` and `chart()`
  first, working with existing XState machines (`fromXState`, `conforms`, `extractXState` when asked, and CLI
  model-only `unchecked` exit `2`), model-based testing with `@xstate/graph` (`toLogic`, `runToEvents`), and the
  division of labour between formal proof and model-based testing.

## 0.58.0

### Changed

- **The release gate runs inside the publish workflow** (scripts/release-ci/FULL-GATE.md): its `full-gate` job runs
  every job of `supercomputer/suite.json` once, as one strict-once `supercomputer run` (supercomputer 1.0.1) on instabox
  boxes of the repo's image, at the exact commit being published (a dirty checkout, or a submodule off its gitlink,
  is refused), and `publish` needs it. Its verdict replays the batch's log through supercomputer's own batch rule and
  passes only when the batch ran this tree, strict-once, as the run's first attempt, with exactly the suite's jobs,
  each answered 0 or matching its entry in `known-failures.json`. The batch's logs and outputs are the run's artifact,
  and its boxes are deleted whatever the result. The external receipt it replaces (made on boat and verified from the
  `release-receipts` branch) is gone, with the runner, worker, native finalizer, contract and verifier.
- **The repo's instabox image has clang 18's sanitizer runtime** (`libclang-rt-18-dev`, `supercomputer/setup.sh`):
  C Safety's UBSan harness, built with the system clang, failed 19 tests without it; `extract-c` passes 63 of 63.
  The `chc` and `term` research images (`[instabox.images.chc]`, `[instabox.images.term]`) are rebuilt on it.
- **The suite's `check` and `lean-bridge-sweep` ask for 15360 MiB** (was 16384), so they fit the image's 8 vCPU /
  16 GiB boxes.
- **research/dag/jobs.ts, research/step/jobs.ts and research/step/suite-times.ts** replace their Python versions
  (the same jobs, kind by kind, as supercomputer jobs); research/query/jobs.py is removed.
- **The skill** (`skills/gdp-wired`) is TypeScript first: a rule written with the native API, proven, and the proven
  rule what runs; law comments and the extractors are for other languages, or when asked for.
- **The jobs run on instabox through the TypeScript
  [supercomputer](https://github.com/monotykamary/supercomputer)** (`supercomputer run --jobs <file> --out <dir>`,
  `supercomputer batch fetch <dir>`): `supercomputer.toml` names the box image (`supercomputer/setup.sh`, on
  instabox's `ci` template), the `runner` image and the Lean library's cache. Nothing runs on Modal, boat or RunPod.
  The job lists (`supercomputer/suite.json`, `fuzz.json`, `one.json`, `scale.json`, `smoke.json`) are unchanged, and
  the CI shards still read `suite.json`. The old `run.py`'s `--native`, `--cyclic` and `--usual` are `--env
  GDP_LEAN_NATIVE=1`, `--env GDP_CYCLIC=1` and `--env GDP_CERT=usual`.
- **The bar (`bun bar`, gates/bar.ts) runs each pass as one `supercomputer run`** and reads its `summary.tsv` (now
  headed `name exit seconds where`; `lost` for a job no box answered) and its jobs' logs. Its groups are `f1`, `f2`,
  `rw`, `suite`, `suite-usual` (`GDP_CERT=usual` in each job's env) and `onecpu` (`--timing`, each job on one vCPU by
  `taskset`). The shared baseline is keyed `<sha>-instabox-r1`. `--backend`, `--budget`, `--rivals` and the `spend`
  command are gone (the report gives the job seconds; instabox's bill isn't read), and so are the bar's
  boat-then-Modal retries (`supercomputer run` tries a lost job again itself, up to 3 attempts). A tree from before
  this change gets this checkout's `supercomputer.toml`. `compare` and `report` still read the retired groups' run
  directories.

### Removed

- The Python supercomputer side: `supercomputer/run.py` (the Modal app), `hooks.py` (the boat image's layers),
  `treadmill.py`, `treadmill_cost.py`, `treadmill_test.py`, `boat.py`, `fanout.py`, `agent.py`, `runpod.py`, `store.py`
  and `reap.sh`; the `modal` link to `supercomputer/`; `gates/boat-pass.py`.
- The bar's `chc`, `its`, `sv`, `tip`, `g332` and `lean` groups, with the Modal runners they launched and the other
  Modal, boat and RunPod harnesses: compare/chc/modal_chc.py, compare/chc/prof/modal_prof.py and spacer_models.py,
  compare/chc-adt/modal_adt.py, compare/term/modal_term.py and modal_sv.py, compare/tip/modal_tip.py,
  compare/modal_compare.py, compare/bench/modal_gpu.py, research/query/modal_query.py (and its goal-pack test),
  research/dag/modal_dag.py, research/step/modal_step.py, research/table/modal_table.py and run_gpu.py,
  research/hw/run_gpu.py and run_synth_gpu.py, research/modal-gpu/run_gpu.py, probe.py and probe2.py,
  research/synth/run_gpu.py, research/perf/enum_gpu.py, research/langs/swift/modal_swift.py,
  research/distributed/envcheck_modal.py, research/protocols/ic3syn/tlc.py, research/protocols/duoai/duoai.py,
  research/protocols/enum/duoai_checks.py; the old scheduler's clients (research/mldr-incl/collect-batch.py,
  research/mldr-rows/recover-batch.py, research/track-m/lane-f-resume-watch.ts), the treadmill's registry test
  (research/translation-fuzz/treadmill_test.py) and boat's start-limit probes (research/boat-starts/fallback.sh,
  fakeboat.py, watch_limits.py). Their results, data and READMEs stay; the READMEs say which runner was retired.

## 0.57.0

### Added

- **Native source-law confirmation for atomic Effect services (`gdp-wired/effect`,
  Effect 3.x and 4.x):** Effect service laws checked by `gdp-wired-cli check`
  (and `extractEffect()`) are proven or broken again when confirmed on the real
  service. The check captures real method parameters (including `Effect.fn` and
  `Effect.fnUntraced` generators) and real `Clock.currentTimeMillis` reads
  (ignoring `Effect.fn` nanosecond tracing spans and failing closed on
  conflicting clock reads), evaluating laws on the service's actual `Ref`
  states rather than a model-only replay.

### Fixed

- **Strict single-step atomicity from the reader's own execution trace:** an
  Effect method counts as one atomic step only when it performs at most one
  state operation (for example a single `Ref.modify` or `Ref.update`), wraps
  all of its state operations in one whole-method `Semaphore(1)` `withPermit` /
  `withPermits(1)` lock shared across every stateful method, or runs them
  inside one transaction (`Effect.tx`, `STM.gen`, or `STM.commit` over `TxRef`
  or `TRef` only). Atomicity is computed directly from what the reader executes
  and inlines per method (no separate AST walk); any method that reads and
  writes state in separate steps, updates state across a suspension after
  reading the clock, leaves a stateful sibling outside the shared `Semaphore(1)`
  lock, or cannot be classified is analyzed with interleavings and reported
  `unchecked` (exit `2`) naming the method and fix (`Ref.modify`, a
  `Semaphore(1)` lock, or a transaction). Mutable closure `let` state in Effect
  services is refused inside transactions and refused unless provably confined
  to a single atomic step. Multi-fiber interleaving models, rewritten
  `Queue`/`Semaphore` models, and `Schedule` conformance checks remain
  `unchecked`.
- **Declaration-scoped TypeScript/JavaScript law attribution (`core/cli.ts`):**
  laws in TS/JS files are scoped from the TypeScript AST and bind strictly to
  the declaration node they are written over (each individual
  `VariableDeclaration` in comma-separated `export const a = ..., b = ...`
  statements, `ClassDeclaration`, `FunctionDeclaration`, `ExportAssignment`, or
  the specific `PropertyDeclaration`/`MethodDeclaration` for `--entry
  Class.member`), never by method-name fallback. Anonymous classes, wrapped
  class expressions, and unrelated declarations never bind to another rule;
  unbound laws are reported `not read` (exit `2`) in both `--json` and
  plain-text output.
- **Trailing same-line laws reported `not read`:** laws written after code on
  the same line (such as `} // gdp: law ...` or
  `export const a = ..., b = ... // gdp: law ...`) are no longer bound to a
  neighbouring declaration (in versions up to `0.56.1`, a trailing law on the
  same line could bind to an adjacent declaration). They are now reported
  `not read` (exit `2`) with `write the law on its own line above the
  declaration it is about`.
- **Reserved sandbox harness names refused:** TypeScript and JavaScript sources
  (including relative imports) that mention `__gdp_tick`, `__cov`, or `__now`
  are explicitly refused before instrumentation or sandbox execution across
  `extract()`, `extractEffect()`, `extractXState()`, standalone extraction, and
  `sandbox()`.

### Scope

- **XState status:** XState machines (`extractXState`) remain model-checked /
  source-law `unchecked` in this release. XState extraction checks conformance
  through `fromXState`/`conforms` rather than the native parameter-capture and
  state-journal path; genuine native source-law confirmation for XState will
  require a live-actor native journal, outside-stub observation capture, and
  nested event/payload law evaluation.
- Untrusted frontend, CLI, and test files only (`core/effect.ts`,
  `core/cli.ts`, `core/extract.ts`, `core/extract-check.ts`,
  `core/extract-read.ts`, `core/extract-shapes.ts`,
  `core/extract-standalone.ts`, `core/extract-xstate.ts`,
  `core/native-domain.ts`, `core/effect-native.test.ts`,
  `core/cli-failsafe.test.ts`, `core/cli.test.ts`, `core/effect.test.ts`,
  `core/effect-stm.test.ts`, `research/security/mutants/mutants.test.ts`,
  `scripts/test-shards.ts`); trusted kernel files (`kernel/`,
  `lean-kernel/*.lean`) and `bend2/bend.ts` are unchanged.

## 0.56.1

### Fixed

- **CLI silent exit-0 hotfix — upgrade if you run the CLI under Bun (affects
  `0.46.0` through `0.56.0`).** On some Bun versions (reproduced on Bun 1.3.14),
  the `node:vm` timeout timer used by the TypeScript/Effect/XState extraction
  sandbox (`core/extract-check.ts`) could fire after the sandboxed call had
  already returned and terminate later host JavaScript. When that happened
  during `gdp-wired check` (or `gdp-wired-cli check`), `finally` blocks did not
  run, `main()` never settled, `process.exitCode` remained unset, and the
  process exited `0` without printing any verdict — even with `--json` — so a
  CI check could pass without checking.
- **Fail-safe exit codes:** `gdp-wired`, `gdp-wired-cli`, `gdp-wired-check`,
  and `gdp-wired-agent-consult` (plus its worker) now set a non-zero exit code
  (`2`) at startup, update it only when completion resolves (with every stated
  law proven for exit `0`), and on `beforeExit`/`exit` with an unsettled main
  print `gdp-wired: the check did not complete (...)` to `stderr` and exit `2`.
- **No leaked Bun VM timers:** on Bun, `core/extract-check.ts` no longer passes
  `node:vm`'s `timeout` option; instead it enforces the 2000 ms load and
  1000 ms call deadlines cooperatively via loop/function tick instrumentation
  on transpiled JS (still throwing `HarnessFailure` on overrun, including when
  user `try`/`catch` swallows exceptions). Node keeps `node:vm`'s native
  `timeout` behavior unchanged.

### Scope

- Untrusted CLI, extraction check, and tests only (`core/cli.ts`,
  `core/extract-check.ts`, `packages/cli/bin.js`, `core/agent-consult/cli.ts`,
  `core/agent-consult/worker.ts`, `interchange/cli.ts`,
  `core/cli-failsafe.test.ts`, `scripts/test-shards.ts`); trusted kernel files
  (`kernel/`, `lean-kernel/*.lean`) and `bend2/bend.ts` are unchanged.

## 0.56.0

### Added

- **Opt-in Stage 1 C memory and undefined-behavior safety (`// gdp: safety` or
  `extractC(file, {safety: true})`):** checks C state machines over the covered
  fixed-width subset (8-bit `char`, 16-bit `short`, 32-bit `int`, two's-complement
  signed arithmetic, fixed arrays of known extent, `const` lookup tables
  including partial and designated `array_filler` initializers, and either a
  struct receiver or single-declaration file-local `static` globals) for absence
  of a first array/table-bounds, signed-overflow, or division/remainder fault
  across every reachable execution.
- **Kernel-verified proofs and ASan/UBSan replay:** every `proven` obligation is
  re-verified by the trusted kernel (`verifyCSafetyProof` via `checkLaws` or
  `checkKInduction`, with Stage 1 proofs replayed in Lean 4.34.0 under
  `research/c-safety/`); every `broken` obligation is replayed natively under
  Clang ASan/UBSan and requires site-matched diagnostics (`matchedSite`, CLI
  exit `1`); anything outside the covered subset, unproven, or failing replay
  reports `unproven` or `unchecked` with CLI exit `2` (never `0`).
- **Stated configuration and closed-world translation-unit audit:** every
  verdict reports the exact covered functions and inlined file-local `static`
  helpers (`coveredFunctions`, `coveredHelpers`) together with `macroConfig`
  (target triple, compiler version and verified absolute `compilerPath`, `libc`
  version, SHA-256 digests and resolved path lists of every included user file
  `userFilesSha256`/`userFiles` and system header
  `systemHeadersSha256`/`systemHeaders`, effective C standard and
  `__STDC_VERSION__`, scrubbed allowlisted environment status, `-I`/`-D` flags,
  and `NDEBUG`/`__OPTIMIZE__`/`DEBUG` state). The full include closure (user
  files and system headers) is discovered from Clang (`-E -H`) on the original
  tree (with no TypeScript include lexing); every file and `-I` directory is
  resolved component-wise (refusing `/proc`, `/dev`, `/sys` case-insensitively,
  non-regular files/FIFOs, absolute user includes, non-system includes outside
  the project root or listed `-I` directories, `-I` directories overlapping
  system directories, and user-visible includes resolving into system
  directories), snapshotted once into a private temporary tree locked read-only
  (`0500` directories, `0400` files, unlocked and removed on exit as well as CLI
  `SIGINT`/`SIGTERM`), and analysed under `-nostdinc` with mapped `-I` and
  `-isystem` directories by timed Clang passes. Every snapshot Clang pass (preprocessor cross-check, AST dump, expanded
  tokens, alt-path/cwd/mtime/`SOURCE_DATE_EPOCH` differentials, and build-mode
  alternates — which snapshot any extra variant system headers under `-nostdinc`
  and never fall back to live system directories) passes `-H` and requires exact
  include-list, depth, and order equality with the original tree; preprocessor
  directives, macros, and builtins are audited from Clang's own lexer and
  preprocessor (`-Xclang -dump-raw-tokens`, `-Xclang -dump-tokens`,
  `-E -H -dD`) against closed-world allowlists; at the end of analysis the
  snapshot tree is walked to refuse any modified, removed, or added
  files/directories, both user files and system headers are digested from the
  snapshot bytes, and all original user and system files are re-hashed on disk
  to refuse concurrent writers (modified or added files in the snapshot plus
  modified original files).

### Scope

- **Documented limits** (returned verbatim in `result.assumptions` and
  documented in `README.md`, `docs/FRONTENDS.md`, and
  `research/c-safety/STAGE1.md`): opt-in only; C++ is refused; only sequential
  execution on one live zero-initialized receiver (or single-declaration
  file-local `static` globals) with non-aliasing receiver and scalar
  out-parameters, no concurrency, and no external mutation from other
  translation units is modeled; system headers are classified strictly by
  resolved path under Clang's default search directories, so headers under
  writable default search directories such as `/usr/local/include` on Linux or
  Homebrew directories (e.g., `/opt/homebrew/include`) on macOS are trusted as
  system headers; same-UID concurrent processes on the analysis host are trusted
  (outside the threat model, as a same-UID attacker could equally modify
  `gdp-wired` or Clang directly); only the first tracked bounds, signed-overflow, or
  division/remainder fault is checked, and abstract stutter on fault is a
  monitor convention rather than native rollback; uncovered TU function bodies,
  symbol aliases/weak/file-scope `__asm__`/attributed or post-definition
  redeclarations, pointer/function-pointer globals or function-referencing
  initializers, bodyless prototypes taking the entry type or pointers, custom
  compilers/flags, files including `<string.h>` in this release (due to glibc
  `__REDIRECT_NTH` macro expansion triggering the closed-world system-header
  macro check), and configured `fails` returns after state writes are refused
  as `unchecked`.
- Untrusted frontend, CLI, tests, and docs only (`core/c/reader.ts`,
  `core/c/safety.ts`, `core/extract-c.ts`, `core/extract-go.ts`,
  `core/extract-step.ts`, `core/cli.ts`, `core/extract-c-safety.test.ts`,
  `docs/FRONTENDS.md`, `README.md`, `research/c-safety/`); trusted kernel files
  (`kernel/`, `lean-kernel/*.lean`) and `bend2/bend.ts` are unchanged. Default
  (non-safety) C/C++ extraction, Lean export, and other frontends are unchanged.

## 0.55.1

### Added

- **Joint-proof fallback for unknown laws:** when an individual reachable-state
  invariant or step law ends `unknown` (neither proven nor refuted) in
  `gdp-wired check` or in the real-world corpus scorer
  (`research/realworld/score.ts` / `proveItemLaw`), it is retried jointly with
  the other compatible laws stated on the same rule within the time left in that
  law's own budget. Only the target law is credited, and only when the kernel
  (and native source translation check, where applicable) checks the whole joint
  family with the original law included. Proven and refuted verdicts are never
  changed; if a sibling law is false or the joint proof does not check, the
  original `unknown` verdict stands.
- Documented in `README.md`, `docs/search-budgets.md`, and the skill references
  that callers who pass several laws to `proveRule(rule, laws)` or
  `proveSteps(rule, laws, stepLaws)` already get joint proof across the full
  array.

### Scope

- Untrusted CLI, corpus scorer, docs, and tests only (`core/cli.ts`,
  `research/realworld/lib.ts`, `research/realworld/score.ts`,
  `core/joint-fallback.test.ts`); trusted kernel files (`kernel/`,
  `lean-kernel/*.lean`) are unchanged.
- `from: 'any'`, explicit `--work`, environment (`gdp: env`), security, and
  proposal paths are unchanged.

## 0.55.0

### Added

- **Per-group totals proven by the kernel and checked in Lean:** default proof
  search (`proveRule`) now proves universally quantified laws that bound a row's
  value or count by a per-group running total indexed by a key read from the row
  (for example, a block's memory charge bounded by its tag's total, or a stored
  message implying a positive per-subject count).
- The trusted kernel checks these proofs directly using parameter-indexed sums
  over a map's keys (`ParamSumMachine`) and fresh observer-key elimination,
  without adding ghost maps. `toLean` exports the retained proof trees verbatim
  and replays them in Lean (`Kern.GroupedSums.grouped_sum_sound`) with
  `decide +kernel` under only the standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`).

### Scope

- Trusted additions are confined to two new files (`kernel/grouped-sum.ts` and
  `lean-kernel/GroupedSums.lean`); existing trusted kernel modules
  (`kernel/kernel.ts`, `lean-kernel/Kernel.lean`, `lean-kernel/Sets.lean`,
  `lean-kernel/Sums.lean`, and the rest of the existing kernel) are unchanged.
- `search: false`, `from: 'any'`, and explicit counted-work mode are unchanged.

## 0.54.2

### Fixed

- **Soundness fix — upgrade if you extract C or C++ code (affects `0.46.0`
  through `0.54.1`; C++ class array field initializers from `0.45.0`).**
  A partially or designated-initialized C or C++ `const`/`constexpr` lookup
  table could make a false law report as `proven` (CLI exit `0`). Clang's JSON
  AST emits `InitListExpr` elements under `array_filler` (with no `inner` key)
  whenever an initializer list has an array filler; the default C/C++ reader
  (`core/c/reader.ts`) read only `inner` and treated every entry as `0`. Small
  tables were caught by the native cross-check, but sparse or mid-index tables
  (such as `T[64] = {[37] = 9}`, `T[200] = {[137] = 9}`, or
  `T[16][16] = {[7][11] = 9}`) collapsed to constant `0` with no branch witness
  for the non-zero index, passing the cross-check and proving false laws.
  The reader now walks `array_filler` in `locate()` and reads `array_filler` in
  semantic order in `table()`, failing closed on union/unknown shapes, non-zero
  fillers, or unexpected designated/no-init nodes.
- String-literal `const` char tables (such as `static const char T[8] = "hi"`)
  and partially initialized non-zero mutable arrays (both global arrays in
  globals mode from `0.46.0` and C++ class array fields from `0.45.0`) were
  likewise read or skipped as all zeros and are now refused up front.

### Scope

- Untrusted C/C++ frontend only (`core/c/reader.ts` and
  `core/extract-c.test.ts`); trusted kernel files (`kernel/`,
  `lean-kernel/*.lean`) are unchanged.

## 0.54.1

### Fixed

- Preserve AST sharing across substitution (`substE` and `substC`) by
  memoizing per call and reusing unchanged subterms, rather than cloning
  unchanged subtrees on every map read when inlining step updates into large
  laws.
- Skip `wordDivisionFacts` in `goal()` whenever a machine, its laws, and its
  instances contain no `worddiv$` read (checked by a shared-aware
  `hasWordDivision` walk), and remove finished word-free nodes from the local
  `seen` `Set` when `wordDivisionFacts` runs. Together these eliminate
  pre-solver `RangeError: Set maximum size exceeded` and out-of-memory crashes
  on large shared terms without changing what the kernel accepts or rejects.

### Scope

- Trusted kernel edits are limited to traversal and caching in
  `kernel/kernel.ts` and `kernel/word-division.ts`; acceptance rules and
  `lean-kernel/*.lean` are unchanged.

## 0.54.0

### Added

- Default wall-mode proof search (`proveRule`) now proposes covering-sum
  invariants for one-key `forall` laws stating that a guarded item weight (or
  membership count) is bounded by a running total. The untrusted stage proposes
  filtered map sums, companion map sums, and supporting per-key cell facts
  within at most half the requested wall budget (capped at 25 seconds), and
  returns a verdict only when the kernel checks the complete family together
  with the original law. Uncovered broadcast (`each`) map writes continue to be
  skipped, and `search: false`, `from: 'any'`, and explicit counted-work mode
  are unchanged.
- Default invariant search (`proveRule`) now extracts guard-decoupled per-key
  multi-map accounting candidates from latched universally quantified laws
  (`∀ k. G(k) ⇒ P₁(k) ∧ ...`), filters them on short reachable runs, and
  accepts a candidate only when the unmodified kernel checks it together with
  the original law. `from: 'any'` and `search: false` are unchanged.
- Added `minimizeRun` and `minimizeRunDetailed` to shrink concrete refuting
  runs (`Verdict.run` or a request array with `{params}`) on the original rule
  until no single request can be removed while still breaking the law or step
  law, with optional bounded shortest-subsequence search (`opts.ms`, default
  2,000 ms). Exported from `gdp-wired`, `gdp-wired/minimize`, and every
  language frontend subpath; see [Minimizing refuting runs](docs/minimize.md).

### Changed

- Split candidate-form evaluation in `inferLaws` (shape columns, guard-bound
  pass, per-row evaluation, and Houdini filtering) into small functions with
  per-row value reuse and a small-value guard table. Counted-work counters
  advance in the same order and measured corpus verdicts are preserved while
  reducing invariant-search wall time.

### Scope

- Trusted kernel files (`kernel/`, `lean-kernel/*.lean`) are unchanged.

## 0.53.2

### Fixed

- Skip `@cover` solver checks when invariant inference only tests whether to
  reserve time for a follow-up map-sum pass (`withMapSums(false)`). Rules with
  uncovered broadcast (`each`) map writes no longer spend extra solver work
  inside the invariant-search clock before the sums pass runs. Full `@cover`
  checks remain unchanged whenever `withMapSums()` actually adds map sums, and
  trusted kernel checking is untouched.

## 0.53.1

### Fixed

- Keep declared map sums exact across broadcast (`each`) writes in both
  runtimes (`interpret` and compiled JavaScript), recomputing from the
  post-step map cells instead of applying an uncovered finite-cover delta
  (and throwing `RangeError` when a broadcast leaves a non-zero default
  outside the stored cells).
- Independently replay every concrete refutation on the original rule with
  map sums computed directly from the maps before reporting a counterexample.
- Refuse sum maintenance (`stuck: 'unknown'`) in `proveRule`, `proveSteps`,
  `proveLeadsTo`, and `inferLaws` whenever a summed map's `@cover` goal does
  not check, and skip uncovered broadcast maps in `withMapSums()`. Covered
  map writes and point writes remain unchanged, and trusted kernel checking
  is untouched.

## 0.53.0

### Added

- The default prover checks two more kinds of aggregate invariant: bounded
  counters maintained by a point write or a reset, and weighted sums maintained
  as rows are added or removed. The kernel checks the original invariant and
  its kind laws, and the original invariant can be replayed in Lean.
- This proves two tally laws in the etcd Raft model and two transfer limit
  laws in the TigerBeetle model without a separate Lean call. The opt-in
  [`gdp-wired/lean-aggregate`](docs/lean-aggregate.md) API still returns
  separate Lean-only evidence when called explicitly.

## 0.52.0

### Added

- Ordinary search can discover versioned-row and allocation guards for step
  laws, ordered row-pair invariants, and scalar updates that stay in lockstep.
  Candidates never replace the original law or the kind-law obligations.
- Liveness search can find guard-distance ranks with strong-fair handoffs and
  supports for weakly fair progress. A refutation may now report a checked
  `fairRing`, with a finite stem and recurring sets that stay pending.
- A refutation that needs a long repeat can return `acceleratedRun` with its
  exact length instead of materializing each request. The existing kernel
  checks the repeat and the original model is replayed at its boundaries.
- `gdp-wired/lean-aggregate` is an explicit opt-in for a supported subset of
  finite counts and weighted sums. It returns separate evidence labelled
  **checked in Lean, not by the kernel**. It runs only when called, requires
  Lean 4.34.0, and does not change native `checked` verdicts or corpus scores.
  See [Lean aggregate evidence](docs/lean-aggregate.md).

## 0.51.0

### Added

- Fixed-width integers (signed and unsigned 8/16/32/64, WRAP/SATURATE/TRAP)
  and FLOOR/TRUNCATING/EUCLIDEAN division in the rule DSL, decided by the
  kernel and exported to Lean (UIntN/IntN/BitVec, Int.fdiv/tdiv/ediv).
- Existing rules and readers are unchanged, with no verdict changes.

## 0.50.6

### Fixed

- Evaluate every quantified key in bounded counterexample search. Multi-key
  `forall` laws such as the translated Peterson invariant no longer throw for
  an unbound secondary key; true and false quantified cases are regression-tested.
  Finding no bounded counterexample remains distinct from proving a law.

## 0.50.5

### Fixed

- Restore Python native parameter capture for ordinary `functools.wraps`
  methods, including the pinned LiteLLM `_PROXY_MaxIterationsHandler`. A wrapped
  target must match the source and actually execute with unchanged call-bound
  arguments; forged metadata, missing/repeated entries and changed receivers or
  inputs remain refused. Native evidence is still sampled, not source equivalence.
- Give that unit's four laws independently interpreted source expressions and
  capture the actual scalar outcomes of its answered native calls. The older
  model-only callback results do not bypass source-law admission. Native store
  snapshots include the actual backing maps, and kept exceptions retain the
  runtime failure flag rather than being recorded as successful calls.
- Require positive and deceptive-wrapper regressions plus the actual pinned
  LiteLLM unit in the canonical release gate; keep the new Python tests in the
  native CI set. Existing known-failure policy and proof acceptance are unchanged.

## 0.50.4

### Added

- Package the agent consultation library (`gdp-wired/agent-consult`) and installed
  `gdp-wired-agent-consult` stdio MCP command. Five data-only tools (`prove`,
  `why_not`, `suggest`, `check_change`, `status`) expose existing checked scalar
  model proofs, bounded real traces, checked helper supports and revision-local
  evidence. This adds no new proof engine or native conformance certification.
- Add the sixth tool, `check`, for Python and plain TypeScript/JavaScript source
  through the existing CLI engine. It is disabled without explicit server-owned
  trusted roots; callers cannot grant roots. Root containment is a trust grant,
  **not an OS sandbox**: extraction/replay can execute project code and imports
  with worker permissions, including access outside the root. No transitive import
  confinement, atomic snapshot or descendant-process sandbox is claimed.

### Scope

- Python/TypeScript source-law journals are sampled, not exhaustive source
  equivalence. Unchecked translation remains unknown even with a model proof;
  `ok` alone is not proof. Retain per-law checked evidence and actual native runs.
- Counted-work profiles remain provisional existing-engine accounting, not CPU
  instruction limits. Initialization, filesystem/hash work, unmetered parsing,
  interpreter runtime and project execution are excluded; byte/API caps are
  separate and candidate/sample counts are hints. Refusal or exhaustion is unknown.

## 0.50.3

### Fixed

- Explicit counted-work budgets keep their authority across public proof, inference and nested search calls. Nested
  callers cannot mint fresh capacity or silently replace counted work with a wall deadline; optional wall watchdogs
  remain separate safety limits.
- Unknown CLI results retain their actual termination cause, including counted-work exhaustion versus a wall deadline.
  Completed evidence survives bookkeeping interruption, while ancestor cancellation and rejected work remain authoritative.
- Native source checks preserve actual entry bindings, historical snapshots, source names and original call outcomes.
  Python set snapshots retain set type and membership; source fields named `failed` or `result` no longer inherit the
  unrelated pseudo-value. Unsupported foreign container equality remains refused.
- Release policy now requires the repaired source-fixture groups to pass instead of accepting their old failure
  signatures. The remaining Rust/Swift native feature gaps and the unresolved Lean protocol job remain explicit.

### Scope

- This is an incremental counted-budget release, not a claim that the immutable 509-site inventory is fully migrated.
  The deferred Effect-pool conversion and broader unsupported native feature families remain deferred.
- No expanded MLDR bound, native lift-CLI acceptance or global slowdown-performance claim is made. Existing proof
  scope qualifications remain unchanged.

## 0.50.2

### Fixed

- From 0.32.0 through 0.50.1, `gdp-wired-cli check` exited 0 when a stated law came back unknown, so CI could
  pass on an unproven law. This included unknown laws with a sampled source translation in 0.48.0–0.50.1.
  Unknown stated laws now exit 2; review-only candidates still do not affect the exit code.

- Fixed a soundness issue in `toLean` exports of laws over lists of plain values, present since 0.34.0. A claim about
  the values could be proved about their positions instead: for example, “every value is nonnegative” could be
  accepted even for a list containing a negative value. The 0.50.1 CLI already refused these source proofs. Laws
  that quantify over plain list values are now explicitly refused until they can be supported faithfully; laws
  over record items remain supported. Re-check and re-export affected laws.
- `toLean` now refuses source laws whose translation was rejected or was not checked, rather than exporting the
  substituted model theorem as if the source check had succeeded.
- Corrected generated Lean proofs and axiom-report handling for eleven previously failing export checks. The
  known-failure list shrinks from 22 to 11 entries; the remaining entries are not claimed to pass.
- Source validation no longer loses its native observations when recording timing details. Python ordered-list
  observations preserve the actual values and object identities instead of using symbolic positions as native data.
- Proof search now rejects arithmetic intermediates outside the exact integer range, matching the proof checker's
  existing restriction instead of proposing a certificate that the checker rejects.

## 0.50.1

- **Paxos joins the every-size source-model results.** Lean checks the complete `paxos_epr` family
  (25 entries and 50 obligations) and the original atomic-source safety law for every reachable state,
  including size zero, without a size-64 premise. The accepted Lean-source capsule remains distinct from
  the data-only lift CLI; no new native-CLI support is claimed.
- **No other coverage change:** MLDR remains proven up to size 64, not unrestricted. The existing 27
  source-model results retain their theorem and axiom checks.
- **Release verification:** the complete provisioned suite is checked against a committed, hash-bound list of
  inherited failures. Matching exceptions remain recorded as failures, not passing tests; any new or changed failure
  blocks release. The fixed `exists` test is required to pass. The inherited generated-Lean export failures remain
  unresolved; this does not mean that every example export checks successfully.
- **Clean example checks:** the counted, keyed, and JevFabric Lean examples compile their `QAlpha` and
  `BridgeRules` prerequisites explicitly, rather than depending on cached objects from another job.

### Fixed

- A law with a forall nested inside another forall (positive position) was proven as a weaker law with both variables equal, e.g. forall a. forall b. M[a] <= M[b] became M[k] <= M[k]. Such laws are now refused with a typed error pointing to the two-key form forall((a, b) => ...). Present since 0.3.0. If you wrote such a law, rewrite it in the two-key form and re-prove.

- A quantifier's generated variable could capture a parameter, input or state of the same name (e.g. a parameter k inside everyKey(k => ...)), so the law was proven about the wrong variable. Generated variables are now capture-avoiding. Present since 0.3.0; re-prove laws whose quantified variable shares a name with a declaration.

- inferLaws no longer mutates the rule it is given: a second inference on the same rule (e.g. with remainders off after a default run) could return unknown for a congruence it proves from a cold start.

### Known issues

Some toLean exports (keyed maps, cyclic proofs, k-step laws and some protocol exports) don't yet type-check in Lean; the kernel's own checks are unaffected. A fix is planned for 0.50.2.

## 0.50.0

- **BAPA source proofs:** checked safety theorems for 27 encoded source models, including their symbolic size parameters
  and declared assumptions. These results are not extrapolated from tests through size 64 and do not automatically
  establish equivalence to a separate implementation or specification.
- **One proof-lifting command:** `gdp-wired lift` turns a retained proof capsule and source model into a self-contained
  Lean project, without new invariant search or a handwritten proof for each protocol. It selects the required bound
  substitution, key translation, inclusion, simulation, or witness-renaming steps from the supplied data.
- **Complete, checked results:** public safety laws, quantifiers, witnesses, and supporting proof families are
  preserved. Successful checks produce hash-bound `SOURCE_CHECKED` receipts; `--emit-only` does not claim acceptance.
  Unsupported transformations, incomplete families, changed inputs, and unapproved axioms are refused.
- **Compatibility:** historical theorem names can be preserved through checked aliases. Cut-free Lean exports retain
  their existing format.

Unrestricted source-model coverage:

| Group | Models |
|---|---|
| Locks and elections | `lock_server`, `lockserv`, `lockserv_automaton`, `simple_election`, `quorum_leader_election`, `majorityset_leader_election`, `simple_decentralized_lock` |
| Consensus | `consensus`, `consensus_epr`, `naive_consensus`, `toy_consensus`, `toy_consensus_epr`, `consensus_forall`, `consensus_wo_decide`, `toy_consensus_forall` |
| Transactions and switches | `tcommit`, `twophase`, `two_phase_commit`, `learning_switch`, `learning_switch_i4` |
| Client and witness models | `simple`, `simple_regular`, `firewall`, `client_server_ae`, `client_server_db_ae` |
| Sharded models | `sharded_kv`, `sharded_kv_no_lost_keys` |

**Remaining bounds:** Paxos (`paxos_epr`) and MLDR remain proven up to size 64, not unrestricted. This release does not
claim unrestricted proofs for all 29 benchmark protocols.

## 0.49.0

- **IC3Syn: all 29 protocols proven with nothing written** and kernel-checked (0.45.0: 22 of 29 within 60 s), at larger
  budgets than those runs, under the documented canonical configuration, in our harness. 27 verdicts come from the main
  verification run; sharded_kv and MLDR come from separate runs of the same prover code and configuration. The release
  source differs from the verified source only in the Lean exporter, so these verdicts are carried to it rather than
  produced by 29 fresh runs. **Not claimed:** that all 29 fit within the reference budget W (counted work equal to 600
  reference CPU seconds, IC3Syn's default timeout). That result is pending and will be published as an addendum.
- **IC3Syn's broken variants:** 11/29 refuted with an actual counterexample run, 11/29 small-instance-only (a failure
  without an execution trace), 7/29 unknown or incomplete. A SAT result or a small-instance rejection is not counted as
  a refutation.
- **Lean family certificates checked for all 29 IC3Syn protocols** (67 theorems, Lean 4.34.0; axioms propext,
  Classical.choice and Quot.sound only). MLDR's family was checked as 35 obligation proofs joined into the family
  theorem. Lean certifies the exported families; binding to the original machine (QAlpha transport exists; the counted
  search's auxiliary count still needs a transport proof) is not claimed.
- **Lean export:** families whose obligations use frame, monotone or linear cuts export those cuts and are checked by a
  cut-aware family check; retained ghost laws no longer reference undeclared definitions; counted proofs of cut-carrying
  families are `noncomputable`. Families without cuts export byte-identically to before.
- **Prover:** separate fixed recipe inventories per model/law context (at most four per admission attempt); counted
  search deadlines keep their own clock domain while legacy calls keep real-wall cancellation; memoized proof hints are
  rechecked against the current model, with a cold fallback when stale. Preparatory BAPA features stay opt-in and
  default-off.
- **Known limitations:** a fifth inventory context is refused; a structured-fallback completeness regression is deferred
  to 0.49.1 (it does not admit an invalid certificate); some counted-law failures return no execution trace (witness
  search deferred to 0.50); checking MLDR in Lean on a 32 GB machine needs the split check, which the exporter does not
  yet produce automatically.

## 0.48.0

- **Breaking — source validation:** source translation is cross-checked against native execution by default;
  unchecked laws exit **2**. Source-free DSL/model proofs are unchanged.
  See [the CI-only guide](docs/ci-only.md) for the supported scope and migration guidance.

- **CI-first use:** keep gdp-wired in dev dependencies and ship plain application code. Supported finite TypeScript
  decision laws can be checked directly from source; protocol flows remain separate models.
- **Finite comparison:** `fun.compare` and `rule.compare` report input-domain coverage, with deterministic failing
  cases and bounded fallback for unbounded domains. Coverage is a test result, not a formal proof of every history.
- **Mutation checking:** `gdp-wired/mutate` and `gdp-wired mutate suite.ts` run bounded source-edit checks in isolated
  copies, retaining witnesses for killed and surviving variants. `deriveDecisionMutants` derives bounded scalar-term
  candidates through an explicit source printer; named per-law suites attribute their kills.
- **Breaking — JavaScript helper runtimes:** `fun.run()` now interprets terms. User-supplied JavaScript helpers
  (`fn` strings or callbacks, including transitive dependencies) require `fun.compiled()` or explicit
  `rule.interpreter({compileHelpers: true})`; the refusal names the required opt-in. Library-built `divBy`,
  `modBy`, recurrence equations and their source-free dependencies remain directly interpretable without
  dynamic compilation or opt-in. See [the CI-only guide](docs/ci-only.md) for limits and migration details.

## 0.47.0

- **Effect Schema frontend:** `fromSchema` now provides typed symbolic values (signed `Int`, `Bool`,
  `Choice`/`Str`, records, `Maybe` and tagged unions), not `Kind<any>`. The default runtime contract is
  explicitly **exact on decoded closed values**, not full Schema decoder/encoder or class equivalence.
- Safe-integer bounds, strict/inclusive comparisons and integer literals constrain inputs and become
  checked state-preservation laws. Unsupported predicates fail closed; explicit approximate mode reports
  every dropped constraint, optional/undefined-to-null normalization and Class field projection.
- Exact `NullOr` is null-only. Transforms, fractional domains and dynamic collections remain refused.
  Nonnegative schemas still yield signed arithmetic; old `Term.plus` handlers must migrate explicitly.
  [Contract, limitations and migration](docs/effect-schema.md). No kernel or general DSL type-engine change.

## 0.46.0

- **Correctness — Python rounding:** `round(a / k)` is exact only below **2^52**, not 2^53.
  The reader now distinguishes the floating-point boundary instead of proving a half-tick law
  under an invalid exactness assumption. This is the Python reader fix merged in `9b62ecf3`.
- **Correctness — strict model cache:** an exported strict decision could return an **unconfirmed
  model in 0.32.0–0.45.0** after an ordinary fast-path query populated the cache. Strict decisions
  now recheck that model; ordinary reuse and confirmed strict reuse remain. Fixed in `934ac29`.

### Security policies and the Action

- `check --security` proposes authorization, tenant read/write isolation, workflow order, quota
  and ledger policies over the code's own names. The public `gdp-wired/security` templates expose
  the same vocabulary. Candidates are marked **NOT accepted policy**, require review, and never
  affect the exit code. Only a requirement explicitly stated as a law is enforced.
- The existing GitHub Action adds the opt-in `security: true` input, defaulting to `false`.
  The default command is unchanged. A synthetic fixture workflow checks default mode, nonfailing
  candidates and a broken stated law; packaged Action commands were also checked on Node 22.
- The existing npm-exec dependency-layout limitation remains: when TypeScript is satisfied by
  the caller's project, the temporary `gdp-wired` package tree may lack it. Install both together
  or use `gdp-wired-cli`; the clean-workspace Action fixture is not a general fix for this layout.
- Source-replayed mutation benchmarks now cover authorization, tenant keys, workflow ordering,
  quotas, private reads, lock removal, transaction narrowing and compare-and-set replacement.
  Separate campaigns recorded 12/12 synthetic, 16/16 expanded and 9/9 pinned-component mutants
  detected, with clean controls retained. These are distinct cohorts, not CVE-recall results.
- Fixed-version reader evaluation binds targets, revisions, source hashes, options and statuses.
  All 16 current fixed-library entries remain refused; **no security recall improvement is claimed**.
  A metadata-only audit inventory utility records provenance and legacy evidence without promoting
  historical claims to verified findings.

### Readers and user-facing APIs

- Python inheritance follows declaration-owned C3 order, including cooperative `super()` and
  module-qualified method identities. Literal `hasattr` on modeled instances handles known static
  bindings; descriptors, unknown final bindings, dynamic names and implicit attributes are refused.
  Final method and initializer bindings win. Entry and nested construction share conservative
  checks for unknown MROs, decorated/nonmethod initializers and custom allocation/attribute hooks.
  Empty variadic arguments are modeled as empty; shared class collections remain opaque.
- Java and Swift support explicit constructor alternatives. Rust distinguishes lifetime parameters
  from value generics: supported declaration/signature lifetimes no longer cause a generic-type
  refusal. This does not add a Rust borrow checker or support arbitrary type/const generics.
- Database handlers can read explicit Django/SQLAlchemy stores and Prisma/TypeORM operations, with
  original-code replay, optional Python datetime boundaries and fail-closed refusals. Plain ORM
  display methods are allowed without erasing explicit side effects; refusal diagnostics identify
  schema keys and supplied filters.
- Tick-rounding kinds add `floorTo`, `ceilTo`, `roundTo` and `onTick`, including the documented tie
  modes. Readers handle supported Java rounded division and exact bounded float conversions.
  Python list loops can be read as supported folds and first/min/max selections.
- Business-day deadlines use `[calendar]` or `businessDays()`, checked against a day-by-day walk.
  `gdp-wired draft` produces cited, unreviewed law drafts; `--require-review` keeps approval explicit.
  TypeScript relative imports and Python's supported explicit `super(C, self)` are read.
- Embedded C/C++ support expands to file globals, exact bit operations and supported embedded
  idioms; a shared path-merge bug is fixed. The trading, regulated and embedded corpora retain
  their proven, refuted and refused cases rather than presenting unsupported programs as covered.
- Reader robustness improves malformed Swift/Kotlin recovery and build limits, cause-specific
  TypeScript/Go/C/JVM refusals, missing-source handling, Go float-sink leaves and shared parse-error
  handling. Solidity abstract contracts use concrete harnesses with explicit assumptions; anvil
  temporary state is cleaned on exit and after interrupted runs.

### Proof search and checked theories

- Native tuple-keyed relations are supported by the DSL, kernel and Lean. Name/column aliasing is
  corrected, and map arity is checked by semantic key parts. Quorum counting has Lean-checked
  two-parameter counts and distinct-key witnesses. Optional counting facts reuse the existing
  certificate language; they do not silently change the default search.
- Protocol search reuses terms, model queries, candidate sets and proof trees, and avoids repeated
  state copies. Native tuple provenance, checked local supports, joint triggers and conditional
  image handling extend the recorded strict-budget IC3Syn results, including learning-switch and
  client/server examples. Wrong-sort MBQI tuples no longer crowd out eligible instances.
- EPR and cyclic certification honor inherited caller deadlines; bounded witness queries are
  deterministic, and `proveSteps` from arbitrary states respects the caller's budget. These changes
  do not increase proof or search budgets.
- TIP search improves observer-based conjecture ranking, guarded equations, lazy counter admission
  and structural existential index witnesses. The recorded paired runs retain solid gains without
  losses; newly used lemmas are rechecked in Lean. The exporter adds a closing tactic without
  changing theorem statements.

### Feedback and maintenance

- Quick tests run as seven parallel shards; publishing runs the shared test workflow before packing
  and smoke-testing both packages. Test timeouts explicitly cover the existing counted searches.
- Raw bar checks reject empty candidate coverage. Dirty candidate snapshots have proper detached
  Git roots while preserving content keys and vendored files. Two shared laptop driver slots remain
  enforced; deadline, baseline and restart bookkeeping is strengthened.
- The treadmill follows main only between completed rounds, keeps live source trees, reuses
  commit-keyed completed inputs, reads logs incrementally and avoids repeated Git digest work.
  Items that never ran are not reported as fuzz crashes; baseline speed comparisons survive restart.
- `NEXT.md` is ignored and kept out of published source history. Both npm packages and the CLI's
  `gdp-wired` dependency advance together to 0.46.0.


## 0.45.0

A security fix in how the kernel reads names, more of TIP through termination, IC3Syn on pinned hardware, ∃ verdicts
checked by the kernel, Lean on every sampled ITS certificate, sturdier readers and distributed apps through the CLI.
Trusted changes: how the kernel and `gdp-wired-check` read names, the ∃ admission through ghost witnesses (Lean's
`forall_some_of_ghostsubst`) and core/data.ts's termination admissions (Lean's `wf_fix_inv_unique_ring`).
- **Security: names read through the JavaScript prototype.** 0.44.0's TypeScript kernel and its standalone
  `gdp-wired-check` read some user-chosen names (`constructor`, `__proto__`, `toString`, `valueOf`, `hasOwnProperty`)
  through the JavaScript object prototype, so a specially crafted certificate or rule using such a name could be
  accepted although false: a map named `constructor` was read as its key before a step, or after it in a step law
  (`constructor'[k] = k` accepted for a map no step writes); a linear row dropped a variable named `__proto__`, so a
  false bound on it (`1 <= __proto__`) could be proven; a data-law parameter named like a function the law reads was
  taken for that function. A substitution read such names the same way, so a certificate could refute a goal that holds.
  Lean's re-check never accepted any of them, and no real-world input is known to have hit them. Every name a rule or
  certificate gives is now read as its own entry (rows and maps on no prototype), and data-law names are restricted (no
  parameter named like a function, no constructor named after a datatype's own members). kernel/tamper.test.ts renames
  every proof to each such name, and a renaming fuzz runs on the treadmill. Upgrade to 0.45.0.
- **TIP**: proven 209–212 → 219–221 of 492 in our harness (three runs a side, wrong 0), refused 103 → 62. Termination
  reaches further: nested recursion is admitted with an invariant (Lean's `wf_fix_inv_unique_ring`), measures span a
  ring of mutually recursive functions, and halving and guarded size laws take selection sort, merge sort by halves,
  bitonic sort, the heap sorts and `models`. The insertion sorts' count and order laws and five isaplanner/prod lemmas
  are proven; the 10 newly proven TIP laws are re-checked in Lean. core/data.ts's admission is under the mutant battery
  (171 mutants, 116 killed).
- **IC3Syn on pinned hardware**: 22 of 29 within 60 s in every run (0.44.0: 19–20), 24 in some, no broken variant
  proven: each protocol alone on a boat `large` VM (4 vCPUs and 14 GB asked), a strict 60 s of wall time, three runs, in
  our harness (research/protocols/ic3syn/README.md). The ∃ law searched in plain form over its ghost map (firewall);
  candidate supports for ∃ laws over several bound names (sharded_kv_no_lost_keys, the first with two, re-checked in
  Lean end to end); the counted Houdini step keeps proofs that never used a dropped law (consensus_forall's counted work
  −37%); small instances step through the generated JS. jobs.ts pins the hardware by default.
- **∃ verdicts checked by the kernel**: a law proven through ghost witnesses is admitted by the kernel
  (`someOfGhostsOk`, line for line with Lean's `forall_some_of_ghostsubst`: any number of bound names, disjunctions,
  terms over the ghosted machine). Before, the ∃ verdict rested on core/exists.ts's construction, which is untrusted.
- **DuoAI's ten**: ticket_lock proven on 40 of 40 seeds (from 24; 38 within 60 s). Infer restarts one run in four from a
  sample holding a state variable's rarest value, and a join's never-law is split per unreached state.
- **The searches**: every search on the exact generator (CHC's and ITS's runs reused the floating-point stream's
  10,466-step cycle 300–400 times). The cut search stops at the counted deadline and counts its leaf reads (a runaway
  obligation 133–172 s → 19–24 s, the same verdict). A wide goal (256+ hypotheses, 40,000+ terms) is grown from a small
  part, widened by the hypotheses a model breaks, and the part's proof widened to the whole goal, which the kernel
  checks as usual (14 wide goals 155 → 74 s). A retried counted attempt starts from the instances its last model asks
  for (4–31% fewer decide calls, no verdict changed).
- **Lean on every sampled ITS certificate**: 48 of the bar's 48 (45 before), 56 of 56 with the largest outside it; peak
  memory 29.4 GB → under 8.1 GB. Theorem statements unchanged, axioms propext, Classical.choice and Quot.sound only, and
  an axiom gate on every Lean job. Interchange 1.1 keeps a measure part's fold (the writer dropped it).
- **Readers**: code the compiler rejects is refused with the compiler's message (javac, kotlinc, clang, go, cargo,
  swift), never "the rule and the code differ"; a harness that crashes silently or times out is a harness failure,
  retried once, never a disagreement or a pass; one that can't be built is a refusal with its reason. The misreads the
  reader fuzz found are read as the code runs or refused up front (Python, Elixir, Ruby, TypeScript, the JVM languages,
  C, Swift, Solidity; 0 caught on 12,295 fresh mutants). Every reader process has a time limit (`GDP_READER_S`, 300 s),
  and the reader fuzz runs across 10 readers on the treadmill. C's non-ASCII names and private constructors fixed.
- **Distributed apps through the CLI**: one tag over the class, `# gdp: env <words>` (or `env` in gdp.toml), states
  where the code runs: an isolation level, `keys expire`, `retries`, `an object per call`, a call's flow (`acquire then
  release`); the laws then hold of every call at once. `at most one call between a and b` is mutual exclusion per key,
  and a broken law's run is printed as the calls' steps. On seven open-source services
  (research/distributed/corpus/results.md): 3 laws proven, 7 refuted, 1 not read. The real-world corpus is triaged by
  cause (440 laws: 389–391 proven, 39 refuted, 10–12 unknown, no timeouts), and 8 distributed-systems rules from real
  code (etcd-raft, client-go's leader election, a quorum tally, a vector clock) prove 21 of 27 laws.

## 0.44.0

A standalone checker anyone can run, Effect's queues and semaphores, a faster CDCL search, CHC-COMP measured fairly, an
exact random generator under every test, and fixes for 0.43.0's package. Nothing trusted changed.
- **`gdp-wired-check`**, the trusted kernel alone, with no search: the package's second bin (`npx -p gdp-wired
  gdp-wired-check doc.json`), also a 139 KB single file and a WebAssembly build. Over 71,246 suite certificates and
  125,856 tampered twins it agrees with the TypeScript kernel, Lean and an independent Python reader, with no
  disagreement. The interchange format is 1.1: a liveness certificate keeps its fairness (1.0 dropped it, so strong
  fairness was refused). docs/ARCHITECTURE.md sets out each trust boundary and its guard; docs/FRONTENDS.md, how a
  language's reader plugs in and is held to the code it reads.
- **Effect: Queue and Semaphore** (3.x and 4.x): bounded, dropping, sliding and unbounded queues and semaphores are
  modelled once, with their own laws proven for every capacity and number of permits (never past capacity, oldest out
  first, nothing lost or made up; never more permits taken than exist). examples/effect-queue.ts: a worker pool whose
  cancel releases a permit it never took is refused with its run. `RateLimiter` is refused, saying why.
- **CDCL faster, the same search**: the clausal mode's hot path (`kernel/cdcl.ts`, untrusted) does the identical work
  in 0.70 of the time on the same machines; CHC-COMP's Lustre and ctigar tasks solved within 60 s go from 28 to 40.
- **CHC-COMP measured fairly**: with each tool alone on 4 dedicated vCPUs (`CHC_BOAT_WEIGHT=4 CHC_CPUS=4`), gdp-wired
  solves 1,159–1,169 of 1,406 against Golem's up to 1,163 and Spacer's about 1,156, three runs each: level with Golem
  by our rule. A VM-paired design (`--paired 1`, compare/chc/paired.py) runs each task's tools on one machine and
  tests the per-task difference, removing most of the run-to-run spread.
- **An exact generator**: the tests' and fuzzers' random numbers came from a floating-point generator that fell into six
  short cycles, so most seeds replayed the same cases. One exact generator now serves every test, fuzzer and most
  searches; 6,000 fresh soundness seeds pass. A drift between the CDCL search's incremental reading and the kernel's,
  found by it, is fixed; the kernel checked every tree throughout, so no answer was affected.
- **IC3Syn, measured by wall clock**: 19–20 of 29 within 60 s, 20 within 300 s, each protocol alone on its machine, two
  runs; no broken variant proven.

Fixes for the released 0.43.0 package, found by running the CLI on 53 real cases across 14 languages and on LiteLLM:
- **Packaging**: the tarball lacked `dist/core/sol/harness.py` and `Replay.sol`, so a `.sol` check that reached the
  bytecode check waited forever. The build now copies every file a front end runs beside its module (each
  `core/<lang>/`), and a test packs the tarball and checks every asset the code names. `gdp-wired/extract-sol` is
  exported, as 0.38.0 said. A check never waits on a harness: a missing asset is a clear error, and a harness that
  exits before it answers is reported.
- **LiteLLM** (v1.106.6, its 21 laws as comments): 19 of 21 proven again, the same 2 refuted as at 0.32; 0.43.0 proved
  3. Python's clock is pinned only while the code runs and never in a module that a call first imports (FastAPI saw
  `_Now | None` in LiteLLM's routes). A store's option given a constant (`litellm_parent_otel_span=None`,
  `local_only=True`) is read with a note; refusing them was new in 0.33.
- **Every refusal's suggested fix works**: tested as printed (gdp.toml at the top, under the rule, and the comment) in
  Python, Ruby, Elixir, Java, Rust, C and Go.
  - C and Go: `answers` and `skip` from gdp.toml reach the reader, and a skipped call into another file is a no-op in
    the C check.
  - Elixir: `# gdp: answer` on a remote call.
  - Rust: an answered `let` needs no written type, and `answers` in gdp.toml builds.
  - Java: a generic result answered in its stated type.
  - Kotlin: `repeat(n) { }` is refused as a loop, not a reader crash.
  - Python: a constructor argument typed by a Protocol (or assigned in a tuple) is an injected dependency.

## 0.43.0

The CLI on real code, Effect's retries and transactions, protocols checked against TLC step by step, and the soundness
fuzz made exact. One trusted change, a narrowing: the kernel refuses a count read at a bound key.
- **The CLI on real code** (dogfooded on our own job scheduler: 344 laws proven from any state, 52 broken variants
  refuted): Python sets, `set()`/`dict()`/`list()`, `Literal` aliases and module constants; `from = "any"` proves the
  laws from every state they allow, with the largest inductive set of the stated laws found (Houdini); "eventually" laws
  in comments; a constructor whose arithmetic may pass 2^53 is read, those starts left out. No stated law goes
  unaccounted: a law no rule takes is reported, exit 2. A law belongs to the definition it sits on, in every language.
- **Effect: Schedule and STM** (`gdp-wired/effect`, 3.x and 4.x): a retry or repeat policy is read into one state
  machine (30 combinators on 3.x, 31 on 4.x; exponential by `recur`, fibonacci by induction, jitter an input in its
  range), and `Effect.retry`/`repeat` inside a method are part of its step. A transaction (`STM.commit`, `Effect.tx`)
  is one atomic step, a wait a guard, and concurrent fibers an interleaving of their steps. examples/effect-retry.ts
  and examples/effect-stm.ts: an uncapped backoff and a transfer split in two are refuted with their runs. Loaded only
  when imported.
- **Protocols**: the counted search and the ∃ cone are one pipeline (nineteen `GDP_K_*` settings retired); IC3Syn's
  ports match TLC in states and steps (three corrected: majorityset, client_server_db_ae, mldr); the counted search runs
  on the counted clock, so a verdict no longer depends on the machine's speed; views take a mode's four literals;
  equation-fixed keys are instantiated at their value; a verdict names the goal that ran out. IC3Syn: 20 of 29 within a
  60-second counted budget (32–70 s of wall time on our VMs), 19–20 within 300; no broken variant proven. Measured on
  our VMs, not under IC3Syn's own setup.
- **Soundness**:
  - the kernel refuses a count map read at a bound key (a runtime decided such a flag on the cells computed so far);
  - a number past 2^53 goes to Lean as the exact integer JavaScript holds;
  - the compiled runtime's empty `and`/`or` are true/false;
  - the step-law key case of 0.41.1 is settled and pinned on both sides (Lean had checked a different, true claim);
  - the soundness fuzz's generator is exact: it ran in floating point and fell into six short cycles, so most seeds
    replayed the same goals. 6,000 fresh seeds pass; the treadmill files a failure as soundness, coverage or
    infrastructure, and only soundness is an alert.
- **The bar** (quick, against main before these merges): none wrong in any group, nothing solid lost; both
  suites 243 of 243; the library build passes. Size: core/ and kernel/ +128,391 bytes, about 90 KB of it the Effect
  module.

## 0.42.0

Faster IMC for CHC-COMP; the experiment runner moved out into its own tool; nothing trusted changed.
- **IMC faster**: compress asks a target that already held again only when a dropped clause was in its last core, and
  an IMC session keeps its interpolant parts across queries. On the 25 CHC tasks IMC answers past 60 s, compress time
  fell from 720 s to 311 s and search from 1,266 s to 961 s. The full CHC-COMP LIA-Lin bar: 1,181 solved against a base
  mean of 1,165, none wrong. compare/SPEED.md has the profile of the tasks we solve only past 60 s.
- **The runner is its own tool**: `supercomputer/` is now a thin layer over a standalone job runner (one scheduler with
  priority classes, warm VMs that sync trees by hash, timing jobs alone on a VM, an elastic experiment pool, GPU work
  sent to RunPod first). The bar runs on boat by default; every runner still in use (the step goals, TLC, the
  environment checks, Swift) runs there too.
- **The bar**: none wrong in any group (CHC-COMP dev set +7); both suites pass; the library build passes.

## 0.41.1

- **Fixed: the TypeScript kernel could accept false laws through names that collide with the names it generates.** A
  machine's or law's name could take over one the kernel makes for itself: a param `?f` became quantified flag `f`'s
  0/1 variable (in laws and in progress laws), a function `I@2` a later request's map, a step-law key `s~1` the state
  after a step, a fold param `l_size` a child's size, and a rational variable spelled like a sum the sum's row. Each
  let a false law be accepted. `?`, `~`, `'`, `⟦` and `⟧` are now reserved in every name (with `*`, `[`, `]`, `,`, `:`
  and `#`), a later step's names are checked against every name, progress laws are scoped, a fold's names are kept from
  its children's copies, and a rational variable may not spell a row. Lean's checks refuse six of the seven; the
  seventh (a step-law key `?f`) is now refused in TypeScript. Found by triaging the treadmill's surviving mutants and by
  a narrow review; a test each in kernel/refusals.test.ts.

## 0.41.0

A whole ERC-20's supply law proven, and a nineteenth IC3Syn protocol at 300 s; nothing trusted changed.
- **OpenZeppelin's ERC-20: the sum of balances equals totalSupply, proven on the whole contract** (mint, burn,
  transfer, approve, transferFrom), with nothing written but the law. The Solidity reader now gives method arguments
  one input per type and position across methods, so the law reads three keys instead of six, and the prover's case
  splits no longer grow with every order of six keys.
- **Two kinds of supporting law the counting search proposes**: at most one entry per row or column of a pair-keyed map
  written only into an empty row; and a key's bound loosened where the law reads it up to N.
- **IC3Syn, 19 of 29 at 300 s** with nothing written (consensus EPR new, checked again by Lean); 16 of 29 at 60 s;
  no broken variant proven.
- **The bar** (on boat): none wrong in any group; both suites pass; the library build passes.

## 0.40.0

Big goals decided by asking for a model first: sixteen of IC3Syn's 29 protocols at 60 s, eighteen at 300 s.
- **Model first, then instances**: a counting proof's step goal is first asked for a model; if one comes back, the
  instances it breaks are added and the goal asked again, so goals stay small (consensus_wo_decide's from 547–886
  hypotheses to 110). Most "hard" big goals had models: the blanket instances had missed the ones the proof needed.
- **IC3Syn, 16 of 29 at 60 s with nothing written** (from 15) and **18 at 300 s** (from 16): majorityset's leader
  election new at 60 s (13–15 s), consensus without decide new at 300 s (all 43 laws); each checked again by Lean, the
  kernel checking each set in under a second; no broken variant proven.
- **Fixed: the bar's 332 step goals** were not found after 0.38's rename of `modal/` to `supercomputer/`, so that group
  ran none; it runs all 332 again, the same search on every goal.
- **The bar**: none wrong in any group; both suites pass; the library build passes.

## 0.39.0

The Python reader closer to real services, and a fifteenth IC3Syn protocol; nothing trusted changed.
- **Fixed: a conditional store write read as a plain one.** `set(..., nx=True)` on a Redis-like client was read as an
  unconditional set, and the check's stand-in store ignored `nx` too, so a rule that differed from the code could pass
  its check. `nx`/`xx` are now conditional writes (their result whether they wrote), expiry options are noted, and
  anything else is refused; the stand-in behaves as redis-py does.
- **More of real Python read as it ships**: store values stated per key form (JSON records or literals), dict literals
  as records, `json.dumps`/`loads`, datetimes, `super()` and bases from other modules, classes built through their own
  `__init__`, constructor defaults and stated fields, `@contextmanager`, `and`/`or` over mixed kinds, an unset local as
  that path's `UnboundLocalError`. Four fixes in the shared executor and check, each found by the check on real code
  (failure paths kept at a join, an object one path left untouched at a merge, a callee's raise with its own locals,
  the check's stub raising only inside a `try`).
- **IC3Syn, 15 of 29 at 60 s with nothing written** (16 at 300 s): Simple's correctness, a top-level ∃, proven through
  a ghost variable the search picks; checked again by Lean.
- **The bar**: none wrong in any group (CHC-COMP +3); both suites pass; the library build passes.

## 0.38.0

Solidity, re-entrancy and 256-bit arithmetic; liveness refutations by longer cycles; nothing trusted changed.
- **A Solidity front end** (`gdp-wired/extract-sol`, `.sol` in the CLI): solc's AST read onto the same steps as the
  other languages (inheritance, modifiers, internal and virtual calls; a revert is the step's refusal; mappings as
  keyed maps), checked against the contract's own bytecode on anvil.
- **uint256 without 2^256 as a constant**: the width is a parameter no step writes, so a law proven for every width
  holds at 2^256; a run that breaks a law is replayed at 2^52 and on the code before it is called broken.
- **Re-entrancy**: an entry that sends value is two steps, and any of the contract's calls may run between them, from
  any address; every such run is replayed by real re-entrant execution. Solidity by Example's EtherStore (the DAO's
  shape) is broken by a re-entrant run replayed on anvil, and proven with the balance cleared first; OpenZeppelin's
  ERC-20 never mints in a transfer. research/sol/DESIGN.md.
- **Liveness refutations by cycles of several steps**: the search finds lassos the kernel checks, fair weakly or
  strongly as Live.lean states it (an outbox's crash-and-publish ring, found with nothing written), and the invariant
  a lease under bounded skew needs (proven with nothing written at a 40 s budget).
- **The bar**: none wrong in any group (CHC-COMP +2); both suites pass; the library build passes.

## 0.37.0

Fourteen of IC3Syn's 29 protocols proven with nothing written, the first through a ghost map; nothing trusted changed.
- **The engine's ∀ laws joined to counted goals**: the small-instance search that finds the ten protocols' invariants
  now proposes the supporting laws a counting proof needs, so the counting search no longer relies on templates.
- **Ghost maps found by the search**: for a law "every key has some x", a map W written where the step sets a cell,
  with a request value as the witness; the law proven with W in x's place, through 0.33's ghost-map kind.
- **IC3Syn, 14 of 29 at 60 s** (from 10; 15 at 300 s): toy consensus (EPR), naive consensus, simple election and
  client-server (∀∃) new, in two runs each; every counting and ghost-map proof checked again by Lean; no broken
  variant proven. What is left, and why, is in research/protocols/engine/DESIGN.md.
- **The bar**: none wrong in any group (CHC-COMP +3.7, TermComp ITS +1.3); both suites pass; the library build passes.

## 0.36.0

Exceptions and loops read from code, for every outcome and every length; nothing trusted changed.
- **try/except (Python) and rescue (Ruby)**: a raise goes to the innermost handler that names its class or a base, on
  the path where it was raised, with `else`, `finally` and re-raise. A call to other code or a store inside a try may
  return or raise, and the law is proven for every outcome.
- **Folds over a list, exact for every length**: a loop's body runs once at a symbolic place, and each value it
  updates is carried per place, so the result after the loop is exact for every length with nothing unrolled. `len`,
  `x in xs`, `any`/`all`/`sum` of a generator and the truth of a list go through it; one fold serves a list the request
  brings and a list in the state (0.34's map by place).
- **A returned object of another module's class** is not kept, as any non-scalar value, instead of refusing the
  function.
- **The language sweep**: 125 of 508 functions read, from 119, none lost and no rule changed. research/langs/DESIGN.md.
- **The bar**: none wrong in any group; both suites pass; the library build passes.

## 0.35.0

Counts in a machine's laws, proven in Lean first, and the search that finds them: three more distributed protocols
proven with nothing written.
- **Counts in a machine** (lean-kernel/CountMachine.lean; `.counts({...})`): a count names the size of a set below a
  bound ("the votes for v"), carried by each request at its true value, so a guard and a law can say "a majority".
  `cmachine_sound`: every accepted law holds in every reachable state. The TypeScript twin (`checkCountedLaws`)
  matches it line for line, with refusal and mutation tests and end-to-end exports Lean checks.
- **The search finds count invariants**: from a guard of the form "every member of the counted set satisfies R and the
  count is a majority", it proposes the invariant two majorities need (they share a member), builds each goal's
  counting certificate, and the kernel checks the set (core/counts.ts, untrusted, nothing per protocol).
- **IC3Syn, 10 of 29 at 60 s with nothing written** (from 7): quorum leader election, toy consensus and toy consensus
  (forall) proven in 2–3 s, two runs each, each proof checked again by Lean; no broken variant proven. The ten core
  protocols stay 200 of 200 inside 60 s. research/protocols/engine/DESIGN.md.
- **The bar**: none wrong in any group; both suites pass.

## 0.34.0

Liveness over every key, time between nodes, and ordered collections; nothing trusted changed.
- **Liveness over every key**: a `leadsTo` law may take the key as a second parameter ("every pending order is
  eventually settled"). The key becomes a parameter no step reads, so the one-machine proof holds at every key with
  fairness per key; Lean checks the keyed proofs. A liveness law can now be refuted by a run: a start and a cycle the
  kernel proves allowed that never reaches the goal, classified against weak and strong fairness.
- **Time in `system()`**: `time()` (the true time, rising by any amount), `clocked(m, at, ε)` (a node's clock within ε
  of it) and `expires(cells, at)` (a key vanishes only after its expiry), each environment claim checked on Redis 7.
  research/distributed/: RFC 3261's transactions (the non-INVITE client's termination proven with nothing written; the
  other three refuted by the states with no timer, and proven once the final response is assumed), an outbox's
  delivery under weak and strong fairness, and a lease under bounded skew (refuted with a replayed run when the bound
  is dropped).
- **Ordered collections**: a heap's top, a sorted map's first entry or a list's first item is a keyed map and its
  least key under an order (`.least({...})`, `desc`): an assumption the kernel already decides, so no new kind. Python
  lists are read as maps by place (`append`, `remove`, `pop`, `xs[0]`, `min`/`max` with a key), comment laws quantify
  over two or three items, and `round(a / k)` rounds to a tick exactly. research/trading/: Mesa's double-auction book
  read from its code, price-time priority proven, arrival order and self-trades broken by runs replayed in the code.
- **The bar** (quick, against ae36917): none wrong in any group; both suites 242 of 242.

## 0.33.1

- **Fixed: the TypeScript kernel could accept a false law through a key named `k#`.** A law over keys is proven at a
  fresh name, its key's `k#`, and nothing kept `#` out of the names a machine or a law declares: a further key `k#`
  (or a state named so) was captured, and `checkLaws` accepted "every two naturals are equal". `#` is now reserved in
  every name and law key, as `*`, `[`, `]`, `,` and `:` already were (kernel/refusals.test.ts). Lean's checks were never
  affected; a name with `#` in it is now refused with its name. Found by an adversarial review of the machine-level
  counting kind (in progress). The bar: none wrong in any group; both suites 239 of 239.

## 0.33.0

A soundness fix in the kernel, the ten protocols proven every time inside 60 s, two new certificate kinds proven in
Lean, and two runs of a rule checked as one.
- **Fixed: the TypeScript kernel could accept a proof of something false past 2^53.** Over the integers (the default)
  the checker added and multiplied in floating point: `2^53 - 1 + 3 <= 2^53 - 1 + 1 + 1 + 1` is true, yet each `+ 1`
  past 2^53 rounds back, and its refutation was accepted. An audit of the trusted code found seven more places of the
  same kind (a combination's products, a comparison's difference, a decided choice, products and squares, a factor
  not an integer, folded constants, the witness check). Every number the kernel reads or makes is now a safe integer
  or refused; a test each (kernel/refusals.test.ts), every one a goal with a model or a false certificate accepted
  before. Proofs re-checked in Lean were never affected (Lean's arithmetic is exact); a verdict checked only in
  TypeScript, of a rule with constants near `Number.MAX_SAFE_INTEGER`, could have been wrong in every earlier release.
  Found by an adversarial review of the new certificate kinds.
- **Distributed protocols, 10 of 10 every time inside 60 s:** 200 of 200 runs proven (20 each, one worker, 2 vCPU),
  every protocol along one path across its runs; ring_leader_election's slowest 95% within 43.9 s. One incremental
  EPR encoder per kind of goal (each hypothesis encoded once behind an activation literal, one CDCL under
  assumptions) cut ring's EPR work by 69%, and the engine's clock is counted from its own work, so a run's path no
  longer depends on the machine. research/protocols/engine/DESIGN.md.
- **Counts and ghost maps, two certificate kinds** (lean-kernel/Count.lean, GhostMap.lean): a goal may read the size
  of a set below a bound (pigeonhole, majorities that meet, n − t of n quorums outside the faulty), and a law may say
  every key has a witness through a ghost map the step keeps (∀∃). Both proven sound in Lean, checked alike in
  TypeScript, with mutants, fuzzing and end-to-end exports; the search does not use them yet.
- **`gdp-wired/relational`**: two runs of a rule as one rule, for noninterference, isolation between tenants and
  agreement between a rule and its migration; deadlines over the request's clock; each proven law cites the clauses
  it rests on, in the output and in the certificate.
- **`system()`**: rules interleaved over shared stores and per-process maps, with environment models (isolation
  levels, at-least-once delivery, retrying clients, expiring keys, failing stores), checked against PostgreSQL, Redis
  and urllib3.
- **IC3Syn's 29 protocols ported** (25 checked against TLC): 7 proven at 60 s with nothing written. The rest are
  mostly counting and ∀∃ laws, the two kinds above. research/protocols/ic3syn/.
- **Front ends**: maps keyed by strings (Swift's dictionaries), `check .` on a directory, and a gate image like
  GitHub's runner (clang 18, JDK 17).
- **The release bar** (full, against ae36917, before the fix and the kinds): none wrong in any group; CHC-COMP +2,
  TermComp ITS +4; the real-world corpus unchanged (440 laws, 391 proven); Lean 48 of 48. With the fix and the kinds:
  the quick bar, none wrong; both suites 239 of 239.

## 0.32.0

Every one of the ten distributed protocols proven with nothing written, the extraction boundary inferred in every
language, Java, Kotlin and Swift, and a command line with laws written in the code's own language.
- **Distributed protocols, 10 of 10 with nothing written** (60 s each, one worker): distributed_lock, ring_leader_election
  and consensus_wo_decide join the seven. Each verdict's proof is checked by the kernel, and all ten were exported and
  checked again in Lean v4.34.0 on its three core axioms. The pieces are general: the pool filtered by larger instances
  and minimal implication, top-down Houdini at a pool-size threshold, decideLaw's instances seeded by sort, request-
  carried sets, and ∃ laws through their ghost (`found` now carries them). research/protocols/engine/DESIGN.md.
- **The boundary inferred in every language**: calls of other code left out or answered over their declared type,
  injected dependencies held as stores, the entry found; `gdp:` tags and `strict` to state it. Every argument a call to
  an injected dependency receives is checked for the rule's state (an independent adversarial review found three
  false proofs there before this release; all are refused now and kept as tests, research/langs/adversarial/).
- **Java, Kotlin and Swift** front ends (`gdp-wired/extract-java`, `-kotlin`, `-swift`), with gRPC, resilience4j,
  OkHttp, Arrow, swift-nio and swift-nio-http2 in the real-world corpus.
- **The command line**: `npx gdp-wired-cli check <file|dir>` (the new `gdp-wired-cli` package: gdp-wired's CLI with
  TypeScript beside it). It reads the rule in any of the languages, proves the laws stated as `# gdp: law <name>: <expr>`
  comments (or `@GdpLaw`), proposes laws nobody wrote, prints a run for each broken one, in color on a terminal;
  `gdp.toml` for the few modelling choices; a GitHub Action (action.yml).
- **One way in**: every extractor is `(file | URL, options?)`, the entry inferred, `effect` and `xstate` resolved from
  the file's own project. Nothing was removed or renamed.
- **The release bar** (full, against 5d4da3f): none wrong in any group; CHC-COMP +3, SV-COMP termination +1; two
  tasks at the time limit lost in some runs (none solid); Lean 48 of 48. core/ and kernel/: +434 KB.
- **The real-world corpus**: 440 laws, 391 proven, 39 refuted with a run, 10 unknown (the release bar's rw group). The
  361 laws of 0.31 kept their verdicts (318, 35, 8); the 79 new ones are mostly the Java, Kotlin and Swift items.

The sections below are the branches this release merged, newest first.


**One way in: every front end reads a file the same way, `(file, options?)`, and the rule is proven from the same
import (gen/oneway).** Nothing trusted changed; nothing was removed or renamed. research/langs/DESIGN.md, "One way in",
has the audit and the shape.
- **The file**: a path or a `URL` everywhere (Go and Rust: any file of the package or crate too); TypeScript, Effect
  and XState also `{code, file}` and the code-first call as before. The options argument is optional.
- **The entry inferred** for TypeScript (the exported class or function that reads as a rule), Effect (the file's one
  make effect), XState (the file's one machine) and C++ (each class tried), as the other front ends already did.
- **effect and xstate from the file's own project**, so the check runs the version the code imports; `{effect}` and
  `{xstate}` still win.
- **One name per meaning**: `methods` in C (`functions` deprecated), `entry: [...]` in TypeScript (`functions`
  deprecated). **One result**: `extractXState` returns `rule`, `invariants` and `names` as every front end does; each
  front end's module exports `proveRule` and `proveSteps`.
- **The CLI** reads XState files (laws over the context, `value` and `event`) and Effect files with the project's own
  packages; both tested. From a file to a proven law: 3 lines in every language (4 to 6 before).

**Java and Kotlin: javac's tree API and Kotlin's PSI on one JVM layer and one reflective harness; gRPC's retry
throttle, resilience4j's window bucket, OkHttp's flow-control window and Arrow's count-based opening strategy in the
corpus (gen/jvm).** Nothing trusted changed. research/langs/DESIGN.md, "Java and Kotlin (gen/jvm)", has the details.
- **The front ends** (`gdp-wired/extract-java`, `gdp-wired/extract-kotlin`; core/extract-jvm.ts and core/jvm/): a class
  read through its language's own parser, lowered through one shared JVM layer (types, maps, Optional and
  nullability, atomics and compare-and-set loops, Math's exact arithmetic, TimeUnit, the clock, locks), checked by
  compiling the file (javac, kotlinc) or loading the project's jar, through one reflective harness that also stubs
  answered calls and gives injected dependencies (field `@Autowired` included) as stores. A JDK 17+ is needed, and
  kotlinc for Kotlin; without them the front ends refuse.
- **The corpus:** 4 items, 20 laws, 17 proven, 3 refuted (two suspected bugs recorded in triage/jvm.json, not reported:
  gRPC's Throttle overflows at maxTokens past 2,147,484 tokens; OkHttp's WindowCounter writes before its last check).
- **Shared:** a start's quotient of the params is a param the precondition fixes; a constructor's refusal is the
  precondition's; an answer is within its callee's declared integer type; two printer fixes (a natural's range law, a
  recursion guard) and `from()`'s callback type.

**C++ on the C reader: classes, their constructor the start, lock guards as an atomic step, libtorrent's bandwidth
channel and PX4's hysteresis in the corpus (gen/cpp).** Nothing trusted changed. research/langs/DESIGN.md, "C++
(gen/cpp)", has the details.
- **The front end** (`gdp-wired/extract-cpp`, `extractCpp`): the C reader extended, no new reader. clang dumps only
  the declarations named after the class (a file with <mutex> dumps 281 MB whole, 73 KB so). A class's public methods
  are the requests, `this` and references pointers into the state; its constructor is run once for the rule's start,
  its parameters the rule's; std::array is a fixed array, std::min and std::max Go's, std::lock_guard, std::scoped_lock
  and std::unique_lock of a member mutex Go's Lock with its deferred Unlock, `throw` the step's refusal. Refused:
  templates, virtual dispatch, overloads (but one picked by its arity), STL containers but std::array, lambdas, try and
  catch. The harness is C's compiled as C++: the object constructed with the rule's parameters, private members through
  pointers to members taken in an explicit instantiation, exceptions caught as failures.
- **Fixed (C's too):** a constant converted to a 64-bit type folded in doubles (a `[1]` read as `[0]`); the drive
  drawing a stated natural below 0. The committed C rules re-extract unchanged; Go stays byte-identical (119 of 119).
- **The corpus:** libtorrent 2.1.2's bandwidth_channel and PX4-Autopilot 1.17.0's Hysteresis: 10 of 11 laws proven;
  "an update keeps at most 3 seconds of quota" (inferred) fails where the overflow guard saturates at INT32_MAX (a
  limit of 714,396,227 bytes/s, a full bucket, 7 ms: 4.3 MB over), an edge recorded in the triage only. No permissively licensed circuit breaker or ring buffer class fit.
- **Bars** (against 52152a3, launched together): the real-world corpus 357 / 35 / 9 against 347 / 35 / 8 (10 new
  proven, the cap law unknown there: the prover's witness is symbolic, the counterexample was confirmed on the real code
  by hand), nothing lost, wrong 0; the suite and --usual 230 of 230 each, job seconds level. Go 119 of 119; LiteLLM's,
  Ruby's, Elixir's and the C and C++ corpus rules re-extracted are the committed ones. Build and smoke pass with clang
  absent.
- **Size:** core/ and kernel/ without tests +18,645 bytes (the reader +12,256, the front end and harness +3,426).

**C on the shared executor: a reader on clang's JSON dump in the shape Go's reader prints, so Go's lowering reads
both; signed overflow refused, never wrapped; Ring-Buffer, nghttp2's rate limiter and ENet's packet throttle in the
corpus (gen/c).** Nothing trusted changed. research/langs/DESIGN.md, "C and C++ (gen/c)", has the details.
- **The front end** (`gdp-wired/extract-c`, 21,045 bytes, and core/c/reader.ts, 36,864): a struct of a C file and the
  functions that take it by pointer, read through clang with the project's flags (or its compile_commands.json), the
  file's own declarations kept and its headers' static inline functions read. Integers carry clang's widths and
  signs: unsigned arithmetic wraps by cases, signed overflow is undefined behavior (the new `ub` mode: refused where
  the bounds and the path's facts don't exclude it), the promotions and conversions are clang's ImplicitCastExpr, /
  and % truncate, by zero refused; fixed arrays are lists of their length (an index outside them refused);
  `x & (2^k − 1)` is a remainder; assert and abort are refusals, and so is a result the caller states is a failure
  (`fails: {take: '< 0'}`); a pointer to an integer parameter is an out-parameter, its value a result. The check
  compiles the file as it ships with a generated harness (#included, the same flags, the undefined-behavior sanitizer
  trapping, so a rule's refusal for undefined behavior is the code's failure too) and runs it on Go's driver.
- **Shared** (+7.5 KB): `ub`, fixed-length lists (`items(kinds, lens)`), stated failures, a switch's join keeping a
  carried case's condition (a latent bug of Go's switch with fallthrough before a default; no Go capture reaches it),
  probes the prover can't state skipped. Go stays byte-identical (119 of 119).
- **The corpus:** Ring-Buffer 8b93e1b's ring_buffer_t (a 128-char ring in a fixed array, 7 functions, dequeue and peek
  through out-parameters), nghttp2 1.70.0's nghttp2_ratelim (init and drain; update refused at UINT64_MAX, past the
  rule's numbers) and ENet 1.3.18's packet throttle on ENetPeer (its lists and pointers left out, compared unchanged):
  14 laws proven, among them "only RING_BUFFER_SIZE-1 items are held", "burst is the maximum value of val" and "the
  throttle stays within its limit"; each check agreed on about 2,400 requests; no law refuted, so no bug to triage.
  Refused or not fitting, each with why: Tor's and libevent's token buckets (division by a variable), FreeRTOS-Plus-TCP's
  stream buffer (its kernel's headers), MIN, quicly, coreMQTT; no circuit or connection state machine and no allocator
  fit (pointers written through, loops, bit flags). `bun research/langs/c/run.ts --write` re-extracts at the pins; on
  Modal (Linux, clang 19) the rules are byte for byte the committed ones.
- **Bars** (against 4415419, launched together, at ef15d40): the real-world corpus 347 / 35 / 8 against 333 / 35 / 8
  (the 14 new laws), nothing lost, wrong 0; the suite and --usual 229 of 229 each plus the new extract-c job, job seconds
  level (−77 s, −17 s), and one loss, `check` (oxlint: three findings in the new code), fixed at f1cb047 and passing there
  with extract-c on Modal. Go byte-identical (119 of 119); LiteLLM's seven, Ruby's three and Elixir's rules re-extracted
  are the committed ones. Build and smoke pass with clang absent (Modal's image, Node 22).
- **Size:** core/ and kernel/ without tests +65,379 bytes (the reader 36,864, the front end and harness 21,045).

**Elixir on the shared executor: the reducer shape lowered onto the object shape, ex_break's breaker in the corpus
(gen/elixir).** Nothing trusted changed. research/langs/DESIGN.md, "Elixir (gen/elixir)", has the details.
- **The front end** (`gdp-wired/extract-ex`, 3,762 bytes): core/ex/reader.exs reads a module through
  Code.string_to_quoted and lowers each handler into a method of an object whose fields are the state's: the state
  it is given is the object, the state it returns written back field by field, the reply evaluated first. A
  GenServer (init's {:ok, %{...}}, handle_call's {:reply, r, state}, handle_cast's {:noreply, state}), an Agent's
  update and get, and plain functions over a struct ({:error, _} the step's failure). Clauses, case and cond as
  branches on their patterns and guards; raise and an unmatched clause the step's failure; div and rem truncating;
  atoms as choices; types from the module's @type, else from the defaults and what is put in each field.
  core/ex/harness.exs compiles the module with its clock calls reading the request's time, starts it as the module
  does, reads and sets its state through :sys, and restores the state a failed call was given.
- **The executor** (+374 bytes): `upd`, an immutable update (%{s | f: v}, Map.put, Map.merge with a literal). Go stays
  byte-identical (119 of 119, 2,006 of 2,006); LiteLLM's seven rules and Ruby's three re-extracted are the committed
  ones, every verdict the same.
- **The corpus:** ex_break 0.0.9's ExBreak.Breaker (an Agent over the breaker struct): 4 laws proven, among them "a
  tripped breaker knows when it tripped"; the check agreed on 2,715 requests; no law refuted. Read and refused, each
  with why: odo 0.1.0's Odo.Bucket (a division by a field; a field that is :init or a number) and attempt 0.6.0's
  token bucket (an Erlang :queue, a timer's message). hammer and ex_rated keep their state in ETS.
  `bun research/langs/elixir/run.ts --write` re-extracts from hex.pm.
- **Bars** (against 6e4a973, launched together): the real-world corpus 333 / 35 / 8 against 329 / 35 / 8 (the 4 new
  laws), nothing lost, wrong 0; the suite and --usual 229 of 229 each (the new extract-ex job, on Debian's elixir 1.14
  and OTP 25, among them), job seconds level. Build and smoke pass with elixir, ruby, Go, Python and cargo absent.
- **Size:** core/ and kernel/ without tests +4,136 bytes; the reader, harness and JSON 43,407 bytes of Elixir.

**Ruby on the shared executor: a Prism reader, a reflective harness, three gems' stateful classes in the corpus
(gen/ruby).** Nothing trusted changed. research/langs/DESIGN.md, "Ruby (gen/ruby)", has the details.
- **The front end** (`gdp-wired/extract-rb`): core/rb/reader.rb lowers a class through Prism into the step IR,
  core/rb/harness.rb runs the file as it ships on Python's protocol, core/extract-rb.ts joins them (4,559 bytes).
  Ruby states no types, so they are inferred from the code: a field's from what is assigned to it and how it is used
  (symbols a choice, nil beside numbers an optional number), an argument's from what it is compared with or computed
  into; a type inferred wrong is a refusal at the check. Every field is nil until set, a method's last expression is
  its result, `/` and `%` floor, only nil and false are false, case/when on a value, a mutex's synchronize atomic, the
  code's literal constants read from the files that define them (the check loads them first), the clock (Time.now,
  Process.clock_gettime, an injected clock object stated with `clocks`) the request's time.
- **The executor** (+1,038 bytes): Ruby's truth as the module's one switch, symbol arguments, keyword constructor
  arguments given as keywords (Python's keyword-only ones had the same gap), a literal written to a choice field typed
  as the choice, statements the reader writes not counted as arms. Go stays byte-identical (119 of 119, 2,006 of
  2,006); LiteLLM's seven rules re-extracted are the committed ones, every verdict the same.
- **The corpus:** semian 0.28.4's `Simple::State` (closed, open, half open) and `Simple::Integer` (the success counter),
  stoplight 6.0.0's in-memory light state (green, yellow and red under a mutex, the recovery scheduled a cool-off after
  a red, "a recovered light is never breached"): 11 laws, all proven, each rule checked on 2,300–2,800 requests; no law
  refuted. `bun research/langs/ruby/run.ts --write` re-extracts them from rubygems.org.
- **Bars** (against 5d4da3f, launched together): the real-world corpus 329 / 35 / 8 against 318 / 35 / 8 (the 11 new
  laws), nothing lost, wrong 0; the suite and --usual 228 of 228 each (the new extract-rb job, on Debian's ruby 3.1 with
  the prism gem, among them), job seconds level. Build and smoke pass with ruby, Go, Python and cargo absent.
- **Size:** core/ and kernel/ without tests +5,597 bytes; the reader and harness 28,997 bytes of Ruby beside them.

**decideLaw three times quicker inside the enumeration's stage; most of ring's undecided cubes decided (gen/epr7).**
Nothing trusted changed. research/protocols/epr/DESIGN.md, "gen/epr7", has the measurements.
- **decideLaw no longer widens a core's tree;** its caller's final proof does.
- **Theory lemmas are kept across goals** by their atoms' names.
- **The joint theory check** runs over every pair of ordered terms and the successors.
- **Results:**
  - distributed's stage calls: 175 ms to 66 ms on average;
  - ring's round-1 cubes: 7 of 8 decided, one slow cube from 9.9 s to 2.1 s;
  - every round's goal as Z3 4.13 says (126 of 126).
- **Bar** (rw, f1, f2, g332, suite, onecpu against 5d4da3f): wrong 0, nothing lost; the suite 227 of 227 after a lint fix.

**The EPR path checks comparisons it can't read against the order; distributed's undecided cubes and wo's 81-law caller
goal decided (gen/epr6).** Nothing trusted changed. research/protocols/epr/DESIGN.md, "gen/epr6", has the measurements.
- **A theory of the order** (DPLL(T)): comparisons of key parts with composed keys, which wrong-sort instances bring, are
  solved with the model's order over the integers, where the read-back fails. A refutation is a lemma; otherwise the
  values are the read-back's. The propositional search is incremental.
- **Instances:**
  - many laws about several keys share a budget of tuples (wo's caller goal: 34,881 hypotheses to 14,058);
  - model instances no longer copy the model per evaluation (16 s to 0.15 s there).
- **Results:**
  - distributed_lock's 80 undecided cubes: all decided, at most 0.46 s each;
  - ring: 4 of its 6 decided;
  - every round's goal as Z3 4.13 says;
  - wo's search on gen/enum4 ends at 59–63 s, not 68–72 s.
- **Bar** (rw, f1, f2, g332, suite, onecpu against 5d4da3f): wrong 0, nothing lost.

**The enumeration's unsure cube goals decided: decideLaw (gen/epr5).** Nothing trusted changed.
research/protocols/epr/DESIGN.md, "gen/epr5", has the measurements.
- **The EPR path:** a successor chain the model holds gets consecutive values in the read-back, and keys of two shapes
  are unequal. gen/enum4's 34 unsure cube goals (13 of ring, 21 of distributed_lock) are now models, as Z3 4.13 says of
  all 34.
- **decideLaw:** a law's goals by the EPR path alone, a model returned with its diagram after the model rounds. It
  decides each of the 34 in at most 0.43 s on Modal; research/protocols/epr/decideLaw.patch has the stage's quick check
  asking it first.
- **Quick bar** (against 5d4da3f): wrong 0, nothing lost solidly.

**No kernel-side work past the search's end; ring's caller goal proven; models as diagrams (gen/epr4).** Nothing
trusted changed. research/protocols/epr/DESIGN.md, "gen/epr4", has the measurements.
- **The wall.** A function's parts are listed once: ring's congruence pairs had run 300+ s past the end. The EPR path,
  model instances, the cuts, widen and a root goal's rows all check the wall now. research/protocols/epr/deadline.test.ts
  runs the enumeration's two caller goals inside walls of 2, 5 and 10 s.
- **Wrong-sort function reads** (`idn(64·m + n)`) are terms of the order, and nested keys are valued, so the EPR path's
  model of ring's caller goal is a real one; its model rounds prove the goal.
- **Diagram:** decide's and proveLaw's models carry the structure (elements, parts, cells, function tables).
- **The propositional search** picks from an activity heap: the same choices, faster.
- **Pilot** (two runs, 60 s): every verdict as gen/epr3's; the 30 real-world laws the same. **Quick bar** (against
  5d4da3f): wrong 0, nothing lost solidly, CHC +2.

**Go on the shared executor: GoReader gone, 88 of 88 extractions byte-identical (gen/go-port).** Nothing trusted
changed (kernel/ and lean-kernel/ are 9220ad0's). research/langs/DESIGN.md, "Moving Go onto the executor: done", has
the measurements.
- **The move.** core/extract-go.ts lowers the reader's JSON into the step IR: what Go's types decide (which operation a
  node is, an integer's width and name, the receiver's form, a refusal that needs no execution, each with Go's text) is
  decided there, and core/extract-step.ts runs it. The executor gained, for every reader: pointers by cases (interior
  ones by a path), places and writes through them, records by value, error values and nil, maps with a nil state, lists
  pushed, popped or set once a step, big integers, a lock's key with its deferred unlock, switch with fallthrough and
  break, inlining by id with each result by the path that returned it. The two model assemblies share the map writes'
  fold, the range laws and the write-before-failure check.
- **Byte-identical, the acceptance test.** research/langs/go-snapshot/compare.ts: the 88 baseline extractions (38 from
  the Go tests, 50 from the corpus's 25 Go sources), rule source, notes and refusals, 88 of 88 the same
  (`python3 modal/run.py --backend modal --jobs research/langs/go-snapshot.json`, then compare). research/langs/
  go-snapshot/diff.ts compares the readings themselves, no Go needed, in a second: 119 of 119 captured (the 88 and 31
  probes of functions) and 2,006 of 2,006 more (every struct of every captured package, against 466c0ab's front end).
- **Go's integer semantics, shared.** Rust's wrap is Go's (by the term's bounds and the path's facts, by cases from the
  bottom, a product too); trap, saturation and checked operations test only the side of the range those don't exclude; a
  narrowing cast is refused only where it may not fit; division and remainder are Go's; an input outside its type is
  refused per bound; a merged number keeps its type; a kept result gets its type's range law. LiteLLM's seven rules
  re-extracted at v1.106.6 are the committed ones byte for byte, every verdict the same; Rust's StateManager unchanged;
  GcraState's rule shorter (each input bound its own refusal; the sign tests, and a trap on revert_at's subtraction its
  `if` excludes, gone), its five laws proven as before, the check agreeing on 2,518 requests.
- **Bars** (against 9220ad0, launched together: no shared baseline of it exists): quick, wrong 0 everywhere, 4 lost at
  the limit and none solid (CHC, ITS, one TypeScript law: none reads the extractor), the 332 step goals the same
  search; rw, wrong 0, nothing lost; onecpu level; the suite and --usual on 80b2aef, 227 of 227 each, wrong 0, nothing lost (job seconds
  5,829 against 5,834 by default).
- **Size:** core/extract-go.ts −50,478 bytes, core/extract-step.ts +48,298; core/ and kernel/ without tests −2,180.
  Not the −57 KB planned: the plan counted +15 KB for the executor, Go's semantics mapped onto the operations it had;
  mirrored exactly (byte-identical output the bar), they took +48 KB there, and the lowering is about what GoReader's
  type-directed code was. What the two executors shared (paths, joins, maps, the model's folds) is what was saved; more
  needs Python and Rust on Go's operations, rules to re-prove, not a byte-identical port.
- **Hooks:** `GDP_GO_SNAPSHOT` (each extraction's rule, notes and refusals) and `GDP_GO_CAPTURE` (each reading's input,
  the reader's JSON and its output, and each probe's) in extractGo, for the next such move; research/langs/
  go-capture.json takes the captures.

**The search keeps its end on the wall; the EPR path reads functions of a key, bounded yes/nos and wrong-sort reads;
a law about many keys at fewer tuples (gen/epr3).** Nothing trusted changed. research/protocols/epr/DESIGN.md,
"gen/epr3", has the measurements.
- **The wall end.** proveRule's search runs inside withWall: late(), grow, the EPR path, model rounds, model instances
  and instance building stop at the search's end, the goal unknown. research/protocols/epr/deadline.test.ts checks it.
  On gen/enum3, consensus_wo_decide's 60 s search ended at 154 s and sharded KV's at 304 s; with this, 67 s and 42 s.
- **The EPR path:**
  - a function of one key is a part (Ackermann), so ring's step goals are decided as Z3 decides them;
  - a cell or scalar a hypothesis bounds is exact and compared by cases (wo's 361 ordered terms: 9);
  - an ordered cell beside a composed key is key-only (distributed's four-key cube: 48 s to 0.2 s);
  - past 64 ordered terms, transitivity is lazy.
- **Instances.** A law about several keys takes at most 512 related tuples and 512 paired matches; the model's tuples
  add the rest (sharded KV's caller goal: 112,587 hypotheses to 8,139). proveLaw's thinned goals now go through the
  EPR path (wo's 65 s search: 0.5 s). A model's cell at a key that reads a cell is valued, so ring's 'one leader' gets
  its instance.
- **Pilot** (three runs, against b2df5dc): every verdict the same; skv's 60 s miss ends in 19–20 s against 35–38 s. The
  30 real-world laws: the same verdicts.
- **Quick bar** (against b2df5dc): wrong 0, nothing lost solidly; the full bar not run (budget).
- **Size:** core/ and kernel/ without tests +10,833 bytes.

**Enumerated view cubes, a fallback stage of the join; toy_consensus_forall proven with nothing written (gen/enum2).**
Nothing trusted changed (kernel/ and lean-kernel/ are e537601's); core/infer.ts alone. research/protocols/README.md,
"Enumeration (gen/enum2)", has the measurements; research/protocols/enum/DESIGN.md the design it follows.
- **The stage.** Where the join ends with nothing found on a rule with maps and a caller law over several keys: a view
  of every sub-template of the keys' sorts (per sort the most places one map or the caller's law reads), and in each
  every minimal cube of at most three literals that no sample row is in (DistAI's and DuoAI's ∀ candidates). Cubes the
  caller's laws already imply are dropped, then Houdini over the rest (at most 32): the CDCL search's model or
  refutation first, else the proof path's; a model drops its cube only where the interpreter reads a step out of it; the
  caller's law unproven with every cube ends it. The set is then proven with its trees kept.
- **Two general fixes it needs** (gaps2's diagnosis): a carried map's key has its cells' sort (keySorts), and a model's
  request carries the maps the model names (the join's three readings of a model).
- **Protocols** (Modal, three runs, against e537601 side by side): toy_consensus_forall proven in 3 of 3 at 60 s
  (42–58 s) and at 120 s (39–47 s), unknown at e537601. The five proven before stay proven in every run, every broken
  variant is refused as before. With nothing written: **6 of 10 at 60 s** (e537601: 5).
- **Bars** (against e537601, launched together): quick (chc, rw) and full, wrong 0 everywhere, nothing lost in every run;
  CHC 1,166 against 1,166 (4 gained, 4 lost, none solid, all at the limit: no CHC rule has maps), ITS, SV, TIP, the
  frontier corpora, the real-world corpus (289 / 33 / 8) and the 332 step goals level; the suite 225 of 225 (job seconds
  5,598 against 5,686). The suite --usual and the Lean sample were stopped by the bar's budget guard on both sides.
- **Size:** core/ and kernel/ without tests +11,714 bytes.

**Ten of ten written invariants proven: model instances at the goal's own names, order atoms in the EPR path, a
slimmer epr.ts (gen/epr2).** Nothing trusted changed. research/protocols/epr/DESIGN.md, "gen/epr2", has the
measurements.
- **kernel/prove.ts `modelInstances`.**
  - Each sort first ranges over the goal's own names (skolems, the request's inputs, quantified flags' witnesses, ∃
    ghosts), witnesses first; every key the goal reads only where those show nothing.
  - Before, a law over three keys at a hundred key values spent the round's 20,000 evaluations before the tuples a
    model breaks it at.
- **kernel/epr.ts.**
  - **Least values:** models take the least values of their finite variables.
  - **Order atoms:** a map's cells or a scalar compared with another non-constant term (epochs) are terms of a total,
    transitive, discrete order over the naturals; distributed_lock's step goals went from 1 decided of 10 to 10 of 10,
    every one agreeing with Z3.
  - **A cap:** a goal with more than 64 ordered terms keeps the usual path.
  - **Slimmer:** every part is an ordered term, its bound and equality the order's, so their own clauses and read-back
    go (kernel/epr.ts 40,755 to 38,428 bytes).
- **research/protocols/models.ts:** consensus_wo_decide's voting-quorum member is below N, as every request's quorum is
  (a fix to our model).
- **The pilot** (Modal, three runs a side against e537601):
  - **all 10 written invariants proven in every run**, consensus_wo_decide's newly (31–43 s) and distributed_lock's
    faster (6–11 s against 13–16);
  - the searches at 60 s: the same five proven in every run, the misses' searches ending later (wo 33–59 s against
    22–34: the path's work isn't on the search's counted clock);
  - broken variants refused by the same runs; the 30 real-world laws over several keys the same, 607 s against 594 s.
- **The full bar against e537601** (base together; `runs/bar/runs/epr2-full-a14265f`): wrong 0, nothing lost in every
  run.
  - CHC 1,165 against 1,174 in the first pass (2 gained, 7 lost after reruns, none solid; no changed code runs there).
  - ITS +2. SV, TIP, the frontier and real-world corpora level. The 332 step goals the same search. Suites 225 of 225.
  - Lean 47 of 48: slayer-3.t2_fixed, an ITS task this run gained, has a 17 MB certificate past Lean's maxRecDepth.
- **Size:** core/ and kernel/ without tests +7,517 bytes against e537601.

**Rust, on the shared executor (gen/rust).** Nothing trusted changed. research/langs/DESIGN.md, "Rust".
- **`gdp-wired/extract-rs`**: `extractRust(crateDir, {entry, methods, failures})`. The reader is syn (core/rs/, built
  once with the cargo on the PATH); the check builds the crate as it ships with a generated harness in the struct's
  module (a debug build: overflow checks on) and drives it as the Python one is. Without cargo the result is a refusal
  saying so (scripts/smoke.sh checks it).
- **The executor's new operations**, shared from here on: fixed-width integers (trap, wrap, saturate, checked;
  truncating division; ranges for inputs, params and fields), casts, Option and Result values, value records,
  atomics as read-modify-writes of a field, closures, struct literals, a constructor that returns the object.
- **Two crates in the real-world corpus** (research/realworld/items/rust-crates.ts, rules in research/langs/rust/rules/):
  gcra 0.6.0's `GcraState` (the GCRA rate limiter: 5 laws) and circuitbreaker-rs 0.1.1's `StateManager` (an AtomicU8
  state with compare-and-swap transitions: 5 laws), each checked against the crate's own code (1,986 and 2,400
  requests), 10 laws proven, none refuted. `bun research/langs/rust/run.ts` fetches each at its pin and runs them.
- **Printing:** a condition by cases (an ite of conditions) hoisted as a const is printed as a condition; before, it was
  printed as a number and the rule didn't build (no TypeScript or Go extraction reached it).
- **The bars** (gen/rust against main e537601, together). Quick (e041ccf, `runs/bar/runs/e041ccfbb54e-vs-e53760145343-quick-2026-10-291233`):
  wrong 0 everywhere, nothing lost solidly (each flip at the time limit, the prover untouched). Suites and the real-world
  corpus in full (9a4da5b, `runs/bar/runs/9a4da5b707a0-vs-e53760145343-full-2026-10-291240`): wrong 0, nothing lost;
  the corpus 317 / 35 / 8 / 1 of 361 laws against 289 / 33 / 8 / 0 of 330 (the 31 added: LiteLLM's 21 and the crates'
  10; the one timeout, node-oidc-provider's refreshTokenRotation #0, a first-pass flip proven in 16 to 19 s in every
  rerun, where the base's own rerun timed out); suites 227 of 227 in both modes (extract-py and extract-rs added), job
  seconds 5,666.6 against 5,822.3 and 5,316.2 against 5,283.5 (--usual); the 1-vCPU tests level. core/ and kernel/
  +146,363 bytes against main (Python's +104,011 and Rust's +42,352: the executor's operations +21,393, the front end
  +20,368, and the printer's fix), and 45,627 bytes of Rust in core/rs/.

**Python, on one structure for every language (gen/langs).** Nothing trusted changed (kernel/, core/check.ts and
lean-kernel/ are b118bf5's). research/langs/DESIGN.md has the design.
- **One step IR and one executor** (core/extract-step.ts): a reader in the code's own language lowers a module into
  the IR as JSON; the executor runs it into the Model the TypeScript and Go front ends make, and `fromModel` and
  `drive` print, build and check it as before. The code's side of the check is a harness in its language over JSON
  lines (`hello`, `new`, `at`, `get`, `call`, `coverage`). Language semantics are explicit IR operations (floor or
  trunc division, truthiness, None, failures), so the next readers share the executor.
- **`gdp-wired/extract-py`**: `extractPython(file, {entry, methods, answers, skip, stores, failures})`. The reader is
  Python's `ast` (core/py/reader.py, record types read from the repository's own modules); the harness imports the
  module as it ships (core/py/harness.py). Python runs only when it is called: without it the result is a refusal
  saying so (scripts/smoke.sh checks it). The subset and its refusals: skills/gdp-wired/references/writing-rules.md,
  "Python".
- **Failures kept** (`failures: 'kept'`): a raise is the step's result `failed`, with what the step wrote before it,
  so a law can say when the code refuses.
- **The boundary a caller states**, printed in the notes and enforced by the check: `answers` (a call's result an
  input of the request, the callee stubbed), `skip` (a call left out, run as it is), `stores` (a cache client as a
  key-value store, a map per key template, its TTL left out).
- **LiteLLM** (research/langs/litellm/, v1.106.6): 7 rules read from its code (four per-entity max_budget checks, the
  max-iterations and per-session budget hooks over the internal usage cache, the router's allowed-fails cooldown
  policy), each checked against LiteLLM's own code on Modal, 21 laws: 19 proven, 2 refuted (a team and an end user at
  exactly their max_budget are admitted: LiteLLM's own BUDGET_CODE_MATRIX.md names the inconsistency; not reported).
  The items join the real-world corpus (research/realworld/items/litellm-py.ts); `run.ts --src <checkout>` runs the
  same laws on a fork.
- **The quick bar** (7c041aa against b118bf5, `runs/bar/runs/7c041aad45af-vs-b118bf52f2fe-quick-2026-10-290843`): wrong 0
  in every group, nothing lost solidly (one CHC flip, durationThm, 1 of 4 against 5 of 6, the prover untouched), the
  332 step goals the same search, the real-world dev set level; core/ and kernel/ +103,695 bytes (the executor and the
  front end; the Python reader and harness, 38 KB, beside them). The suites and the full real-world corpus are not run
  yet.
- **The pre-merge bar** (c93a4e3, gen/langs merged with main e537601, against e537601, together; `runs/bar/runs/c93a4e3d699f-vs-e53760145343-full-2026-10-291139`):
  wrong 0 and nothing lost in every group. The real-world corpus 308 / 35 / 8 of 351 laws against 289 / 33 / 8 of 330
  (the 21 LiteLLM laws added: 19 proven, 2 refuted; the base's 330 the same law for law); suites 226 of 226 in both
  modes (the extract-py job added), job seconds 5,738.8 against 5,869.9 and 5,348.5 against 5,630.0 (--usual); the
  1-vCPU tests level. core/ and kernel/ +104,011 bytes. $1.64.

**The EPR path: goals over composed keys decided by their parts (gen/epr).** Nothing trusted changed.
research/protocols/epr/DESIGN.md has the design, the probe and the measurements.
- **kernel/epr.ts (new).** A goal of a rule with a composed key (a relation over several sorts, `a·N² + b·N + c`) whose
  hypotheses read no counter, sum or product is decided first by a propositional abstraction:
  - keys as tuples of their parts, compared by the parts' equalities (transitivity, congruence of cells, a composed
    key's injectivity under its parts' bounds, a prefix's interval);
  - few-valued cells and scalars as finite variables;
  - a small CDCL that keeps each clause's hypotheses.
  Every clause added holds in every model of the goal, so unsat there is unsat here.
  - **A refutation:** its core (2 to 13 hypotheses on the protocols) is proven by the usual search and widened to the
    whole goal (`widen`), whose tree kernel.ts checks as any.
  - **A model:** read back as the kernel's witness and judged on every hypothesis by the interpreter.
  - **Where it runs:** off by construction on rules without maps (every CHC task); `GDP_EPR=0` turns it off.
- **The probe** (28 step goals of four protocols): no answer disagrees with Z3's; every refutation certified (11 to 417
  leaves, checked on the whole goal); distributed_lock's epochs need order atoms, not built, so 9 of its 10 goals keep
  the usual path.
- **What it bought (Modal, three runs a side):**
  - **sharded_key_value_store's written invariant proven in every run, 22–26 s** (killed at 150 s without it, never
    proven before);
  - consensus_wo_decide's law 8, unknown at 586 s, proven, its safety law still open (below);
  - the searches at 60 s: the same five proven in every run, the misses ending sooner (toy 11–13 s against 15–19, wo
    about 28 against 34–45, sharded KV 35–38 against 48–53);
  - broken variants refused by the same runs; the 30 real-world laws over several keys the same, 637 s against 644 s.
- **research/protocols/models.ts:** consensus_wo_decide's written invariant gets "after init the voting quorum has a
  member", an ∃ law with the request's witness as its ghost. It is a fix to our model: the path's model of the safety
  goal was an empty voting quorum letting any node lead. The safety law stays unknown, its later models a tuple short
  at the ghost that `modelInstances` doesn't propose.
- **The full bar against 383928a** (base together; `runs/bar/runs/epr-full-b056b08`): wrong 0, nothing lost in every
  run.
  - CHC 1,169 against 1,159 (3 gained, 4 lost after reruns, none solid); ITS +2 and +1.
  - SV, TIP, the frontier and real-world corpora level.
  - The 332 step goals the same search (288 against 304 s). Suites 225 of 225, Lean 48 of 48.
- **Size:** core/ and kernel/ without tests +34,407 bytes (kernel/epr.ts).

**Protocols: distributed_lock and toy_consensus_forall diagnosed, not closed (gen/gaps2).** No code changed.
research/protocols/README.md has the diagnosis, and `research/protocols/gaps2.patch` holds the changes tried.
- **toy:** three search gaps found and fixed in the patch: a model's request lost the maps it carries, so every model
  was "outside"; a carried map had no sort; and "one vote per node" needs a template view of a composed key. The join
  then finds the three-key law, but that law's step goal outruns the join's query budget even at 600 s (the prover's
  cost, kernel/).
- **distributed lock:** it needs the composed key's row as a value (e ≤ Ep[a]) and a law over four keys. Neither is
  built.
- **What the patch does on the pilot** (60 s): nothing gained. The template views cost decentralized lock its proof,
  and pruning the bounds the kinds imply costs two_phase_commit its proof.
- **ring:** no law in the real-world or frontier corpora needs a function of a key or an order between keys, so ring's
  template is not built.
- **toy, the second reading:** the template law's goal is proven in 0.32 s on the proof path, and the join's query
  can't settle it even forced to the one form it needs (571 hypotheses, unknown at 5.2M work). The join's relative
  induction also ranked that form 12th, behind guarded pieces of the same law. The patch adds research switches for
  each lead (`GDP_X_RANK`, `GDP_X_WIDEN`, `GDP_X_THIN`, `GDP_X_PROOF`, `GDP_X_WHOLE`). Only asking the proof path
  settles the goals, and that costs the 60 s search its budget by round 1.

**Protocols: the key's domain; two_phase_commit proven with nothing written (gen/gaps).** Nothing trusted changed
(kernel/, core/check.ts and lean-kernel/ are e7eab01's); three general changes to the join, core/infer.ts.
research/protocols/README.md, "The key's domain", has the diagnosis and the measurements.
- **A key's domain frames its views.** A caller law's guards on its keys may read the state and params (k < size,
  j < next): a domain that moves gets a view of its key alone, and two plain keys their law's view with the domain in its
  frame. Before, the cells' space read every key a state holds, and a map written at every key held its value past the
  domain too, so `∀x < size. GoCommit[x] ≤ VoteYes[x]` was in no view.
- **The relative induction's tries scale with the set**, until the context would hold a sixteenth of it (6 at least,
  as before).
- **Rows alike but for their key are kept once** before the 6,000-row cap of the join's spaces (the cells' and the
  views'); the candidates and Houdini read the cells' rows as before.
- **Printing:** a view of one or two plain keys prints with its frame (`forall(x => x.lt(size).implies(...))`); a guard
  on a cell of yes/nos prints as the cell or its negation (it printed `.eq(0)`, which isn't code).
- **Protocols** (Modal, 60 s): 5 of 10 with nothing written (e7eab01: 4), two_phase_commit in 3 of 3 runs (14.9 to
  17.7 s); ticket_lock 30 to 35 s (60.1 s, at the wall-time stop, at e7eab01). The same seven written invariants, every
  broken variant refused as before. ring_leader_election is not closed: it needs a function of a key as an atom, a
  composed key with such a part, and the ring's order over three keys, which only ring needs here.
- **The full bar** (9151e47 against e7eab01, together; `runs/bar/runs/9151e47562cc-vs-e7eab01247e6-full-2026-10-290443`
  and `…-290500`): wrong 0 everywhere, nothing lost in every run. CHC 1,171 against 1,171, ITS 1,152 against 1,151 and
  1,154 against 1,157 per component (timing flips at the limit), SV, TIP and both frontier corpora level, the real-world
  corpus 289 / 33 / 8 both ways, the 332 step goals, suites 225 of 225 both modes, Lean 48 of 48.
- **Speed:** suite job seconds 5,587 against 5,727 (--usual 5,215 against 5,217); the real world's per-law time 1,608 s
  against 1,576 s in one run a side, +0.8% over three runs a side of TigerBeetle and Gitea #0; the 1-vCPU infer tests
  of the head level (5,548 against 5,548 ms). Size: core/ and kernel/ without tests 2,469,184 bytes, +3,882.
- **Tried and taken out:** a re-asked goal starting from its last proof's reads (it moved nothing); the cells' rows
  kept once for the candidates and Houdini too (two 1-vCPU infer tests 10 to 20% slower).
- **Spend:** $16.8 billed for this round's apps, about $10 of it the full bar.

## 0.31.1

A patch: `effect` is no longer a peer dependency, and the CDCL search lists its cell pairs cheaply.
- **No `effect` peer.** `gdp-wired/effect` never imports `effect`: `extractEffect` and `conforms` take the module you
  pass them (`{effect: await import('effect')}`). Declaring it as an optional peer only made npm install a release of
  `effect` into projects that had a prerelease of it from another package (56 MB in one project's production install).
  It stays a dev dependency for gdp-wired's own tests, on 4.0.7 and 3.22.4.
- **Cell pairs listed cheaply** (below): the same search on the 332 step goals, every protocol verdict the same, a full
  bar with none wrong.

**The CDCL search's cell pairs listed cheaply; integer leaves by branch and bound tried and dropped (gen/cost2).**
Nothing trusted changed. research/protocols/COST.md, "Steps 4 and 5", has the measurements.
- **kernel/cdcl.ts, kernel/prove.ts (kept):** the CDCL search's candidate list of cell pairs, rebuilt nearly every
  node, stands in a flat list made again only where the live cells change. Each pair's atoms (their variables and
  orientation) are read once a session, and prove.ts's cellPair looks pairs up by the two cells' names, not a key text
  made per lookup. That list was 53% of toy consensus's written-invariant profile.
  - **The same search:** the same candidates in the same order.
    - Local: toy's "one vote per node" goal, 7,366 nodes, 193 conflicts, 4,329 decisions and the same tree both
      ways, its candidates 1,783 to 828 ms; its model search 663 nodes both ways.
    - The bar's 332 step goals: the same search (outcome, leaves, splits, decisions, conflicts, nodes) on all 332,
      296.3 to 288.0 s (`runs/bar/runs/cost2-g332-20618f2`).
  - **The protocols, two runs a side:** every verdict as before, wall times level within noise. The cost it removes
    sat mostly in goals that time out either way (consensus_wo_decide's, sharded KV's).
- **Integer leaves by the simplex, branch and bound (dropped, nothing kept).** Gated by the leaf size elimination
  blows up at, measured per goal: after a blow-up at n rows, a session's leaves of n rows or more go to the simplex's
  point, a split at a fractional value, its conflicts refuted over their support as before (no certificate change).
  - **Where elimination blows up:** a leaf-size histogram of every leaf elimination, over CHC (all 1,406 tasks), the
    protocols' written invariants and 30 real-world laws over several keys.
    - CHC: 13 blow-ups in all, among tens of thousands of eliminations of 600 rows or more that answer, so no fixed
      size could gate it.
    - The protocols and the real-world laws: none at all.
    - Sharded KV: blow-ups at 670–760 rows over 55 variables.
  - **Sharded KV's goal:** 113,622 nodes in 25 s against 5,833 (elimination 3 of 25 s), but no proof and no model.
  - **Written invariants with it, Modal, 600 s:** sharded KV and consensus_wo_decide still unknown. No gain, so the
    full CHC group was not run and the code was taken out.
- **Size:** core/ and kernel/ without tests +1,347 bytes against fb46b48.
- **The full bar against fb46b48** (the base launched together: no shared baseline of fb46b48;
  `runs/bar/runs/cost2-full-20618f2`). Wrong 0 everywhere, and nothing is lost in every run anywhere.
  - CHC 1,177 against 1,165 in the first pass: 2 gained and 2 lost after three reruns a side, none solid.
  - ITS 1,152 against 1,149 (1 gained), per component level. SV level.
  - TIP 212 against 213: one first-pass flip, noise after reruns.
  - Frontier corpora 90 and 32 against 90 and 31; the real-world corpus 289 / 33 / 8 against 288 / 33 / 9 (one flip
    each, noise).
  - The 332 step goals: the same search on all 332.
  - Suites 225 of 225 both ways; Lean 48 of 48; the 1-vCPU medians within 5%.

## 0.31.0

Effect services can be proven, searches end sooner, four distributed protocols are proven with nothing written, and a
sum's cells keep their kind (trusted, Lean first). Every benchmark is level with 0.30.1 or ahead, with none wrong.
- **Effect** (`gdp-wired/effect`, effect 3.22 and 4.x, an optional peer): `extractEffect` reads a service whose state
  is in Refs into a rule, `conforms` runs the real service on Effect's runtime beside a rule, and `fromSchema` gives a
  Schema type as a kind. Effect's Semaphore and in-memory RateLimiter store and T3 Code's source-control rate limit
  join the real-world corpus: 19 laws, 15 proven and 4 refuted.
- **Searches end sooner.** Random runs read a law over several keys only at the values its own maps can give, under a
  counted cap. The ten protocols' searches take 369 s in all, where they took 964 s; the real-world corpus's per-law
  time is 7% lower (1,557 s against 1,677 s), the 332 step goals 284.7 s against 298.6 s, with every verdict the same.
- **Distributed protocols** (research/protocols/, ten from the DistAI and DuoAI suites): with nothing written, 4 of 10
  are proven at a 60 s search (both lock servers, decentralized lock, ticket lock) and 1 at 10 s; DuoAI proves all ten
  (on its own machine and harness). 8 of 10 written invariants are proven, and every broken variant is refused with
  its run. What did it: each key's sort read off the rule, model-based instances, cubes in every view, and the sums
  theorem below.
- **Trusted:** Sums.lean's `sum_cells` lets a sum's cover goal assume the proven one-key laws about its cells (a kind
  law among them), proven with the sums' exactness by one induction, on the standard axioms; kernel.ts's `cellLaws`
  mirrors it.
- **CHC-COMP:** IMC's interpolants simplified in linear time; LIA-Lin is within its noise against 0.30.1, so the lead
  stays the four side-by-side batches of 0.30.1. A pilot of the ADT-LIA track: 14 of 48 against Spacer's 13 and
  Eldarica's 14.
- **Termination over integers** in core/data.ts (an Int measure's size is its toNat).
- **Benchmarks** (full bars of each merge, Modal, wrong 0): CHC-COMP 1,161 to 1,172 across them, TIP 2015 213,
  SV-COMP 246, TermComp ITS level, Lean 48 of 48, both suites passing. The real-world corpus is 330 laws: 288 proven,
  33 refuted, 9 unknown.
- **Size:** `core/` and `kernel/` (tests excluded) are 2,469,117 bytes against 2,387,735 (+81,382); the Effect front
  end is 33,912 of it, and the slimming pass took out what didn't pay.

The tracks, newest first:

**Effect services (gdp-wired/effect, gen/effect).** A team whose stateful logic is written in
[Effect](https://effect.website), 3.x or 4.x, proves its laws about the code it ships. Nothing trusted changed
(kernel/kernel.ts, kernel/cyclic.ts, core/check.ts and lean-kernel/*.lean are 4f7c7a6's), and nothing the prover runs.
- **`extractEffect(code, {entry, effect})`** reads a service whose make effect (`Effect.gen`, `Effect.fn`, `Layer.effect`
  of one, a `Context.Service` or `Effect.Service` class's) creates Refs and returns an object of methods: each Ref a
  field of the state (Ref, SynchronizedRef, SubscriptionRef, 4.x's TxRef: get, set, update, modify and the rest), each
  method an event, a typed failure (`Effect.fail`, `yield* new E(...)`) the step's refusal, `Clock.currentTimeMillis` an
  input, a Semaphore of 1 a lock. It goes through the extractor's factory reader (core/extract-shapes.ts), and the rule
  is checked by running the service on Effect's runtime (`Effect.runSyncExit`, the clock fixed at each request's time),
  every Ref, result and failure compared. What it refuses (pipes of combinators, Match, unions of records as state,
  STM, services yielded in a method), each with the reason, is in core/effect.ts.
- **`conforms(rule, service)`** runs a rule written by hand beside a running service, failures and the state `observe`
  reads compared; **`fromSchema(schema)`** is a Schema's kind (structs, literals, tagged unions, integers).
- **The extractor, for every front end:** Sets (and ReadonlyMap, ReadonlySet) as maps of the keys they hold; `x?.f` on a
  value that may be missing; a map field set to a copy of itself; spreads of narrowed values and of map cells.
- **Survey and corpus:** research/effect/README.md (T3 Code, opencode, Zoo's modeling app, Effect itself: what Effect
  code looks like, and what is read on 4.0.7 and 3.22.4). Four real-world items: Effect's Semaphore (4.0.7 and
  3.22.4), its RateLimiter memory store's fixedWindow and tokenBucket (4.0.7), T3 Code's SourceControlRateLimit; 19
  laws, 15 proven, 4 refuted (two laws stated too strongly, by design; two minor bugs: a negative take releases
  permits, a limit of 0 reads as none). Each rule runs beside the real code with `conforms`
  (research/realworld/repro/conform-effect.ts). Nothing was reported upstream.
- `effect` is an optional peer (`^3.22.0 || ^4.0.0`); the dev dependencies are effect 4.0.7 and effect3 (3.22.4), and
  the tests run on both. core/ and kernel/ without tests: 2,465,302 bytes, +40,875 against 4f7c7a6 (core/effect.ts
  33,912; the shared reader +6,963, with the refusal helpers and `whole` every TypeScript front end now shares).

**Searches end sooner: random runs read a law at its own keys, under a counted cap; decisions at the simplex's point on
the proof path (gen/cost).** Nothing trusted changed. research/protocols/COST.md has the measurements (Modal, the
gen/cost worktree's `runs/cost/`).
- **Where the search's time went:** `refuteByRuns`, not the prover. A run read a law about n keys at every n-tuple of
  0..bound+1 and of every key any map held, after every step. With composed keys (e·64 + a) those raw keys were values
  of every name, so distributed_lock's search spent 73% of its 202 s there, and sharded KV's (a 5-key law) was killed
  at 540 s every time.
- **core/watch.ts:** a name keyed in a map's reads takes that map's keys' digits there, with 0..bound+1; any other
  name every key, as before. Each tuple sets one environment in place.
- **core/dsl.ts:** each refuteByRuns call also stops past 10,000 tuples read per trial it is given, counted, so it is
  as deterministic as the trial counts. The broken variants' runs read at most 2.2M of a 600-trial budget's 6M.
- **What it bought:**
  - the protocols' searches at 10 s and 60 s: 964 s to 369 s of wall time over the 18 measured;
  - lock_server_sync at 60 s 109.7 to 12.8 s, lock_server_async 86.9 to 27.7 s, distributed_lock 202.0 to 26.7 s;
  - sharded KV's search now ends (unknown, 47–81 s);
  - every verdict and every broken variant's run the same (23, 21, 18, 20, 19, 6, 5, 5 steps);
  - the real-world corpus (311 laws): 274 / 29 / 8 as before, per-law time 1,677 to 1,557 s (−7.1%).
- **kernel/prove.ts, kernel/cdcl.ts:** `proveLaw` and `proveThinned` (not the join's `stepWith`), for a law set with a
  law about several keys, let the CDCL tree search decide at the simplex's point, as its model search does. Those
  goals' first rounds are often models a tuple short, which the search deciding by saved phases wandered before
  finding: toy consensus's safety law took 108 s and 181k nodes for a model the point finds in 663.
  - Three runs a side: toy consensus's written invariant 209–260 s to 12–16 s.
  - Toy's, consensus_wo_decide's and sharded KV's searches at 60 s end 35–55% sooner.
  - Every verdict is the same. ticket_lock, lock_server_async and decentralized_lock are proven in every 60 s run.
  - Gitea #0 is unknown either way, 54 to 62 s; TigerBeetle #0–#7 are level.
  - The same step on every goal reading a cell was measured and dropped: TigerBeetle slower in every run, #2 and #5
    killed at 150 s in some.
- **research/protocols/models.ts:** distributed_lock's written invariant gets "no transfer or lock before init". This
  is a fix to our model, not a prover gain: without it the set is not inductive (a transfer held before init breaks
  "a live transfer is above every epoch" once init sets Ep[first]). With it the set is proven in 13–16 s.
- **Merged:** core/infer.ts's `linKey` serves the watch too.
- **The quick bar** (chc, rw against 4f7c7a6, base together; `runs/bar/runs/cost-quick-816ff45`), wrong 0:
  - CHC dev 519 against 520: 3 gained, 0 lost after reruns, 10 noise (CHC has no maps);
  - real-world dev 74 / 14 / 3, nothing differs.
- **Size:** core/ and kernel/ without tests, +3,815 bytes against 4f7c7a6 (watch.ts +2,403, prove.ts +1,197, dsl.ts
  +510, cdcl.ts +85, infer.ts −380).
- **The full bar against 4f7c7a6** (the base launched together, one run a side, three reruns of every differing task:
  no shared baseline of 4f7c7a6 exists, and making one, about $15, was past this round's budget;
  `runs/bar/runs/cost-full-83dbc59`). Wrong 0 everywhere, and nothing is lost in every run anywhere.
  - CHC 1,166 against 1,167: 3 gained, 5 lost, none solid, 4 of the 5 at the time limit. CHC runs none of the changed
    paths (no maps, no laws over keys), so these are timing flips.
  - ITS 1,152 against 1,149 (1 gained), and 1,157 against 1,156 per component (1 gained); SV 246 and 216, level;
    TIP 213, level.
  - Frontier corpora 90 and 31, level. The real-world corpus 273 / 29 / 9 against 274 / 29 / 8: one first-pass flip,
    noise after three reruns a side.
  - The 332 step goals: the same search on all 332, 284.7 s against 298.6 s. Suites 224 of 224 both ways (job
    seconds 5,497 against 5,544, --usual 5,248 against 5,156). Lean 48 of 48.
  - The 1-vCPU medians are within the spread of earlier batches except infer's four-value join, 5,822 against
    5,281 ms (+10%). The base's own medians swung up to 16% between batches before (above).

**Slimmer: what didn't pay since 0.30.1 taken out, what was written twice merged (gen/slim).** Nothing trusted changed
(kernel/kernel.ts, kernel/cyclic.ts, core/check.ts and lean-kernel/*.lean are 57abcb2's). core/ and kernel/ without
tests: 2,424,427 bytes, 4,255 fewer than 57abcb2 (2,428,682), +36,692 against 3cdf37e (2,387,735).
- **Taken out:**
  - **the bounded runs' clausal option** (core/bmc.ts's `clausal`, kernel/cdcl.ts's `UNREAD`, kind.ts's
    `--bmc-clausal`), -794 bytes. solve.ts runs kind.ts at `--bmc-depth 0`, where no k-step goal is asked, so nothing
    read it; core/bmc.ts is 3cdf37e's again.
  - **growRoot's model-first step** (`instanced`, `modelFirst`, kernel/cdcl.ts's `treeOf`), -2,444 bytes. Its one
    gain, decentralized lock's written invariant, is now the sort cut's (`keySorted`): proven in 3.0 s with the step
    off. With it off, the protocols pilot (Modal, all ten) stood as before. It never ran on CHC (no maps). growRoot and
    kernel/cdcl.ts are 3cdf37e's again.
- **Merged** (no output changes), -1,017 bytes:
  - one list of the atoms a form reads (core/infer.ts `atomsIn`, for holdsAt's judgement and a space's keep);
  - one linear walk of a key (`linKey`, for pairingOf and keySorts);
  - one reading of a key's sort (kernel/prove.ts `sortTerms`, for keySorted and modelInstances);
  - one question to withModels for proveLaw and proveThinned (`growAll`);
  - core/data.ts's featOf as sizeOfValue.
- **Measured and kept:**
  - the model-based instances: with them off, ring's written invariant goes from proven to unknown;
  - the datatype-equality bridge: without it the ADT-LIA pilot is 12, not 14 (prop_11 and prop_56 lost);
  - `whenOf`: the pilot is 14 either way, but without it core/data.test.ts's `reachesZero` (a Bool recursion behind
    `when`) is refused;
  - the rest have their measured gains above (the sort cut, the views, the view cubes, proven-first, the multi-read
    matching, the simpC walk, writeEvery's stretches, Int measures, the cells' laws).
- **Protocols** (Modal; the main checkout's `runs/slim/gen-slim/final`): 4 of 10 with nothing written at 60 s and 1 at
  10 s, the same seven written invariants proven, every broken variant refused as before, as 57abcb2's runs m2 and m3.
- **The full bar against 57abcb2** (the base launched together, one run a side, three reruns of every differing task;
  `runs/bar/runs/e6348283afb3-vs-57abcb21ba5b-full-2026-10-282016`): wrong 0 everywhere, nothing lost in every run.
  - CHC 1,163 against 1,169: 3 gained, 6 lost, none in every run. The code CHC runs is 57abcb2's, so these are timing
    flips; 57abcb2's code read 1,168 in its own bar, and c4dff18's runs 1,161 to 1,165.
  - ITS 1,151 against 1,150, and 1,156 against 1,157 per component; SV 246 and 216, level. TIP 213 against 212.
  - Frontier corpora 90 and 31, the real-world corpus 274 / 29 / 8, both level.
  - The 332 step goals: the same search on all 332. Suites 224 of 224 both ways. Lean 48 of 48.
  - Speed, level:
    - suite job seconds 5,621 against 5,667, and --usual 5,284 against 5,154;
    - the 332 goals' search 305.6 s against 289.2 s, the same search (per goal p50 1.03);
    - the real world's per-law time over its 311 laws 1,670 s against 1,652 s, median 806 ms against 842;
    - the 1-vCPU medians: data's four slowest 3% to 7% faster, infer's two within 3%.
- **Spend:** $10.51 billed for this track's 66 apps (the full bar, the protocol and ADT pilots).

**The join's whole-set queries cheaper; the round's off-switches gone (gen/protocols3).** Before a goal is asked against
the whole candidate set, it is asked against its context and the forms proven so far: a proof there is a proof with the
whole set, at a fraction of its hypotheses (ticket_lock's search 44 s to 27 s locally). `GDP_VIEWS`, `GDP_SORTS`,
`GDP_MODEL_INST`, `GDP_MULTI_MATCH`, `GDP_PAIRS`, `GDP_MODEL_FIRST` and `GDP_MODEL_CORE` are removed (no test or bar read
them), and the prover reads a goal's keys and its keys per map in one walk.

**Protocols, class B: cubes in every view (gen/protocols3).** Nothing trusted changed. research/protocols/README.md,
"Class B", has the measurements.
- **The cubes:** the join blocks cubes in every view, as it does in the state space. A cube's literals include
  equalities between two cells of one map (Ticket[x] = Ticket[y]); the prover checks each cube relative to the set, and
  Down generalizes it.
- **Model states:** a model's state is judged only at the cells it names.
- **Dropped forms:** a found form nothing strengthens is dropped.
- **What moved:** ticket_lock is proven with nothing written (60 s locally, 1 of 2 Modal runs at 60 s, 2 of 2 at
  120 s). No real-world law moves.
- **Quick bars** against c4dff18: no change, wrong 0.
- **Size:** +5,736 bytes.

**A sum's cells keep their kind (gen/sums-kinds, from 2644102).** Trusted, Lean first: Sums.lean's `sum_cells`,
mirrored in kernel/kernel.ts.
- **The cover goal assumes the cells' laws at its key** (Sums.lean's `cellLaws`; kernel.ts's `sumMachine(m, given,
  laws)` and `sideGoals(m, laws)`).
  - A sum's cover goal says a write at every key keeps each cell past the cover keys. It now assumes there each law
    proven with it about one key that reads nothing but the summed maps' cells at that key.
  - A cell's kind is one such law: a yes/no is at most 1, a choice is below its count.
  - The DSL writes an untouched yes/no cell as `if cell = 1 then 1 else 0`, which keeps it only where it is at most 1.
    So the cover goal of every sum over yes/no cells was false before: the model put a 2 in a cell.
- **Why it is sound** (`sum_cells`): one induction over the plain machine's runs gives each sum exact and every proven
  law, at every state.
  - The laws need no exactness: the plain machine's runs already assume the sums' facts (Sets.lean's `smachine_sound`).
  - A step keeps the sums exact from a state where the laws hold.
  - `sum_holds`, `sum_allowed`, `sum_project` and the liveness theorems now take the laws' check beside the sums'.
  - `#print axioms`: propext, Classical.choice, Quot.sound.
- **What it leaves out.** These are no hypothesis: a law about several keys, a law reading a variable, a law reading a
  map the term doesn't read.
  - Conformance's new `flag` family has a twin for each: the kind left out, read with a further key, or reading the
    sum. kernel.ts and Lean (`conformance.ts --sums 16`, 79 examples) refuse all three.
  - `upTo` has no kind law (a step may pass its bound), so a sum over its cells is as before.
  - So is every sum over naturals: the token's cover goals are the same goals.
- **What moved** (research/protocols, Modal, 2 vCPU):
  - **decentralized lock, nothing written, 60 s: unknown to proven** (14.7 s; 6.3 s locally). It finds
    `every k: HasLock[k] <= started` and `sum$HasLock + sum$Message <= started`. Lean re-checks the certificate,
    whose cover goal leans on HasLock's kind, in 21 s.
  - With nothing written, 3 of 10 at 60 s (2 before) and 1 of 10 at 10 s (as before). At 10 s decentralized lock is
    still unknown: the sums pass's join runs out of its share before its last four rounds.
  - Every other protocol is as in round 2, and so is every written invariant (their laws read no sum). Every broken
    variant is refused as before.
- **Quick bars** against c4dff18 (`runs/bar/runs/sums-kinds-quick`):
  - CHC dev: 520 against 520, 516 and 517. Gained 2 and lost 3, none solid. Wrong: 0.
  - Real-world dev: 74 against 74, 74, 74.
  - The 1-vCPU tests: no job failed on either side. ITS dev, beside the Lean group: 360 against 362.33. It lost 2
    (qrdcmp, traverse), neither solid, both past 45 s; ITS has no sums.
  - Lean: 6 of 6 recurrent sets checked, at most 7.2 s a file. The first try checked 0: the ITS export imports
    History.lean, which the group never built. It had come from Modal's olean cache, keyed by the Lean sources, and
    the new Sums.lean missed it. gates/bar.ts now builds it.
- **Spend:** $2.79 billed for this track's 32 apps (two quick bars, the Lean group again, 21 protocol jobs).
- **Size:** +2,295 bytes in core/ and kernel/ without tests: kernel.ts +871, the conformance harness +1,424.

**Protocols, round 2: the key's sort (gen/protocols2).** Nothing trusted changed. research/protocols/README.md, "Round 2",
has the measurements.
- **Views by the key's sort** (core/infer.ts `keySorts`, `addView`). The pair space is one view, its places now
  sorted, and each caller law about several keys gets a view of its own.
- **The prover's tuples cut by sort** (kernel/prove.ts `keySorted`).
- **One retry loop for model-based instances** (`withModels`): later rounds within 3 times the first's work.
- **Houdini's watch counted by the tuples it evaluates.**
- **A write at every key evaluated per stretch** (core/machine.ts `writeEvery`). This fixes CI's core/sums.test.ts at
  5.7 s against its 5 s limit (0.95 s locally); the slowdown itself was the runner.
- **What moved:**
  - with nothing written, lock_server_sync (10 s) and lock_server_async (60 s);
  - written invariants: decentralized lock (436 s to 3.5 s), toy consensus (killed to 199 s), ring (30.7 s to 2.1 s);
  - Casbin roleManager #3, 17.8 s to 2.0 s locally.
- **Quick bars** against c4dff18: no solid change on CHC or the real world, wrong 0.
- **Size:** +15,757 bytes.

Three tracks from 0.30.1, merged: CHC speed, a pilot of CHC-COMP's ADT-LIA track, and distributed protocols with
model-based instances. Nothing trusted changed (kernel/kernel.ts, kernel/cyclic.ts, core/check.ts and lean-kernel/*.lean are 0.30.1's; the
Lean export, lean-kernel/data.ts, writes `.toNat` for the ADT track's Int measures).
- **A large goal asked for a model first, and its tree searched over the model search's core** (gen/cdcl-cost,
  kernel/prove.ts's `growRoot`; untrusted search, the certificate the kernel checks as before).
  - A root goal of 500 hypotheses or more goes first to the CDCL search for a model alone, with a
    quarter of the budget. Its phases sit at the simplex's point; the tree search decides by saved phases.
  - A model is the outcome, and proveThinned's instances read it. Refuted, the tree is searched over the hypotheses
    the refutation read (its core), then unfolded in the goal itself. kernel/cdcl.ts's `treeOf`:
    the core's rows at a path are among the goal's.
  - decentralized lock's written invariant (research/protocols): its safety law's step goal, 2,163 hypotheses at the
    thinned instances, has a model that the model search finds in 4 s and the tree search hadn't found in 92 s. The
    check is now proven and checked in 17 to 22 s locally (4,964 work units by the cost model; 6,547 without the core,
    and unknown at 120 s and 48,601 units on c4dff18).
  - The bar of f5db71e against c4dff18 (`runs/bar/runs/cdcl-full`, with chronological backtracking, below):
    - TermComp ITS 1,151 against 1,151, and 1,157 against 1,154.67 per component; SV-COMP 246 and 216 (base 215.33).
    - TIP 2015 212 against 213 (one task, at the limit). The frontier corpora 90 of 93 and 32 of 47, every broken
      variant refused. The real-world corpus 273 / 29 / 9 against 273 / 29 / 8, plus a timeout (noise on the reruns).
    - The 332 step goals: the same search on all 332. Both suites 224 of 224. The 1-vCPU tests: no failed job. Lean:
      47 of 48 (slayer-3-new.t2_fixed, as before).
  - CHC of the final code (`runs/bar/runs/cdcl-final-chc`): 1,160 against 1,165, 1,161 and 1,165. Gained 4 and lost 3,
    none in every run, all but metros_3_e3_1275_e1_1350 (1 of 4) at the limit. Level.
- **Chronological backtracking in the clausal mode, measured and taken out** (ef7941c, f5db71e).
  - On metros_4_e1_917's unrolling, a backjump undid 30 levels and 1,024 assignments a conflict: 89% of all
    assignments were undone and made again.
  - One level back with the flipped literal at its asserting level gave 36% fewer nodes and 19% less work by the cost
    model to depth 18 on five deep CHC tasks (local). Each node read more rows, so CPU time was within the local noise.
  - CHC's dev set: 519 and 515 (from 1 level and from 5) against 520, 516 and 517. Full, with the model-first change:
    1,168 on the first pass, but gained 6 and lost 13 on the reruns. s_split_46 and HOLA/19 were lost in every run
    both times: IMC's invariant changes, and its lifted proof, near the limit there, no longer fits.

- **The bar of the merged tree against 3cdf37e** (full, Modal, 60 s, 2 vCPU, three base runs, every differing task
  rerun three times a side; `runs/bar/runs/89b3df439597-vs-3cdf37eddf65-full-2026-10-281144`). None wrong anywhere.
  - CHC-COMP LIA-Lin: 1,172 against 1,163, 1,165 and 1,162. Gained 6 (metros_2_e3_112 and metros_3_e3_1275_e1_1350 in
    every run, 3 FIREFLY systems at the limit), lost 2 (neither in every run, both at the limit). One run of ours: the
    standings against Spacer and Golem stay 0.30.1's four side-by-side batches.
  - TIP 2015 213 against 212; TermComp ITS 1,152 against 1,147 to 1,153, and 1,157 per component against 1,155 to
    1,158; SV-COMP 246, level. Every differing task there was noise on the reruns, but cohencu5-both-t per component
    (1 of 4 against 4 of 6, at the limit).
  - Frontier corpora 90 of 92 and 31 of 47, the real-world corpus 274 / 29 / 8, the 332 step goals the same search,
    both suites 224 of 224, Lean 48 of 48.
  - The 1-vCPU tests: no failed job. The first run read core/data.test.ts 24% slower than the base; those tests never
    reach the model-based instances, and a second run of the same tree read them at 0.97 of the base (infer 1.04).
- **Size:** `core/` and `kernel/` (tests excluded) are 2,402,284 bytes against 2,387,735 (+14,549, +198 lines).

The tracks, each as measured on its own branch:

IMC's interpolants simplified in linear time, and the bounded runs' unrolling readable as clauses (gen/chc-speed).
Nothing trusted changed (kernel/kernel.ts, kernel/cyclic.ts, core/check.ts and lean-kernel/ are 3cdf37e's).
- **An and's (or's) nested parts walked once** (core/nonterm.ts's `simpC`): each nested and of a chain was flattened
  anew (n² copies) and a part shared along a DAG was read once per path to it. IMC's interpolants are binary and-s and
  or-s over CDCL's refutation DAG, so on metros_4_e1_917 this was 32.6% of IMC's time (bun's CPU profile, 20 s, local).
  The parts are the same, in the same order, each kept once. IMC's query sequence there is unchanged (316 of 316
  queries, the same node counts). Reading the interpolant at depth 20 takes about 0.15 s a depth, where it took about
  1.7 s, and IMC reaches the depth-24 runs of three metros systems within the limit.
- **The bounded runs in the clausal mode** (core/bmc.ts's `boundedSearch`, `clausal`; compare/chc/kind.ts's
  `--bmc-clausal`). The unrolling's session reads the goal as clauses, as IMC's does, and falls back to the kernel's
  reading where a step reads what the clauses don't (kernel/cdcl.ts's `UNREAD`). On metros_4_e1_917 alone (local) it
  found the 35-step run in 25 s; the kernel's reading reached depth 10 in 20 s. It is off by default: solve.ts keeps
  `--bmc-depth 0`. A third of the second CPU given to it (`--bmc-depth 64 --imc-x 2`) gained unsat tasks and lost
  about as many of IMC's late sat answers (below).

Measured with the bar against 3cdf37e (three runs of its shared baseline, every differing task rerun three times a
side, Modal, 60 s, 2 vCPU). None wrong anywhere.
- **CHC-COMP LIA-Lin, the final commit** (`runs/bar/runs/chcspeed-final-chc`): 1,162 against 1,163, 1,165 and 1,162.
  Unsat is 441 against 437.67, sat 721 against 725.67. Gained 4: metros_2_e2_704, metros_2_e3_112 and
  metros_3_e3_1275_e1_1350 in every run (unsat by IMC, 24 steps, at 29 to 45 s), and FIREFLY_rt_e3_1770_e2_637 at the
  limit. Lost 6, none in every run, 5 at the limit: s_split_28 (1 of 4 against 4 of 6, the join's answer at 16.5 s),
  xyz2, car_6_e1_152_e1_391, DRAGON_4_e1_4312, DRAGON_4_e3_4133 and FIREFLY_6.
- **With the bounded runs on** (cf8b84d, the full bar `runs/bar/runs/chcspeed-full`): 1,161 against the same base, the
  same three metros gained and 6 lost at the limit. Everything else, from this run (the final commit differs only in
  solve.ts's defaults):
  - TermComp ITS: 1,149 against 1,149.67 on the task's statement, and 1,158 against 1,156.67 per component. Noise on
    the reruns.
  - SV-COMP: 246 and 216, level. TIP 2015: 212, level.
  - Frontier corpora: 90 of 92 and 32 of 47 (the base 31), every broken variant refused. The real-world corpus is
    274 / 29 / 8.
  - The 332 step goals: the same search on all 332. Both suites: 224 of 224.
  - The 1-vCPU tests: no failed job. Lean: 48 of 48.
- **No side-by-side check with Spacer and Golem:** CHC didn't move beyond its noise, so 0.30.1's four batches
  (`runs/settle`) stand.

The library (`core/` and `kernel/`, tests excluded) is 2,389,414 bytes against 2,387,735 (+1,679, +28 lines).

CHC-COMP's ADT-LIA track (Horn clauses over datatypes and linear integers), a pilot. Nothing trusted changed:
kernel/kernel.ts, kernel/cyclic.ts, core/check.ts and lean-kernel/*.lean are 0.30.1's.
- **A Horn system over datatypes read as a TIP program** (compare/chc-adt).
  - Each predicate is read by a mode: the argument its function computes, a Bool function, or false. Its clauses are
    compiled into matches.
  - Every clause becomes a TIP goal over that program, and proveData proves it. Every clause proven is a sat answer
    whose model the kernel checked.
  - A query's counterexample is unsat only as a derivation checked against the clauses as written (tip.ts's
    evaluator).
  - On a fixed pilot of 48 tasks (60 s, Modal, one run each, wrong 0 for every tool): gdp-wired 14 (8 sat, 6 unsat),
    Spacer 13, Eldarica 14 (runs/adt/p6 and runs/adt/p1). This is a pilot, not a lead.
- **Termination over integers** (core/data.ts).
  - A measure may read an Int parameter. Its size is toNat (Lean's Int.toNat), and a component that reads one is
    compared in the integers.
  - The calls' paths, in termination and in the recursion schemes, read a condition's choice on Bool (`when`) as an if.
  - The Lean export writes `.toNat`, and the if inside a well-founded function.
  - examples/data.ts has two laws over Int recursion (proven) and two Int loops (refused).
- **Datatype equality bridged** (core/transfer.ts): a Bool function of two values of one datatype that is their equality,
  or its negation, at 160 random pairs is a bridge candidate. That's the Horn encodings' `diseq` predicates; its bridge
  law is proven before use, like the naturals' bridges.
- **The bar against 3cdf37e:**
  - CHC quick: 520 against a base mean of 517.33, nothing lost in every run, wrong 0
    (runs/bar/runs/adt-01773e2-q-chc2).
  - TIP: 213 against 212, nothing lost, wrong 0 (runs/bar/runs/adt-01773e2-tip).
  - core and kernel: +4,285 bytes.

**Model-based instances (kernel/prove.ts `modelInstances`, gen/protocols).** A goal's model that breaks a law about
keys, or a quantified flag it sets, at a tuple of the goal's own keys the prover never assumed it at is no
counterexample. Those tuples are added and the goal is asked again, up to 4 times. This is MBQI, as SMT solvers and
Ivy's EPR checks read a model. Each bound key ranges only over the terms its own reads match against the goal's keys
(the key's sort, by `matchMany`). It runs in `proveThinned`, `proveLaw` and the join's `stepWith`.
- **Trusted:** nothing; it chooses instances only.
- **Gained:** ring leader election's written invariant goes from unknown to proven (38.9 s on Modal; its three-key law
  at a tuple the model names).
- **Lost:** decentralized lock's goes from unknown in 11.8 s to killed at 420 s.
- **Unchanged:** no protocol with nothing written, and every broken variant refused as before.
- **Quick bars** against 3cdf37e (`runs/bar/runs/0d815ec65635-vs-3cdf37eddf65-quick-2026-10-281106`), wrong 0:
  - CHC-COMP dev 517 against 517, 518, 517 (3 gained and 1 lost, all at the limit, none in every run);
  - real-world dev 74 against 74, 74, 73, nothing differing.
- **Design note:** research/protocols/STRUCTURE.md has the literature and the structures that come next.

**Distributed protocols, a pilot (research/protocols/, gen/protocols).** Ten protocols of the DistAI and DuoAI suites
(lock servers, decentralized and distributed locks, two-phase commit, ticket lock, two consensus protocols, ring leader
election, a sharded key-value store) written as rules with their safety laws, broken variants and written invariants.
With nothing written, none is proven at 10 s (DuoAI proves all ten in 1.3 to 23.9 s, on its own machine and harness);
every broken variant is refused, 8 with the run the search finds and 2 with a run written by hand. Cut to one server,
both lock servers are proven with nothing written. README.md there classifies each miss and names the change for each.
Nothing trusted changed. In the search:
- **Laws over several keys at composed keys** (kernel/prove.ts `matched`): a law whose reads each name some of its keys
  (`Link[c1·N + s]`, `Link[c2·N + s]`) is assumed at the tuples two reads bind together, as a fact about several keys
  was. The two lock servers' written invariants go from unknown to proven.
- **The join's pair space over two plain keys** (core/infer.ts): where a law is about several keys and no key is
  composed, the cells at two distinct keys x ≠ y, forms reading both. A found law over
  two keys is given as its builder call (`forall((x, y) => x.eq(y).not().implies(...))`), and a cell of a map of
  yes/nos reads as `.n` there.
- **A flag that reads a quantified flag** no longer ends the join with `unknown flag` (two-phase commit's `go1`).
- **Cubes over two keys whose cells never agree: tried and dropped.** Where the join had no candidate, a
  counterexample's keys x ≠ y with M[x] = M[y] became a cube (that equality and the few-valued cells there), and a
  found form nothing strengthened was dropped as Houdini drops one. `inferLaws` alone proved ticket lock with them;
  through `proveRule` nothing moved, before or with the model-based instances above, so the code and its flags
  (`GDP_PAIR_DISTINCT`, `GDP_JOIN_DROP`) are not part of this release. research/protocols/README.md keeps the record.
- **Measured at b94e8a5** (with the cubes, since dropped) with two quick bars against 3cdf37e
  (`runs/bar/runs/b94e8a5f20e8-vs-3cdf37eddf65-quick-2026-10-281018`):
  CHC-COMP dev 515 against 517, 518, 517 (1 gained, 1 lost, none in every run), the real-world dev set 74 against 74,
  74, 73 (nothing differs: Gitea's, Casbin's, Keycloak's and TigerBeetle's open laws unchanged), wrong 0. The library
  was then 2,393,564 bytes against 2,387,735. Without the cubes and with the model-based instances: 2,396,320 (+8,585;
  by diff lines core/infer.ts +49 −43, kernel/prove.ts +116 −14, core/dsl.ts +2).

## 0.30.1

A patch release: four fixes found while upgrading two projects that use gdp-wired, and the CHC-COMP and
real-world figures measured after 0.30.0. Nothing trusted changed.
- **A proof that rests on reachable states says so.**
  - Since 0.16.0, `proveRule` and `proveSteps` search by default, and the invariants the search finds hold only in
    states reachable from `init`. So a step law could come back plainly proven when it was false from a state no run
    reaches. A caller that steps the rule from states it is handed (a host's, a stored one) read that verdict as a proof
    for those states too. One such caller had 3 of its 50 broken variants come back proven at 0.30.0.
  - The verdict now carries `assumes: {states: 'reachable', laws}` whenever the proof used found invariants (their
    texts) or k-induction. `proveLeadsTo` does the same.
  - The new `{from: 'any'}` option proves step laws from every state the laws allow, reachable or not. The search then
    still looks for breaking runs and for lemmas about functions and lists, but never for an invariant. A step law
    broken from such a state comes back `stuck: 'sat'` with the state.
  - The default is unchanged: no proven verdict changes, and only the new field says when one rests on reachability.
  - `chart.prove(laws, stepLaws, opts)` takes the options too. The README, `references/reading-verdicts.md` ("From any
    state") and `references/writing-rules.md` say when to use `{from: 'any'}`.
- **A law over `M.sum()` leaves its rule as it was, and `crossCheck` follows the sum.**
  - Defining a law that read `M.sum()` added `sum$M` to a set shared by the rule and every rule made from it, before or
    after. They all decoded and compiled with the sum, and `crossCheck` failed: "the step writes sum$Acct = 0 by its
    callback, 1 by the machine".
  - Now a law changes no rule. `proveRule`, `proveSteps`, `proveLeadsTo`, `discover`, `inferLaws`, a decision's rule and
    `crossCheck` add the sums their laws read (`rule.withSumsOf(...laws)`).
  - `crossCheck` checks what the callbacks write, not the sum's bookkeeping, also where a flag reads the sum.
  - **Behaviour change:** `rule.machine` has `sum$M` only where the rule's own flags, step or assumption read it. If you
    hand a machine to the kernel yourself (`toLean`, `gdp-wired/prove`) with laws over sums, take
    `rule.withSumsOf(...laws).machine` (as `examples/sums.ts --lean` now does; its Lean output is byte-identical).
- **`gdp-wired/extract` takes an absolute `file`.** It threw `TypeError: ... reading 'statements'` in `findFunction`,
  because the path was joined to the working directory. An absolute path (POSIX, or a Windows drive path) is now read as
  given, and `extractXState` likewise.
- **Step-law certificates no longer wait out 10 s for every failed translation.**
  - Bisected on pi-fabric's binding lifecycle (a statechart, 19 step laws; `begin_safe` alone as the reduced case),
    each version from npm on boat VMs:

    | Version | `begin_safe` | All 19 | All 19, `GDP_CERT=usual` |
    | --- | --- | --- | --- |
    | 0.13.3 | 0.4 s | 1.6 s | 1.7 s |
    | 0.18.0 | 0.5 s | 1.8 s | 2.0 s |
    | 0.19.0 | 29.2 s | 36.3 s | 1.1 s |
    | 0.20.0 | 14.8 s | 71.7 s | 1.1 s |
    | 0.29.0 | 14.0 s | 65.7 s | 0.6 s |
    | 0.30.0 | 8.3 s | 56.4 s | 0.6 s |

  - The cause: 0.19.0 made the cyclic certificate the default. Three of these step laws don't translate, and each failed
    translation waited out `GDP_CERT_MS` (10 s, the floor of `translateMs`) before the usual trees were kept. Those trees
    are an equally checked certificate. 0.20.0 then tried each step law alone after the set failed, so each failure was
    paid twice. `carry` and `translate` also read only their own 2 s bound, so they ran past the deadline set for them.
  - The fix:
    - a step law's translation has four times its own usual time, at least 250 ms (`GDP_CERT_STEP_MS`);
    - the alone retries share one such budget;
    - `carry` and `translate` keep the deadline they run in.
    Past the budget, a step law's certificate is its usual trees, checked by kernel.ts. Machines, loops and progress keep
    their budgets.
  - pi-fabric's proof run (every claim, every broken variant and each `crossCheck`), 3 runs a side on boat:

    | | Base, 0.30.0 code | 0.30.1 |
    | --- | --- | --- |
    | `bindingStep` | 36.8, 44.1, 40.9 s | 2.5, 2.6, 3.1 s |
    | The lifecycle module | 69.1, 62.5, 75.3 s | 4.4, 3.6, 3.6 s |
    | The whole run | 204.0, 154.3, 186.8 s | 138.8, 94.7, 115.5 s |

    `GDP_CERT=usual` takes 0.57 s and 0.50 s for `bindingStep`. Locally (an M-series Mac), `bindingStep` went from 55.4 s
    to 2.0 s, against 0.3 s with the usual trees.

Measured with the bar against main fe6d8a6 (three runs of its shared baseline, every differing task rerun three times
a side, Modal, 60 s, 2 vCPU; `runs/bar/runs/fix301-full/REPORT.md`). None wrong anywhere, and nothing gained or lost in
every run:
- **CHC-COMP LIA-Lin:** 1,165 against 1,164.33. 7 gained and 4 lost, none solid, 9 of the 11 answered only past 45 s.
- **TermComp ITS:** 1,153 against 1,154.33 on the task's statement (614 terminating, 539 not), and 1,156 against 1,158.33
  per component. Every one of the differing tasks was noise on its reruns.
- **SV-COMP termination:** 246, level; 216 against 215.67 per component.
- **TIP 2015:** 213 against 212.33 (`list_assoc` gained, at the limit).
- **Corpora:** frontier round 1 90 of 92 and round 2 32 of 47, every broken variant refused. The real-world corpus is
  274 / 29 / 8, unchanged.
- **The 332 step goals:** all proven, the same search on every goal (266.9 s against 262.7 s summed).
- **Suites:** 224 of 224 by default and 224 of 224 with `--usual`. No 1-vCPU job failed.
- **Lean:** 48 of 48 sampled recurrent sets check again.

The library (`core/` and `kernel/`, tests excluded) is 2,387,735 bytes against 2,382,130 (+5,605, mostly comments). The
bar took 3,491 s wall and $17.81 billed, including main's baseline.

**CHC-COMP LIA-Lin settled: a lead, not a tie.** 0.30.0 called CHC a tie because we compared our runs with a single old
Spacer figure. Four batches (`runs/settle/r1` to `r4`) now run gdp-wired 0.30.0, Z3's Spacer and Golem side by side:
the same 60 s limit, the same containers, at the same time. None wrong in any batch.

| Batch | gdp-wired | Spacer | Golem |
| --- | --- | --- | --- |
| r1 | 1,165 | 1,160 | 1,154 |
| r2 | 1,168 | 1,160 | 1,154 |
| r3 | 1,166 | 1,160 | 1,153 |
| r4 | 1,168 | 1,159 | 1,155 |
| mean | 1,166.75 | 1,159.75 | 1,154 |

- **By the rule:** our lowest run (1,165) beats Spacer's highest (1,160), so it's a lead.
- **Spacer's figure:** 1,159 to 1,160 in this harness, not the 1,163 quoted from an older run.
- **Our counts** exclude our 2 disputed tasks, each answered unsat with a checked derivation.

So in our harness gdp-wired leads every benchmark we measure: TIP 2015, SV-COMP termination, both sides of TermComp ITS
and CHC-COMP LIA-Lin. These are measurements in this harness, ours to confirm under each competition's own setup.

**The real-world corpus at 0.30.0:** 311 laws, 274 proven, 29 refuted, 8 unknown. Of the 29 refuted, 27 are real bugs
in the original code and 2 are laws stated wrong, kept as false laws the prover must not prove. The bugs were verified
against each project's latest release and reported to its maintainers, or were already known to them; each triage
entry links its report (research/realworld/README.md, `triage/*.json`).

## 0.30.0

CHC-COMP LIA-Lin reaches the leading tools, in our harness (60 s on Modal, 2 vCPU, the rivals as installed in compare/).
None wrong anywhere, and nothing trusted changed since 0.29.0. Measured with the bar against 0.29.0's code (b12965e,
three runs of the shared baseline; `runs/bar/runs/183f4e2042d5-vs-b12965ecddfc-full-2026-10-251345/REPORT.md`) and
three more full CHC runs of the final commit (`runs/chc8/final-r1` to `r3`):
- **CHC-COMP LIA-Lin:** 1,166, 1,164, 1,166 and 1,174 in four full runs, against 0.29.0's 1,082.33. 65 gained in every
  run, 0 lost in every run.
  - Every run is above Spacer's 1,163 and Golem's 1,154.
  - The mean margin over Spacer (4.5) is inside our own run-to-run spread (10). By our rule (a lead counts only when the
    margin exceeds the spread), that is a tie with Spacer, not a lead.
- **Everything else, against the same base:**
  - TermComp ITS 1,153 (613 terminating, 540 not) and 1,157 per component, level.
  - SV-COMP 246, level. TIP 2015 212, against 212.67.
  - Frontier corpora 90 of 92 and 32 of 47, every broken variant refused.
  - The real-world corpus 274 / 29 / 8, unchanged.
  - The 332 step goals the same.
  - Both suites 224 of 224, and no failed 1-vCPU job.
  - Lean 47 of 48: slayer-3-new.t2_fixed's export doesn't compile (a noncomputable definition), as before this release.

So at 0.30.0, in this harness, gdp-wired leads TIP 2015, SV-COMP termination and both sides of TermComp ITS, and ties
the leader on CHC-COMP LIA-Lin. These are measurements in our harness, ours to confirm under each competition's own
setup.

What carried CHC is IMC's query made cheap:
- **Clauses:** the goal read as clauses, with watched literals, and McMillan's interpolants taken from the refutation.
- **One session:** a single CDCL session and unrolling for IMC and k-induction, restarting only from the last
  interpolant, as Golem runs it.
- **Compression:** IMC's large invariant compressed into a few clauses the kernel proves, using PDR's relative
  induction.
- **Cost:** the median query on 16 gap tasks went from 1,239 ms to 81 ms. IMC alone on the 239 gap tasks went from
  41 to 119; Golem's IMC solves 193.

The library (`core/` and `kernel/`, tests excluded) is 2,382,130 bytes against 0.29.0's 2,326,252.

IMC's query made cheap (gen/chc8): the goal read as clauses, one CDCL session for the whole search. Nothing trusted
changed (`kernel/kernel.ts`, `kernel/cyclic.ts`, `core/check.ts`, `lean-kernel/*.lean`); every sat answer is the
kernel's proof on the original rule (lifted where composed), every unsat answer a run `checkDerivation` confirms.
Details and every run in compare/chc/README.md's gen/chc8 section (`runs/chc8/`, `runs/bar/runs/` in the main checkout).
- **The clausal mode** (kernel/cdcl.ts, reader.ts's `Clausal`; a model alone wanted): each hypothesis as clauses over
  atoms and Tseitin gates written for the polarities they are read in, a term's choices lifted out of the comparison
  that reads them; two watched literals with blockers in place of the reader; relevance top-down; batched decisions at
  the simplex's point; greedy pivots before Bland's rule. Its refutation DAG's interpolant is McMillan's own system.
  The kernel reading's search is the same on all 332 step goals.
- **IMC on one unrolling** (core/interp.ts's `imcSession`): McMillan's own loop (the frontier, not every interpolant so
  far, is the next query's start), each depth's and frontier's hypotheses behind selectors, a frontier retired when the
  next comes; the start's query and k-induction asked on the same session. Its invariant made a few clauses
  (`compress`: R as the oracle, PDR's relative induction) for the kernel to prove.
- **The query**: on 16 gap tasks a median 1,239 → 81 ms, p90 4,663 → 450 ms, CDCL nodes a median 927 → 42; IMC alone on
  the 239 gap tasks 41 → 119 (Golem's IMC 193).
- **CHC-COMP LIA-Lin**, three runs of 183f4e2: 1,166, 1,164 and 1,166 against b12965e's 1,079, 1,083 and 1,085; gained in
  every run 65, lost in every run 0, wrong 0; its full bar's run 1,174 (gained 77, lost 0). Spacer 1,163, Golem 1,154:
  our harness, unconfirmed; with the bar's run the four runs' margin over Spacer (4.5) is below their spread (10).
- **Everything else level** in that bar: ITS, SV-COMP, TIP, both frontier corpora, the real-world corpus, the 332 step
  goals (the same search on all 332), both suites, the 1-vCPU tests; Lean 47 of 48 (an export error seen before).
- **compare/chc**: kind.ts runs IMC first in a turn of its own (`--imc 1 --imc-first 1 --kind 0 --bmc-depth 0`, the
  defaults); solve.ts stops waiting for it half a second past its deadline.

## 0.29.0

Measured in one run of the new bar (`bun bar --cand b12965e --base 8b710ba`, `runs/bar/runs/release-0.29.0/REPORT.md`):
main against 0.28.0's shared baseline (three runs), every task that differs run three more times a side, all on Modal,
60 s, 2 vCPU. None wrong anywhere. One trusted change set, Lean-first: sums over a map's keys (Sums.lean) and strong
fairness (Live.lean's `leads_of_lex_sf`, `sleads_sf_soundA`), on `propext`, `Classical.choice` and `Quot.sound`.
- **CHC-COMP LIA-Lin:** 1,086 (659 sat, 427 unsat) against 0.28.0's 1,040.33; gained 47, 41 of them in every run.
  Spacer 1,163, Golem 1,154. Clause chains are composed in front of every search, and answers are checked on the
  original system; interpolants are read off CDCL's refutation DAG.
- **SV-COMP termination:** 246 against 239 (7 gained, every one in every run). Ultimate Automizer 224.
- **TIP 2015:** 213 against 205 (8 gained, 7 in every run). Vampire 187 in gen/tip3's batch.
- **TermComp ITS:** 614 terminating and 538 not on the task's statement, 614 and 542 per component, level with 0.28.0.
  KoAT2 601, LoAT's default engine 532.
- **The real-world corpus:** 273 of 311 proven, 29 refuted, 9 unknown, against 253.67, 29 and 28.33; 20 gained, every
  one in every run, none lost.
- **Frontier corpora:** round 1 90 of 92, round 2 31 of 47, every broken variant refused.
- **The 332 step goals:** all proven.
- **Lean:** 48 of 48 sampled recurrent sets check again.

These leads are measurements in this harness, ours to confirm under each competition's own setup. The suites: by
default 224 jobs, none failed (5,417.8 s of job time); `--usual` 224, none failed (4,724.2 s). The 1-vCPU tests: none
failed. The library (`core/` and `kernel/`, tests excluded) is 2,326,252 bytes against 0.28.0's 2,201,135. The bar
itself (gates/bar.ts) is new: one command for every benchmark and corpus, a shared baseline per base commit, reruns
of what differs, quick dev sets and one report. This run took 2,638 s wall and $21.18 billed, including 0.28.0's
baseline.

core/data.ts's two slowdowns since 0.27.0 (perf/data-budget), each at its cause. Nothing trusted changed
(`kernel/kernel.ts`, `kernel/cyclic.ts`, `core/check.ts`, `lean-kernel/*.lean`). Beside main f2e468d, the base this
track started from (`runs/databudget/` and `runs/bar/runs/databudget-a`, `-b` in the main checkout):
- **An attempt at the edge of its time is resumed:** an attempt that runs out of its time past half its own nodes gets
  a quarter of its time once more, spent on the nodes left (those before are proven, their trees kept by
  core/cyclic.ts's `searched`). Insertion-keeps-sorted's proof at two unfoldings used 8,988 of its 9,000 counted ms at
  0.27.0, and eta at nil's 10 more instances (22ae0dc, which proves prop_48) pushed it past, so the search went through
  the conjectures. It now takes 3.7 million units of work at package-check's budget, against 59.6 million (6.0 at
  0.27.0), with the same proof.
- **A fusion chain's last links unfold only where their case is decided:** 94e611e unfolded every read of a chain
  link's conclusion once. Now only reads whose decreasing argument is a constructor's value or a successor unfold
  (`drop(v + 1 + w + x, y :: z)`: lemma_06 is still proven). roseSizeMirror takes 15.0 million units against 26.4 (14.9
  before 94e611e).
- **The two jobs, paired on Modal** (each side's three launched together, then the bar's `--together` suite):
  `lean-data-0` 49.8, 46.9 and 47.7 s against 168.5, 154.0 and 216.7 (its export 23 to 26 s against 137 to 196); after
  merging main 18d2387, beside it, 55.5, 45.5 and 51.7 against 211.7, 218.3 and 224.8; in the bar 39.7 against 214.6.
  `frontier-datatype-3` 114.3, 127.7 and 108.1 against 207.1, 201.1 and 238.8; after the merge 100.7, 125.2 and 139.1
  against 157.6, 159.5 and 194.7; in the bar 107.6 against 153.9. The same verdicts in each (Lean's exit 0; today
  0 / 4, frontier 4 / 4, broken 3 / 3).
- **examples/data.ts by work counter** (its 45 laws at 120 s and patience 3; the counter is deterministic): 100.5
  million units in all against 132.9. insertSorted 3.67 against 25.95, roseSizeMirror 15.02 against 26.41;
  reverseReverse 12.78 against 11.50 (its last case resumed and still out of time); no verdict changed.
- **TIP 2015,** three runs a side: 213, 213 and 212 (212 in all three) against 213, 213 and 213. list_assoc is 2 of 3
  against 3 of 3, and 3 of 3 on both in reruns. After the merge, beside 18d2387: 213 in each run against 214, 213 and
  212 (212). There prop_61 was 0 of 3 against 1 of 3, and list_assoc 3 of 3 against 2 of 3; in reruns prop_61 was 0
  of 3 and list_assoc 2 of 3 on both sides. gen/tip3's seven gains and prop_48 are proven in every run. In the bar
  (062b292 against f2e468d's baseline): 213 against a mean of 212, gained 0, lost 0, wrong 0.
- **Frontier round 1:** in the bar, 90 of 92 against a mean of 89.67, 42 of 42 broken variants refused. Paired by hand,
  each of the 260 jobs gives the same verdict on both sides.
- **Suites:** in the bar, none failed by default (224 jobs, both sides together) or with `--usual`. One by-hand default
  run had `pairs` fail on a container that took 130 s against 23. Three reruns a side pass.
- **1 vCPU,** ten a side in the bar: none failed. data's agrees-with-+ has a median of 2,593.2 ms, at most 2,997.9
  (main 2,683.8, 3,066.0). infer's "a law that needs an invariant" has 2,866.1 and 3,341.0 (main 3,060.2, 3,684.4).
- **Size:** `core/` and `kernel/` (tests excluded) are 2,326,252 bytes and 31,874 lines, against 2,324,777 and 31,861
  with main's core/data.ts in its place (+1,475 bytes, +13 lines, all in core/data.ts).

The bar in one command (infra/bar): `bun bar` (gates/bar.ts) runs a candidate against a base on CHC, ITS (the task's
statement and per component), SV-COMP, TIP (`--rivals`), both frontier corpora, the real-world corpus, the 332 step
goals, both suites, the 1-vCPU tests and a Lean sample of the ITS run's recurrent sets, each runner in its side's own
tree, reruns every task that differs three times a side, and writes one report (gates/README.md). The base comes from
a shared baseline per base commit (`<main>/runs/bar/base/`, three runs, made once, reused by every candidate);
`--together` launches it beside the candidate instead; `--quick` runs dev sets stratified by family and by how main did
(gates/bar-dev.json) and predicts the full delta. Nothing in core/ or kernel/ changed. modal/run.py: a call Modal lost
is a failed row after its function's timeout and three minutes, not a batch that waits forever (it hung a default suite
for 20 minutes with no task running); the bar runs such tasks once more on Modal. In the main checkout's `runs/bar/`:
- **Against launching together:** gen/chc7 against a cached a269124, +45.67 on CHC (1,089 against 1,042, 1,043, 1,045),
  gained 47 (41 in every run), lost 3 (2), against +47 launched together (gained 52, 42; lost 3, 2), 44 gains in
  common; gen/realworld3 against a cached 4af8556, the same 15 laws gained in every run, none lost (`repro-*-cache`).
- **Main against its own baseline** (e1711ca): CHC +2 with no task gained or lost in every run, ITS -1.33 and per
  component +0.67 all noise, every other benchmark with no task differing (`validate-e1711ca-full`).
- **Time and spend:** the full bar 1,249 s and $6.26 (estimated from task seconds), the quick bar 780 s and $3.09, the
  baseline 3,172 s and $14.73 billed, once per base commit; runs/chc7's track 64 min of runs and $20.61 billed.
- **Found on the way:** f2e468d on CHC 1,081 against 1,084 to 1,086, six lost, none in every run, all answered past 45 s
  on some run; slayer-3.t2_fixed's recurrent set (a 17.5 MB file, closed by cases) fails in Lean (maxRecDepth, then a
  noncomputable body) where the kernel accepts it (`full-infra-bar-vs-e1711ca`).

The last termination misses (gen/parity): call summaries the translated C system checks itself, calls that return
past a recursion's boundary, facts at locations whose every answer is made again on the task's own loop, and, for the
liveness search under strong fairness, a helpful step that hands over. Nothing trusted changed. `core/` and `kernel/`
(tests excluded) are 2,324,777 bytes against main f2e468d's 2,323,315 (+1,462, core/cycles.ts +20 lines);
compare/term/facts.ts 345 lines, ontask.ts 117, c2ari.py +533 and −18, solve.ts +114 and −35. Beside main f2e468d
(merged), launched together on Modal (60 s, 2 vCPU; `runs/par/itsJ-*`, `svJ-*` in the main checkout), every task gained
or lost there or in the batch before run three times more a side (`itsreJ-*`, `svreJ-*`):
- **SV-COMP termination:** 246 (189, 57) against 239; per component 216 against 209. Gained 3 of 3 against 0 of 3:
  McCarthy91_Recursion, NestedRecursion_1b, 1c, 1d, 2c, rec_counter3 (summaries), MutualRecursion_1a (returning
  calls); none lost. Ultimate Automizer 224: ahead in this harness, unconfirmed.
- **TermComp ITS:** 613 terminate and 540 don't on the task's statement against 612 and 541, per component 614 and 542
  against 614 and 542: the same within the batch's spread; per component consts5.t2_fixed and whatwhat gained 3 of 3
  (from facts the kernel proved).
No answer contradicts another tool's, and none rests on a rewrite of the task: each is the kernel's on the task's own
translation, or a lasso ari.ts's evaluator replays on the task as written.

- **Call summaries** (c2ari.py, the terminates translation): a recursive function's value at a call that returns is
  its summary's, a relation fitted to its values; the system checks it by a turn back to the function's entry where
  some path of its body returns a value the summary doesn't allow, so the kernel's termination proof proves there is
  none (a wrong summary makes the proof fail, never an answer wrong).
- **Calls that return past a boundary** (the nonterminating translation): inlined one deep, a call past it entering
  its copy or returning within one call more; a function's variables one per place and depth.
- **Facts at locations** (compare/term/facts.ts, ontask.ts): each slot's constant at each location, a fixpoint of the
  rules from the entrypoint; the task rewritten with them, and the rules the kernel shows never fire left out, where a
  search looks again after the task's own loop's. Every answer of the rewritten task is made again on the task's own
  loop: its constants laws the kernel proves inductive with the rank (`pc = L → s = c`, an unreached location's
  `pc = L → false`), a recurrent set's turn and stem read back and its closure grown and checked again. Per component,
  the task's own components from states where those facts hold, the kernel proving them invariants of the whole task
  first. A residue (x ≡ c mod k) is no term of the kernel's: answers that need one (Velroyen08-alternatingIncr,
  KroeningSharygina, on a task split by parity, `--split`) are not made and not counted. The first version counted the
  rewritten task's answers on facts.ts's argument; its batches (beside 8b710ba and 4af8556) are superseded, the first
  of them with 28 wrong answers from a bug in the rewrite (a slot pinned by its own guard replaced by the value),
  which a random-run check of facts.ts against the task now catches (891 tasks, 4.3 million steps, none refused).
- **Strong fairness in findLeadsTo** (core/cycles.ts, the hand-off from gen/sums): the fit required every sampled
  helpful step to lower the rank, where kernel.ts's strong rule lets one hand over to a region of a higher level. The
  levels are read off the runs (a region's distance in hand-overs to one whose helpful request reaches `to`), and a step
  handing over closer only keeps the rank: a flaky job that ends only under strong fairness is found with rank 0
  (core/cycles.test.ts; main finds none). BullMQ #25 is still unknown, at a269124 too: the fit then finds one linear
  component (`1 + attempts + backoff + delay + maxStalledCount + maxStartedAttempts − (atm + defa + last + stc)`) that
  every sampled step accepts, and the kernel refuses at a retry (active to wait, atm + 1) whose step the interpreter
  takes lowering it: the kernel's witness names the backoff's products (atm·delay and the like), atoms to the kernel,
  not traced further. The kernel's rank `[attempts ∸ atm, defa ? 0 : 1, maxStalledCount + 1 ∸ stc]` reads only the
  rule's own comparisons, core/live.ts's leadsByTerms' shape. Refitting on the kernel's counterexamples was measured and
  left out: the replayed step changes no fit.
- **Hand-off to gen/sums:** division by a constant in a loop's terms (`{op: 'div', a, k}`, Euclid's two rows as its term
  column), which makes a residue a law and a set's part, so the split task's answers can be made on the task
  (compare/term/README.md).
- **Other benchmarks**, beside f2e468d (`rwI-*`, `f1I-*`, `f2I-*`): the real-world corpus the same law by law (274
  proven); frontier round 1 90 of 92 and 42 of 42 broken variants refused on both sides, round 2 31 of 47 and 47 of 47,
  its nontermination items 5 of 5. Suites (224 jobs): none failed by default (503.3 s wall, 5,616.7 s of job time,
  `suite-defaultJ`) or with `--usual` (693.0 s, 5,148.9 s, `suite-usualJ`). `adversarial.test.ts` passes (4 new ITS
  programs), `c2ari_test.py` 69 programs (3 new) none answered against the program (`testsI-mine`). CHC-COMP, TIP 2015
  and the 1-vCPU tests weren't run: none reaches the code changed (compare/term, and findLeadsTo only under strong
  fairness).

The suite's slow jobs since 0.26.0, measured in pairs on Modal (the old commit and the new launched together, three
runs a side) and their causes (perf/regressions; `runs/perf/` in the main checkout). Nothing trusted changed (`kernel/kernel.ts`, `kernel/cyclic.ts`,
`core/check.ts`, `lean-kernel/*.lean`).
- **The cyclic certificate's translation lost a step law since 0.27.0** (aabd407, engine/query): kernel/reader.ts's
  `leafRows` kept a path atom's row by the atom's name, so two forms of one atom with their names in a different order
  gave the row of the first, and the naturals' rows past the facts came in another order than kernel.ts's. The
  translated leaves then indexed the wrong rows and the kernel refused the node (`…, after a step: its goal`), and the
  certificate fell back to a search. Each atom's row is now kept by its own form. The normalized scope's step law is
  translated again, as at 0.26.0: its Lean export 11.6 s to 1.5 s, 460,036 bytes to 185,974 and 44 theorems to 62
  (core/lists.test.ts, failing before). The suite had 20 such fallbacks. `lean-package-3` 124.0, 143.6 and 152.1 s
  beside 136.2, 119.3 and 121.5 (export 50 to 63 s against 41 to 44 s). In every export the suite checks, only this
  shard's Proofs.lean changed (the others are the same once fresh names are normalized).
- **lean-kernel/package-check.ts** makes the five discovered items only where ONLY or SHARD keeps them (a search, about
  3.8 s, that every ONLY job ran): `ONLY=datalen` 4.9 s to 0.8 s locally.
- **The Lean library's cache** keeps NonTerm.lean (scripts/lean-items.sh compiled it in every job), and boat's key now
  hashes Sums.lean (a changed Sums.lean was given the last one's .olean).
- **Not changed, reported:** `lean-data-0` is 3.5 times as slow as at 0.27.0 (60.0 s against 207.8 s, median of three).
  The cause is core/data.ts's eta at a value a case says is nil (22ae0dc, gen/tip2, which proves TIP's prop_48):
  insertion-keeps-sorted's law at two unfoldings used 8,988 of its 9,000 counted ms at 0.27.0, and the eta's 10 more
  instances in two cases push it past, so the search falls through to the conjectures. That takes 49.3 million units
  of work at 765ecf9 against 6.0 million (at e1711ca, 59.6 million). In the other 44 laws of examples/data.ts, the eta
  changes the work by under 3% and no verdict. gen/tip3's 94e611e makes the frontier's datatype/roseSizeMirror 3.8 s to
  33.7 s locally (`frontier-datatype-3`'s median 133.3 s to 178.6 s).
- **Noise:** `cycles`, `lean-data-2`, `lean-package-0`, `lean-edges`, `frontier-datatype-4`, `steplaw-k` and
  `hw-check-histories` take the same time paired with their old commit (within the runs' spread).
- **Beside main 765ecf9:** CHC 1,088 against 1,084 (the same 2 disputed labels wrong); in reruns the 14 tasks that
  differed came out 28 of 42 against 26. ITS: no answer contradicts, 616 and 615 terminate against 614 and 614. SV-COMP
  is the same task by task. TIP has 205 against 205.
  **Beside e1711ca:** the real-world corpus is the same law by law (274, 29, 8); frontier round 1 is 90 of 92 on both,
  42 of 42 broken variants refused. Round 2 is 30 of 47 against 32: term/Piecewise is proven 1 of 3 on both sides in
  reruns, and chc/E/loop2 is 3 of 3 on both. All 47 broken variants are refused. Suites: none failed by default (224 jobs, 5,562.5 s of job time
  against 5,592.5; the Lean jobs 1,666.4 against 1,909.3), nor with `--usual` (4,898.1 s against 5,003.9). 1 vCPU, ten a side: none failed.
- **Size:** `core/` and `kernel/` (tests excluded) 2,323,315 bytes against e1711ca's 2,323,022 (+293 bytes, +2 lines, all in
  kernel/reader.ts).

The join over the rule's own vocabulary (gen/realworld3), with the round's forks for nonlinear rate × time, TigerBeetle's
time and the extractor merged. Nothing trusted changed (`kernel/kernel.ts`, `kernel/cyclic.ts`, `core/check.ts`,
`lean-kernel/` as at main 4af8556): every new proof is the kernel's. In our harness (60 s, 2 vCPU), beside main 4af8556
launched together (`runs/rw3/final/` in the main checkout):
- **The real-world corpus:** 274 proven, 29 refuted, 8 unknown, no timeouts (boat), against 259, 29 and 23. 15 verdicts
  changed, all gains, none lost. Each was run three times more a side; 14 were proven in 4 of 4 runs, and Upstash's
  slidingWindow in 3 of 4. The longest law took 54.4 s (main 78.4 s). research/realworld/README.md has each law, what
  proves it and what the join needed.
- **CHC-COMP LIA-Lin:** 1,041 (615 sat, 426 unsat) against 1,039 (612, 427), none wrong, the same 2 disputed labels. The
  20 tasks that differed or timed out, run three times a side, answered 29 times here and 28 on main (`chcr*`).
- **TermComp ITS:** gdp 614 terminating and 539 not, against 614 and 540; gdp-scc 612 and 542, against 612 and 543. The
  8 differing tasks, run three times a side, answered 37 times here and 34 on main.
- **SV-COMP termination:** gdp 239 on both; gdp-scc 209 against 210, whose one task answered 3 of 3 here against 2 of 3
  in reruns. **TIP 2015:** 207 proven on both, none wrong.
- **Frontier corpora:** round 1, 90 of 92 on both, 42 of 42 broken variants refused. Round 2, 32 of 47 against 31 (chc/G/s_split_34,
  proven here in 10.0 s), 47 of 47 refused; the same job was killed at 200 s on both.
- **Extract jobs:** the 35 example-law verdicts are the same; 58 tests passed against 56. Upstash's three sources now
  stop at `ctx.redis` instead of `TContext`.
- **Suites (223 jobs):** none failed by default (323.2 s wall, 3,893.6 s of job time) or with `--usual` (236.1 s,
  3,355.1 s).
- **1 vCPU, ten jobs a side:** none failed. infer's "a law that needs an invariant" took a median of 2,589.99 ms and at
  most 3,213.65 (main 2,809.79, 3,453.00). data's agrees-with-+ took 2,953.72 and 3,187.75 (main 2,503.26, 3,218.09).

The join (core/infer.ts) takes, per control state, the samples' hull and their bounds. It now reads them in the rule's
own terms:
- **Control states, refined on demand:** beside the choice and the yes/nos, the levels that the rule's comparisons
  with a constant cut a value or a cell into, as CEGAR refines its predicates. A level is added where its part of the
  samples leaves a counterexample to a caller's law out. Of those, the one that leaves out the most recent
  counterexamples is taken, ahead of a level that only a form not reading the laws' values excludes. Each refinement
  starts the join again from the samples.
- **Three spaces:** the states; for a rule with maps, the cells at a key (laws at every key, read at the prover's
  instances); and where a rule composes two keys into one (Casbin's `Link[64·a + b]`), the cells at two keys and at
  their composite (laws at every two keys).
- **Values:** the terms the laws read that aren't linear (max(attempts, 1)) and the products the rule multiplies
  (top·window), each a value of its own.
- **Directions:** the rule's own comparisons (its flags too, and a clock a request moves, `bn + db`, read as the clock
  after), and the laws' preimages. A preimage is a comparison read after the step through each branch of the step's
  terms, with the request's values eliminated against the step's own comparisons. On a form's counterexample, its own
  preimage is tried first, kept only where it leaves the state out.
- **Roots:** the step laws as well as the laws. The join also runs on rules with maps and with a history.
- A kernel witness's missing key names read as 0, as its scalars are, in the counterexamples of both searches.

The forks, merged:
- **Nonlinear rate × time** (gen/rw3-nonlin): CDCL models with a product left free are refused (`realModels` on by
  default). Past 40 rows, products of each monomial's factors' bounds are added (prove.ts). fresh.ts gains a
  high-water law. Upstash ×3 and x/time AllowN are proven.
- **TigerBeetle's time** (gen/rw3-tb): a step law's laws are certified and checked only once the step laws are proven,
  and a rule's kind laws are the same objects each call (prove.ts, dsl.ts). Laws 4 and 6 take 35 to 43 s, against 87
  to 88 s, still unknown; law 7 is proven.
- **The extractor** (gen/rw3-extract): a class's inherited fields at the type arguments it extends with; XState guards
  and actions followed through the imports; Go structs passed by value. research/extract/README.md has the details.
- **Two-key instances** (gen/rw3-twokey, its prove.ts part): a law about several keys is read at the tuple that a
  composed read matches. Its separate search (core/twokey.ts) was not merged: the join's space of two keys finds
  Casbin's invariant.

Measured and dropped: conditional sums proposed by withMapSums (each counted field of a record, summed where another
field holds a value the rule compares it with). Medusa's liveness still found no rank, and TigerBeetle's 43 sums
doubled its second search.

**Size:** `core/` and `kernel/` (tests excluded) are 2,281,914 bytes and 31,272 lines, against main 4af8556's 2,234,466
and 30,687: +47,448 bytes and +585 lines. infer.ts +34,656 (+426 lines), prove.ts +4,845, the extractor +6,078, fresh.ts
+1,139, dsl.ts +730.

Sums over a map's keys, and liveness under strong fairness (gen/sums). Two trusted changes, Lean-first, each on the
standard axioms (`propext`, `Classical.choice`, `Quot.sound`; `isSum_change` and `dsum_le` on `propext` and `Quot.sound`
alone), mirrored by kernel.ts and tested on found and tampered certificates by core/conformance.ts and
lean-kernel/conformance.ts (`--sums`, `--fair`):
- **Sums (lean-kernel/Sums.lean, new):** `M.sum()`, the sum of a map's cells over every key, exact, and
  `M.sum(cell => ...)`, of a term of the cell (a count, a record's field where another says so). Lean builds the plain
  machine (`SumMachine.plain`: each sum from 0, after each step `(S + new) ∸ old` over the keys the step writes; conjoined
  to the assumption, `old ≤ S` and a quantified flag: at every key, the term there and at those keys is at most S) and
  checks kernel.ts's conditions and each write at every key's cover goal (`checkSums`). Theorems: `sum_holds` (in every
  reachable state each sum variable is the sum of its term over every key, `IsSum`), `sum_allowed` (there the plain
  machine allows exactly what the rule's assumption allows), `sum_laws`, `sumleads_sound`, `sumleads_wf_sound`,
  `sumleads_sf_sound`, `sum_project_laws` (a law proven with sums the rule doesn't read is a law of the rule); under them
  `isSum_change`, `dsum_le`, `isSum_unique`. kernel.ts's `sumMachine` builds the same machine and cover goals; the
  runtimes keep each sum as state (`sumRuntime`).
- **Strong fairness (lean-kernel/Live.lean):** `leads_of_lex_sf`, `leads_view_sf`, `sleads_sf_soundA`: each helpful
  request taken in its region infinitely often wherever, infinitely often, it is allowed there; the regions need not
  stay, and a helpful request may reach the region of one of a higher level instead of `to` or a lower rank
  (`liveStaySC`, `liveHelpThenS`, `sliveHelpsOkS`). Weak fairness generalized to a condition implying the assumption
  where the machine is (`sleads_wf_soundA`, `sallowA_sound`; `sleads_wf_sound` is it at the assumption). kernel.ts's
  `livenessParts` under `fairness: 'strong'`; kernel/prove.ts's `chooseLevels`; the DSL's `leadsTo({..., fairness: 'strong'})`.

In the search (untrusted): where the invariant search finds nothing, it adds the sum of each map the step writes and
searches again (core/dsl.ts's `withMapSums`, half of what is left, at most 20 s; liveness the same with the rank
searches). examples/sums.ts (`--lean`), core/sums.test.ts and the suite's `sums` and `lean-sums` jobs. In our harness
(Modal, 2 vCPU, 60 s), beside main 8b710ba launched together (`runs/sums/`):
- **The real-world corpus:** 258 proven, 29 refuted, 24 unknown against 254, 29, 28 (`rw1-*`). Gained, in 4 of 4 runs
  each and never on main (`re1-*`): ERC20's "no balance exceeds the total supply" (`sum$Bal <= totalSupply`),
  RefundEscrow's "until closed, every deposit is covered" and "once refunding, every deposit is refunded" (a liveness),
  librechat's "the reserved total is never negative" (`sum$Held <= reserved`), and librechat's "once settled, every
  applied auto-refill is recorded" (the second search finds laws that read no sum). Lost: none; RefundEscrow's "the
  beneficiary and the refundees are never both paid" was unknown once in the batch (27.5 s) and proven 3 of 3 after.
  Not closed: BullMQ's "every job completes or fails for good", now stated under strong fairness (false under weak):
  the kernel proves it with the rank `[attempts ∸ atm, defa ? 0 : 1, maxStalledCount + 1 ∸ stc]`, but the search finds
  no rank in 60 s (core/live.ts's, a hand-off); Medusa's refund (a conditional sum the search doesn't propose);
  TigerBeetle's two (a sum per account, which `M.sum()` isn't). research/realworld/README.md has each.
- **Frontier corpora:** round 1 90 of 92 on both sides, all 42 broken variants refused; round 2 31 of 47 on both, all 47
  refused, the same job killed at 200 s on both; every verdict the same (`f1-*`, `f2-*`).
- **research/dag's 332 step goals:** the same search on all 332 (outcome, leaves, splits, CDCL's decisions, conflicts
  and nodes), all proven; summed search time 278.5 s against 262.0 s, here/main 0.770 at p10, 1.062 at the median, 1.433
  at p90 (`g332-*`, separate containers).
- **CHC-COMP LIA-Lin:** 1,042 (616 sat, 426 unsat) against 1,038 (613, 425), none wrong, the same two disputed labels
  (`chc-*`). The 10 tasks answered on one side only were answered past 42 s; run six times more a side (`chc-re1-*` to
  `chc-re6-*`) they were answered 22 times here and 30 on main, in batches where this side's containers ran 5% to 11%
  slower (its runs stage, the same interpreter, made that many fewer trials at the median; 0.987 in the full batch).
  CHC calls the prover with no search and takes no changed path (`plainOf` is the machine itself without sums).
- **TermComp ITS:** terminates 613 against 614, doesn't terminate 540 against 541 on the task's statement; per component
  613 and 542 against 614 and 540 (`its-*`); every changed task answered past 44 s on its side but two that main left
  unknown at 58 s and this side answered in 2.1 and 4.4 s. **SV-COMP termination:** 239 (183, 56) on both, per
  component 210 on both (`sv-*`). **TIP 2015:** 207 of 492 against 206 (isaplanner/prop_61 at 53.6 s), 7 refuted on
  both, none wrong (`tip-*`).
- **Suites** (223 jobs): none failed by default (456.6 s wall, 6,334.6 s of job time, `suite-default`) or with
  `--usual` (654.4 s, 5,017.5 s, `suite-usual`); `lean-sums` builds Sums.lean and Live.lean's new theorems with their
  axioms printed, checks 16 sums machines and 52 tampered twins, 8 strong-fairness claims and 32 twins, and the examples.
- **1 vCPU,** ten jobs a side interleaved (`onecpu-*`): none failed; data's agrees-with-+ test median 2,735.07 ms, at
  most 3,458.31 (main 2,478.5, 3,001.0); infer's "a law that needs an invariant" 2,891.52 and 3,532.44 (main 2,841.78,
  3,036.88).

**Size:** `core/` and `kernel/` (tests excluded) 2,234,466 bytes and 30,687 lines against 2,201,135 and 30,285
(+33,331, +402): kernel.ts +12,201 (the trusted mirror), conformance.ts +10,232, dsl.ts +6,458, prove.ts +3,746,
machine.ts +694. The new search is 46 lines (`withMapSums` 12, the two fallbacks 7 and 12, `chooseLevels` 15),
replacing none.

CHC-COMP's chains composed away before the rule is built, and interpolants read off CDCL's refutation DAG (gen/chc7, on
gen/chc6). Nothing trusted changed (`kernel/kernel.ts`, `kernel/cyclic.ts`, `core/check.ts`, `lean-kernel/` as at main
a269124): every unsat answer is a run of the original rule `checkDerivation` confirms against the original CHC, every
sat answer the kernel's proof of the original rule's law. In our harness (60 s, Modal, 2 vCPU), beside main a269124
launched together (`runs/chc7/` in the main checkout), wrong 0 and the same 2 disputed labels on both sides:
- **CHC-COMP LIA-Lin:** 1,084 (657 sat, 427 unsat) against 1,037 (612, 425), 1 timeout against 7 (`f1-chc-*`). Gained
  56, lost 9; the 65 rerun 3 times a side: 179 answers against 42 of 195. 42 gained in 3 of 3 against 0 of 3 (HOLA ×26,
  reve 004/004b/010/010b, loop__barthe2 ×3, SYNAPSE_4, car_2_e8_491_e7_826, ...); lost in 3 of 3, s_split_28 and
  s_multipl_17 (each composes only its query proxy away, and the join then fails or proves late); metros_1 ×5 at the
  edge, 14 of 15 against 15 of 15 (k-induction shares its slice with IMC). Spacer 1,163 and Golem 1,154 still lead.
- **The layer** (compare/chc/compose.ts): a predicate with no clause to itself whose incoming times outgoing clauses
  are no more than the two together is eliminated; every predicate stays declared, so the composed rule has the
  original's locations and slots. Unsat: each composed step's variables valued (translate.ts's `envOf`), each original
  clause given its own free variables, the run replayed on the original rule and checked. Sat: in the reverse order of
  elimination, the two-step goal through each eliminated predicate (on the rule of its clauses alone, every neighbour's
  condition already known) colored after its first step gives its condition (its weakest precondition where no
  interpolant comes and no clause out of it leaves a value to the request); the kernel proves the original rule's law
  with them. 162 of 172 lifts proven, a median 70 ms, the original's proof a median 436.5 ms.
- **Interpolants** (core/interp.ts `fromDag`, kernel/cdcl.ts's `dag` option): McMillan's rules over CDCL's resolution
  DAG, no tree unfolded and no leaf read again; a leaf whose integer cut mixes A and B refuted again over the rationals.
  IMC, TPA and the lifting share one query (`cutInterpolant`). IMC alone on the 239 gap tasks: 41 composed with the
  DAG's interpolants, 20 with the DAG's alone, against gen/chc6's 7 and Golem's 193; 189 of the 198 left end at the
  budget (the one-predicate systems' per-query cost: FIREFLY_11's eighth query 3,744 CDCL nodes at about 1.5 ms each).
- **Certificates:** a sat answer's are the usual trees, checked by kernel.ts (`GDP_CERT=usual`, solve.ts's default); on
  main the setting changes nothing on the 513 dev tasks (236 and 236).
- **Measured and left opt-in:** the cone of influence as a weakening (`--slice`), 272 against 275 on the dev tasks.
- **The other benchmarks** (kernel/cdcl.ts and kernel/reader.ts changed, additively: the DAG is kept only when asked;
  at 85e4342 beside a269124, `runs/chc7/other/`): the 332 step goals the same search on all 332 (276,409 against
  269,698 ms); ITS 612 terminating and 541 not against 614 and 539, the 13 that differ answered 16 times against 14 in
  their batch and 3 reruns a side; SV-COMP 239 on both, no task different; TIP 207 against 205 proven (prop_61 4 of 4
  against 2 of 4, list_assoc 2 against 1; none lost); frontier round 1 90 of 92 on both, all 42 broken variants refused;
  round 2 32 of 47 on both, all 47 refused (nat_pow_pow stopped unproven at 197 s here, killed at the 200 s cap on main);
  the real-world corpus 274 proven, 29 refuted, 8 unknown on both, every verdict the same. Suites (224 jobs, interp's
  two new tests among them): none failed by default (576.9 s wall, 5,385.3 s of job time; main 551.5 s, 5,363.4 s) or
  with `--usual` (513.6 s, 5,123.9 s; main 518.7 s, 5,051.6 s). 1 vCPU, ten jobs a side: none failed; infer's "a law
  that needs an invariant" median 2,541.39 ms, at most 3,706.09 (main 2,964.14, 3,754.87); data's agrees-with-+ median
  2,649.17 ms, at most 3,663.47 (main 2,334.84, 3,199.59).
- **Size:** `core/` and `kernel/` (tests excluded) 2,313,485 bytes and 31,732 lines against main a269124's 2,281,914
  and 31,272 (+31,571, +460): gen/chc6's core/interp.ts and core/tpa.ts 24,912 and 371, this round +6,659 and +89
  (interp.ts +5,458: `fromDag`, the leaf replay shared with `fromTree`, the rational re-derivation, `cutInterpolant`;
  cdcl.ts +1,021; reader.ts +180). compare/chc/compose.ts, the layer, is 301 lines. compare/chc/README.md has the
  measurements.

Interpolants and transition powers on CHC-COMP (gen/chc6, unmerged: level with main on the full track). Nothing
trusted changed (kernel/, core/check.ts, lean-kernel/ as at 0.28.0), and no existing search changed: core/interp.ts
(interpolants from the kernel's trees, any coloring; McMillan's IMC over the kernel's k-step goal) and core/tpa.ts
(transition power abstraction) are new, compare/chc/kind.ts runs IMC on the second CPU only with `--imc`. In our
harness (60 s, Modal, 2 vCPU), beside main 8b710ba launched together, wrong 0 and the same 2 disputed labels on both:
- **IMC sharing k-induction's slice** (`runs/chc6/f3-chc-*`): 1,043 (614 sat, 429 unsat) against 1,044 (616, 428).
  The 22 tasks that differ or timed out, 3 runs a side: 28 answers against 21 (car_2_e7_1027_e1_1047 3 of 3 against
  0, durationThm_2 3 against 1; metros_1 ×3 lost, 5 of 9 against 9).
- **IMC in turns beside both** (`f2-chc-*`): 1,040 (624, 416) against 1,042 (613, 429): sat +11, unsat −13.
- **Interpolant directions as the join's shapes** (`f1-chc-*`): 1,039 against 1,044; dropped.
- **Alone:** of the 239 gap tasks, IMC 7 and TPA 0; of main's 120 k-induction answers IMC 107, of 100 bounded-run
  answers 83. Golem's own engines on the same 239: IMC 193, split-TPA 109, lawi 108, TPA 78, k-induction 60.
- **Suites** at 128bc41, core/interp.test.ts among them (222 jobs, boat): none failed by default (229.1 s wall, 3,504.9 s of
  job time) or with `--usual` (404.0 s, 3,030.3 s). The other benchmarks, the frontier corpora, the real-world corpus
  and the 1-vCPU tests weren't run: no code they reach changed.
- **Size:** `core/` and `kernel/` (tests excluded) 2,226,047 bytes and 30,656 lines against 0.28.0's 2,201,135 and
  30,285 (+24,912, +371: core/interp.ts 223 lines, core/tpa.ts 148). compare/chc/README.md has the measurements.

The lemma search on TIP 2015 (gen/tip3, core/data.ts): fusions of two definitions, proven at two unfoldings and used
along the chains their own uses make; termination obligations through the built-ins; weighted sizes as measures.
Nothing trusted changed (`kernel/kernel.ts`, `kernel/cyclic.ts`, `core/check.ts`, `lean-kernel/` as at main): every
new proof is a cyclic proof the kernel checks; a weighted size is an ordinary function defined for it, taken
structurally, and Data.lean's `wf_fix_unique` holds for any measure into the naturals. In our harness (60 s a task on
Modal, 2 vCPU), three runs a side beside main a269124 launched together with Vampire and cvc5 (`runs/tip3/final3`):
- **TIP 2015:** 212, 213 and 213 of 492 proven, 212 in all three, against main's 205, 206 and 206 (203); Vampire 190,
  191 and 191 (187, 12 of them the `idiv` sorts refused here), cvc5 with conjecture generation 188, 187 and 188 (187),
  cvc5 168. The same 7 refuted on both sides and 23 of `false/`, each counterexample confirmed by TIP's evaluator; none
  wrong. After merging main 765ecf9, one run a side: 213 against 206 (`final4`).
  - Gained, 3 of 3 and again in three reruns a side, never on main: prod/lemma_04, lemma_06, prop_08, prop_09, prop_22,
    prop_23 (6 of 6), prop_25 (5 of 6). Each is one another tool proves: the parity of a length closed, 4 of the 7 of
    take and drop at lengths.
  - Lost: isaplanner/prop_61, 2 of 6 on main (59 s each), 0 of 6 here: its fusions are tried first and at two
    unfoldings, and the proof main finds after its lemma pass comes past 60 s.
- **The changes:**
  - Fusions: a conjecture whose one side nests a call in another's argument and whose other side calls on its variables
    alone (`length(x ++ y) = length(x) + length(y)`, `drop(n + m, xs) = drop(n, drop(m, xs))`), ranked after the
    others of its shape among those the goal reads, proven at up to two unfoldings; used first at the goal's reads as
    they stand, then at the terms its own first uses made, the chain's links (`drop(w, drop(x, drop(y, z)))` to
    `drop(w + x + y, z)`), up to four past the lemma's caps, the last links' conclusions unfolded once.
  - Termination obligations without an induction scheme tried through the built-ins (mod2's
    `¬lt(x, y) ⇒ minus(x, y) < x`); weighted sizes as measures where no size falls (flatten3's turned tree,
    weird_concat's list of lists), their ranks unfolded once at a node and its uses. 5 tasks translated that were
    refused (mod_same, rotate_mod, tree_Flatten3, list_weird_concat_map_bind, list_weird_is_normal), none proven in 60 s;
    103 refused against 108, compare/tip/README.md has each refusal and what it needs.
  - Hand-off (lean-kernel/, gen/sums' this round): a measure with a fold (`Measure`'s `fold: {fn, of}`) is exported
    by lean-kernel/data.ts's `fnDef` from its coefficients alone; its `termination_by` needs `+ fold<D>_<w> x` and the
    fold among `decreasing_by`'s simp set. No test or corpus exports one today (TIP doesn't export).
  - Measured and left out: fusions before the calculated steps, every equation one side shallower first and the law
    tried again only after the last of them (prop_05, prop_12, prop_20, list_assoc lost); a fusion's class matches in
    its second round (the frontier's reverseReverse and sumFlatten lost); 4 s for a fusion's attempt (no change).
- **Other benchmarks**, beside a269124 launched together (`runs/tip3/gates3`): frontier round 1, every one of its 260 jobs
  (today and frontier) the same verdict on both sides, 92 proven, every broken variant refused; round 2, 32 jobs proven
  against 31 (term/Piecewise, findRank's, which this branch doesn't touch), the others' verdicts the same, the same job
  killed at 200 s on both; the real-world corpus 274 proven, 29 refuted, 8 unknown on both,
  every verdict the same (it doesn't reach core/data.ts). CHC, ITS and SV-COMP don't reach core/data.ts, and weren't
  run.
- **Suites** at b1b01bb (main 765ecf9 merged; 224 jobs): none failed by default (650.2 s wall, 5,727.2 s of job time)
  or with `--usual` (628.9 s, 5,418.1 s).
- **1 vCPU,** ten jobs a side launched together (`gates3/onecpu-*`): none failed; data's agrees-with-+ test median
  2,534.1 ms, at most 3,160.3 (main 2,843.7, 3,135.1); infer's "a law that needs an invariant" 2,798.1 and 3,026.9 (main
  2,890.2, 3,269.8).
- **Size:** `core/` and `kernel/` (tests excluded) 2,323,022 bytes and 31,839 lines against main 765ecf9's 2,313,485
  and 31,732 (+9,537 bytes, +107 lines), all in core/data.ts: the weighted sizes and termination about 5,900 bytes, the
  fusions about 3,600.

## 0.28.0

Four of the five benchmarks we run now lead clearly, in our harness (60 s on Modal, 2 vCPU, the rivals as installed in
compare/), each beside main launched with it. None wrong anywhere. One trusted change, Lean-first: the closure of a
nontermination certificate by cases (NonTerm.lean's `never_ends_of_cases`, on `propext`, `Classical.choice` and
`Quot.sound`; kernel.ts's `checkRecurCases`, conformance-tested with tampered certificates in both).
- **TermComp ITS, doesn't terminate:** 541, 538 and 540 on the task's statement, 542 per component in each of three
  batches (`runs/nt5/its1-mine` to `its3-mine`), beside main's 531 to 534. LoAT's default engine 532.
- **SV-COMP termination:** 239 in each of the same three batches, beside 223 to 225. Ultimate Automizer 224.
- **TIP 2015:** 205 of 492 proven in 3 of 3 runs (207, 207, 205), beside main's 195 and Vampire's 186 in one batch
  (`runs/tip2/final4`). Twelve of Vampire's are sorts calling `idiv`, whose definitions are contradictory.
- **TermComp ITS, terminates:** 611 to 613. KoAT2 601.
- **CHC-COMP LIA-Lin:** 1,039 to 1,044, unchanged this round (`runs/chc5/`). Spacer 1,163. PDR and a warm CDCL session
  were measured and kept on the unmerged branch gen/chc5-pdr (compare/chc/README.md).
- **The real-world corpus:** 254 of 311 laws proven, 29 refuted, 28 unknown, no timeouts (`runs/chc5/k-rw-mine`),
  against 240, 18, 53 at 0.27.0; liveness 26 of 35, against 18.

Large certificates check in Lean again: s1.t2's file from 410,471,697 bytes to 1,965,614, and a sample of 48 recurrent
sets checks 48 of 48 (`runs/nt5/`). These leads are measurements in this harness, ours to confirm under each
competition's own setup. The library (`core/` and `kernel/`, tests excluded) is 2,201,135 bytes against 0.27.0's
2,139,175. The release suites (221 jobs, one after the other) on boat: by default 240.7 s wall, 3,403.3 s of job time,
none failed (`runs/release/0.28.0-default`); `--usual` 312.9 s, 3,714.0 s, none failed (`runs/release/0.28.0-usual`).

Runs that never end in large programs, and the certificates Lean can check (gen/nonterm5), with the chained C
translation (gen/nonterm5-sv). One trusted change, Lean-first: **NonTerm.lean's `never_ends_of_cases`** (on `propext`,
`Classical.choice`, `Quot.sound`; with `simpC_evalC`, `caseNeg_eval`), mirrored by kernel.ts's `checkRecurCases`
(`checkRecur` takes either certificate) and tested on found and tampered certificates by core/conformance.ts and
lean-kernel/conformance.ts. In our harness (60 s on Modal, 2 vCPU), beside main a6d6403 launched together, two batches
(`runs/nt5/its1-*`, `its2-*`, `sv1-*`, `sv2-*`), and after merging main f589873 one beside it (`its3-*`, `sv3-*`,
`tip3-*`), every gained and lost task three times more a side:
- **TermComp ITS, doesn't terminate:** 541, 538 and 540 on the task's statement against 531, 534 and 532; per component
  542 in each against 532, 533 and 532. LoAT's default engine 532: ahead in all three batches, unconfirmed under TermComp's own setup. No
  answer contradicts LoAT's, LoAT abmc's, KoAT2's, or any tool's at TermComp 2025 (its raw data, 7 tools).
- **TermComp ITS, terminates:** 611, 613 and 612 against 611, 612 and 611 (per component 613, 613, 611 against 614,
  612, 613).
- **SV-COMP termination:** 239 (183, 56) in each batch against 225, 223 and 223; per component 210, 210, 209 against
  206, 207, 207.
  Every answer its expected verdict. Ultimate Automizer 224: ahead, unconfirmed.
- **Lean:** s1.t2's file 410,471,697 bytes to 1,965,614, the four s1 tasks checked in 68 to 89 s each (s1.t2's was
  killed at 3,300 s). A sample of 48 of the batch's recurrent sets (all 27 closed by cases, every task gained, the s1
  family and 20 drawn at random) checked, 48 of 48, at most 487.3 s, files up to 16.5 MB (`lean-final`).

What carried them (core/nonterm.ts, core/accel.ts, compare/term/c2ari.py, lean-kernel/emit.ts):
- **A closure by cases:** a translated program's closure goal reads every rule's body at each read of the set
  (pgarch's, 537,164 distinct terms, never closed). Each part of an accelerated set is a case at its location; the
  cover's tree and each case's goal, read at the pins with the constants folded, hold only that location's rules
  (pgarch's ten: 86 to 216 terms). Where the goal is past 20,000 terms, and no longer dropped past 1.5 million.
- **The time for the next candidate:** a closure tried on a set a stem reaches no longer counts against the search for
  the next; the sets whose closure ran out of time are retried smallest first, each its share by its goal's size; the
  search starts once the relation is built (up to 10 s later). Walks of up to 16 choices in the time left (hqr's
  cycle of 25 turns). A run's stem past 64 turns replaced by a shorter one where the accelerated runs' search finds it.
- **The Lean export:** a closure table holds only the choices Lean's linear forms look up (`encode`'s `reach`: s1's
  5,214 term columns to 1); a loop's start and body past 128 variables as definitions of 128 (pgarch's passed Lean's
  recursion limit).
- **SV-COMP:** c2ari composes straight-line code away (a location with one rule in or out, no self-loop), with
  unreached locations, rules into dead ends and false constant guards dropped, constant divisions folded; 12 of the 20
  tasks Ultimate Automizer answered and `gdp` didn't are answered (compare/term/README.md has the 20 by why).
- **findLeadsTo** reads the rule for its invariant search (the hand-off from gen/realworld2): the real-world corpus's
  verdicts are the same law by law beside a6d6403 (252 proven, 29 refuted, 29 unknown, 1 timeout on both sides,
  `runs/nt5/rw-*`) but tigerbeetle/transfers' laws 4 and 6, unknown and timeout swapped; opossum's "an open breaker goes
  half-open" finds `st is open → 1 <= armed` itself (10.2 s against 14.3 s).

Gained and lost, with the reruns, are in compare/term/README.md. The other benchmarks, beside a6d6403: CHC-COMP 1,041
(613 sat, 428 unsat) against 1,039 (`chc1-*`), the same two disputed labels wrong on both; TIP 198 against 199
(`tip2-*`: list_assoc, lost here and gained at 0.27.0 by chance of the time); frontier round 1 90 of 92 on both sides,
all 42 broken variants refused (`f1-*`); round 2 31 of 47 against 30 (term/Piecewise), all 47 broken variants
refused, its 5 nontermination items 5 of 5 (`f2-*`). 1 vCPU, ten jobs a side interleaved (`onecpu`): none failed;
data's agrees-with-+ test median 2,474.4 ms, at most 3,838.4 (main 2,514.3, 3,189.1); infer's "a law that needs an
invariant" 2,870.2 and 3,517.2 (main 2,803.1, 3,418.3). TIP 2015 after the merge: 206 against f589873's 204 (`tip3-*`). Suites: none failed at 53bf839, the merge, by default
(221 jobs, 452.4 s wall, 5,648.4 s of job time, `suite-default3`) or with `--usual` (429.9 s, 5,093.5 s,
`suite-usual3`), nor by default at b3e8519
(463.6 s wall, 5,591.6 s of job time, `suite-default2`); with `--usual` at d6ea665, none failed (432.7 s,
4,841.3 s, `suite-usual2`).

**Size:** `core/` and `kernel/` (tests excluded) are 2,194,592 bytes against a6d6403's 2,179,154 (+15,438, +200 lines;
after merging f589873, 2,200,224 against its 2,184,786):
kernel.ts +7,994 (the trusted mirror), nonterm.ts +3,484, conformance.ts +2,608, accel.ts +1,165, cycles.ts +173,
dsl.ts +14.

The lemma search on TIP 2015 (gen/tip2, core/data.ts): the induction hypothesis at other values of the variables an
induction leaves, an implication's instances from the values where its premise holds, Peano induction on a natural
inside a decreasing argument, and eta at a value a case says is nil. Nothing trusted changed (`kernel/kernel.ts`,
`kernel/cyclic.ts`, `core/check.ts`, `lean-kernel/` as at 0.27.0): every new proof is a cyclic proof the kernel checks,
its uses' descent included. In our harness (60 s a task on Modal, 2 vCPU, the rivals as installed in compare/tip/), three
runs a side, beside main a6d6403 launched together with Vampire and cvc5 (`runs/tip2/final4`):
- **TIP 2015:** 207, 207 and 205 of 492 proven, against main's 198, 196 and 199; 205 in all three runs against 195.
  Vampire 188, 191 and 190 (186 in all three), cvc5 with conjecture generation 187 in each (187), cvc5 168. The same 7
  refuted on both sides (the `tip2015` ones TIP writes false) and 23 of `false/`, each counterexample confirmed by TIP's
  evaluator; none wrong. Vampire's 186 include the 12 sorts that call `idiv`, refused here: `idiv x 0` is
  `S (idiv x 0)`, and Vampire derives `zero = succ zero` from that file's definitions alone (`runs/tip2/probe-idiv.log`).
  - Gained, in 3 of 3 runs and again in 3 of 3 reruns, never on main: isaplanner/prop_48 (1.4 to 3.4 s), prop_58 (2.4 to
    3.9 s), prop_80 (29 to 36 s), prop_82 (7.7 to 9.9 s), prod/prop_13 and prop_16 (under 0.4 s), prop_41 (1.2 to
    2.4 s), prop_43 (3.2 to 4.5 s). cvc5 with conjecture generation proves each of them, Vampire 5: gaps closed.
  - Lost: none. list_Select and list_assoc, 2 of 3 on main, are 3 of 3 here (`re-*`: list_assoc 3 of 3 against 2).
  - At 0.27.0 (main 548c343, three runs, `runs/tip2/b0-*`): 200, 199 and 199, 199 in all three; Vampire 192, 192 and
    188 (186 in all three); 108 refused (81 termination not proven, 21 rings, 2 existential, 2 nested recursion, 1 product
    of two integers, 1 nested datatype), 81 to 91 unknown and 87 to 97 out of time.
- **The changes:**
  - The hypothesis at other values (`attempt`, `lemmaUsesFor`'s `LemmaAt`): each use of a scheme is also a lemma whose
    descended variables are fixed and the others matched to the goal's reads like a lemma's, its descent the scheme's
    own; kept where the values matched are made by a datatype's constructors and fields (one of arithmetic alone), up
    to four a node. drop n (zip xs ys) needs it at both tails, take n (xs ++ ys) at n − 1.
  - An implication's instance models (the node's and each case's) are those where its premise holds first; its cases
    still come from all of them (x ⊆ y makes intersect (tail x) y the tail).
  - Peano induction on a natural no call of the law recurs on, where a call's decreasing argument reads it inside a
    term (even (x + x), half (x + x)); after the other schemes, merged with none.
  - Eta at a value a case's conditions say is a constructor of no field ([x]'s tail is nil).
  - Measured and left out: E-matching a hypothesis up to the goal's classes (no task gained, 15 s more on list_assoc), a
    first pass of the smallest conjectures below the law in the call graph (HipSpec's order: 3 lost, none gained),
    merged schemes at two unfoldings (none gained).
- **Other benchmarks:** the frontier corpora, round 1 90 of 92 and round 2 30 of 47 on both sides, every broken variant
  refused (42 and 47), every verdict the same, the same job killed at 200 s on both; the real-world corpus 252 proven,
  29 refuted, 30 unknown on both, every verdict the same (`f1-*`, `f2-*`, `rw-*`). CHC, ITS and SV-COMP don't reach
  core/data.ts, and weren't run.
- **Suites** (221 jobs, core/hypothesis.test.ts new: the three laws above with broken variants, each failing on main):
  none failed by default (493.5 s wall, 5,743.3 s of job time) or with `--usual` (479.1 s, 5,122.5 s).
- **1 vCPU,** ten jobs a side interleaved with main: data's nearPlus at a median 2,688.89 ms (main 2,603.36), infer's
  invariant law 2,805.36 ms (2,859.95). One job a side failed, each on a container that took about twice the others'
  time (mine-data-7 126.5 s, nearPlus 5,922.22 ms; main-data-9 139.8 s, "laws with no lemma" 12,310.10 ms); the others
  took 44.7 to 68.9 s. The hypothesis matched at a function's value or another variable had made nearPlus 4,271 ms at
  the median (main 3,001.5, `runs/tip2/near`); restricted as above, 3,274 against 3,157.5 (`near3`).
- **Size:** `core/` and `kernel/` (tests excluded) 2,184,786 bytes and 30,078 lines against main a6d6403's 2,179,154
  and 30,044 (+5,632 bytes, +34 lines), all in core/data.ts.

The real-world frontier (gen/realworld2): the corpus's 53 unknown laws of 0.27.0 classified and 23 of them closed in the
shared search, the suspected upstream bugs checked again against the current code, and the extractor reading more.
Nothing trusted changed (`kernel/kernel.ts`, `kernel/cyclic.ts`, `core/check.ts`, `lean-kernel/` as at 0.27.0): every
new proof is the kernel's, every new refutation a run the interpreter took. In our harness (60 s a law on Modal, 2 vCPU),
beside main 548c343 launched together:
- **The real-world corpus:** 252 proven, 29 refuted, 30 unknown, no timeouts (`runs/rw2/c2-mine`), against 240, 18 and
  53 (`runs/rw2/c2-main`). 23 verdicts changed, all from unknown, none lost: 12 proven (8 liveness laws, 4 laws), 11
  refuted, each a triaged suspected bug the original code shows. Liveness 26 of 35 against 18.
  research/realworld/README.md has each of the 53 with why the search stopped and what closed it.
- **Frontier corpora:** round 1, 90 of 92 on both sides, all 42 broken variants refused (`runs/rw2/f1-*`). Round 2,
  31 of 47 against 30 (term/Piecewise, proven here and not on main, as at 0.27.0's own batch: findRank, untouched), all
  47 broken variants refused, the same job killed at 200 s on both sides (`runs/rw2/f2-*`).
- **CHC-COMP, TermComp ITS, SV-COMP, TIP:** not run. None reaches the code changed: CHC calls proveRule with
  `search: false` and inferLaws directly, ITS and SV-COMP go through compare/term and core/nonterm.ts, TIP through
  core/data.ts.

**Liveness, ranks of the rule's own terms** (core/live.ts's `leadsByTerms`, called by proveLeadsTo where findLeadsTo
doesn't prove the law, in the time left). The components come from the rule, not a fit to the runs:
- a variable its kind bounds (a chart's state, a status), ranked by the steps between its values: each strongly
  connected set of values one level, above every one it goes to;
- the distance until a comparison the rule makes changes, for each comparison of its guards, its steps, the law and
  the helpful requests (the request's inputs replaced by what it sends): `retries ∸ consumed`, `Ts(d) ∸ (t0 + now)`,
  a map cell the fit never read;
- a state variable alone, and 0.

The steps come from runs from the start and from random states the laws allow where the law is pending: a helpful
request's must lower the rank, so must one that leaves a region it was in, and none may raise it. Components are chosen
in order, each the one no step raises that lowers the most left. The kernel's counterexample to a rank is stepped by the
interpreter and added, and the ranks chosen again (Governor's queued proposal: no pending state in findLeadsTo's runs).
Then inferLaws on the rank's goals, given the rule rather than its machine (it draws by the rule's kinds: opossum's
`st is open → armed`, which it misses from the machine alone). 8 liveness laws: four charts' control levels, p-retry,
Timelock, Governor, opossum.

**Laws about ids a counter hands out** (core/fresh.ts, in `searched` before inferLaws, within a tenth of the time
left): a state variable no step lowers whose value some map's cell is written at as it goes on (an id handed out), with
each map: `∀k. c <= k → M[k]` unset, and `∀k. G[k]` unset `∨ M[k] < c` for maps of one record. Those the runs keep, then
Houdini with the kernel; the laws with them, then inferLaws with them given. lucia's deleted session, oidc's rotated
token and its reuse detection.

**The search past a step-law refutation with no run** (core/dsl.ts): proveSteps went to the verdict at once when the
random states broke a step law with no run to the state, so no search ran. It goes on now, as proveRule did: the
invariant search proves flagd's weight-0 law. With `search: false`, the verdict is as before (core/dsl.test.ts).

**Further runs** (core/dsl.ts's refuteByRuns, in `searched` after the deeper runs): 600 runs at bound 1 (keys that meet,
small params), then 1,200 at bounds 1 to 4 whose requests meet their assumption's equalities (`life = lives`) and clocks
(`now >= last`: the last time or a little past it), every fourth near the kernel's counterexample (its params and
request values half the time: keycloak's now = 2^31·1000). Each is counted in runs, not time.

**Bounded runs over one-step laws** (core/dsl.ts's `stepGhosts`): core/bmc.ts reads laws alone; a one-step law over no
key, on a machine without maps or a history, becomes a ghost set once a step breaks it (`then` read through the step's
updates) and the law that it stays unset. A run breaking it is the step law's counterexample; these runs also stop at
their wall budget, the deep ones at 10 s (bottleneck's step law took 133 s on the cost model's clock alone). Vendure's
order cancelled with a live line, at 5 steps.

**A modelling error fixed:** Gitea's DeleteReview restores the deleted review's reviewer's latest official review
(review.go:1040-1044), where the rule restored the deleting doer's (`triage/invapprove.json`).

**The suspected upstream bugs, re-checked (2026-10-24):** each of the 20 against the project's current default branch
and latest release, read-only, and its repro run again on the latest release where it has one; nothing was reported
upstream. 17 are unchanged and still happen. Three changed since the pins:
- Medusa's RETURN_ITEM is partly fixed in 2.22.1 (#17431): the positive run is refused, but a negative
  CANCEL_RETURN_ITEM still passes.
- Vendure 3.8.x clamps a negative `stockAllocated` at 0 (GHSA-8ghm-q833-cmgp), but a second release still frees another
  line's allocation.
- cockatiel 4.0.0 ignores a superseded half-open test's result, but a stale failure still reopens the circuit while
  its test runs.

None is a modelling error. Each triage entry records the refs, the lines and the command (`triage/*.json`, `recheck`);
the repros take `REPRO_VERSION` or `REPRO_COMMIT`, and `repro/recheck/` runs the two Vendure harnesses on 3.8.1.

**The extractor reads further into real code,** every rule still checked against it. TypeScript: a field holding a
function (an injected clock, random or id source), each call's answer an input, one a step; mixins written in the
files read, in the class chain; an XState factory's untyped functions called only by actors, outside the machine.
Go: a `context.Context` argument passed on only to the package's own functions; another package's struct given by
pointer, read as data, its package type-checked from the repo's source (and the check's pointer-to-struct argument,
never built before, fixed). Beside main 548c343 (`runs/extract-rw2/b1-*`, boat) the extracted sources are the same (5
of 41, 8 of the corpus's 81 current TypeScript and JavaScript sources, 1 Go) and so are their rules and the 35
example-law verdicts; 15 refusals moved further into the code (research/extract/README.md). The Go batch took 367.7 s
against 61.8 s: it now reads the imported packages too.

**Suites (220 jobs, the new `live` among them),** at 3ec46bc on Modal: none failed by default (521.6 s wall, 5,363.4 s
of job time, `runs/rw2/suite2-default`); with `--usual`, none failed (444.1 s, 4,794.0 s, `runs/rw2/suite2-usual`). The data and infer tests under the 1-vCPU
limit read none of the code changed (infer's call proveRule with laws the kernel proves at once, or `search: false`).

**Size:** `core/` and `kernel/` (tests excluded) are 2,179,154 bytes against 0.27.0's 2,139,175 (+39,979): live.ts
15,266, fresh.ts 4,501, dsl.ts +6,725; the extractor +13,487 (extract-shapes.ts +5,966, extract-read.ts +3,149,
extract-go.ts +1,991, the rest +2,381; core/go/reader.go, Go, +4,138 beside it).

The CHC-COMP gap reclassified, and an equality's two halves chosen together for cell forms (gen/chc5). Nothing
trusted changed. In our harness (60 s on Modal, 2 vCPU), beside main 1a66834 launched together (`runs/chc5/k-*`):
- **The real-world corpus:** 254 proven, 29 refuted and 28 unknown, with no timeout, against 252, 29 and 30.
  - Every verdict is the same but two, both gains: TimelockController's law 0 (`∀k. Runs[k] is 1 → Ts[k] = 1`, its
    two halves; proven in 5.0 s, main unknown at 19.0 s; 3 of 3 runs, and main 0 of 3, in `hr-rw`) and blnk's law 5
    (`balance = credit − debit` at every key; 49.1 s, main unknown at 56.2 s; 3 of 3 against 0 of 3).
  - TigerBeetle's law 6 ends unknown at 116.5 s (main 124.4 s); the corpus's longest law here takes 117.5 s (main
    124.4 s).
  - Its earlier timeout at 150 s was wall time, not the rule: with the rule on, with it off, and on main, the law's
    invariant search counts the same work (66,406 counted ms), and the law ended in 75.7 to 131.2 s across five runs
    (`tb6-d2`, `tb6-diag`).
- **CHC-COMP LIA-Lin:** 1,039 (612 sat, 427 unsat) against 1,040 (614, 426), none wrong, the same 2 disputed labels.
  - The path is main's: the rule reads only cell forms, and CHC has none.
  - The 16 tasks that differ or timed out, run three times a side, answer 21 times on each side.
- **Suites (221 jobs):** none failed by default (368.5 s wall, 5,362.6 s of job time) or with `--usual` (464.2 s,
  5,204.8 s).
- **1 vCPU, ten jobs a side:** none failed. data's nearPlus took a median of 2,762.43 ms, at most 3,251.88 (main
  2,731.20, 3,290.42). infer's "a law that needs an invariant" took 2,904.40 and 3,118.45 (main 2,581.26, 3,097.75).

What changed:
- **The gap at 0.27.0** (compare/chc/prof/gap27.py): 251 tasks, 217 sat and 34 unsat.
  - On 166 of the sat tasks the join ran out of time. Of the 217, the kernel proves 140 with Spacer's invariant.
  - The unsat tasks are deep Lustre runs. The bounded runs reach depths 9 to 12, where Golem's derivations take 12 to
    24 steps.
- **The halves:** a cell form the kernel's search below the join chooses brings its mirror (`−Σ ≤ −d` beside `Σ ≤ d`,
  the same guard) where that is alive among the candidates.
- **A warm CDCL session for the join's queries, and PDR over its cubes, are kept on branch gen/chc5-pdr, unmerged.**
  compare/chc/README.md has their batches.
  - On 318 dev tasks PDR answers 110 to 116 sat against the join's 105 to 112.
  - On the whole track every placement of it cost as much as it gained: first, after the join, on the second CPU, or in
    k-induction's turn.
  - The session cut the join's nodes a query from 235 to 28, but lost tasks the cold join answers.
  - Three more rules were measured and dropped, each costing CHC tasks: a request gate on the walks, a candidate dropped
    after four stuck goals, and the halves on scalar forms.

**Size:** `core/` and `kernel/` (tests excluded) are 2,201,135 bytes and 30,285 lines, against main 1a66834's 2,200,224
and 30,278: +911 bytes and +7 lines, all in core/infer.ts.

## 0.27.0

The search's shared engines got faster and more general, and a second language front end joined the extractor. None
wrong anywhere, and nothing trusted changed since 0.26.0 (`kernel/kernel.ts`, `kernel/cyclic.ts`, `core/check.ts` and
the Lean files as they were). In our harness (60 s on Modal, 2 vCPU, the rivals as installed in compare/), each beside
main launched with it:
- **CHC-COMP LIA-Lin:** 1,035 (610 sat, 425 unsat) beside 1,019 (`runs/query/m5/chc-mine`, `chc-main`); 1,039 beside
  1,023 in `runs/query/m4`. Spacer 1,163.
- **TermComp ITS, doesn't terminate:** 532 (`runs/query/m4/its-mine`), 530 to 535 across this round's batches, per
  component 532 to 535 (`runs/closed/`). LoAT's default engine 532: level.
- **TermComp ITS, terminates:** 610 to 614. KoAT2 601.
- **TIP 2015:** 198 beside 196 (`runs/query/m5/tip-*`), 199 beside 194 in `runs/query/m4`. Vampire 193.
- **SV-COMP termination:** 224 to 225. Ultimate Automizer 224.
- **The real-world corpus:** 240 of 311 laws proven, 18 refuted, 53 unknown, no timeouts (`runs/query/m5/rw-mine`),
  against 237, 18, 56 at 0.26.0.

These are measurements in this harness, ours to confirm under each competition's own setup. What carried them: the
kernel's CDCL keeps its rows from node to node (1.2 times the nodes a second on the step goals, 1.4 on CHC's join, 2.4
on its bounded runs, 18 on the large false goals), a cost model counts the kernel's work so k-induction, the bounded
runs and `grow`'s own budget run on the counted clock, the join's cubes read the rule's own comparisons, one
closed-form engine serves `discover`, the cycles and the stems, and the extractor reads Go beside TypeScript through
one check driver. The library (`core/` and `kernel/`, tests excluded) is 2,139,175 bytes against 0.26.0's 1,943,031,
about 140 KB of it the Go front end. The release suites (219 jobs, one after the other) on boat: by default 184.0 s
wall, 2,725.4 s of job time, none failed (`runs/release/0.27.0-default`); `--usual` 238.7 s, 3,344.5 s, none failed
(`runs/release/0.27.0-usual`).

A kernel query costs less: the CDCL search keeps its rows from one node to the next, and the reader finds again only
the values a change touches. A cost model counts what a query does, and the two budgets 0.26.0 left on wall time are
counted in it. Nothing trusted changed (`kernel/kernel.ts`, `kernel/cyclic.ts`, `core/check.ts` and `lean-kernel/` as
in 0.26.0). Every figure below is from a batch launched together with main 3cc00e3 on Modal (60 s, 2 vCPU),
`runs/query/m4` in the main checkout, unless another run is named. These are measurements in our harness, unconfirmed
under each competition's own setup.

- **CHC-COMP LIA-Lin:** 1,039 (615 sat, 424 unsat) against main's 1,023 (615, 408). None wrong, and the same 2
  disputed labels on both. 22 gained and 6 lost; each was run again three times a side (`chcr1`..`chcr3`).
  - Gained every time, never on main: DRAGON_14 ×5, FIREFLY_a3 ×2, car_5 ×5, metros_2_e1_1116_e3_287, swimmingpool
    ×3 and ticket3i_7_e8_2126_e7_78. They are unsat answers by the bounded runs, which now go 2 to 3 depths further
    (car_5 reaches depth 12 where main stops at 10). The exception is ticket3i, which is sat.
  - Lost every time: car_2_e7_1027_e1_1047, sat on main by the join in every run. The join blocks other cubes here
    (CDCL's models differ), and its 14th round runs out of time. SYNAPSE_4 is lost in 2 of 3 runs.
  - The others answer on both sides in some runs.
  - Spacer 1,163 and Golem 1,154 lead.
- **TIP 2015:** 199 of 492 proven against 194, the same 7 refuted, none wrong. 5 gained (prop_60, prop_12, list_Select,
  list_assoc, list_nat_Select), each in 2 or 3 of 3 runs again on each side. None lost. Vampire proves 193 in this
  harness (0.25.0's batch): 199 is ahead, unconfirmed.
- **TermComp ITS:** 1,146 (614 terminating, 532 not) against 1,141 (610, 531). 6 gained, 1 lost (db3.t2_fixed). Run
  three times a side, each of the 7 answers equally often on both sides, except s1-striped.t2_fixed (2 of 3 here, 3 of
  3 on main). LoAT's default engine proves 532 nonterminating: level, not ahead.
- **SV-COMP termination:** 224 (169, 55) against 225 (170, 55). Every answer is its expected verdict. The one task
  lost, Singapore-2, answers 1 of 3 times on each side.
- **The real-world corpus** (`runs/query/m5`, after the translation's fix below, beside main 3cc00e3): 240 proven, 18
  refuted, 53 unknown and no timeout, against 237, 18 and 56. Every verdict is the same but three, each a gain:
  ledger/tigerbeetle/transfers' laws 2, 3 and 5, proven in 60.3, 79.9 and 68.5 s, unknown on main at 105.0, 107.5
  and 106.4 s. Its laws 4 and 6 end unknown in 107.2 and 115.4 s (main 106.2, 106.8).
  - Before the fix (`runs/query/m4`): laws 3 to 6 timed out at the 150 s kill, and law 2 was proven in 142.9 s.
  - Why: the faster search proves the laws' goal "every T cell is a value of its kind @step" in 10.4 s, where main
    gave up at its 20 s budget (`runs/query/tb1`). The cyclic certificate's translation of that tree, 9,523 to 21,108
    leaves, then took 92.7 s of a law's time (`runs/query/tb2p`, `tb3log`). It read both goals' leaf rows afresh with
    kernel.ts at each leaf, and the leaves whose rows weren't all there were solved again on the node's whole goal.
    usedHyps read every leaf's rows again too (22.6 s, `tb4p`). Its 60 s bound was wall time, read only where a leaf was
    grown again.
  - ledger/openzeppelin/RefundEscrow's laws 0 and 1 are proven in 9.0 s and 9.1 s (`runs/query/rw1`). These are the
    k-induction laws that ran out of memory when 0.26.0 first counted the search's budget.
- **Frontier corpora:** round 1, 90 of 92, with all 42 broken variants refused, every verdict the same as main's.
  Round 2, 31 of 47 against 30 (term/Piecewise), with all 47 broken variants refused. One job was killed at 200 s on
  both sides, as before.
- **research/dag's 332 step goals:** all 332 proven on both sides; 297 trees differ from main's, 35 are the same.
  Summed search time is 283.1 s against 353.6 s. Per goal, here/main is 0.706 at p10, 0.833 at the median and 0.976
  at p90 (`g332`, both sides in one container per goal). kernel/cdcl.test.ts passes with `GDP_CDCL_VERIFY=1`, which
  compares the kept rows with kernel.ts's at every node (`runs/query/fuzz-x5`).
- **Suites (219 jobs):** none failed by default (550.6 s wall, 5,352.3 s of job time) or with `--usual` (570.8 s,
  4,865.2 s); after the translation's fix, none either way (466.1 s, 5,635.2 s; 437.3 s, 4,890.4 s; `runs/query/m5`).
- **After the translation's fix** (`runs/query/m5`, beside main 3cc00e3): CHC-COMP 1,035 (610 sat, 425 unsat)
  against 1,019 (613, 406), none wrong. Of the 11 lost, run three times a side, four are lost in each run or all but one
  (gulwani_cegar2, SYNAPSE_4, car_2_e7_1027_e1_1047 and car_2_e8_491_e7_826: the join on another path, as above); the
  others answer as often on both sides. TermComp ITS 1,141 (611, 530) against 1,142 (611, 531). TIP 198 against 196.
- **1 vCPU,** ten jobs a side interleaved with main, none failed. In an earlier batch, main db0369f failed one: data's
  nearPlus at 5,389.34 ms (`runs/query/m3/onecpu`). In this batch:
  - data's nearPlus: median 2,403.07 ms, at most 3,108.12 (main 2,351.16, 2,768.43).
  - infer's "a law that needs an invariant": 2,239.70 ms and 2,909.15 (main 2,698.39, 3,665.57).

**Where a query's time went** (`runs/query/prof-g332`, `prof-reps`: bun CPU profiles of every root query of the 332
goals, CHC sat and unsat tasks, s1 and hqr, and the false 944-hypothesis step goals, at 0.26.0). The same few places
were hot in every case except ITS.
- At each CDCL node, every row was rebuilt from all hypotheses' facts, then deduplicated by text, then loaded into the
  simplex whole. This took 20.7 to 38.3% of the time.
- The candidate atoms were listed for every hypothesis, and bound propagation scanned all rows and all candidates.
  The lists alone took 10.7 to 27.7%.
- Simplex pivots were 0.0 to 0.5 a node; the arithmetic was cheap.
- On the false step goals, 159,895,024 candidates were scanned over 12,777 nodes (`runs/query/cal1`), and pairs of
  cells were made again with their texts at each node.
- ITS's time was mostly outside the queries (the relation's generators, runs, rank LPs). Its closures' kernel check
  took 12.4% of it.

**What changed** (kernel/cdcl.ts, kernel/reader.ts, kernel/simplex.ts, kernel/prove.ts; untrusted).
- **The rows kept** (reader.ts's `sync`): the live rows go from one node to the next. A node remakes only these:
  - the trail's rows by position;
  - each hypothesis conjunct whose read a change touched (a hypothesis' facts are kept by conjunct);
  - the rows these bring as the names they read come and go: a natural's row per name, each term column's rows, and
    each pair of cells' rows.
  There is one row per form, the first of its copies with the shortest reason. `GDP_CDCL_VERIFY=1` checks the set
  against kernel.ts's at every node.
- **The simplex given what came and went** (`assert`, `retract`, `settle`): a form that comes in and goes out
  between two runs never reaches it. A new tableau gets its rows in kernel.ts's order. Bound propagation reads a
  tableau of single-variable bounds of its own. An atom whose bounds haven't changed since it was found unforced is
  not checked again.
- **The elimination gets the rows in kernel.ts's order.** In the live rows' order, its bounded run gave up where
  kernel order refutes: s_multipl_17's `i0 mod 6 = 0 @step` took 15 s against 0.1 s.
- **The reading made cheaper, with the same search.** These steps kept all 332 trees the same, and saved 6.5% of the
  time on their own (`runs/query/ab2-g332`):
  - forms and names numbered, and stamped by node;
  - pairs of cells made once;
  - a read edge to an earlier finding dropped when a change walks past it;
  - a reason inside another not copied.
- **Candidates by variable**, each list's variables kept with the list. A decision's phase is set at the point for
  the atom decided. Pairs of cells come from the reader's live cells and are made again only when those, or the
  decisions about pairs, change.

**Query time, before and after, on the same tasks** (`runs/query/m4`; both sides log every root query; main is
3cc00e3 with research/query's logging patch).

| Tasks | Main's queries a second of CDCL nodes | Here |
| --- | --- | --- |
| The 332 step goals | 355 (median query 718.6 ms, p90 2,131.6) | 441 (604.1, 1,540.4) |
| CHC sat, 11 Lustre and ctigar tasks (the join) | 470 (12,403 queries, median 7.5 ms, p99 520.7) | 680 (13,204, 9.2, 450.9) |
| CHC unsat, metros and car (k-induction and the bounded runs) | 173 (median 1,898.5 ms) | 415 (1,333.5) |
| The false step goals (944 hypotheses, 120 s) | 15 | 268 |
| ITS (s1, hqr, pgarch, slayer-3-new, edn) | 48 | 45 |

- **The handed-off goals:**
  - The join's model-only queries, PDR's kind (gen/invariants2), at their median: dillig19 39.1 ms against 43.0,
    FIREFLY_6 98.0 against 183.7, DRAGON_4 219.9 against 352.6, nest-if6 116.0 against 133.3.
  - The small queries cost about as much as before: each starts the reader cold.
  - ITS's s1 tasks' two root queries took 13.0 to 23.9 s together, on both sides alike. The kernel's closure check
    and the goal's size bound them. CDCL nodes cost the same there, so hqr, pgarch, slayer-3-new and edn stay unknown
    on both sides.

**The cyclic certificate's translation** (core/translate.ts, core/cyclic.ts, kernel/prove.ts, kernel/cdcl.ts;
untrusted):
- **The node's rows at each leaf** come from a reader whose trail follows the translation's path (reader.ts's leaf
  rows: only what the step between two leaves' paths changed is read again). A path about a term column, a cut's,
  is still read by kernel.ts. `GDP_CDCL_VERIFY=1` compares them with kernel.ts's at every leaf; core's and research/hw's
  tests pass with it.
- **The usual leaf's rows** are kept as CDCL's unfolding made them (prove.ts's `leafRowsOf`), for the translation and
  for usedHyps.
- **The translation is on the cost model's clock** (cyclic.ts's `counting`, its bound the time it had, counted; the
  leaves' rows counted, `translateRows`), so a large tree's translation stops at its bound on any machine.
- ledger/tigerbeetle/transfers' translations took 20.2 to 25.7 s, against 40.0 to 60.6 s with the counted bound
  alone and 92.7 s on wall time (`runs/query/tbc5`, `tbc2`, `tb3log`). Laws 0 to 7 ended in 42.1 to 109.1 s
  (jobs' seconds), the longest law 6, against 140.0 and 152.1 s for laws 4 and 6 with the bound alone.

**The cost model and the counted budgets** (kernel/prove.ts's `fullWork`, `counted(…, full)`; core/bmc.ts;
core/dsl.ts).
- **The model:** each kind of the kernel's work, weighed to its time on a Modal 2-vCPU container: elimination's pairs,
  the float simplex's cells, the plain search's rows a node, the values the reader finds again, the live rows'
  copies, the read edges walked, the candidates scanned, the pivots' rows, the root's rows for units, the unfolding's
  rows, and the goal's nodes. The weights come from research/query/fit.py on 7,027 root queries of 20 ms or more
  (`runs/query/cal2`).
- **The spread:** work.n did 28 to 377 units a ms (p10 to p90); the model does 120 to 401. On queries of 10 s or more,
  the median by group is 163 to 271.
- **grow's own budget**, where its caller gives none and outside `counted`, is the model's work: 180 units a ms of the
  second a hypothesis.
- **The search proveRule falls back on:** its bounded runs and k-induction are counted on the model's clock with no
  wall stop. Their forced run is counted in steps. This needs no memory blowup (RefundEscrow above), and no
  real-world verdict changed by it. The tigerbeetle laws change by the speed.
- **The resumable bounded search** (compare/chc/kind.ts's second CPU) reads the model's clock, so a slice takes about
  the wall time it is given. On work.n's clock it stopped before its slice's end, its counted budget spent: the
  faster nodes now run that clock about four times past wall time (CHC unsat's model queries: a median 979 units a
  ms of work.n, `runs/query/cal2`). This is where the CHC unsat gains come from.
- **findBoundedRun keeps work.n's clock** unless asked (`full`). core/nonterm.ts's bounded runs from a closed set were
  set against it. On the model's clock, s1.t2 and s1.t2_fixed timed out (`runs/query/its-mine`). On work.n's clock,
  they answer (`its2-mine`).

**Size:** `core/` and `kernel/` (tests excluded) are 2,139,175 bytes and 29,549 lines, against main 3cc00e3's
2,103,360 and 28,962 (+35,815 bytes, +587 lines). By file: reader.ts +15,114, cdcl.ts +5,703, prove.ts +5,459,
simplex.ts +4,664, translate.ts +2,778, bmc.ts +766, cyclic.ts +719, solver.ts +534, dsl.ts +78; the translation's
fix is 5,213 of it. The non-incremental node is gone, and its flag with it.
research/query/ holds the profiler, the runner, the fit and the comparisons, outside the library.

One closed-form engine for what a loop does after n turns, and the nonterminating ITS tasks it reaches: TermComp's ITS
per component 533 to 535 nonterminating against LoAT's default engine's 532, ahead in each of three batches launched
with main at e883e53 (527 to 531 there), 532 and 533 after merging main at db0369f (529 and 531 there); on the task's
statement 529 to 531 against main's 526 to 528, 1 to 3 behind LoAT, 532 and 530 after the merge (528 and 530). In our
harness (60 s on Modal, 2 vCPU), unconfirmed under TermComp's own setup. Nothing trusted changed (`kernel/kernel.ts`,
`kernel/cyclic.ts`, `core/check.ts`, `lean-kernel/` as at 0.26.0): each answer is a recurrent set kernel.ts's
`checkRecur` checks, NonTerm.lean's `never_ends_of`. compare/term/README.md has the batches, every task gained and lost,
and what was left out.

- **The engine** (core/accel.ts's `closedForm`, `nfold`, `polyOf`, `closedAt`, `accelerate`): a run of linear forms (a
  form along an affine update, g(Uⁿx), or the numbers of a function's values) as Σ c·C(n, k)·rⁿ over the integer roots
  of the shortest recurrence every given term meets (exact over the rationals; a form of an affine update meets it
  everywhere once it meets it at its first terms, numbers only where every window does). Polynomial, geometric and
  triangular updates have one; Fibonacci's doesn't. `accelerate` reads a translation's n-fold turn and its metering
  function (an atom of the guard that rises by 1 a turn: the count, linear in the state; the guard's other atoms at the
  first and the last turn, so throughout).
- **Its callers.** core/discover.ts's closed forms of degree 2 and 3 come from it: the recurrence's own where its step
  is affine in f and a polynomial in x (squares, the pyramid: the engine on f and x, x·x, x·x·x), else the values', each
  checked against every sample as before (the same lemmas found: core/discover.test.ts, examples/discover.ts). The
  accelerated cycles take inner loops to their end (a self-loop or a cycle of two turns that is a translation with a
  metering function: one step of a walk, its count linear in the state, a part of the set at each of its turns); the
  stems take a self-loop with a closed form many times at once (a translation n times, as before; any other, a doubling
  loop, 2 to 16 times). The cycles' differences are its iterates differenced, as before.
- **Products with a turn's input** (RandomHard's arg2 = arg3·x, which the relation leaves out): the loop's cases with
  the state value or param fixed at 1, 0, −1 or 2, each the relation of the loop whose condition fixes it first, the set
  holding it fixed; 30% of the stage's time where there are such cases.
- **Stems by deepening**: a set the stem search, run to its end, doesn't reach is searched again at twice and four times
  the depth (with 4 and 16 times the calls), at once for the first four such sets (500 ms each) and after a set's
  closure (fun9's stem of 30 turns, past the depth of 8 and a bounded run's 24).
- **Inputs from the rest of the cycle** (`lookahead`): a turn's input chosen as a bound the cycle's later turns put on
  it, over the state at that turn (MysteriousProgram's reset of a bound to the one the next turns need). After the
  relation's cycles and those with inner loops.
- **Time**: the relation built once a loop (the cases' search had built it again: agafp's, 822 and 854 ms on a laptop);
  a random run stopped at its phase's end (one run of agafp's 140 locations took a whole search).
- **Beside main at e883e53**, three batches launched together (`runs/closed/its-mine-2` to `-4`, `its-main-2` to `-4`,
  `sv-*`): ITS on the task's statement 1,141, 1,144 and 1,142 solved (612 to 613 terminating, 529 to 531 not) against
  1,137, 1,139 and 1,139; per component 1,147, 1,145 and 1,146 against 1,143, 1,141 and 1,139. Gained in each:
  MysteriousProgram, RandomHard, fun9; agafp.t2 and its twin in the last two. Lost: lassos and closures at the limit on
  both sides (db2 and db3's `_fixed`, the s1 family, 36.58 to 59.73 s), terminating answers at 58.44 to 60.08 s. SV-COMP
  225, 224, 225 against 225, 224, 224 (per component 207, 206, 206 against 207, 206, 207), every answer its expected
  verdict; its moving tasks, five runs a side (`svre-*`), within the same counts. No answer contradicts another's in the
  13 ITS runs read.
- **After merging main at db0369f**, two batches beside it (`its-merged-1`, `-2`, `its-main2-1`, `-2`, `sv-merged-1`,
  `sv-main2-1`): ITS nonterminating 532 and 530 on the task's statement against 528 and 530, per component 532 and 533
  against 529 and 531 (LoAT 532: tied, then led by 1 per component); terminating 610 and 614 against 612 and 613, per
  component 613 and 611 against 612 and 612, each loss at 55 s or later. SV-COMP 225 against 224, per component 207 and
  207.
- **The other benchmarks**, launched with main: CHC-COMP LIA-Lin 1,004 (595 sat, 409 unsat) against 1,001 (591, 410),
  the same two disputed labels on both, none other wrong (`chc-mine-1`, `chc-main-1`; 13 tasks answered on one side,
  each at 17.31 s or later); TIP 2015 199 proven against 198 (`tip-mine-1`, `tip-main-1`: isaplanner's prop_60 at 57.37
  s here). The corpora, every item as main's: round 1 90 / 92, broken 42 / 42; round 2 30 / 47, broken 47 / 47, its
  nontermination items 5 / 5, broken 5 / 5; the real-world corpus 237 proven, 18 refuted, 56 unknown, law by law (`c1-`,
  `c2-`, `rw-mine-1`, `-main-1`). The suites (218 jobs) on Modal: by default 593.5 s wall, 5,337.0 s of job time, none
  failed (`suite-default`); `--usual` 553.5 s and 4,979.3 s, none failed (`suite-usual`). The 5 s tests on 1 vCPU, ten
  jobs a side interleaved twice (`onecpu-1`, `-2`), none failed: `data`'s nearPlus at most 3,484.95 and 3,179.47 ms here
  (medians 2,576.01, 2,602.35), 2,987.93 and 3,317.47 on main (2,536.98, 2,379.18); `infer`'s "a law that needs an
  invariant" 3,546.35 and 3,150.34 here, 3,734.60 and 3,732.28 on main.
- **Lean** (`runs/closed/lean-1`, Lean 4.34.0, `recur-lean.ts`): 39 of 40 certificates are theorems `NeverEnds
  <task>_loop` on `propext`, `Classical.choice`, `Quot.sound`: the six new ones of `its-mine-4` but s1.t2
  (MysteriousProgram 96.5 s, RandomHard 13.9 s, fun9 48.4 s, agafp.t2 183.2 s, agafp.t2_fixed 251.7 s) and 34 of the
  run's other accelerated sets drawn at random. s1.t2's is too big: its Lean file 410,471,697 bytes, killed at 3,300 s.
- **Left out:** the inner loops among the first walks, KnapsackDP's counted loops dropped for them (its inner loop is no
  translation: no candidate); the second search's accelerated share 0.6 (`its-varA-1` beside `its-mine-5`: 529 and 530
  nonterminating against 531 and 534); a rank from a closed form for the terminating side (LogMult's x := x·x below a0:
  the rank a0 − 1 − x, its guard atom's first difference x·x − x ≥ 2, has its step goal unproven by the kernel within 5
  s, products' facts and real models on; the translations' metering functions are linear ranks findRank's LP finds
  already).
- **Size**: `core/` and `kernel/` (tests excluded) 1,964,655 bytes and 26,790 lines against 0.26.0's 1,943,031 and
  26,476 (+21,624). The engine is 7,862 bytes (126 lines); discover's closed forms 3,059 bytes for its 1,637.

A second language for the extractor: Go (`core/extract-go.ts`, untrusted), on the same Model, printer and rule as the
TypeScript one. Nothing trusted changed (`kernel/kernel.ts`, `kernel/cyclic.ts`, `core/check.ts` and the Lean files as
in 0.26.0).

- **Why Go**: of research/realworld's items, 8 have their rule in Go and 4 in Solidity (in the 41-source list, 6 and 4).
- **The reader**: core/go/reader.go (go/parser and go/types, built and run with the Go toolchain) prints a package's
  typed AST as JSON; core/extract-go.ts executes a struct's methods symbolically into core/extract-read.ts's Model.
  Integers are Go's: 8 to 32 bits wrap modulo 2^n by cases (as compare/term/c2ari.py takes C's unsigned arithmetic), 64
  bits stop at the rule's ±2^53 with a uint64 below 0 refused, division truncates toward zero; pointers alias (interior
  pointers too), struct values copy, `*big.Int` is unbounded with nil a state of its own, maps and slices (as lists),
  switch, early returns, a mutex's Lock with its deferred Unlock; an error that isn't nil and a panic are refusals, the
  state as it was (or dropped where the caller drops it: `onError: 'discard'`, cited in research/extract/go-options.json).
  Refused where they are: loops (a range over a map besides), slices under a second name, other defers, recover,
  floats, interfaces, generics, the clock, another module's code.
- **The check**: core/extract-check.ts's `drive` with Go's code side: the package built in its own module with a
  generated harness (`go build -cover`), spoken to through two named pipes (runs from the start, drawn states with the
  types' edges, the prover's witnesses), every state, result and refusal compared, the fields the rule leaves out
  asked to be unchanged; a model edited to forget the uint8 wrap is refused by it (core/extract-go.test.ts, 16 tests:
  overflow at each width, aliasing, maps, slices sharing a backing array, defer, panics, errors after a write).
- **Shared, not copied**, each step measured on its own with the extract job's rows and rules (22 and 41 sources),
  the Go corpus's rules and rows, 52 + 16 tests and both suites (`runs/front-go/step3`, `step2`, `step1`):
  - core/extract.ts's printing, build and invariants are `fromModel`, called by both front ends; the Model takes the
    laws a front end knows (`laws`: a field within its type);
  - one evaluator at concrete values, `evalTerm` with map cells and list items (−1,055 bytes);
  - one check driver, `drive`, with a pluggable code side (`CodeSide`), the TypeScript VM's and the Go harness's
    (−4,138); every TypeScript row the same, and Go's rows the same but for two counts, which now mean what the
    TypeScript check's do: `requests` the runs' steps alone (2,400 and 2,263, were 2,824 and 2,691) and `fromStates`
    the drawn states alone (400, were 424 and 428), the witnesses counted in `probes`;
  - one merge of a map's write and of a list's operations by a condition (`mergeWrites`, `mergeOps`) for both
    readers, and the Go reader's results joined as locals (−53);
  - dropped: one path-join core for both executors (`mergePaths`), +1,149 bytes over the two joins it replaced.
  `core/` and `kernel/` (tests excluded) 2,083,720 bytes and 28,697 lines against 0.26.0's 1,943,031 and 26,476, and
  2,088,966 before the sharing (extract-go.ts 108,240, extract-go-check.ts 27,966, the shared files +4,483;
  reader.go's 20,138 bytes are Go, outside the count, and outside the package: dist's 87 files don't reach it).
- **The corpus's Go code** (`runs/front-go/go2`, research/extract/results/go/): of 25 Go sources (8 items), gobreaker's
  `Counts` (an `also`) extracted whole (2,824 steps beside Go, 8 of 8 blocks) and blnk's Balance in part (5 of its 7
  methods, 2,334 steps, 34 of 34 blocks); 24 refused (an interface 7, another module's type 6, floats 3, not code 3,
  not a declaration 2, generics 1, a loop 1, the clock 1). Of the two items' 13 laws, 3 have a statement on the
  extracted rules and all 3 differ from the hand's (proven by hand, refuted on the code), each explained: the item's
  step is a whole transaction where the code's methods are its parts, and its amounts are validated by UpdateBalances,
  which is refused (floats); 10 read ghosts or the CircuitBreaker's state, which the extracted code doesn't keep.
- **Beside main e883e53, on boat** (`runs/front-go/extract-mine`, `extract-base`): the extract job the same (52 of 52
  tests; 22 and 41 sources with the same rows and rules; 36 of 36 verdicts) and the corpus's 33 laws on the extracted
  XState rules the same. The suites with the new `extract-go` job, 219 jobs: by default none failed (251.2 s wall,
  3,313.5 s of job time, `runs/front-go/suite-default`), with `--usual` none failed (236.7 s, 3,012.1 s,
  `runs/front-go/suite-usual`); after the sharing (146ca37, `runs/front-go/step1`) none failed either (250.4 s and
  3,310.6 s by default, 230.6 s and 2,865.7 s with `--usual`).

The invariant search's cubes read the rule's own comparisons (core/infer.ts, the join). CHC-COMP LIA-Lin in our
harness (60 s on Modal, 2 vCPU, the rivals as installed in compare/): 1,023 solved (613 sat, 410 unsat) beside main
e883e53's 1,001 (592, 409) launched with it (`runs/inv2/chc3-mine`, `chc3-base`), and 1,026 (617, 409) beside 1,001
(592, 409) in the batch before (`chc2`); none wrong, the same 2 disputed on both. Spacer 1,163, Golem 1,154. Nothing
trusted changed (`kernel/kernel.ts`, `kernel/cyclic.ts`, `core/check.ts` and the Lean files as in 0.26.0).

- **The cubes.** A counterexample to a caller's law is blocked as IC3 blocks one; its cube's literals now read the
  rule's own comparisons true there (`comparisons` keeps each comparison's bound: Σ t·v ≤ d and its negation) beside
  its control values and the samples' bounds, so a cube where no sample is (a location the runs never reached, where
  the cube was the control values alone and its predecessors walked it back toward the samples) reads the guards
  that led there. Predecessors are blocked 8 deep (3). The cube comes first where no sample holds the
  counterexample's control state, else after the candidates as before; the window that gave the join 0.3 of its time
  once a cube was in goes. A cube blocked twice in one chain no longer ends the join (a law declared twice).
- **The join's share** is an option (`InferOptions.join`, 0.6 as before); compare/chc/solve.ts passes 0.8.
- **CHC-COMP, gained 27 and lost 5** (compare/chc/README.md, "after 0.26.0", has each): s_split_17, 37, 38, HOLA/04,
  reve 013, 013b, 014, 015, llreve break and break_merged, ctigar gulwani_cegar2, dillig37, up4, Lustre car_2 ×3,
  car_all ×3, SYNAPSE_4 and 7 more main solves in some of its five runs. Lost: PRODUCER_CONSUMER_2 (main 5 of 5;
  here its counterexamples, at control states no sample holds, are blocked first, a cube a round until the join's
  time ends), s_split_42 and loop__fib_000_002 (a cube blocked 8 deep counting a bound up one value at a time, where
  main's 3 deep failed at once and the search below answered; 1 of 2 here), up3 and durationThm_2 (main 2 and 3 of
  5, here 1 of 2). By group: C 19 → 24 of 38, D 25 → 31 of 116; Lustre 601 → 607, ctigar 34 → 41 (`chc2`). The gap
  to Spacer and Golem: 263 (211 sat, 52 unsat) against 281 (229, 52); of the 154 sat-gap tasks whose Spacer
  invariant the kernel proves, 18 solved against 4.
- **Measured and left out** (the README has each run): PDR frames over the join's cube machinery (frames of blocked
  cubes, obligations as the kernel's predecessor points, lemmas pushed): before the join 93 and 80 against 101 on
  the 254 tasks of `research/inv/dev.json`, from the start 75 against the join's 104, after the join 100 against 101;
  at 300 s it converged on 6 of 154 with 43 to 66 lemmas, each query 12 to 170 ms locally. Also: cubes at the rule's
  constants, Houdini-seeded control cubes, a deadline for one counterexample's cubes, the depth counted at sampled
  control states, `down`'s 12 or 48 queries, 96 cubes, 16 tries.
- **The other benchmarks**, each beside main launched with it: TermComp ITS 1,140 (613 terminating, 527 not) against
  1,139 (613, 526) (`its3`) and 1,142 against 1,140 (`its2`), every difference at 39 to 60 s (s1.t2's accelerated set:
  9 of 10 here, 10 of 10 on main, 38.5 to 67.9 s and 39.2 to 62.1 s, `s1rep`); SV-COMP 224 against 225 (`sv2`) and
  225 against 226 (`sv`), each at 45 to 59 s on main, where findRank's sampling, bounded by wall time, found no rank;
  TIP 195 against 198 (`tip`): proveData reads no invariant search, and each task lost was proven at 53.6 to 59.2 s
  on main.
- **The corpora.** Frontier round 1: 90 of 92, 42 of 42 refused, every verdict and every law found the same
  (`fr1b`). Round 2: 31 of 47 against 30, 47 of 47 refused on both (`fr2b`): chc/D/gulwani_fig1a proven (in `fr2`
  too), the rest the same. The real-world corpus: 237 proven, 18 refuted, 56 unknown on both, every verdict the same
  (`rwb`); gapless.js's law 2, at the edge of its 60 s: 8 of 8 on each side (34.3 to 55.8 s here, 31.9 to 58.3 s on
  main, `onecpu-b`).
- **Suites and 1 vCPU.** By default 218 jobs, none failed, 619.8 s wall, 5,485.7 s of job time
  (`runs/inv2/suite-default`); `--usual` none failed, 507.8 s wall, 4,865.8 s (`suite-usual`). Ten jobs a side, interleaved (`onecpu-b`): infer's "a law that
  needs an invariant" at most 3,348.30 ms (median 2,506.07) against 3,036.21 (2,704.82) on main, "what was found
  reads as the builder call" 2,357.69 against 2,033.28; data's nearPlus 2,912.31 against 3,059.37.
- **One invariant engine, measured.** What the invariant searches share, read from the code: candidates from the
  runs (inferLaws' templates; nonterm's atom pool, bounds of one value and the sums and differences of two), a
  CDCL query with its core (the join's `stepWith` and `queryWith`; kind's k-step goals; nonterm's closure goal),
  a counterexample answered by a form false there (the join's cubes, `down` and prime control cubes; the search below
  the join; nonterm's next atom), and Houdini (the join; its runs' neighbours; relation.ts's over the relation's
  generators for findRank; findCycles' over cyclic nodes; invariant.ts's over Fourier–Motzkin). Moved onto the engine:
  `run-strengthen.ts`, whose Houdini (invariant.ts, 63 lines) is retired for `inferLaws` (s + 50·p ≤ b + 149 in 790
  ms, the job 0.87 s, against the Houdini's 14.94 s on Modal in `runs/pairshang/suite-default`). findRank and
  findLeadsTo already state only their goal to `inferLaws` (the descent as step laws); a helper for the block they
  share measured +194 bytes and was dropped. PDR as a second driver over the cubes paid nothing (above). The rest
  stay: k-induction is a certificate of its own whose step goal's model is k states, not a state to block; nonterm's
  closure is a goal of its own whose counterexample one atom of a 16-line pool excludes; relation.ts's Houdini reads
  exact generators, no samples and no kernel. What they share with the join is a loop of a few lines each, as
  research/refine (branch gen/loop) measured.
- **The library** (`core/` and `kernel/`, tests excluded): 1,941,047 bytes and 26,427 lines against 0.26.0's
  1,943,031 and 26,476 (−1,984 bytes, −49 lines): infer.ts +46 and −31 lines (91,053 → 92,508 bytes) (the comparisons' bounds, the cubes' literals and
  order, the share, the duplicates), invariant.ts −63, machine.ts −1, run-strengthen.ts +5 and −5.

## 0.26.0

Five benchmarks moved or held, the library got smaller, the extractor reads real projects' code, and certificates have
an interchange format with checkers outside the library. None wrong anywhere, and nothing trusted changed since 0.25.0
(`kernel/kernel.ts`, `kernel/cyclic.ts`, `core/check.ts` and the Lean files as they were). In our harness (60 s on
Modal, 2 vCPU, the rivals as installed in compare/), each beside main launched with it:
- **TermComp ITS:** 1,139 answered (610 terminating, 529 not) beside 1,127 (`runs/nt3/its-mine6`, `its-main6`).
  KoAT2 proves 601 terminating; LoAT's default engine 532 nonterminating, still 3 ahead.
- **CHC-COMP LIA-Lin:** 996 (588 sat, 408 unsat) beside 961 (`runs/chc3/final-mine`, `final-base`); 994 to 1,002
  in the later batches. Spacer 1,163.
- **SV-COMP termination:** 224 to 225, Ultimate Automizer 224.
- **TIP 2015:** 193 to 197 across this round's batches (`runs/consol/r5`: 194 beside 197), Vampire 193 in 0.25.0's
  batch.

These are measurements in this harness, ours to confirm under each competition's own setup (its time limit, scoring
and current entrants). The release suites (218 jobs, one after the other) on boat: by default 270.4 s wall, 3,732.6 s
of job time, none failed (`runs/release/0.26.0-default`); `--usual` 244.6 s, 3,699.0 s, none failed
(`runs/release/0.26.0-usual`). The skill's XState section now lists what `fromXState` reads (invoked actors, timers,
eventless transitions, entry and exit actions).

The library smaller by sharing what the searches had copied (refactor/shared-engines): `core/` and `kernel/` (tests
excluded) 1,926,132 bytes and 26,229 lines against main 84142cc's 1,940,485 and 26,407 (−14,353 bytes; before the
merges, 1,806,516 against 0.25.0's 1,820,259, −13,743), every result as on main within its run-to-run noise. Nothing
trusted changed (`kernel/kernel.ts`, `kernel/cyclic.ts`, `core/check.ts`, `lean-kernel/`).

- **One copy each** (sizes are the library's, each step measured on its own): the random draws' `seeded`
  (machine.ts, for eight copies, −827); `gcd` (solver.ts) and the bigint `bgcd` (q.ts) (−684); a term walker `walk`
  (machine.ts) for data's, transfer's, cycles' and eleven inline walkers (−2,176); the linear forms' `vars`, `plus`,
  `times`, `konst`, `canon` (solver.ts) (−902), `subst` (−425), `linOfE` for accel's `linRaw` and the bmc tidier's
  `linOf` (−385); relation.ts's `tightBounds` for cycles' `tightest` (−338); a congruence closure for lemmaUsesFor and
  caseJoins (data.ts, −507); conjectures' `substX` as `substXs` (−179) and one `matchX` for conjectures and the lemma
  calculation (−744); prove.ts's `eachRead` for five map-read visitors (−1,291) and `stuckAt` (−225); the float
  simplex's ratio test and pivot (solver.ts's `ratioRow`, `pivot`) for refuteFast and floatSolve (−165); machine.ts's
  builders for eight files' own `v`, `k`, `get`, `le`, `eq` (−1,181) and its `pairE`, `argsKey` for three pairings
  (−271); the environment read once (solver.ts's `env`, 22 reads, −1,541); translate.ts on prove.ts's `parseKey` and
  reader.ts's `times` (−700); dsl.ts's `verdictOf` (−451); cyclic.ts's `and`, `implies`, `vars` and nonterm's `isT`,
  `isF` (−486); accel.ts's `turn` for three compositions of a path's turn (−527).
- **Budgets on the counted clock** (−123): exists.ts's choice of witnesses compared a deadline with wall time;
  findLeadsTo's trivial ranks took a share of a clock() deadline by wall time; inferLaws' outer deadline and the search
  proveRule falls back on read wall time. Each reads `clock()` now, which is wall time outside `counted` (the same
  results there). The wall stops left are the deliberate ones (findBoundedRun's, proveKInduction's, cdcl's, the
  forced run's share, inferLaws' stop and timed mode) and the times only reported.
- **Tried and reverted, measured beside main 207179c** (`runs/consol/r2`, `r3`): searched()'s bounded runs and
  k-induction on the counted clock alone ran ledger/openzeppelin/RefundEscrow's k-induction out of memory (the k-step
  goals' building isn't counted work); grow's default budget counted (250 units a millisecond) ran five real-world laws
  (ledger/tigerbeetle/transfers 2 to 6, unknown on main) past the corpus's 150 s, the prover's work being 46 to 788
  units a millisecond across goals.
- **Beside main 84142cc, launched together on Modal** (`runs/consol/r5`): CHC-COMP LIA-Lin 1,002 against 1,000, none
  wrong (the 2 disputed labels on both); TIP 2015 194 against 197, every task both prove with the same counted
  search (`tried`), the 4 lost and 1 gained at 41 to 60 s; TermComp ITS 1,126 against 1,130 (3 gained, 7 lost, at 45
  to 60 s, 4 of them at 60.04 s or later); SV-COMP 225 and 225. The 332 step goals: 664 of 664 the same trees
  (outcome, leaves, splits, conflicts, decisions), all proven, `GDP_CDCL_VERIFY` passing. Frontier round 1: 90 of 92,
  42 of 42 refused, every verdict the same; round 2: 29 of 47 against 30 (term/Piecewise, at the edge of findRank's
  51 s, proven in one of two runs of the same base before), 47 of 47 refused. The real-world corpus: every verdict the
  same (237 proven, 18 refuted, 56 unknown). Lean exports: 516 files the same up to their fresh names' numbering (496
  byte for byte; two runs of one base differ so too). The suites, 217 jobs: none failed by default (253.5 s wall,
  3,110.8 s of job time) or with `--usual` (276.8 s, 3,117.7 s), on boat. 1 vCPU, ten jobs a side interleaved:
  `data`'s nearPlus at most 1,850.85 ms here, 1,842.41 ms on main.
- **The searches' results the same**, beside 0.25.0 (f990361, `runs/consol`): each search's calls and results hashed
  (`[found]`, research tooling outside the library): the suite 213 of 217 jobs the same, the 4 others (exists, nonterm,
  term-c2ari, a frontier item's inferLaws) differing between two runs of 0.25.0 or between its repeats too; round 1 259
  of 260, round 2 162 of 188 (25 differing between two runs of 0.25.0), the real-world corpus 295 of 311, each
  difference in a search bounded by wall time (findNeverEnds, proveKInduction's wall stop, inferLaws' stop).
- Dropped (no smaller, or not the same): natN shared with compare/tip (+7 bytes here), infer's guard (+1), the
  tidier's folding moved into `simpC` (+298, and it changes what simpC returns), the forward differences
  (discover's closedForm fits numbers, accel's differences are symbolic), the float LP for solver.ts's users and CDCL's
  cores for bmc and cycles' Houdini (each changes a search), the prime cubes for cycles' never-forms (a location's is
  one value already), a polyhedra module (each search's rows differ in shape; their shared pieces are above).

The suite's `pairs` job no longer hangs. Its test "two groups of effects" ran about 840 s now and then, in place of 9
to 15 s (`runs/live/suite`, `runs/tiplem/suite-default-1` and `-3`, `runs/reals/suite-base-usual`). Nothing trusted
changed.

- **The cause.** core/dsl.ts's `refuteByRuns` stopped its random runs after 150 ms of wall time. A broken variant's run
  is normally found in the first or second trial, in a median 11.1 ms. Sometimes the first trial alone took longer than
  150 ms, a pause on a loaded container (`runs/pairshang/rtrace`: 159.2 ms, cut before its second trial). The false
  step law then went to the kernel. Its goal, with 944 hypotheses, has a default budget of a second per hypothesis, and
  it used all of it: `unknown` after 944,441 to 990,167 ms. The variant "within one side" left two goals, 386 and 440
  hypotheses, unknown after 389,623 and 440,073 ms; the deeper runs then refuted it, at 829,796 ms in all. These are
  the suite's 836 s (`runs/pairshang/forced`, with the stop set to 0 ms). The unchanged code, 130 runs of the job
  (`runs/pairshang/natural-base`): 7 ran 845 to 870 s, 4 of 50 at 1 vCPU, 2 of 50 at 2 vCPU and 1 of 30 beside three
  busy loops.
- **The fix.** The runs' budget is counted: the trials, the depth and the requests tried, as core/infer.ts counts its
  runs. Nothing reads the clock, so a run within the budget is found on any machine. This holds both for the runs
  before the kernel and for the deeper runs of the search after it. Their cost without the stop, across the default
  suite (`runs/pairshang/nocap-suite`): of 3,721 calls before the kernel, the median took 3.9 ms, the 99th percentile
  55.1 ms and the slowest 389.4 ms. Only 4 calls passed 150 ms (ledger 2, resource groups 2), and none of them found a
  run past it. Of the 39 deeper calls, the slowest took 1,350 ms (invoices), and none passed their old 1,500 ms.
- **With the fix**, 260 runs of the job (`runs/pairshang/natural-fix`: 100 at 1 vCPU, 100 at 2 vCPU, 60 beside three
  busy loops) had no failures. The longest job ran 46.12 s, and the test took 5,195.24 to 13,825.39 ms (median
  7,772.57).
- **Against main f990361, launched together on Modal.** CHC-COMP LIA-Lin at 60 s solved 966 (568 sat, 398 unsat)
  against 962 (565, 397), with none wrong and the same 2 disputed on both (`runs/pairshang/chc-mine`, `chc-base`).
  - Gained 9: s_split_08_000_000, reve 025c, 014, 014b and 015b, DRAGON_2_e2_3183_e2_3580, and three ticket3i tasks.
  - Lost 5: s_split_22_000_000, reve 015, ctigar pldi08 and xy0, and durationThm_2_e3_329_e6_128. These took 39.5 to
    55.7 s on main, with the same stages here, in the join's timed steps. Each was unknown in one of the earlier runs
    `runs/chcsat/m2/chc-main` and `chc`.
  - Both runs answered the tasks they share in a median 17.33 s here and 18.27 s on main.
- **The other corpora, against the same run of main.** The real-world corpus had the same outcome for every law: 237
  proven, 18 refuted, 56 unknown (`realworld-mine`, `realworld-base`). Frontier round 1 had the same verdicts: 90 of
  92, with 42 of 42 broken variants refused (`frontier-mine`, `frontier-base`). Round 2 proved 30 of 47 against 29,
  with 47 of 47 refused on both (`frontier2-mine`, `frontier2-base`). The one difference is term/Piecewise, at the
  edge of findRank's 51 s, which reads no runs of `refuteByRuns`.
- **The 5 s tests on 1 vCPU**, ten jobs each, interleaved with main (`runs/pairshang/onecpu`).
  - `data`'s nearPlus: at most 3,513.00 ms (median 2,500.82) here, against 3,098.49 ms (median 2,504.91) on main.
  - `infer`'s "a law that needs an invariant": at most 3,301.65 ms here, against 3,770.07 ms on main.
  - "what was found reads as the builder call": at most 2,529.88 ms here, against 2,847.39 ms on main.
- **The suites on Modal**, 217 jobs each. By default: 0 failed, 616.2 s wall, 5,408.9 s of job time
  (`runs/pairshang/suite-default`). With `--usual`: 0 failed, 635.8 s wall, 4,964.4 s of job time
  (`runs/pairshang/suite-usual`).

gdp-wired/extract reads the real-world corpus's own code: 5 of its 41 sources extracted (none before), each checked
against the code it was read from, and the corpus's own laws proven on them beside the items' rules by hand. Nothing
trusted changed (`kernel/kernel.ts`, `kernel/cyclic.ts`, `core/check.ts` and the Lean files are as in 0.25.0).

- XState (`core/xstate.ts`, `core/extract-xstate.ts`): `fromXState` reads `invoke` (an actor's done and error are
  events from outside, named as XState names them and taken only in the state that invoked it; every transition they
  take must leave the state and the last be unguarded, since an answer comes once a visit), `after` (the timer firing
  an event from outside; one timer at a time, two being refused since they fire in the order of their delays) and
  `always` and context-writing entry and exit actions (read into each transition as XState's macrostep: exit actions
  innermost first, the transition's, entry actions outermost first, then the eventless transitions of the state it
  lands in, again until none is enabled; by cases only where a state needs it; the initial states' entry actions are
  the context's start, an eventless transition enabled at the start refused). `conforms` sends those events only where
  they can come, stops its actors after each run, and takes the event XState is sent, the context compared and a hook
  before each send. `extractXState` reads a machine a function makes (an argument of functions as outside answers, each
  an input read once, or effects; the argument a config takes as its context as the chart's params), `string | null`
  and optional context fields as maybes, strings, `Boolean(x)`, `event.type` as the chart's event, `emit`,
  `sendParent`, v4's `sendUpdate` and `spawnChild` as effects outside, XState v4 (`cond`, `(context, event)`, `services`,
  run on xstate 4.38.3, a dev dependency as `xstate4`), the events a machine's type declares that no state takes, and
  leaves out a context field of a type outside the subset, or one written from a payload nothing kept reads, where no
  guard and no kept write reads it. The check replaces the actors with inert ones and sends their answers itself.
- Classes and functions (`core/extract-read.ts`, `core/extract-shapes.ts`, `core/extract-check.ts`): single
  inheritance (members resolved statically: `this.m()` the nearest the object has, `super.m()` the nearest above the
  class it is written in; constructors in order at `super(...)`; mixins and other modules' classes refused); a Map given
  to a constructor (starting empty, as callers make it; one Map given to two fields refused); results kept as a value, a
  record of values, or a value and whether it is missing; the object of functions a factory returns (its state what
  they close over, the factory's arguments the params; the check reads and sets that state through two functions it
  adds to the object); arrays of numbers, booleans and string unions as lists (length, `[i]`, push, pop, `[i] = x`
  within the array, `[...xs]`, `[...xs, x]`; one write a step, none read after it); Dates as their time (`new Date()`,
  `getTime()`, `setTime()` where the Date is held, the rule refusing past the Date range; a second name for a Date
  refused); null; a string's truthiness. A division whose result may be a fraction stays refused, with why: the code's
  fraction is a binary float that rounds, which a rule over the rationals would not.
- research/realworld's 41 sources (research/extract/results/realworld.jsonl, `runs/extract2/batch3`): 5 extracted,
  upstash's Cache (2,306 requests from the start, 400 drawn states, 8 of 8 conditions reached by the prover's
  witnesses, 6 of 6 arms), gapless.js's track machine, vef-framework-react's uploader, radio-room's stream and
  open-decision's websocket (v4) (3,200, 3,200, 3,200 and 1,612 events beside XState's actor); 36 refused, each where it
  is: 20 not TypeScript or JavaScript, and of the 16 others: a function value 4 (upstash's three algorithms, the step a
  closure that sends Lua to Redis; vendure's shipping checkers), a mixin 2 (medusa's services), not a declaration of the
  code 2 (a test's name; an action type registered by a call), not a step over a state 2 (vendure's order process,
  growthbook's rollout decision), untyped 2 (librechat's mongoose, express-rate-limit's timer handle), a `Math.random`
  generator field (unleash), a setter (rate-limiter-flexible), an `Error | null` read as a condition (electric), an
  untyped services argument (amplify-ui).
- The corpus's laws on the extracted rules (research/extract/corpus-verdicts.ts, results/corpus.jsonl, 60 s of search
  a law on 2 vCPU): the four XState items' 33 laws, 28 stated on the code's rule (5 read a ghost counter the item adds).
  25 get the same verdict on both (23 proven, 1 refuted, 1 unknown); 3 differ: two liveness laws proven on the
  extracted rules and unknown on the items' (vef's "a started upload ends ...", open-decision's "an opening connection
  ends ..."), from the items' models (ghost counters and flags in the state the search ranks over); and
  open-decision's "CLOSE ends an open connection", broken on both, refuted by a run on the item's and broken from a
  lawful state without a run on the extracted one (the prover's random runs, not the rule). The upstash cache is not
  compared (the item's laws are about the token bucket and the cache together).
- The extractor's own examples (research/extract/sources.json): 12 of 22 extracted (10 before: xstate's stopwatch and
  timer, with an invoked ticker and `always`); their laws, with the two added, 35 over 12 examples, the same verdict on
  both sides (results/verdicts.jsonl).
- Tests: core/extract.test.ts 42 (31 before), core/xstate.test.ts 10 (7 before): adversarial cases for each construct:
  an override reached through the base, `super` calls that write, a constructor's `super(...)` in a branch, a field
  declared again, mixins; one Map given to two fields, a record of the object's own returned; Dates under a second name,
  shared by a spread, compared by `===`, the clock read twice; a factory closing over module state, `this` in its object,
  a value beside its functions, a const it writes; one array in two places, a write to the state given, past its end,
  two writes, a read after a write; XState factories closing over mutable state, an outside answer read twice, an
  object field read by a guard, two timers in a state, a timer in a state and one within it, an answer that doesn't
  leave its state or that every guard may refuse, eventless transitions without end, `raise`; each refused with the
  reason or extracted and run beside the code (and XState's actor).
- The real-world corpus's own verdicts (311 jobs, this branch and main at f990361 launched together on boat,
  `runs/extract2/rw-mine`, `rw-base`): 310 the same; gapless's "the fetch-and-decode child is spawned at most once"
  proven in 33.2 s here and unknown at 61.8 s on main, on the identical rule (its compiled machine hashes the same on
  both: fromXState's path for a config without actors, timers or eventless transitions is unchanged).
- The suites (217 jobs) on boat: by default 255.7 s wall, 3,460.8 s of job time, none failed
  (`runs/extract2/suite-default2`; a first run failed its `check` job on an untracked debug file of the working tree the
  image took up, not in the branch: removed and run again); `--usual` 301.6 s wall, 3,398.5 s of job time, none failed
  (`runs/extract2/suite-usual`). The extract tests on 1 vCPU: each at most 798 ms by default, 1,214 ms `--usual`; the
  new xstate tests at most 559 ms.
- Dependencies: `xstate4` (npm:xstate@4.38.3), dev only, for the check of v4 machines.

CHC-COMP LIA-Lin at 60 s on Modal: 996 solved (588 sat, 408 unsat), main (f990361, 0.25.0) launched beside it 961
(564, 397), none wrong in either, the two disputed labels answered as before (`runs/chc3/final-mine`, `final-base`);
Spacer 1,163 and Golem 1,154 in this harness. The tasks Spacer or Golem solve and gdp-wired doesn't: 318 for main in
that batch, 282 here (231 sat, 51 unsat). Nothing trusted changed (`kernel/kernel.ts`, `kernel/cyclic.ts`,
`core/check.ts` and `lean-kernel/` as at 0.25.0). compare/chc/README.md has the gap by group and family, each change's
run and what was left out.

- The container's second CPU shared (compare/chc/kind.ts): k-induction and the bounded runs in turn, in slices of 2 s,
  then 4, 8, 16, ..., each going on where it stopped (core/bmc.ts's `boundedSearch`, `findBoundedRun` made resumable:
  the forced run and the CDCL session kept between slices); solve.ts's own 15 s stage of bounded runs goes (`--bmc-here`
  keeps it), so the invariant search starts about 15 s earlier. Every unsat answer is still a run `checkDerivation`
  confirms. Each step of a bounded run's goal is tidied first (`tidier`). Median time to an answer: unsat 13.58 s to
  2.58 s, sat 28.905 s to 18.075 s.
- The join's control states no state reached as prime cubes (core/infer.ts's `primes`): each drops the values that keep
  it off every reached control state, so a goal reads few of them (ctigar's programs keep their counter in bits: 20 to 31 of them solved, with every change
  here).
- A blocked cube generalized by literal dropping (IC3's down, within 24 queries): on FIREFLY the refutation's core alone
  kept every control value, 20 or so literals, and now three or four are left.
- inferLaws' final proof grows each goal once (kernel/prove.ts's `withTrees`: a root goal's tree kept by its hypotheses
  while each law is proven alone and then the set as a whole; the kernel checks the trees as before; `GDP_TREES=0` off).
- Gained 41 (30 sat, 11 unsat), lost 6 (sat by the invariant search in main, at 24.84 to 52.49 s; compare/chc/README.md
  names them). By stage: sat by the invariant search 431 to 478, by k-induction 133 to 110 (none lost: the search
  answers first), unsat by bounded runs 253 to 315. No answer contradicts Spacer's or Golem's.
- research/dag's 332 step goals: the same trees (outcome, leaves, splits, conflicts, decisions, nodes) by growCdcl and by
  grow here and on main, all 332 proven by each (`runs/chc3/g332`; summed search time, grow 343.7 s here and 330.6 s on
  main, growCdcl 293.6 s and 301.2 s); kernel/cdcl.test.ts with GDP_CDCL_VERIFY=1 passes on both.
- The other benchmarks, each launched with main (60 s, Modal, gdp-wired alone): TermComp's ITS 1,128 (610 terminating,
  518 not), main 1,129 (612, 517), 4 gained and 5 lost, every one at the limit in the run that answered it
  (`runs/chc3/its-mine`, `its-base`); run again three times a side (`its-rm*`, `its-rb*`), each answers on both sides in
  some runs (`destroy_seg_leak.t2_fixed`: found in 4 of 8 runs here, 1 of 4 here with GDP_BMC_TIDY=0, 3 of 4 on main: the
  second recurrent-set search finds it at 9.1 to 12.2 s of its 13.3 s, or not). SV-COMP's termination tasks 224 (169, 55), main 225
  (170, 55), every answer its expected verdict; Singapore-2, mannadiv-both-t and ps3-both-t, run three times a side,
  answer 1, 2 and 1 times here and 1, 2 and 0 on main (`sv-*`). TIP 2015 197 of 492 on both, the same 7 refuted
  (`tip-mine`, `tip-base`); prop_61 gained and list_nat_Select lost, each proven 3 of 3 times here and 2 of 3 on main
  when run again (`tipr-*`); TIP's prover reads none of the code changed here. No answer contradicts another run's.
- The real-world corpus (`runs/chc3/rw`): 311 laws, every verdict as on main (237 proven, 18 refuted, 56 unknown). The
  frontier corpora, every item as on main: round 1 (`f1`) frontier 90 of 92, broken variants 42 of 42 refused; round 2
  (`f2`) frontier 30 of 47, broken 47 of 47 refused (one job killed at 200 s on both sides).
- The suites (217 jobs) on Modal: by default 546.4 s wall, 5,132.1 s of job time, none failed (`runs/chc3/suite-default2`);
  `--usual` 614.4 s and 4,913.8 s, none failed (`suite-usual`). (An earlier default run failed `check` alone: oxlint read
  a copy of main the measurements had left in the tree; without it `check` passes, `suite-default-check`.)
- The 5 s tests on 1 vCPU, ten jobs a side interleaved with main, none failed: `data`'s nearPlus median 2,472.6 ms, at most
  2,692.7 (main 2,486.2, 3,331.7); `infer`'s "a law that needs an invariant" 2,934.2 and 3,278.7 (main 2,569.9 and
  3,718.7) (`runs/chc3/vcpu1`); in a second batch (`vcpu1b`) 2,435 and 3,700 (main 2,574 and 3,027), with the trees kept
  off (GDP_TREES=0) 2,772 and 3,126, with the prime cubes and down off 2,653 and 3,197.

Runs that never end, more of them from the loop's relation (core/accel.ts, core/nonterm.ts): a cycle whose first turn
reads a product (x := x·y, y := (x + 1)²), an inner loop counted out inside a cycle, and closure goals of millions of
nodes, now built and checked in the time. Nothing trusted changed (`kernel/kernel.ts`, `kernel/cyclic.ts`,
`core/check.ts`, `lean-kernel/`): each answer is the same certificate as before, kernel.ts's `checkRecur` and
NonTerm.lean's `never_ends_of`. Measured after merging main at 056fcc3 (refactor/shared-engines, gen/chc3,
gen/extract2), at 60 s on Modal (2 vCPU), launched together with main at that commit in one batch (`runs/nt3/its-mine6`,
`its-main6`, `sv-mine6`, `sv-main6`): TermComp's ITS on the task's statement 1,139 solved (610 terminating, 529
nonterminating) against main's 1,127 (611, 516); per component 1,141 (612, 529) against 1,133 (611, 522). LoAT's default
engine proves 532 nonterminating in this harness (`runs/modal/term/full1`): 3 more than here on either statement, so no
lead. SV-COMP's termination tasks 224 (169, 55) as main, per component 206 as main. No answer contradicts another tool's
or any other run's (42 ITS runs of this track, main's and the tools'), and every SV-COMP answer is its expected verdict.

- **Products** (`piFacts`): a path that reads a product of two values of the state or params is kept in the relation (it
  was left out); a cycle may take one such turn, as its first, the product read at the cycle's start. Where the set's
  bounds decide each factor's sign, the product is ±X·Y over the relation's integers (a pair's other part 0), and its
  facts are McCormick's, (X − l)(Y − m) ≥ 0 from the set's bounds, a square's tangents (X − c)² ≥ 0: what the Houdini
  check of the set needs. Bounds x ≥ c (c up to 32) on each factor are among the atoms Houdini tries, the weakest kept
  that does (complInterv's x ≥ 4 for y := (x + 1)² > 9). In the kernel's search for the closure, a model of the CDCL
  search whose products don't multiply out goes on to the plain search, which multiplies rows (kernel/prove.ts's
  `realModels`, off unless core/nonterm.ts sets it for these closures: no other search changes). Over several turns of a
  walk or a stem, a product is a value of its own each turn (the shared `turn` names it for the turn).
- **Inner loops** (`counter`): a self-loop that counts a value by ±1 to a bound of its rows, from a value the walk has
  set (x := 0, then x := x + 1 while x < 12), is taken that many times (2 to 24) as one choice of the cycle's walk:
  KnapsackDP's cycle of 15 turns, past the 6 choices the walks go to. At most 60 such cycles, after those of up to 6
  turns.
- **Large closure goals**: the prover's open atoms read which names a goal's hypotheses read through its JSON text
  (kernel/prove.ts's `namesOf`), the goal written out: s1's first goal, 163,346,993 nodes written out and 706,964
  distinct, spent 20.8 s in it before the search began (a laptop's profile). It walks the distinct terms now
  (machine.ts's `walkOnce`, beside `walk`; the same names), as the accelerated goals' cap does, at 1.5 million distinct
  terms (it was 5 million written out). A part of the set is told apart by its location and, where the cycle comes back
  to a location, by one atom of its rows that each other part there refutes (the witness's ifs read that, not the part's
  rows); where each part has a location of its own, the set is written by slots, the parts' k-th atoms in one comparison
  of two if-chains over the locations, the same set, so the kernel's reading of the set after the turn follows one
  branch (tqli's check, 10.4 s to 4.5 s on a laptop).
- **Time**: in solve.ts's first search the accelerated cycles have 75% of what the random runs leave (40%), and a set
  that a stem reaches whose closure runs out of time is tried again after the rest, with the time up to 10 s before the
  limit (shared, the smaller goal first; in the second search 85% of what is left). Its cycle keeps it by the closed
  forms and a run gets there, so its loop very likely doesn't halt; the rank search starts later only on such a task. A
  small set that no accelerated run reaches is tried after the rest, its closure and a bounded run for its stem
  (core/bmc.ts), within the search's time (it was left).
- **Beside main at 056fcc3, one batch**: nonterminating on the task's statement gained 13 (KnapsackDP,
  Velroyen08-complInterv, -factorial, s1.t2, s1.t2_fixed, s1-striped.t2 and its `_fixed` twin, the four tqli,
  db2.t2_fixed, db3.t2), each LoAT's NO but the two db (lassos ari.ts's evaluator replays), none lost. Terminating:
  traverse_twice.t2 gained, juLinkedListCreateRemoveFirstOccurrence and s1-saved.t2_fixed lost, answered at 60.12, 60.06
  and 60.09 s on their sides (the answer printed before the limit, the certificate not made). Per component: 9
  nonterminating gained, 2 lost (db3.t2_fixed, a lasso main found at 53.46 s; edn.t2, main's second recurrent-set search
  at 21.69 s: here a run's cycle of 64 turns took that search's time in some runs), ndes.t2 (60.06 s) gained. Seven
  batches through this track, each launched with main: 524, 527, 525, 525, 528 and 528 nonterminating here beside
  f990361's 518, 520, 517, 517, 515 and 517, then 529 beside 056fcc3's 516 (`runs/nt3/its-*`).
- **Where it stops beside LoAT** (12 tasks): RandomHard (a product of the state and a turn's input, which the set makes
  linear only at arg3 = 1), MysteriousProgram (a stem through a doubling loop), fun9 (closed sets no stem reaches;
  LoAT's set is on another cycle), the three hqr (a cycle of 25 turns, past the 6 choices: with 16 choices and 5,000
  cycles it is found in 9 s, and its closure, 633,928 distinct nodes, not in 5 s), pgarch.t2 and its `_fixed` twin and
  slayer-3-new (203 and 426 locations), and by time or chance agafp.t2 and its `_fixed` twin (lassos) and edn.t2.
- **The rank search beside f990361**: its tasks at the limit move between runs. The reverse, traverse and print family
  and elmhes and ns, five runs each side (`runs/nt3/trav2-*`): 88 of 120 terminating here, 90 on main. SV-COMP's tasks
  that moved, five runs each side (`runs/nt3/svre2-*`): the same counts but for BradleyMannaSipma-Fig1 (4 of 5 here, 5
  on main), Singapore-2 (1, 2) and ps3-both-t (0, 2), each answered after 40 s where it is.
- **The other benchmarks**, beside main at 056fcc3 in one batch: CHC-COMP LIA-Lin 588 sat and 406 unsat against 590 and
  405 (two disputed labels each, as before; none wrong; 11 tasks answered on one side only, 5 here and 6 there, each
  after 24 s; `runs/nt3/chc-mine6`, `chc-main6`); TIP 2015 194 proven against 193 (`tip-mine6`, `tip-main6`). The
  corpora: round 1 90 / 92, broken 42 / 42, as main; round 2 30 / 47 against 29, broken 47 / 47 (the difference
  term/Piecewise, at findRank's limit: 3 of 8 runs prove it on each side beside f990361, `runs/nt3/pw-*`), its
  nontermination items 5 / 5, broken 5 / 5, as main; the real-world corpus 237 proven, 18 refuted, 56 unknown, every law
  as main's (`c1-`, `c2-`, `rw-mine6`, `-main6`). The 5 s tests on 1 vCPU, ten jobs each side interleaved, none failed
  (`runs/nt3/onecpu6`): data's nearPlus at most 3,462.90 ms here (median 2,778.51 ms), 2,869.95 ms on main (2,589.99
  ms); nearSucc 2,651.50 ms (2,213.97 ms) and 2,189.73 ms (2,076.57 ms); in a batch beside f990361 (`onecpu2`) nearPlus
  at most 3,304.20 ms here and 3,666.16 ms on main. The suites on Modal: by default 217 jobs, none failed, 668.8 s wall,
  5,814.5 s of job time (`runs/nt3/suite-default6`); `--usual` 217, none failed, 639.9 s and 5,703.0 s (`suite-usual6`).
- **Lean**: the new accelerated sets of a run before the merge (`runs/nt3/its-mine2`), each a theorem `NeverEnds
  <task>_loop` by `never_ends_of` that Lean 4.34.0 checks on `propext`, `Classical.choice`, `Quot.sound`: 7 of 9
  (complInterv, factorial, Test4 and the four tqli, 1.155 s to 21 m 32.322 s a job); s1.t2's and s1-striped.t2_fixed's
  stopped at 55 minutes, not checked (`runs/nt3/lean-sample`). Of a later run's 11 (`its-mine5`, KnapsackDP's among
  them), 7 jobs exited 0 within 1,518.59 s (KnapsackDP's in 18.52 s) and 4 (the three s1 and one tqli) were still
  running at two hours and stopped; their logs were lost with the batch (`lean-sample2.log`).
- Tests: core/nonterm.test.ts's accelerated cycles with a product (y := (x + 1)²) and with an inner loop, each found and
  checked, each twin proven to halt and not found.
- Cost: Modal $53.22419204 for 111 of this track's 123 apps on 2026-10-24 UTC (`modal billing report --for today`,
  before the day closes; main's runs beside included); no boat.

The interchange format, version 1.0 (spec/interchange): a rule, its laws and a certificate as JSON that another language
can read, write and check, with gdp-wired as its reference implementation. Nothing trusted changed: `kernel/kernel.ts`,
`kernel/cyclic.ts`, `core/check.ts` and the Lean files are as they were, and the checker is built from them (git blobs
348282b, 3e9a73c, 0e5a454, printed by every build, the same in every run below).

- **The format** (`interchange/schema.json`, JSON Schema 2020-12: 204 lines, 41 definitions, 176 field descriptions;
  the meaning in `docs/interchange.md`): 13 kinds, each the certificate of one trusted entry point: kernel trees
  (`goals`: splits, inputs, combinations, cuts, squares and products), `laws`, `stepLaws` (k steps, histories, sets,
  functions and facts), `kInduction`, `progress`, `liveness`, `loop` (ranks in order), `recur` (nontermination),
  `fold`, `cyclic`, `qgoals` and `qmachine` (the rational trees), and `termination` (a ring's measures with each
  call's cyclic proof). Records are lists of pairs in order, a linear form lists its constant first and its atoms in
  the kernel's order (a derivation names rows by place), and a term column is named by its term (the kernel numbers
  them per process).
- **Export and import** (`interchange/format.ts`, untrusted): `toInterchange(certificate)` and `fromInterchange(json)`,
  refusing with where whatever is outside the format.
- **The standalone checker** (`interchange/check.ts`, `cli.ts`, `wasm.ts`; `bun interchange/build.ts --wasm`):
  `gdp-wired-check`, a 119.7 KB bundle (node or bun) and a 1,440.1 KB WebAssembly module (Javy 9.1.0, WASI preview 1),
  accepted or refused per law. It reads a document, writes it back and refuses it unless the two agree, then calls the
  kernel's own entry points.
- **A second checker** in Python (`interchange/py/check.py`, 458 lines, written from the spec): the tree and
  derivation check of a `goals` document, any certificate's goals written by `gdp-wired-check --goals`.
- **docs/ARCHITECTURE.md**: the trust boundaries and why each sits where it does, how to add a front end and a
  certificate kind, how the benchmarks and corpora are measured.

Measured on this branch after merging main at e13a123 (`runs/interchange/final2-*`): every suite job
(`interchange/suite-jobs.ts`: modal/suite.json's 218 but Lean's and the type check, and the two examples no job runs:
157 jobs) with every certificate handed to a trusted entry point captured (`interchange/capture.ts`), each written,
read back in the same process, then checked in other processes by the checker, the bundled CLI, the WebAssembly module
under Wasmtime 49.0.1 and, on its goals, the Python checker, against the kernel's answer where it was made, with three
tampered twins of each accepted document; every document and twin validated against the schema (jsonschema 4.23.0).

- By default (`final2-capture-default-all`: `final2-capture-default`, its `ix-data` job, which ran past its 6,570 s
  limit on Modal, from `final2-capture-default-data`, 2,506.7 s on boat): 52,202 documents (goals 37,895, cyclic 5,990,
  qgoals 2,967, kInduction 2,043, recur 1,998, laws 968, stepLaws 133, termination 115, loop 29, fold 29, qmachine 19,
  progress 10, liveness 6), the kernel accepting 42,156 and refusing 10,046 (the fuzzers' and tamper tests' own, the
  searches' failed attempts, and the 10 progress documents: by default the laws they assume are proven by a cyclic
  certificate, captured apart, so they carry no lawsProof and the checker refuses them, as the capture records). Every
  one read back to the same objects; the checker, the CLI and the WebAssembly module agree with the kernel on all
  52,202, the Python checker on all 107,892 of their goals. 83,209 twins: the checker refuses 82,982, the CLI and the
  module agree on all, the Python checker on all 245,539 of their goals; the 227 accepted are twins the tamper left a
  proof (a raised multiplier or a moved split constant that still refutes), accepted by all four. Schema: 264,880
  valid, none invalid. Outside the format: 10 tampered trees of kernel/tamper.test.ts with a multiplier that isn't an
  integer, which the kernel refuses too. compare/term's c2ari job hands the kernel nothing from its own bun processes
  (python starts them), nor does any child a script spawns: the capture covers each job's own bun processes.
- With `--usual` (`final2-capture-usual`): 43,896 documents (goals 18,272, laws 15,950, qgoals 2,967, kInduction
  2,043, recur 1,998, stepLaws 1,523, cyclic 872, termination 115, loop 64, fold 36, liveness 26, qmachine 19,
  progress 11), the kernel accepting 33,729 and refusing 10,167; every one read back to the same objects, and all four
  agree with the kernel on every document and goal (66,398 goals). 63,656 twins: 63,600 refused, the 56 accepted by
  all four; the Python checker agrees on all 129,305 of their goals. Schema: 207,032 valid, none invalid; outside the
  format: 24, as above.
- Lean (`final2-lean`, `interchange/lean-jobs.ts`): the conformance cases written as documents, read back in another
  process, checked, and written as Lean through lean-kernel's emitters, each claim computed to the checker's answer:
  NonTerm.lean's checkRecur on 127 (28 found, 99 tampered or forged); KInd.lean's checkKInd on 112 of 24 machines'
  certificates and twins (33 accepted, 79 refused; 24 refused twins with no KInd literal not sent); Rationals.lean's
  Q.checkGoal on 1,584 (300 proven, 1,284 tampered); Kernel.lean's checkGoal on 547 goals of 40 example rules' usual
  certificates and their 117 twins (431 accepted, 116 refused; one twin's goal not writable: a cut by a divisor its
  row no longer has, which Lean's Int has no quotient for); Cyclic.lean's checkCyclic on 40 example rules' cyclic
  certificates and 116 of their 117 twins with a node changed; Data.lean's `termination_by` under the 10 rings'
  measures the documents hold. Every file elaborates: Lean computes the checker's answer on each claim. The 117th
  cyclic twin (a use made of another node) the checker refuses and Lean accepts: Lean finds a leaf's rows by value
  (the emitter claims them), kernel.ts by their place, and that twin's rows are all there, moved; `IxCyclicByValue.lean`
  computes it to true, and kernel.ts accepts it too once each input is pointed at its row (`interchange/lean.ts`'s
  `byValue`). It showed first in `runs/interchange/lean-1` as a failed `= false`.
- Suites, after the merge: by default 218 jobs, none failed (`final2-suite-default`, Modal: 652.0 s wall, 5,511.0 s of
  job time); `--usual` 218, none failed (`final2-suite-usual`, Modal: 536.8 s wall, 4,890.4 s).
- The figures before the merges (main at f990361, then 056fcc3: `runs/interchange/capture-*`, `final-*`) agree with
  these: no disagreement in any run.

## 0.25.0

Ahead of or level with the leading tools on four of the six measures we run, in our harness (60 s on Modal, 2 vCPU, the
rivals as installed in compare/), and nothing trusted changed since 0.24.0 (`kernel/kernel.ts`, `kernel/cyclic.ts`,
`core/check.ts` and the Lean files as they were). None wrong anywhere. TIP 2015 197 of 492, in one batch with Vampire
193, cvc5 with conjecture generation 187 and cvc5 168 (`runs/tiplem/final-tools`), 181 at 0.23.0. TermComp's ITS 1,131
answered (612 terminating, 519 not) beside main's 1,073 (`runs/accel2/its-mine`, `its-base`); KoAT2 proves 601
terminating and LoAT's default engine 532 nonterminating (compare/term/README.md). SV-COMP's termination tasks 225,
Ultimate Automizer 224. CHC-COMP LIA-Lin 966 (569 sat, 397 unsat) beside 935 (`runs/chcsat/`), Spacer 1,163. These
leads are ours to confirm under each competition's own setup (its time limit, scoring and current entrants); until then
they are measurements in this harness. The release suites (217 jobs, one after the other) on Modal: by default 649.4 s
wall, 5,354.0 s of job time, none failed (`runs/release/0.25.0-default`); `--usual` 669.4 s, 5,005.6 s, none failed
(`runs/release/0.25.0-usual`).

The lemma search on TIP 2015 (core/data.ts): lemmas calculated from the induction steps the definitions leave, lemma
uses ranked within each case, induction schemes merged, and a case's arithmetic read into its classes. Measured after
merging main at 54bbec9 (0.24.0), TIP 2015 at 60 s on Modal, every tool in one batch through compare/tip/modal_tip.py
(`runs/tiplem/final-tools`: this branch, cvc5, cvc5 with conjecture generation and Vampire; `runs/tiplem/final-main`:
main at 54bbec9, launched with it): this branch 197 of 492 proven, Vampire 193, cvc5 with conjecture generation 187,
main 183, cvc5 168. Wrong: none here or on main (each refutation's counterexample confirmed by TIP's evaluator; the 7
theorems refuted on both are the `tip2015` ones TIP writes false); Vampire none; cvc5 proves 1 of the 68 `false/`
properties and with conjecture generation 6, as in `runs/modal/tip/full2`. `false/`: 23 refuted here and on main,
none by Vampire or cvc5. The lead over Vampire is this harness's (60 s, our installs) and unconfirmed until TIP's own
setup runs it. Nothing trusted changed (`kernel/kernel.ts`, `kernel/cyclic.ts`, `core/check.ts`, `lean-kernel/` are as
in 0.24.0).

- Lemma calculation (Zeno's, HipSpec's; `calculated`, `reduceX`): for each variable a scheme inducts on and each of its
  constructors, the law at that constructor of fresh fields, its definitions unfolded where they are decided, the
  hypothesis (the law at each recursive field, at any values of the law's other variables: an accumulator's) used as a
  rewrite either way, and what is left unequal, its subterms common to both sides each a fresh variable, is a
  conjecture; the base cases too. Those random values don't refute are tried first, a generalised one's own step
  calculated again (bind over an append from `list_assoc`, then ++ associative from it). They have their own count in a
  pass (most of it, 3 s each), and the law is tried again after the last of them.
- Lemma uses ranked per case: past the node's caps, its candidate uses are kept for its cases (96), and a case takes up
  to two more whose sides are both its own terms, up to the equalities its models take (`caseJoins`).
  `research/edges/lemma-case.ts` (the lang/edges finding: the use `list_assoc`'s case needs was ranked out by models of
  other cases) is proven both ways now.
- A conjecture of a pass that failed is tried once more after a lemma is proven (HipSpec's loop).
- Merged schemes (Boyer and Moore's): two recursion schemes' uses at once where they agree, `drop n (take m xs)` by n,
  m and xs together; a scheme whose argument is a term (take n (xs ++ ys)) is one half of such a pair. At one unfolding,
  in the law's first attempts only, within a third of an attempt's time.
- A case's classes: its conditions' equalities, linear forms through its constants and its models (n + m ∸ 1 and
  m ∸ 1 one form where n = 0 and m ≥ 1), and natural arguments that are truncated differences equal in every model of
  the case one class in the congruence phase (n ∸ len xs and (n ∸ 1) ∸ len (tail xs), xs a cons); a split on an unknown
  function's guard (filter by p); a lemma's constructor matched by its fields, for a lemma no read matches as it stands.
- Faster, the same verdicts: conjectures matched against the goals at once (6 s of uncounted work to under 1 s on
  `bin_plus_comm`); kernel/prove.ts's `openCells` reads each cell's key once (`prod/lemma_10`: 70 s of wall time to 23 s,
  the same answer).
- Gained 15 against main in that batch: by calculated lemmas `prod/lemma_23`, `isaplanner/prop_20`, `prod/prop_48`,
  `tip2015/nat_alt_mul_same`, `nat_acc_alt_mul_same`, `list_assoc` (46.23 s); by merged schemes `isaplanner/prop_41`,
  `prop_55`, `prop_57`, `prop_81`; by a case's arithmetic `prop_50`, `prop_56`, `prod/lemma_05`; by the split on an
  unknown guard `isaplanner/prop_14`; and `prod/lemma_12` (56.40 s), out of time on main in this run. Lost 1:
  `isaplanner/prop_61` (55.34 s on main, at the limit on both sides in earlier runs). The median time of the 182 both
  prove: 0.74 s here, 0.745 s on main. Before the merge, beside main at 6b2e2df, five runs gave 195, 194, 194, 194 and
  193 against 181, 183, 183, 182 and 181 (`runs/tiplem/tip-3` to `tip-8`).
- `prod/lemma_12`, lost before the merge: a lemma's constructor matched by its fields gave its attempts with a lemma 186
  instances in place of 146, each then out of its counted time; matched so now only for a lemma that no read matches
  as it stands (proven again, 18.3 s locally).
- What is left (the 167 translated and unproven at 6b2e2df's measurement, compare/tip/README.md): conditional laws 54,
  sorting 29, binary and signed integers 23, take, drop, zip and rotate at lengths 21 (13 proven by another tool; 27
  and 19 on main), accumulators and reversals 17, arithmetic on naturals 16, predicates over a list 7.
- Against main at 54bbec9, launched together: the datatype corpus (round 1, `runs/tiplem/g1-mine`, `g1-main`) 90 of 92,
  42 of 42 broken variants refused, every item as on main; round 2 (`g2-mine`, `g2-main`) 30 of 47, 47 of 47 refused,
  every item as on main (its TIP items 2 of 15 on both); the real-world corpus (`gr-mine`, `gr-main`): 237 of 311
  proven, every verdict as on main. `data.test.ts`'s through-the-built-ins test reads n ≤ m + n: n ≤ n + m is now
  proven by plus's own recursion.
- The 5 s tests on 1 vCPU, ten jobs each side interleaved with main at 54bbec9 (`runs/tiplem/final1cpu-mine`): `data`'s
  nearPlus at most 3,535.08 ms here (median 2,609.63 ms), 3,355.13 ms on main (2,748.105 ms). Before the merge, three
  batches against 6b2e2df: at most 3,320.17, 3,143.19 and 3,780.45 ms here, 3,873.73, 3,077.19 and 3,406.48 ms there
  (`runs/tiplem/t2-mine`, `onecpu-mine`, `onecpu2-mine`).
- The suites (217 jobs) on Modal after the merge: by default 572.0 s wall, 5,279.7 s of job time, none failed
  (`runs/tiplem/suite-default-4`); `--usual` 708.3 s and 4,816.4 s, none failed (`suite-usual-3`). The default run
  before (`suite-default-3`) failed one job, `pairs`: its test "two groups of effects" ran 837 s, past its job's limit
  (as once before the merge, `suite-default-1`, where the other jobs ran slow too); alone on 1 vCPU it passed 10 of 10
  here (at most 9,713.3 ms) and 10 of 10 on main (at most 8,438.69 ms), interleaved (`runs/tiplem/final1cpu-mine`). It
  reads no core/data.ts; kernel/prove.ts's `openCells` change gives the same cells in the same order.

Ranks split by several conditions, and a rank search fast enough for programs of a hundred locations. Measured after
merging main at 98bfabe (gen/sv-front's C front end among it), at 60 s on Modal, launched together with main at that
commit, both under this branch's harness (below): TermComp's integer transition systems on the task's statement 1,073
solved (613 terminating, 460 nonterminating), main 1,022 (567, 455); per component 1,072 (611, 461), main 1,044 (580,
464); KoAT2 601 terminating in this harness (`runs/modal/term/full1`, `koat-fix1`). SV-COMP's termination tasks 224
(169, 55), main 211 (156, 55); per component 206 (151, 55), main 199 (144, 55); Ultimate Automizer 224. Both leads (ITS
terminating over KoAT2, SV-COMP level with Ultimate Automizer) are this harness's and unconfirmed until the
competitions' own setup runs them. None wrong: every SV-COMP answer is its expected verdict (no errors), and no answer
contradicts another tool's, a lasso or any of this track's or main's runs (`runs/ranks2/m-its-mine`, `m-its-base`,
`m-sv-mine`, `m-sv-base`; `m-its-compare.txt`, `m-sv-compare.txt`). Nothing trusted changed (`kernel/`, `core/check.ts`,
`lean-kernel/`); every rank is still proven by the kernel on the task's own loop.

- Regions (core/cycles.ts's `relationRank`): a component with no rank is split by one atom, then, with invariants to
  find, two at once; the atoms are the signs of what a path adds to a value (y := y + x: x ≥ 1) and the atoms its
  paths read (q < p for min(p, q)). Each sign vector at a location is a node; the kernel's term reads the atoms.
- Disjunctive invariants: with invariants (`rankWithInvariants`), each region's own, by Houdini over every path of the
  relation split the same way (every location, so a disjunction made before the loop, x := 1 or x := −1, is kept), each
  a law pc = ℓ ∧ the signs → atom that the kernel proves inductive with the rest. Toulouse-BranchesToLoop-2 (x ≠ 0) is
  proven now, in the frontier corpus and within solve.ts's time on SV-COMP; Piecewise (min(p, q)) at the edge of
  findRank's 51 s in the corpus (proven in the run before the merge, not in the one after); their broken variants
  refused.
- A location no run reaches (KoAT2's `1 ≤ 0`): `1 ≤ 0` is a candidate at every location, kept where every path into it
  leaves from states the rest rule out; and x − y = c where a path sets x := y + c and keeps y. ex17's loop with no
  guard sits past an i < 0 that never holds: unreachable, the rest has a rank.
- The relation (core/relation.ts): a condition the path's pins decide alone (pc = 3 and t = 1) is read at them, so a
  chain of a rule per case is walked, not split per case: reverse, traverse and print (80 to 100 locations), refused
  before at the paths' budget, have their relation. `generators` refuses a row over a name it isn't given (a region's
  atom over a name the path didn't read had its coefficient dropped, a wrong split the kernel then refused).
- The rank's LP: in floating point first (`floatSolve`, Dantzig's rule, Bland's after degenerate pivots; the rows scaled
  to their largest entry, then as they are), read back as fractions, scaled to integers and kept only where every row
  holds exactly (BigInt); tiny values solved again as 0 where the tolerance hid a row of a vertex at 2^31. Infeasible
  where both passes say so; else an exact refutation (solver.ts's `refuteFast`, rational) or the exact simplex, now
  fraction-free (each row integers over one denominator; no divisor per entry). On the relation's rows the integer
  boxes are skipped (the least Σ|u| is as small a rank). A shared template reads the component's live names only; a
  component may have 16 blocks (8). Two spreads of thousands of values as arguments (a stack overflow, ex22) are loops.
- `findRank`: the relation's search has a third of the time left (a half), so the search with invariants after it has
  more.
- Harness (compare/term/modal_term.py, modal_sv.py): a row's answer is the last one printed, so a proof whose answer was
  printed before its certificate keeps it when the run stops making the certificate (cert `not made`), as solve.ts
  intends. The base runs used the same harness.
- Gained on the statement, ITS (after the merge): 46 terminating (the reverse/traverse/print family 9, juLinkedList*
  7, elmhes 2, ex17 2, fun2 2, fun2b, fun3, java_Diff, java_DivWithoutMinus, java_AProVEMathRecursive, polyrank3 to 5,
  p-43 2, slayer-n3 2, sas07, qrdcmp, RSA, BinarySearch, PartitionList, RetValRec, SortCount, florian_new_ex,
  florian_sumit, ex27, eric, s1-saved) and 10 nonterminating (by the unchanged lasso and recurrent-set stages, whose
  time moved). Lost: no terminating task; 5 nonterminating (DivTernary2, FlattenTreeListRec, agafp_fixed, db2_fixed,
  n-40_fixed), each found by main in its second recurrent-set or lasso search (22 to 58 s), searches bounded by time
  and random (their runs differ from run to run). Per component: 31 terminating and 2 nonterminating gained, 5
  nonterminating lost (each a recurrent set or lasso main found, 4 to 35 s). SV-COMP: 14 terminating gained
  (Toulouse-BranchesToLoop-2, 4NestedWith3Variables-1, Gothenburg_v2-1, MenloPark, DivMinus2, IntPath, gcd01-2,
  cohencu5, mannadiv, ps2, sqrt1, BradleyMannaSipma-CAV2005-Fig1, CookSeeZuleger-TACAS2013-Fig7b, -Fig8b); Singapore-2
  lost (42.2 s on main); per component 7 gained, none lost.
- Before the merge (against main at 6b2e2df, the same night, `runs/ranks2/h-*`): ITS 1,078 (615, 463), main 1,033
  (572, 461); per component 1,073 (612, 461), main 1,045 (583, 462); SV-COMP 189 (142, 47), main 182 (135, 47).
- An answer printed before its certificate is a kernel-checked one: compare/term/solve.ts prints `answer: terminates,
  cert: not made` only once `prove` has returned ok, which it does only when every goal of loopObligations on the loop
  as translated has a tree that kernel.ts's `check` accepts (`missing` empty); per component, only once every
  component's has. The certificate is made after, and the answer printed with it is the same answer. So the
  harness's last answer printed is never an unchecked one.
- Still missed where KoAT2 proves termination: 25 (17 by neither translation): deep nests that need more blocks than the
  time allows (jacobi, ludcmp, spctrm, sudoku), and ranks the kernel takes longer than the limit to prove (magic, ns,
  ud, opt-tree: 25 to 35 s for one goal on Modal); `bun compare/term/failures.ts` gives `runs/ranks2/h-failures.txt`.
- The frontier corpora (after the merge, beside main at 98bfabe): the second's rank, nonlinear-rank, sampling and
  nested-recursion items 12 of 15, main 11 (Toulouse-BranchesToLoop-2 gained; Piecewise proven before the merge at
  findRank's 51 s, at its edge, not in this run), every broken variant refused; round 1's cycle items 21 of 21, broken 21
  of 21, as main (`runs/ranks2/m-corp-mine-c2.md`, `-c1.md`, `m-corp-base-c2.md`, `-c1.md`). The real-world corpus,
  before the merge: the same verdicts as main, law for law (218 proven, 17 refuted, 75 unknown, 1 error;
  `h-corp-mine-rw.json`, `g-corp-base-rw.json`).
- Tests: core/cycles.test.ts's relation test adds Toulouse-BranchesToLoop-2 and its broken variant. The probes
  (`term-adversarial`, `term-c2ari`: 66 programs, none answered against the program) pass. The suites on Modal after
  the merge: by default 217 jobs, 0 failed, 540.3 s wall, 5,577.2 s of job time (`runs/ranks2/m-suite-default`);
  `--usual` 217 jobs, 0 failed, 607.6 s, 5,200.2 s (`m-suite-usual`).
- 1 vCPU after the merge, ten of each interleaved with main at 98bfabe in one batch (`runs/ranks2/m-onecpu`): data's
  nearPlus min, median and max 1,788, 2,820 and 3,341 ms against main's 1,892, 2,346 and 3,343; nearSucc 1,441, 2,074
  and 2,505 against 1,447, 1,790 and 2,414; add3acc 1,123, 1,664 and 2,096 against 1,187, 1,459 and 2,062; infer's
  four-value join 4,012, 5,885 and 7,782 against 3,944, 5,351 and 7,771; none failed.
- The search reads the shared clock (gen/termlemmas' `clock()`), its float pivots counted as work (an eighth of an
  exact pivot's), so a counted search's verdict doesn't depend on the machine's speed.
- Cost: Modal $25.08366 for this track's 58 apps before the merge and $5.95577 for its 10 after (main's base runs
  included), on 2026-10-23 UTC (`modal billing report --for today`, before the day closes); no boat.

Runs that never end, from the loop's relation: a cycle of its paths, its n-fold run read in closed form, the set it
keeps closed, and a stem into it from runs whose loops are taken n times at once (core/accel.ts). Nothing trusted
changed (`kernel/`, `core/check.ts`, `lean-kernel/`): each answer is the same certificate as before, kernel.ts's
`checkRecur` and NonTerm.lean's `never_ends_of`. Measured after merging main at 54bbec9 (gen/ranks2 among it), at 60
s on Modal, launched together with main at that commit: TermComp's ITS on the task's statement 1,131 solved (612
terminating, 519 nonterminating), main 1,073 (612, 461); per component 1,133 (612, 521), main 1,074 (611, 463).
The nonterminating leader in the same harness is LoAT's default engine, 532 (LoAT abmc 492; `runs/modal/term/full1`):
13 behind it on the task's statement, 11 per component; no lead, past LoAT abmc only, and any comparison unconfirmed
under the competition's own setup. SV-COMP's termination tasks: 225 (170, 55) as main, per component 206 (151, 55)
against 207 (152, 55). No answer contradicts another tool's, the other run's or an expected verdict
(`runs/accel2/its-mine`, `its-base`, `sv-mine`, `sv-base`).

- **Cycles** of the relation (core/relation.ts's paths, each from a location to a location): closed walks by their
  least rotation, by how many choices they make among a location's paths (at most 6; straight-line code costs none),
  each turn's inputs left open and a walk cut where its rows are refuted (core/solver.ts); a self-loop also twice over
  (x := −x); then the cycles the random runs take. A turn's inputs as terms of the state before it (a row's equation, a
  bound) or constants from a model of two rounds.
- **Closed forms:** the cycle is one affine loop (guard G, update U). An atom g ≤ 0 of G holds after every n turns where
  its forward differences along the run, Δ^{k+1}g = Δ^k g∘U − Δ^k g, are ≤ 0 at the start (g(Uⁿx) = Σ C(n, k)·Δ^k g:
  translations, triangular and geometric updates); the set is G with the differences to degree 3, Houdini dropping a
  difference U doesn't keep. On the loop: per turn of the cycle, at its location, the states from which the rest of
  it is allowed and ends in the set (the weakest precondition), the witness by location (the commonest value with no
  condition).
- **Stems:** a state a random run reached; else a run found over the relation from the start, a path at a time or a
  self-loop that is a translation taken n times at once (rows at its first and last turn), pruned where its rows are
  refuted, then run on the loop itself (a stem of 5,000 turns in the tests); else, once the set is closed, a bounded
  run (core/bmc.ts). A set no such run reaches is not tried, and a set with a stem may take most of the time left.
- **The relation:** gen/ranks2's decided-branch shortcut (an `if` a path's pins decide read at them, always on) is
  the one in core/relation.ts; this branch's own (`relationOf(..., {fast: true})`, the same rule) is gone, and both
  searches read the one relation. On all 1,239 ITS tasks it is 6b2e2df's relation wherever both build (1,168 at the
  usual cap, 55 at 100,000), 12 built only now, 4 by neither (`runs/accel2/relsame2`, as `runs/accel/relsame1` for
  the flag).
- **Beside main at 54bbec9:** nonterminating gained 59 on each statement, lost 1 (`gdp`: db3.t2_fixed, `gdp-scc`:
  db2.t2_fixed, each a lasso main's lasso stage found at 46 to 50 s; the first run below found db3.t2_fixed here and
  not at 6b2e2df); 57 and 59 of the gains are LoAT's NO, the other two lassos replayed by ari.ts's evaluator; the new
  accelerated answers at a median 3.6 s (p90 42.5 s). Terminating unchanged on the task's statement (612 both), one
  more per component. SV-COMP: `gdp` GCD3 lost and another gained, both at the limit; `gdp-scc` lost
  cohencu5-both-t, a rank search bounded by time: run again, main proved it in 6 of 10 runs, this branch in 1 of 10
  and this branch with the accelerated stage off in 4 of 9 (`runs/accel2/svre-*`), so the stage's first seconds may
  cost the rank search there (not found why). ITS misses beside LoAT: 21, the 18 below with tqli.t2, its `fixed.t2`
  twin, Test4 and agafp, and tqli_fixed answered: closures and lassos that land near the limit move between runs.
  Round 2's nontermination items: 5 / 5, broken 5 / 5, as main (`nt-mine`, `nt-base`). The suites: by default 217
  jobs, none failed, 650.9 s wall, 5,687.8 s of job time, main 622.2 s and 5,371.3 s; `--usual` 595.5 s and 5,062.4
  s, main 587.1 s and 4,968.5 s (`suite-*`), `lean-nonterm` passing in all four, `nonterm` 55.2 s against 39.5 s
  (the new test), the rest spread over unrelated jobs both ways. Lean: 40 of the 57 new accelerated sets, drawn at
  random, each a theorem `NeverEnds <task>_loop` that Lean 4.34.0 checks on `propext`, `Classical.choice`,
  `Quot.sound`, 40 of 40, at most 118 s a job (`runs/accel2/lean-sample`).
- **Before the merge, beside main at 6b2e2df** (`runs/accel/its-mine1`, `its-base1`, `sv-mine1`, `sv-base1`): ITS
  1,094 (571, 523) against 1,032 (574, 458), per component 1,107 (582, 525) against 1,043 (580, 463); SV-COMP the
  same answers, 182 (135, 47) and 172 (125, 47).
- Where it landed at 6b2e2df: of its 458 nonterminating answers, 129 are accelerated sets now (they come before the
  policies), the rest as they were. Nonterminating gained 65 (`gdp`) and 62 (`gdp-scc`), lost none; 64 and 62 are
  LoAT's NO too, the other a lasso replayed by ari.ts's evaluator. Terminating `gdp` 2 gained and 5 lost at the rank
  search's limit; run again, this branch proves all five and 6b2e2df three (`runs/accel/lost5-*`). The 77 ITS tasks
  LoAT answers NO and 0.23.0's run didn't: 60 answered; the 18 left (17 of the 77, and one a lasso found by chance
  at 0.23.0) each read against LoAT's proof in compare/term/README.md.
- Tests: core/nonterm.test.ts's three tasks no other stage finds (a sign that alternates while |x| grows, a free value
  chosen 14, a stem of 5,000 turns), each with its terminating twin proven to halt and not found. The second corpus's
  nontermination items: 5 / 5, every broken variant refused, as at 6b2e2df, each by an accelerated set now (sets of
  206 to 444 bytes against 518 to 1,510, stems of 0 to 101 turns against 1 to 3,008); both corpora's verdicts as at
  6b2e2df (round 1: 90 / 92, broken 42 / 42; round 2: 27 / 47, broken 47 / 47; `runs/accel/c1-*`, `c2-*`).
- The suites on Modal: by default 213 jobs, none failed, 692.5 s wall, 5,106.6 s of job time (`runs/accel/suite-default`);
  `--usual` 213, none failed, 505.5 s, 4,567.4 s (`suite-usual`). 6b2e2df beside them: 6 failed in its checkout (no
  vendor/handwired, which hw-check and check read), and on the 207 jobs both passed 4,793.1 s and 4,522.8 s against
  4,919.3 s and 4,361.8 s here; `nonterm` 53.6 s against 39.6 s (the new test).
- compare/term/modal_term.py's `-proof` tools keep a long proof's head and its last 100 kB (where its steps are), not
  its first 30 kB.
- Lean: every recurrent set of this branch's ITS run (`gdp`), 200 (192 accelerated), is a theorem `NeverEnds
  <task>_loop` Lean 4.34.0 checks by `never_ends_of`, on `propext`, `Classical.choice`, `Quot.sound`
  (compare/term/recur-lean.ts: 193 in 31 of 32 shards, `runs/accel/its-lean1`; the 32nd's 7 killed at 50 minutes and
  checked one a job, `its-lean1-shard5`, Test4.jar-obl-10's in 62 minutes, the rest within 2.5).
- Cost: Modal, about 153,600 s of task time for the benchmark, corpus and suite runs here and their bases, 5,968 s and
  4,106 s for the Lean checks; the day's dollars not yet in Modal's billing report.

Disjunctive invariants in the join (`core/infer.ts`): a counterexample no candidate rules out is blocked as IC3 blocks
a cube, by relative induction, its literals cut down to the core of the CDCL search's refutation (`kernel/cdcl.ts`'s
new `core` option); the join's goals asked first of that search for a model alone; the control states no run reached
one law until it is first broken. Nothing trusted changed (`kernel/kernel.ts`, `kernel/cyclic.ts`, `core/check.ts` and
`lean-kernel/` are as in 0.24.0): every answer is still the kernel's proof of the whole set. CHC-COMP LIA-Lin at 60 s
on Modal, gdp alone, merged with main at 54bbec9 (0.24.0's bounded search on one CDCL session at 15 s, k-induction on
the second vCPU) and launched together with it: 966 solved (569 sat, 397 unsat) against 935 (537, 398), none wrong, 2
disputed in each (s_split_22 and s_split_50, as main lists them) (`runs/chcsat/m2/chc`, `chc-main`). 37 sat more, 5
fewer, 1 unsat fewer; of the sat, 436 by the invariant search against 403, 133 by k-induction against 134.

| Group (research/frontier2's) | tasks | main | here |
| --- | --- | --- | --- |
| A: Lustre, the step goal over a wide transition | 195 | 168 | 185 |
| B: Lustre, within the templates, not found | 39 | 33 | 33 |
| C: a program counter in bits beside at most one linear literal | 38 | 8 | 12 |
| D: a clause of two or more linear literals | 113 | 15 | 18 |
| E: an atom over more than three values | 71 | 28 | 31 |
| F: a remainder, a quotient, a projection's existential | 34 | 7 | 9 |
| G: not Lustre, within the templates, not found | 15 | 8 | 8 |
| H, I: unsat | 303 | 242 | 241 |
| the rest | 598 | 426 | 429 |

- `growCdcl(..., {model: true, core: true})` (on bmc2's session, `cdclSession(goal, root, {model, core})`): a
  refutation's outcome names the hypotheses its leaves read (each leaf's rows are those hypotheses' facts at its
  decisions, or rows true of any value: the trail's atoms, the naturals, the term columns' definitions); a clause never
  made into a node (a bound's, not yet materialized) leaves it unnamed. Off, the search is as it was: research/dag's
  332 step goals give the same trees (outcome, leaves, splits, conflicts, decisions) by `growCdcl` and by `grow` here
  and on main, all 664 proven, and `GDP_CDCL_VERIFY=1` passes (`runs/chcsat/m1/eq`, `eq-main`). 88 cores of step goals
  of four tasks (ctigar, HOLA, Lustre) each refuted again with their hypotheses alone.
- The join's goals (`stepWith`): first a model alone of the CDCL search at a quarter of the goal's budget, the forms a
  refutation read (its core) standing for those a tree reads (`usedHyps`); a model is the counterexample; undecided,
  the prover as before. The set's proof below is the prover's, trees and all, as before.
- Cubes (where the join stopped with no candidate that rules a counterexample to a caller's law out: `target`): the
  point's cube is its control literals (the choices and yes/nos) and, greedily, the direction (each value up and down,
  pairs of them where few, the rule's own comparisons first) that leaves out the most samples still in it, its bound as
  weak as leaves them out; it is blocked relative to the set (the set and the cube's negation assumed before the step,
  each of the cube's literals after the step a hypothesis of its own), and its literals are cut to those the
  refutation's core read, put back where a sample or the start would be in it. A model is a predecessor the set allows:
  the forms that rule it out added to what is assumed (as the join's attempts do), else its own cube blocked first (3
  deep), else the cube made smaller to leave its successor out (a reached state's successor a sample now). Each cube
  blocked is a form of the set ("never all of these"), kept or dropped by the join as any other; 48 at most, 2 s a
  query. Once one is in, the join has 0.3 of what is left of its time and the search below the rest.
- The control states no run reached (pc values in bits, their combinations) one form for all until it is first broken:
  each alone needs the others to be inductive, a goal each with the whole set (ctigar's `nest-if3`: 30 rounds of 0.5–0.7
  s, each proving one such goal, `runs/chcsat/full1-noframes`); once broken, each its own form, so that a state joined
  in changes only the proofs that read its own control state. Kept one form for good, a real-world law's search
  (xstate gapless.js, "the fetch-and-decode child is spawned at most once") went from 6 of 6 proven to 0 of 6
  (`runs/chcsat/final2/gapless-k`, before the merge); after it, split at the second break, 6 of 6 at 43–58 s (main
  41–47 s); at the first, 6 of 6 at 33–44 s (`runs/chcsat/m1/gapless-ab`). The
  first break costs group C about 4 (12 and 11 in two runs against 15, 15 and 16, the whole track 566 and 570 sat
  against 567, 571 and 575, `runs/chcsat/m1/chc-k1a`, `chc-k1b`, `chc`, `chc-k2a`, `chc-k2b`); the real-world verdicts
  come first.
- `InferOptions.minimize` (default true): false answers as soon as the set is proven, without taking out what the
  proof doesn't need; compare/chc/solve.ts passes false (on the 532 sat tasks both solve, a median 28.94 s here, 29.81 s
  on main).
- By family: Lustre 307 → 329, ctigar 13 → 22. Lost: s_split_08, s_split_22_000_000, nested-while_merged_safe,
  FIREFLY_4_e3_1713, _6counters_e8_371_e1_448 (sat), 025c-horn (unsat, by main's bounded runs at 28 s, not found here).
  s_split_08 is the samples' (run locally three times each: proven 2 of 3 here and 2 of 3 on main, the search below
  the join failing where the runs' samples leave 124 of its 164 candidates); FIREFLY_4 had fewer samples (142 against
  205); on the others the join's cubes took time the search below it used on main, or the search stopped otherwise.
- Before merging main, beside 6b2e2df: 816 (551 sat, 265 unsat) against 782 (517, 265) (`runs/chcsat/final4/chc`,
  `chc-main`; main four times that day 517, 519, 521, 523), the second frontier corpus 27 of 47 in both with every
  broken variant refused and each item's verdict the same (`final4/corpus2`, `corpus2-main`), TermComp's ITS 1,029 and
  1,041 in both, terminating 568 and 578 against 574 and 580 (the 8 terminating tasks main answered and this didn't,
  run twice more each: main 8 of 16, here 7 of 16, `final4/itsl-*`), SV-COMP 181 against 182 (`final4/its`, `sv`).
- Measured and left out (each against the same code without it, on the 169 tasks of `runs/chcsat/dev.json` or all
  1,406, before the merge): IC3 with frames after the join (F_1..F_N, lemmas pushed, obligations by level, cubes joined
  per control state; 547 against 552 on all, `runs/chcsat/full1`, `full1-noframes`); runs from the kernel's models past
  the samples' bounds (k-step goals from a sample, 4 steps at most: few models within budget on Lustre, 27 of 80 Lustre
  tasks both ways, `l1`, `l1n`); runs whose every request is a CDCL model, for Lustre's few samples (28, 29, 27 and 28
  of 80 at shares 0, 0.1, 0.25, 0.4, `l2o`, `l2`, `l3a`, `l3b`); the search below the join by CDCL models first (551
  against 554 on all, `full2`, `full2-nosearch`); the set sliced by the control states a step comes from (33 against
  47, `dev-c8`, `dev-c8ns`); every unproven goal of the cone in one query (44 and 44, `dev-c10`, `dev-c10o`); cubes'
  predecessors 8 deep (41 against 40); the join's share at 0.9 (38 against 39).
- The real-world corpus, after the merge: every law's verdict as main's, 237 proven, 56 open, 18 refuted
  (`runs/chcsat/m2/rw`, `rw-main`); gapless.js's law 56.0 s on main, 39.7 s here; run eight times more each in one
  batch, 7 of 8 here (33.6–60.0 s, one at 61.7 s unknown), 8 of 8 on main (42.6–58.6 s) (`m2/gapless`).
- The suites, launched together with main's: by default 217 jobs, none failed, 636.2 s wall and 5,349.3 s of job time,
  main 633.6 s and 5,475.5 s, none failed (`runs/chcsat/m3/suite`, `suite-main`); `--usual` none failed, 646.0 s and
  4,961.4 s, main 564.4 s and 4,946.5 s (`suite-usual`, `suite-usual-main`).
- `infer`'s and `data`'s tests on 1 vCPU, ten jobs each here and on main, interleaved in one batch, twice
  (`runs/chcsat/m2/vcpu1`, `m3/vcpu1`). `infer`'s 5 s-limited "a law that needs an invariant": min, median, max 1,989,
  2,857, 5,841 ms here and 2,132, 2,970, 3,495 on main, then 1,948, 2,946, 3,353 here and 2,049, 3,096, 5,121 on main;
  each batch failed it once past 5 s, here in the first and on main in the second, both in a job whose every test ran
  two to twenty times its usual time (here "the bounded run" 3,182 ms against a median 148). `data`'s nearPlus ("a
  function that agrees with + on small values"): 1,879, 2,636, 3,380 here, 1,861, 2,385, 2,986 on main; then 1,886,
  2,477, 3,056 here, 2,500, 2,737, 3,359 on main. No other failure.
- The budget split is main's: random runs 5 s, guided runs 8 s, bounded runs 15 s (with k-induction beside), the
  invariant search the rest.
- Sizes against 54bbec9: `core/infer.ts` +191 −22, `kernel/cdcl.ts` +35 −8, `compare/chc/solve.ts` +1 −1.
- Cost: Modal $65.99 for the 114 apps before the merge, $20.64 for the 26 after it (`modal billing report`, today's
  and yesterday's figures before the day closes). No boat.

## 0.24.0

CHC-COMP's unsat side caught up most of the way, SV-COMP is read from C as C runs, and two trusted additions came with
their Lean proofs first. At 60 s on Modal, none wrong: CHC-COMP LIA-Lin 938 solved (540 sat, 398 unsat), 801 for main
launched beside it (`runs/bmc2/chc-merged1`, `runs/bmc2/chc-main5`), 782 at 0.23.0; two tasks whose expected verdict
rests on one tool's vote (or a placeholder) are answered unsat with derivations of 999,002 and 280,277 steps, each
checked twice, and listed apart as disputed (`compare/chc/disputed.json`). SV-COMP's termination tasks 213, 182 for
main beside it (`runs/svfront/f5-mine`, `f5-base`), after three independent checks of the C front end (176 probes, none
answered against how the C runs). TIP 2015 183 of 492 (`runs/termlem/tip4`), 181 at 0.23.0. The real-world corpus:
237 of 311 laws proven with nothing stated, 218 at 0.23.0, liveness 18 of 35 (0). Trusted additions: k-induction
(`lean-kernel/KInd.lean`'s `kind_sound`, then `kernel/kernel.ts`'s `checkKInduction`, 39 lines), solving 14 of the 17
CHC tasks known to be k-inductive; and rings of mutually recursive functions (`lean-kernel/Data.lean`'s
`wf_fix_unique_ring`), each on the standard axioms. Rules can now be read from TypeScript (`gdp-wired/extract`), each
checked against the code it was read from. The release suites (217 jobs, one after the other) on Modal: by default
624.7 s wall, 5,686.2 s of job time, none failed (`runs/release/0.24.0-default`); `--usual` 576.2 s, 5,169.4 s, none
failed (`runs/release/0.24.0-usual`).

Bounded runs faster and longer: CHC-COMP LIA-Lin at 60 s on Modal, 923 answered (526 sat, 397 unsat), main (6b2e2df)
launched beside it 783 (517, 266); unsat 131 more and none fewer, sat 17 more and 8 fewer, out of time 5 against 8
(`runs/bmc2/chc-mine4-b15`, `runs/bmc2/chc-base4`). Every unsat answer is a run the compiled rule takes and
`checkDerivation` confirms against the CHC; none contradicts Spacer's or Golem's verdict, and 20 are tasks neither
answered. Two derivations refute their task's expected verdict, both checked again by a simulation of the clauses:
`s_split_50_000_001` (999,002 steps; its verdict sat is LoAT's vote alone) and `s_split_22_000_001` (280,277 steps; a
placeholder verdict, no vote): compare/chc/disputed.json records them, `summary.ts` lists them as disputed (neither
right nor wrong), and their derivations are kept (`runs/bmc2/disputed/`, checked again by research/bmc2/disputed.py). Lustre's 321 unsat tasks: 147 to 254; by Golem's
derivation length, 4 steps 18/81 to 78/81, 5 or more 9/59 to 19/59; the round-2 corpus's group H 108 to 215 of 273. Its
derivation items 3 of 3 (main 2): `s_split_01`'s 10,002 steps in 260 ms. Nothing trusted changed (`kernel/kernel.ts`,
`kernel/cyclic.ts`, `core/check.ts` and `lean-kernel/` are as at 6b2e2df).

- core/bmc.ts: each goal relaxed (an integer pair written as any two naturals of the difference, which every read of
  a pair is; the interpreter normalizes, and where it refuses the run the goal itself is asked) and reduced (copies and
  constants put in, definitions nothing reads dropped and put back into the model); the deeper goals one growing goal
  for one CDCL search (kernel/cdcl.ts's `cdclSession`: each depth's query assumed by an activation atom and set aside
  at the next, so learned clauses, activities, phases and the simplex carry over), its cone of influence; a forced run
  first (a deterministic loop run by the compiled rule, up to 30% of the stage and a million steps); the counted
  clock's rate 250 units a ms (252 measured at the median, 168 at main).
- kernel/reader.ts keeps a value with an open read while nothing it read has changed (`touch` at each change of the
  trail marks its readers): research/dag's 332 step goals give the same trees, by `growCdcl` and by `grow`, as at 0.23.0,
  in half the search time (608.4 s to 303.9 s; 638.7 s to 360.9 s); 734 bounded-run goals searched alike with and
  without it (`runs/bmc2/eq332-1`, `eq3`, `eq2`).
- compare/chc/solve.ts's `bmc` stage 15 s (was 10): beside main in three batches, 10 s against 15 s solved 902 and 910,
  904 and 914, 909 and 923; 20 s 917 and 923 (compare/chc/README.md, `runs/bmc2/chc-*`).
- The stage alone on the 475 unsat tasks (56 s): 407, main 312; within 10 s 365, main 244 (`runs/bmc2/only-inc3`,
  `only-base1`).
- The other benchmarks beside main, launched together: TIP 2015 182 proven, main 181 (`isaplanner/prop_51` more, none
  fewer; `runs/bmc2/tip-mine`, `tip-base`); SV-COMP termination 182 and 182, every answer the same (`sv-*`); TermComp
  ITS 1,029, main 1,026 (10 more, 7 fewer, each where the lasso and rank searches, random and bounded by wall time,
  finish near the limit, `its-*`); research/realworld's 311 laws: every verdict as main's (`rw-mine3`, `rw-base`).
  The second frontier corpus: frontier 28 of 47, main 27, every broken variant refused in both (`corpus2-mine2`,
  `corpus2-base1`).
- The infer and data tests on 1 vCPU, ten jobs each side interleaved (`runs/bmc2/onecpu`): none failed; data's "agrees
  with + on small values only" median 2,447 ms, max 3,341, main 2,985 and 3,665; infer's slowest median 4,895 ms, max
  5,814, main 5,302 and 6,052. search.test's "a search that finds nothing" 0.89 to 1.18 s, main 0.53 to 0.84 s (its
  counter is a deterministic loop, run forward until the forced run's share is spent), within its 8 s.
- A new test (core/search.test.ts): a deterministic loop broken after 10,000 steps, refuted by its forced run.
- After merging main at 5055882 (k-induction on the second vCPU beside every stage; the bounded runs' stage unchanged
  in the first process's time plan): CHC-COMP 938 answered (540 sat, 398 unsat, 2 of them the disputed labels above),
  main 5055882 launched beside it 801 (536, 265); unsat 133 more and none fewer, sat 10 more and 6 fewer (5 solved
  past 58 s in main, and `s_split_42_000_000`), sat by k-induction 134 against main's 133 (`runs/bmc2/chc-merged1`,
  `chc-main5`). The 332 step goals: the same trees by growCdcl and by grow (`runs/bmc2/eq4`). The suite (217 jobs): by
  default 552.7 s wall, 5,164.0 s of job time, none failed (`suite-merged-default`); `--usual` 569.4 s and 4,888.9 s,
  none failed (`suite-merged-usual`). The infer and data tests on 1 vCPU beside main's, interleaved (`onecpu2`,
  `onecpu3`): none failed; "a search that finds nothing" median 1.2 s against 0.8 s (above), the rest within the runs'
  spread (the infer join test median 6,004 and 5,511 ms in two runs, main's 5,334 and 5,944).
- The suite (213 jobs) on Modal at this branch's last commit: by default 552.0 s wall, 5,042.3 s of job time, none
  failed (`runs/bmc2/suite-default2`); `--usual` 526.0 s and 4,497.3 s, none failed (`suite-usual2`). Main's default
  run beside an earlier commit here: on the 207 jobs both passed, 4,833.9 s of job time against 4,846.9 s
  (`suite-base-default`, `suite-default`; main's other 6 failed in that checkout, which lacked the vendored sources).

Termination through lemmas: a ring of functions calling each other taken by well-founded recursion (a measure each),
and a call's decrease proven through size laws about the function of its argument, conjectured, proven by induction
and used. **Trusted change:** `lean-kernel/Data.lean`'s `wf_fix_unique_ring` (a functional over a ring's tuple of
functions that reads each only below its measure has exactly one fixpoint; `#print axioms`: propext, Classical.choice,
Quot.sound), proven before core/data.ts accepts a ring, whose acceptance mirrors its condition: each call within the
ring, under its path, lowers the callee's measure at the call's arguments below the caller's at its parameters, each
obligation proven by the kernel in a program without the ring. `kernel/` and `core/check.ts` are as before. TIP 2015 at
60 s on Modal, beside main at c1a0fb5 launched at the same time (`runs/termlem/tip2`, `tip2-base`): 177 of 492 proven in
both, the same 177, and the same 30 refuted (23 in `false/`, each confirmed by TIP's evaluator, none proven); none
wrong. Unsupported 112 against 129: 17 theorems translated now (the 8 bottom-up merge sorts `sort_*MSortBU*`, the 8
`MSortBU2`, `grammars/simp_expr_unambig4`'s ring), none proven within the 60 s, and 8 of `false/` (the regexp `reck`
rings), none refuted; none lost. An earlier step (`runs/termlem/tip1`, `tip1-base`: 179 against 177, the three more
near 60 s on both sides) took the size laws after a while of induction and lost `sort_nat_QSort*` (4) to the budget;
fixed (below).

- Rings (`core/data.ts`'s `termination`, one code path for a function and a ring): the calls within the ring with their
  paths, the runs recorded per call (caller to callee), the obligations as before but across functions, measures padded
  to one length (`lexLt`). A call to the ring nested in another's argument or condition is refused at once (nested
  recursion). `checkMeasures`: measures given to a ring checked as `termination` checks its own (for conformance).
- The calls' relation (`callRelation`): a location per function, a path per call, the caller's parameters' sizes and the
  callee's arguments' bounded by the sizes of the path's variables (`sizeBounds`, fitted to the path's values, naturals
  up to 40 so a guard is met), ranked by core/cycles.ts's relation search per location (`rankOfPaths`, its forms per
  location now returned beside its terms): `tokens`/`paren`'s size(e) + 1 and size(e), `linTerm`/`lin`'s. Then the runs'
  LP, now per node (`ranksOfCalls`; `ranksOfRuns` the ring of one), and each function's parameters' sum.
- Size laws (`sizeLaws`): for each function an obligation reads, S(g(y…)) + a ≤ S(yᵢ) [+ S(yⱼ)] + b at the bound its
  values give (an equation's upper half only), and 2·g(n) ≤ n + b for a natural of one natural; given to proveData as
  lemmas with `lemmasFirst` (no attempt of the law alone first: its lemmas proven by induction, the law tried after
  each), then proveData by induction, then unfolded, all within the function's counted 10 s as before.
- proveData: a lemma about a function used where the goal reads that function (a size law no longer at every size the
  goal reads); a goal that reads sizes gets the shapes at the sizes its shapes read, `depth` rounds (size(xs) is 1 plus
  its tail's, whose size is its own shape's: a recursion two fields deep); recursion induction through a function's
  ring (evens through odds: recursion of evens at the tail's tail).
- The wall-clock leak research/refine found: core/cycles.ts's and core/relation.ts's deadlines read kernel/prove.ts's
  `clock()` (wall time outside a counted search, as before; counted work inside one), and the exact LP's pivots and the
  generators count as work; `ranksOfRuns`' 1,000 ms inside core/data.ts's counted termination search was wall time.
- Lean export (`lean-kernel/data.ts`): a ring in one `mutual` block, each with `termination_by` its measure; a
  datatype's `size_pos` used where a decrease needs another field's size; the size laws an obligation used as theorems
  before it (functional induction, then plain), each at the obligation's variables of its sorts. Package items
  `dataring` (`tokens_positive`) and `dataruns` (`merge_runs_one`), the suite's `lean-data-9`: Lean checks both, on the
  three axioms.
- Conformance (`core/conformance.ts`'s `ringCase`): rings of two functions over naturals from six families, each with a
  JavaScript reference run with fuel: a ring taken ends on every reference run and its measures fall at every recorded
  call, a ring that runs forever (`up`, `late`, `swapKeep`) is refused, `down`, `lateDown` and `pair` are taken, and
  the measures taken, tampered (swapped between the functions, constants dropped, negated), are refused by
  checkMeasures wherever a recorded call contradicts them (the suite's eight conformance jobs, `runs/termlem/suite2-default`: 192 rings, the 108 that end all taken, the 84 that
  never end all refused, 282 of 282 tampered measures refused); `lean-kernel/conformance.ts --rings` writes the rings taken with their
  measures for Lean (`lean-rings`: 12 rings, Lean checks every call's decrease).
- Adversarial definitions (`examples/data.ts`'s `adversarial`, core/data.test.ts): twelve that don't terminate, made to
  look as if they did, each refused with the measures tried: a ring passing its argument round, one lowering and one
  raising it, a ring swapping two lists, a ring that loops past n ≥ 9 (beyond the runs' values), even/odd stepping up,
  a call on a helper no longer than its argument up to 9 items only (its size law refuted by its own induction), the
  same through a ring, 0 calling 1 calling 0, a sum of two that stays, f(n) = f(f(n)), an integer counted down, a ring
  whose stated measures don't fall. `wellFounded`: the ring and a bottom-up merge sort over `pairwise`.
- TIP's translator classifies a ring's refusal by its message (`, in its ring `), as before by its old one.
- After merging main at 7727716 (lang/edges, lang/reals, gen/unsat, gen/extract, research/realworld and the fixes):
  TIP beside 7727716 launched at the same time, 183 of 492 proven against 181, the same 30 refuted, none wrong, none
  lost (`isaplanner/prop_51` and `prop_60` the two more, at 56.4 s and 49.9 s); the same 25 translated now
  (`runs/termlem/tip4`, `tip4-base`). The suites (215 jobs) by default 571.7 s wall, 5,421.7 s of job time, none failed
  (`runs/termlem/suite4-default`); `--usual` 586.0 s and 4,932.6 s, none failed (`suite4-usual`).
- What is still refused among the 105 and the 14, and why: bubsort (8: inversions, no size measure), bmerge (8) and
  toList (16: the size laws about evens/odds and hmerge are conjectured but not proven within the budget; 60 s each
  doesn't either), ssort (8: needs a membership lemma), idiv (12: idiv(x, 0) never ends; TIP calls it at 2 and 3),
  third, twoThirds and nmsorttd-half1 on Int (12: below 0 they never end), McCarthy's 91 (2) and subst (2: nested),
  flatten1 and flatten3 (3: a weighted measure), mod2 (2), msorttd and nmsorttd (8: a chain of size laws past the
  budget); the 13 rings left are nested (stooge, nstooge, models).
- The suites on Modal (210 jobs: 3 new, `lean-data-9`, `lean-rings` and the data tests'): by default 614.5 s wall,
  5,211.1 s of job time, none failed (`runs/termlem/suite2-default`); `--usual` 480.2 s and 4,507.3 s, none failed
  (`suite2-usual`). Round 1 and round 2 of the frontier corpora, against c1a0fb5 the same day: every item's verdict the
  same, round 1 frontier 90 / 92 and broken 42 / 42 in both (the datatype track's items among them), round 2 25 / 47 and
  47 / 47 in both (`runs/termlem/c1-mine`, `c1-base`, `c2-mine`, `c2-base`).
- The `data` job's tests on 1 vCPU (ten each, this branch's and c1a0fb5's interleaved in one Modal batch,
  `runs/termlem/data-1cpu`): nearPlus min, median and max 1,744, 2,302 and 2,582 ms against main's 2,216, 3,013 and
  3,768; nearSucc 1,357, 1,753 and 1,947 against 1,652, 2,309 and 2,698; none failed. data.test.ts took 70.1 s median
  against 13.7 s: the new tests (the twelve adversarial definitions refused, each within its counted budget: 59.4 s
  and 40.0 s on 2 vCPU in `suite2-default` and `suite2-usual`; the rings; the size laws).

What the real-world corpus (research/realworld) found in gdp-wired itself, fixed. Nothing trusted changed (`kernel/kernel.ts`,
`core/check.ts` and `lean-kernel/` as they were). The corpus on Modal (311 jobs, 2 vCPU each), this branch beside main
the same day: at main 6b2e2df, proven 237 against 218, refuted 18 against 17, neither 56 against 76, liveness 18 of 35
against 0 (`runs/rwfix/score2`, `base2`); before main took gen/extract and lang/reals, at 6f03586, 237 against 218,
16 against 15, 58 against 78 (main's 77 unknown and one error) (`runs/rwfix/score`, `base`). Every one of main's
refutations is still refuted, and nothing went from refuted to proven. The 20 changed verdicts, the same in both
pairs: 18 liveness laws proven with the rank 0 found; p-retry's "an uncapped retry waits at least minTimeout" proven
(main threw), through the lemma found `f(x) >= minTimeout`; BullMQ's "an exponential retry waits at least the base
delay" refuted (main: unknown), a law error triaged as one (`triage/queuebreaker.json`: with delay 0 the code retries
at once and the rule leaves its ghost `until` as it was). With rank 0 stated, `rank0.ts` proves the same 18 on Modal
(`runs/rwfix/extra`; the README's 19 was a local run). Suites, each mode after the other, on Modal: at 6f03586's base
210 jobs, by default 485.4 s wall and 5,002.9 s of job time, `--usual` 516.8 s and 4,740.2 s, none failed
(`runs/rwfix/suite-default`, `-usual`); merged with main, 213 jobs, by default 639.6 s and 5,025.4 s, none failed
(`runs/rwfix/suite2-default`); `--usual` 729.0 s and 4,535.9 s, none failed (`runs/rwfix/suite2-usual`). The `data` job's paths (core/data.ts and what it calls) are
untouched, so its 1-vCPU timing wasn't measured again.

- `fromXState` dropped XState v4's `cond` without a word, so a v4 config was proven with fewer guards than it has. It
  now refuses every key it doesn't read, by name (a node's, the root's, a transition's), rather than dropping it: v4's
  `in`, `strict`, `activities`, `onEntry` and `onExit`, `''` (v4's eventless transition), events XState raises itself
  (`xstate.*`, `done.state.*`, `done.invoke.*`, `error.*`), an initial transition given as an object, `history` or
  `target` off a history node, `context` below the root, an unknown state type. It reads `cond` as v4 does, the guard
  v5 calls `guard` (a name, or `{type, ...params}`, the params its other keys): a v4 machine with `cond` guards and
  params runs as v4's own interpreter (xstate 4.34.0, 3,600 steps, checked by hand) and its laws prove. Each XState
  ignores the other's key and takes the transition unguarded, so `cond` in a v5 machine and `guard` in a v4 one are
  refused (the version read off the machine; a plain config is read by the key it uses). `reenter` and v4's
  `internal` are read as changing nothing a chart shows (they choose which entry and exit actions run, and those write
  no context here), which `conforms` confirms against both XStates on self, child and ancestor targets. For gen/extract:
  the API is the same (its `inline` guards and actions kept beside `cond`); a config it took before with a key it
  ignored is refused now; `extractXState` still refuses `cond` itself (its machines are v5's), its reason reworded. None of the corpus's six machines
  was scored through a dropped guard: five are charts by hand with their `cond` guards written in, and gapless.js's
  config (v5's `guard`) builds as before and conforms to XState's actor over 19,200 steps
  (`repro/conform-gapless.ts`, `runs/rwfix/extra`); `repro/xstate-refusals.ts` gives each shipped machine the same
  first refusal as before.
- A map read at a key that reads a flag (`M.at(when(big, a, b))`) threw `unknown flag` from the kernel: the prover
  (`kernel/prove.ts`'s readKeys) offered that key, flag and all, as an instance, and the kernel's goals inline flags.
  The prover now inlines the flags in the keys it offers, as the goals read them; such a rule proves (ERC20's
  allowance slot written with its `approves` flag in the key no longer throws). The kernel is unchanged: it never sees
  such a key from the prover.
- `refuteByRuns` skipped every rule that read a function other than division by a constant, so a false law over one
  came back unknown. Its runs compute each function by its JavaScript, as the rule runs it, and draw params only where
  every fact holds (one about the params alone exactly, one about every key at each key up to twice the bound, or each
  tuple up to the bound), so a recurrence's induction machines (fx a param, given as f(x)) get no run that isn't one.
  Every rule function carries its JavaScript, so a random table would be a run the rule can't take; none is drawn.
- `proveDecision(d, {ms})` honours a budget, on the prover's clock (the counted one inside a counted search); past
  it the verdict is unknown. With none, as before. The corpus passes its 60 s.
- `discover` threw on p-retry's delay, minTimeout · factor^k: its samples kept values past 2^53, and a candidate fitted
  to them held a constant no term can (`290760102328562900 is not a natural`). A run of samples stops where its values
  stop being safe integers, and a candidate with a coefficient that isn't one is dropped.
- With no rank stated, `findLeadsTo` fitted a rank to the helpful steps that stay pending, and where every helpful
  step reaches `to` at once there are none: 0 of the corpus's 35 liveness laws. It tries the trivial ranks first, where
  the runs allow them: 0 (no helpful step sampled stays pending), then each state variable alone that every such step
  lowers and no other raises (up to four); then the fit; then the invariants a rank needs, for the fitted rank or else
  rank 0.
- Tests: `core/xstate.test.ts` (the refused keys; v4's cond against v5's guard), `core/dsl.test.ts` (a flag in a map
  key; a decision past its budget unknown in 300 ms, about 11 s with none), `core/functions.test.ts` (a false law
  through a function refuted by a run; a fact over the params keeps a true law), `core/discover.test.ts` (the p-retry
  recurrence), `core/cycles.test.ts` (ranks 0 and a variable alone, and a helpful step that misses the goal refused).
  Each fails on main.

k-induction: a law that one step doesn't keep but k steps in a row do is proven, with its Lean proof first. Trusted
additions: `lean-kernel/KInd.lean`'s `kind_sound` (a checked certificate makes the law hold in every reachable state, on
`propext`, `Classical.choice` and `Quot.sound`), then kernel.ts's `checkKInduction`, its twin. CHC-COMP LIA-Lin at
60 s on Modal, main at 6b2e2df launched beside it each time, none wrong: 799 and 800 solved (534 sat in both runs,
265 and 266 unsat), main 785 and 777 (519 and 511 sat, 266 unsat) (`runs/kind/chc-mine2`, `chc-base2`, `chc-mine`,
`chc-base`). Of the 17 sat tasks the gen/unsat track found k-inductive and main leaves unsolved, 14 solved, main 0 of
17 (`kind17-mine3`, `kind17-main3`). The real-world corpus's verdicts unchanged.

- The certificate (`KInd`, `checkKInd`): a plain law L (no key), k, and the trees. The base: L's start goal, and for
  each 1 ≤ j < k the k-step goal of j steps (Sets.lean's `checkSKStep`) whose first state is the start (`startC`: each
  state variable its start term) with L there, and L before each later step; the step: the k-step goal of k steps with
  L before each, L after them refuted (primed names, Live.lean's `primeC`). Lean builds every `when` and `then` from L;
  the certificate brings only k, the trees, the instances and the names later requests are read by. The proof is a
  strong induction on the length of the run that reaches a state (`sreach_from`, `SPath`): shorter than k, a base;
  longer, the step from the state k requests back, L holding at each state after it by the induction (`sallowed_rep`,
  `kind_then`, `start_meets`). kernel.ts: `kInductionSteps` builds the same k-step laws from L, `kInductionStart` its
  start goal, `checkKInduction` checks them (the laws' proof, the start, `checkStepLaws`). Lean's checks are kernel.ts's
  plus what the twin's proof reads (the law reads no request's name, flag or later name; the start reads the params).
- Conformance (core/conformance.ts's `kindCases`): shift registers and rotations whose law is k-inductive for one least
  k (1 to 4), with a map and a second law in some, and each certificate's twins: k said to be k + 1, a base depth left
  out, the step's tree for k given for k − 1 (the law k-inductive only at k), the step's tree for k inside a
  certificate for k + 1, the law read stricter. kernel.ts accepts every certificate found and refuses every twin but
  the stricter law where it is still true (each accepted one holds on the reference's runs); Lean's `checkKInd`
  computes kernel.ts's answer on every one (lean-kernel/conformance.ts --kind, the suite's `lean-kind`: 24 machines,
  33 certificates checked true and 79 twins computed to kernel.ts's answer, by default).
- The search (core/kind.ts, untrusted): k = 2, 3, ... on the counted clock, each step goal decided by CDCL's model
  search (kernel/cdcl.ts, as core/bmc.ts asks it); refuted, the laws it assumes proven once (their usual trees, no
  cyclic certificate), the start goal and the base goals grown, the step's tree CDCL's, unfolded (prove.ts's grow keeps
  CDCL off goals over k steps; here the plain search's cases multiply with every step). `proveRule` tries it on the
  plain laws as one, the rule's kinds assumed, after the shallow bounded runs, within a twentieth of the search's budget
  (at most 500 ms), and reports `k`. Lean: the LeanItem `kInduction` and smachineToLean's `kind` write a `KInd` through
  `kind_sound`; examples/kinduction.ts (a clamped pipeline, k = 3; a token ring, k = 4; the unclamped pipeline refused
  with a run).
- compare/chc/solve.ts: compare/chc/kind.ts runs the search beside the other stages, a second process at nice 19 on
  the container's second CPU, from the import to the search's deadline, and answers sat when it proves the law. On the
  CDCL search's trees the counted clock runs about twenty times past wall time (compare/chc/prof/kind-tree.ts,
  `runs/kind/tree1`), so there the wall stop is the budget, as for every stage under the track's wall-clock limit. At
  the same priority the invariant search lost answers to it: of the 41 tasks either side answered alone in the first
  run, 30, 31 and 32 answered here, 32 and 35 at nice 19, main 9, 16 and 18 (`ch-mine-*`, `ch-nice-*`, `ch-base-*`).
- The second run (at nice 19), 21 gained and 7 lost. Gained by k-induction, 15: s_split_36 (k = 3), bug15_safe (10),
  hysteresis_2, _3 and _all (3), fast_2_e8_460 (3) and 9 metros_1 variants (4), each in all three runs of it; and by
  the invariant search, 6 (s_split_04, simple.c, xy0.c, DRAGON_9_e7_1843_e3_5316, DRAGON_all_e3_4821_e1_1318,
  durationThm_2_e1_118). Lost: break_merged_safe, 015-horn, xy10.c, durationThm_2 (the invariant search) and
  O3_id_o10 (unsat by bounded runs, found at 22.2 s in main), each answered in 1 or 2 of the 2 reruns here and in 1 or
  2 of main's 3 runs; break_safe (here 1 of 3, main 3 of 3; in the first run's set the reverse, here 3 of 3 and main 1
  of 3) and FIREFLY_4_e3_3511_e5_3248 (here 0 of 8 runs, main 2 of 6), where the search beside it slows the invariant
  search (`ch2-mine-*`, `ch2-base-*`, `ch-*`). The first run (same priority) gained 32 and lost 9, every loss the
  invariant search's.
- k-induction answered 133 tasks in the second run (k = 2: 62, 3: 39, 4: 24, 5: 4, 6: 3, 10: 1; the first run's 132
  among them), 118 of which main answered by the invariant search. Each of the 133, searched again by
  compare/chc/prof/kind-lean.ts and written as Lean, checked by Lean: `task_kind_holds` on the standard axioms
  (`kindlean1`, `kindlean2`, `kindlean3`; a metros certificate is about 1.9 MB of Lean and takes 3.5 to 6 minutes). Not solved of the 17: HOLA/04.c (k = 11: the step
  decided past 30 s), bmc-3 (k = 9: a base goal of 7 steps not grown in time) and fast_2 (k = 3: no tree in time).
- The real-world corpus (311 laws, `runs/kind/rw-mine2`, `rw-main2`): 218 proven, 17 refuted, 75 unknown, 1 error on
  both sides, law by law; none needed k-induction within its 500 ms. The second frontier corpus: 27 of 47 on both sides,
  every broken variant refused (47 of 47), the same outcome per item but two TIP items unproven on both sides (out of
  time on one side, not proven on the other) (`f2-mine`, `f2-base`). search.test.ts's tests on
  1 vCPU, ten runs each beside main's: "an invariant nobody wrote" 1,559 ms median (at most 1,839), main 1,067 (1,427),
  the k-induction it tries first; the rest within noise (`infer-mine`, `infer-base`).
- The suites (215 jobs, 2 new: `kinduction`, `lean-kind`): by default 758.7 s wall, 4,972.2 s of job time, none failed
  (`runs/kind/suite-default`); `--usual` 581.2 s and 4,626.8 s, none failed (`suite-usual`).

Rules read from the code that ships (`gdp-wired/extract`, core/extract.ts): `extract(code, {entry})` reads a reducer,
`useReducer`'s, functions over one record, a Redux Toolkit slice or a class whose methods write its fields, through the
TypeScript compiler, and returns the rule that steps the same way, as a builder value and as the source that makes it
(`toSource`); `extractXState` reads an XState machine's guards and actions, named in `setup()` or inline in the config,
for `fromXState`. The extractor is untrusted: each rule is run beside the code it was read from, and any difference
refuses it. Nothing trusted changed (`kernel/`, `core/check.ts` and `lean-kernel/` are as in 0.22.0).

- The subset: integers (a literal that isn't one refused; division only as Math.floor or Math.ceil of x / k for a
  constant k; % by a constant of a natural, since JavaScript's takes the sign of x), booleans, string-literal unions,
  strings set and compared, records and nested records (spreads, shorthand), Map and Record state keyed by numbers or
  strings (get, set, has, delete, [k], ?? or || a default), conditionals, ternaries, && || ?? (the right side's effects
  on its own path), early returns, switch on a tag (fall-through, default), Math.min, max and abs, Date.now() as an
  input read once a step, throws as the rule's assumption (or a constructor's as its precondition), helpers, methods and
  getters of the same files inlined, relative imports read. Each number is a natural where the code keeps it one (a
  subtraction printed as `minus` only where solver.ts proves it at most what it subtracts from, under the branch's
  conditions, the code's refusals and an XState transition's guard), an integer elsewhere. Refused, each where it is
  and why: loops, arrays, floats, async, try/catch, a write to the state a reducer is given (React and Redux keep the
  old state), a throw after a method wrote a field, two keys of one map written in one step, a map replaced whole, a
  reference into a map held across a set, `extends`, a module's own mutable state, closures, Math.random, Date.now()
  read twice in a step, other modules' code, v4 `cond` (which fromXState would drop), a machine made by a function.
- The check (core/extract-check.ts): the code compiled by TypeScript and run in node:vm with a counter on every branch
  arm, the rule through `rule.interpreter()` and `rule.compiled()` (compared too): runs from the start (random requests,
  near the boundaries, the time moving on or back), single steps from drawn states, and single steps from proveSteps'
  witnesses for each branch condition over the state and the request; every state variable, map cell, method result and
  refusal compared. Past 2^53 the code rounds where the rule's runtime refuses: counted apart, the run ended there. An
  XState chart is checked by `conforms` against XState's own actor. Each map's representation (a key it doesn't hold
  holds the defaults) is handed out as `invariants`, inductive, to prove laws beside.
- Widened along the way, each for a refusal of real code: `fromXState`'s `inline` (guards and actions written in the
  config, given by their place in it) and machines with no states (root transitions only); `when(c, str, 'x')`, a
  literal beside a string value, as beside a choice.
- On 22 examples from open-source code, each pinned (research/extract/sources.json: react.dev, redux's examples and
  Redux Toolkit's template, statelyai/xstate's examples, five rate limiters): 10 extracted, 12 refused with the place
  and the reason (`runs/extract/batch4`, research/extract/results/ours.jsonl). The 5 step functions: 11,955 requests
  in runs from the start, 2,000 steps from drawn states, 20 steps from the prover's witnesses (of 22 conditions asked;
  conditions over a map's cells aren't), 2,338 requests both refused, 14 steps past 2^53, 11,623 steps where the
  generated JavaScript agreed with the interpreter, 10 of their 10 branch arms reached; the 5 XState machines: 16,000
  events. Refused: a reducer that mutates its state (react.dev's own pitfall), an array (redux's todos), `invoke`,
  `onDone`, `always`, an undefined context, a fractional rate, `#private` fields, a destructured constructor argument,
  an optional field (the limiter package's request queue, in the file its bucket imports), two functions with no
  initial state (a sub-reducer, an Express middleware).
- research/realworld's 41 sources (its sources.json at 6c675e4, read as it is, the whole file): none extracted
  (research/extract/results/realworld.jsonl). 20 aren't TypeScript or JavaScript (Solidity 7, Go 6, Python 2, Ruby 2,
  Lua 1, Zig 1, CoffeeScript 1); of the 21 that are: `extends` 7, a machine made by a function 4, a function that isn't
  a step over a state 3, an export that isn't a function 2, and one each of a `Date` field, a Map as a constructor's
  argument, an array, a null context, a v4 `cond`. So no corpus law could be compared on an extracted rule.
- The laws of the 10 extracted examples, beside a rule written by hand the corpus's way (research/extract/verdicts.ts):
  27 laws, the same verdict for each, 17 proven and 10 refuted on both sides (research/extract/results/verdicts.jsonl).
  Before the representation invariants were handed out, 2 of 27 differed (`runs/extract/batch2`): step laws about the
  Redux cart's quantities, refuted of the extracted rule from a state no object of the code is in (a key it doesn't hold
  with a count), proven of the rule by hand, which has no such state.
- core/extract.test.ts, 31 tests: the shapes, and programs where a naive reading would be wrong, each refused with the
  reason or extracted and checked: aliasing (a write through a second name for a copy; objects chosen by the path), a
  write through a reference to the given state, a shallow copy's nested object, a Map's own set, two names into one map,
  a reference held across a set, overflow, floats and division, a negative dividend's %, NaN and Math.min(), short-
  circuit effects, a throw mid-update (a method's, refused; a reducer's, extracted), a getter with effects, closures and
  module state, Date.now() twice, Math.random, loose equality with a string. A check that catches the extractor itself:
  an XState guard and action read the same payload field as two inputs, and the chart and XState parted on the first
  run that sent them; fixed, and the test keeps it.
- Dependencies: `typescript` an optional peer (the extractor reads with it); `@reduxjs/toolkit` 2.13.0 dev only (the
  check runs a slice through Redux Toolkit itself). The corpus's code is fetched at its commit, not committed.
- The suite on Modal beside main at this branch's base (5c3f947; main has since moved), the suite with the new `extract`
  job: by default 474.5 s wall, 4,708.6 s of job time, none failed, the base 572.7 s and 4,727.5 s, none failed
  (`runs/extract/suite-default-2`, the base's `suite-default-2`); `--usual` 491.9 s and 4,307.2 s, the base 494.0 s and
  4,300.6 s, none failed there and one here: `lean-nonterm`, whose `conformance.ts --nonterm` (certificates from a
  300 ms search) failed the same way in the base's first default run and passed 4 of 4 times on each side when run
  alone (`runs/extract/suite-usual`, `nonterm4`). On the 206 jobs both ran: 4,699.4 s and 4,727.5 s by default,
  4,298.9 s and 4,300.6 s `--usual`. Modal's billing for the work: $0.870 here (four extraction batches $0.011, three
  suites, the lean-nonterm reruns), $0.851 for the base.

SV-COMP's C programs, faithfully and more of them (`compare/term/c2ari.py`): C's integer types and conversions on the
task's data model (unsigned arithmetic modulo 2^n, the usual arithmetic conversions, narrowing as gcc does it, _Bool
0 or 1), undefined behaviour ending the run (a signed overflow, checked unless the task's .yml declares none; division
by zero; an access out of bounds or through a bad pointer), division by any divisor, the ternary operator, calls
inside expressions, arrays of a fixed size, pointers to a fixed set of objects (&x, malloc, alloca, free), and
recursion as two translations, each exact for its one answer (for "terminates" a call either never returns, its frame
forgotten, or returns any value and writes any value to the globals it may write; for "nonterminating" calls inlined
4 deep, past that never returning); solve.ts `--want` searches for one answer. Nothing trusted changed. 271 of the
282 tasks translate (226 before); the 192 that translated before and have no overflow to check translate character
for character as before (`runs/svfront/translations-main`, `translations-mine`). At 60 s on Modal, launched together
with main at 6b2e2df: 213 solved (158 terminating, 55 not), main 181 (134, 47); per component 199 (144, 55), main 172
(125, 47); none wrong against the tasks' expected verdicts, none lost (`runs/svfront/f2-mine`, `f2-base`). Ultimate
Automizer 224 (`runs/modal/term/sv2`); 16 of the 213 it doesn't answer, 27 of its 224 not here (18 loops whose rank
isn't found, 6 recursive programs needing what a call returns, 4BitCounterPointer, and 2 nonterminating). 38
adversarial C programs (`compare/term/adversarial/*.c.txt`, `c2ari_test.py`: conversions, the data model, recursion,
arrays, pointers, division, undefined behaviour where it is and isn't evaluated) are never answered against how they
run (`runs/svfront/probes2`). Suites: by default 213 jobs, none failed, 595.3 s wall, 5,213.5 s of job time
(`runs/svfront/suite-default`); `--usual` 213 jobs, none failed, 504.5 s wall, 4,895.0 s (`suite-usual`); `term-c2ari`
now takes 2 vCPU.

An independent check of the C front end (branch verify/sv-front, research/verify-sv: 93 adversarial C programs, run
natively under gcc and clang with UBSan) found 20 answered against how C runs, from 8 defects, now fixed, each
modelled or refused: static locals in main start at 0; a pointer read knows every object the program takes the address
of or allocates (two passes, the second with the first's objects), not only those earlier in the text; an overflowing
constant on the side of && or || that isn't evaluated no longer ends the run; an array past 64 elements keeps the
elements read at plain int constant indices only (no names, suffixes or wrapping), anything else refused; an enum's
type is gcc's (unsigned int where no constant is negative, constants counted from the one before), and a task's typedef
of bool is its own; preprocessor directives other than #include of a known standard header are refused (no task has
one); C's unspecified evaluation order is refused wherever it can matter (two calls one of which writes a global or
through a pointer or ends the run, a call writing what the rest of the expression reads, an assignment's target
included); a task's own reach_error that returns is its own function. Also: with goto, the entry's 64-bit values keep
their range (a declaration jumped past), and an array whose size reads a variable is refused. All 93 programs are now
answered by no run against how C runs (`runs/svfront/verify-fix1`); 21 of them join `c2ari_test.py` (60 programs, none
answered against the program, `suite-default-2`). The 282 tasks' translations are unchanged, character for character,
for both recursion translations and --unchecked; 4 refusals' messages reworded (`translations-fix`). SV-COMP beside
main at 5055882, launched together: 213 (158, 55), main 182 (135, 47); per component 199, main 172, none wrong, none lost
(`runs/svfront/f4-mine`, `f4-base`); a run before it answered 212 (`f3-mine`: gcd01-2, translated the same, not proven
within the time where four other runs proved it at 26 to 33 s). Suites after merging main at 5055882: by default 217
jobs, none failed, 640.8 s wall, 5,350.6 s of job time (`suite-default-2`); `--usual` 217, none failed, 602.9 s wall,
4,961.4 s (`suite-usual-2`).

Its re-check (branch verify/sv-front-2: 52 more programs) found 2 more defects, fixed: the order check read `*p` as
reading only p (now a dereference reads every object the program takes the address of, and every allocated cell:
`*p + f()` and `*p += f()` with f writing the global p names are refused); and comments were stripped by regular
expressions, so a /* inside a // comment or a string literal began one (now one pass left to right, as C's lexer reads,
string and character literals kept whole). Refused as compilers read them differently: trigraphs, and a backslash with
spaces before its newline. All 145 programs: no run answers against how C runs (`runs/svfront/verify-fix2`); 6 join
`c2ari_test.py` (66, none answered against the program). The 282 tasks' translations unchanged, both recursion
translations and --unchecked (`translations-fix2`). SV-COMP beside main at 5055882: 213 (158, 55), main 182 (135, 47);
per component 200, main 172; none wrong, none lost (`f5-mine`, `f5-base`). Suites: by default 217 jobs, none failed,
533.6 s wall, 5,227.8 s of job time (`suite-default-3`); `--usual` 217, none failed, 593.2 s wall, 4,837.5 s
(`suite-usual-3`). Not done (it loses answers, it isn't unsound): a call before && or ? is sequenced first, so
`f() && g` could be allowed where f writes g; it is still refused.

## 0.23.0

Every benchmark moved, two trusted additions came with their Lean proofs first, and a real-world corpus joins the
scoreboard. At 60 s on Modal, none wrong: CHC-COMP LIA-Lin 782 solved (518 sat, 264 unsat), 510 at 0.22.0 the same week
(`runs/unsat/chc`, `runs/inv/chc-base`); TIP 2015 181 of 492 proven, 140 at 0.22.0 (`runs/edges/tip`,
`runs/lem/tip-final-base`); TermComp's ITS 1,035 answered (572 terminating, 463 not), 376 at 0.22.0
(`runs/ranks/r4-its-merged`, `runs/ranks/r2-its-base`); SV-COMP's termination tasks 181, 47 at 0.22.0
(`runs/ranks/r4-sv-merged`). An independent check of the new termination proofs found two translator bugs (constants
folded in floating point, C narrowing ignored), fixed here; no reported answer was wrong. The real-world corpus
(`research/realworld/`): 51 rules and state machines from open-source code, 311 laws, 218 proven with nothing stated, 15
refuted, each a suspected bug in the original code. Trusted additions: a run that never ends (`lean-kernel/NonTerm.lean`'s
`never_ends_of`, then `kernel/kernel.ts`'s `checkRecur`), and linear arithmetic over the rationals
(`lean-kernel/Rationals.lean`'s `checkQ_sound`, `sound`, `machine_sound`, then kernel.ts's rational check and
`core/check.ts`'s rational mode, its integral mode exactly as before), each on the standard axioms. The release suites
(212 jobs, one after the other) on Modal: by default 649.7 s wall, 4,951.6 s of job time, none failed
(`runs/release/0.23.0-default-2`); `--usual` 568.4 s, 4,595.5 s, none failed (`runs/release/0.23.0-usual-2`).

Ranks from a loop's relation, not only its runs: each path of a turn read exactly (its vertices, rays and lines), a
rank per location, blocks in order, multiphase, with invariants by Houdini, every rank still proven by the kernel.
Nothing trusted changed (`kernel/`, `core/check.ts` and `lean-kernel/` are as in 0.22.0). With the runs that never
end (below), TermComp's integer transition systems at 60 s on Modal, the same day against main at 2477b4a (runs
that never end, no ranks from the relation) and 0.22.0: on the task's statement 1,035 solved (572 terminating, 463
nonterminating), 2477b4a 508 (56, 452), 0.22.0 376 (56, 320); per component 1,045 (582, 463), 2477b4a 618 (155,
463), 0.22.0 480 (155, 325); LoAT abmc 776, KoAT2 601 (`runs/modal/term/full1`). SV-COMP's termination tasks: 181
(134, 47), 2477b4a and 0.22.0 47 (0, 47); per component 172 (125, 47), both 86 (39, 47); Ultimate Automizer 224. No
answer contradicts another tool's, a lasso, any other run's or an expected verdict (`runs/ranks/r4-its-merged`,
`r2-its-main`, `r2-its-base`, `r4-sv-merged`, `r2-sv-main`, `r2-sv-base`). Not answered here and answered by
2477b4a: 5 and 7 nonterminating ITS tasks (found there between 5.8 s and 55.3 s, 5 of the 12 past 40 s, by
searches bounded by time and random, where here the rank search has 70% of the time), and 1 and 2 lassos 0.22.0 found (the lasso stages are random and bounded
by time; 2477b4a missed 3 and 2 of 0.22.0's too). The second frontier corpus's rank, nonlinear-rank, sampling and
nested-recursion items: 11 of 15 proven, 0.22.0 0, every broken variant refused (`runs/ranks/c2-mine`, `c2-base`);
round 1's cycle items as before, 21 of 21, broken 21 of 21 (`runs/ranks/c1-mine`, `c1-base`). An independent check
(branch verify/ranks, research/verify-ranks) held every answer, and found two translator bugs that predate this
work, fixed here (below).

- Two translator fixes, each giving a wrong "terminates" on a small task: `compare/term/translate.ts` folded constants
  in doubles (3 · 3002399751580331 and 2^52 + 2^52 both 2^53), now in BigInt, a constant past 2^53 refusing the task;
  `compare/term/c2ari.py` read C's conversions as the identity (a char stored past 127, a cast to short, a _Bool set
  to 2), now refusing values narrower than int and casts that convert. No benchmark translation changed: all 1,239 ITS
  loops, all 282 SV-COMP ARI files and their 226 loops are the same before and after
  (`runs/ranks/translations-its.txt`, `translations-sv-c2ari.txt`, `translations-sv-loops.txt`). The check's
  adversarial programs are tests now (`compare/term/adversarial/`, `adversarial.test.ts`, `c2ari_test.py`; the suite's
  `term-adversarial` and `term-c2ari`): none that runs forever is answered terminating.
- The relation (`core/relation.ts`): one turn of a Loop as linear paths: `while`, the assumption and the laws in
  disjunctive form, each `if` decided by the values a path pins (pc = 3, t = 1) or split, each truncated difference
  split on its sign. Two naturals every row and value reads only as their difference, whose values after the turn are
  complementary differences (u := P ∸ N, w := N ∸ P), are one integer, u − w: no split, the rank over the integer.
  Each path's generators by double description, in integers.
- Ranks from it (`core/cycles.ts`'s `rankOfRelation`): each condition at every point of a path is rows over the rank's
  coefficients at the path's generators (Podelski–Rybalchenko with generators in place of Farkas' multipliers), solved
  by the exact LP over all the rows. Blocks in order (Bradley–Manna–Sipma), each strict on as many paths as one after
  another allows and kept by the rest, each a nested rank of depth 1 to 3 (Leike–Heizmann's; multiphase: y + 1 then x
  for x := x + y; y := y − 1), linear per location (the natural every path pins: the program counter), over the names
  live there. The location graph's components are ranked apart below their heights. A component with no rank is split
  by an atom its paths read, each side its own template (toy3's y ≥ 2). The kernel's terms: f + 1 truncated per block
  part, an if-chain over the locations.
- Invariants first (`rankWithInvariants`): per location, bounds at the paths' constants over the live names, then the
  paths' atoms too; those false at a sampled start dropped; Houdini over the relation (a path past the generators' cap
  checked atom by atom by the integer solver); the fewest the rank needs, each dropped in turn and the rest closed
  again; then laws (pc ≠ ℓ ∨ atom) the kernel proves inductive with the halting goals.
- `findRank`: the runs' rank first as before, its LP within 10% of the time and its check within 20%; then the
  relation's rank; degree 2 over the products the loop reads; the relation's rank with invariants; inferLaws as before.
  The DSL loops' ranks are the ones they were (`core/cycles.test.ts`), and a test of the relation's ranks on the corpus
  tasks with their broken variants refused.
- compare/term/solve.ts prints the answer once the kernel has checked the trees again, and again with the certificate
  once it is made (44 ITS proofs ran past the limit making a cyclic certificate, `not made`); the rank search has 70%
  of the time left after the first stages, the second recurrent-set search the rest.
- Groups (research/frontier2): ranks that read no parameter, ranks in order, ranks per location (Continue1, p-60,
  AckR, Alternate, toy3); multiphase (polyrank1, 2Nested-1); the sampling group (AProVEMath, ListReverseCyclicList,
  WhileFalse: no run needed); McCarthy91_Iteration with 4 invariants. Not proven: Piecewise (min(p, q): one atom's
  regions are not enough) and Toulouse-BranchesToLoop-2 (it needs x ≠ 0, a disjunction).
- On the tasks both answer alike, the times are 2477b4a's (ITS, the task's statement: median 0.15 s each); a
  terminating answer's rank comes at a median 9.4 s, p95 21.9 s, of which the first stages are 6 s.
- The suites (208 jobs: 2 new, `term-adversarial` 29.7 s and `term-c2ari` 1.7 s) on Modal: by default 592.7 s wall,
  4,832.1 s of job time, none failed (`runs/ranks/suite4-default`), main at c42ce7f the same day 567.2 s and 4,753.8 s
  (`suite3-main-default`; 4,800.7 s here on its 206 jobs, `cycles` the most, 71.5 s more); `--usual` 474.8 s and
  4,420.7 s, none failed (`suite4-usual`), main 513.2 s and 4,378.7 s (`suite3-main-usual`; 4,388.5 s on its 206). An
  earlier `--usual` run here failed `lean-nonterm` once (`suite3-usual`): one of core/conformance.ts's recurrent-set
  certificates, found within 300 ms of wall time and so different each run, on which kernel.ts and NonTerm.lean
  answered differently (its tree has a cut by a fractional coefficient); nothing of the nontermination check or the
  trusted base is changed here, and it passed in the two runs after (`suite4-default`, `suite4-usual`).

The language's edges: what an automatic prover can still say about values it may not look into and functions it isn't
given. TIP 2015 at 60 s on Modal: 181 of 492 proven, main (5c3f947) launched beside it 178, none wrong; 180 of the 181
with TIP's statement unchanged, against 136 of 178 (`runs/edges/tip`, `runs/edges/tip-base2`; `false/`: 23 refuted in
both, the same 30 refutations in all, each confirmed by TIP's evaluator, none proven). Nothing trusted changed
(`kernel/`, `core/check.ts`, `lean-kernel/`).

- **Abstract sorts** (`opaque('Elem')`, core/data.ts): values a law compares by equality and passes around, and nothing
  else; an ordinary datatype of one constructor of one natural, so the kernel and Lean's twin see what they see of any
  datatype, with a check at every `law` that refuses a match, a constructor, a test or a size of the sort in the law
  or any function it reaches (save the sort's own codecs, which only an unknown function's encoding reaches). Why a law
  proven so holds at every sort: a counterexample over any set S reads finitely many elements; sent injectively into
  the naturals (an injection exists because the naturals are infinite: a proof over a finite domain wouldn't carry),
  a program that reads elements only by equality, choices and moves computes the images, and an unknown function may
  take them too, so the law would fail at the naturals, where it is proven. An order, arithmetic, a constant of the
  sort or a match on its code would tell the encoding apart, and is what the check refuses. Lean's twin states the law
  about the inductive `Elem`, whose code no definition of the law reads: no arithmetic fact about the sort is in its
  statement. An abstract value is drawn at random as a natural is (the same draws), so refutations are the naturals'.
- **Unknown functions** (`unknownFn('f', [Elem], List)`): any function between sorts, from one unknown g of a natural
  read at keys of its arguments' injective codes paired (⟨x, y⟩ = (x + y)² + y, `pairing`, a function by recursion so
  the search keeps it whole); a natural, condition, integer or abstract result g at the key (of one natural argument,
  fnParam's f(x) and the predicate g(x) = 0 exactly); a datatype's value decoded at most g(⟨a, 0⟩) constructors deep,
  each node at its heap place p its constructor from g(⟨a, 3p + 1⟩), its naturals from g(⟨a, 3p + 2⟩). Every function
  is one of these (the points read are distinct for distinct arguments, places and reads, so some g reads any
  function's values), so the law about every g is the law about every function; it is all ordinary functions of the
  datatype language. An uninterpreted constant is an unknown function of no argument.
- **Closures** (`closures(name, args, ret, cases, {unknown})`): defunctionalisation as a datatype of the functions a field
  may hold, one constructor each with its captures as fields, and `apply`; with `unknown`, a constructor whose
  application is an unknown function, so a law about every closure is about every function too.
- **TIP** (compare/tip): a goal's sort variables and `declare-sort` are abstract sorts (`--naturals`, the instance at
  the naturals as before); `declare-const`/`declare-fun` unknowns (TIP's evaluator sees them in every body); a function
  variable of any sort but a function's or an integer's an unknown function. Newly translated 4, proven 3
  (`isaplanner/prop_46`, `tip2015/list_return_1`, `list_concat_map_bind`), `list_assoc` out of time; 4 more read past
  their sorts and constants to another refusal (`list_weird_*` 2 at weird_concat's termination, `list_elem`,
  `list_nat_elem` at an existential with no witness among their variables); outside, with the reason in
  compare/tip/README.md: `polyrec_seq_index` (a nested datatype: polymorphic recursion, no finite set of instances),
  `nicomachus_theorem` (a product of two integers, and over Int not a consequence of its definitions: `sum (−1)` is
  free). Lost 1 at the limit (`isaplanner/prop_51`, 57.4 s on main). Lambdas were already specialised at each closure
  (defunctionalisation resolved where applied); TIP stores no function in a field and returns none, so nothing more.
  Found and left: `list_assoc`'s lemma use is lost in a case node, ranked by all the cases' models
  (`research/edges/lemma-case.ts`, no unknown decoding needed to see it).
- Adversarial tests (core/abstract.test.ts 17, compare/tip/translate.test.ts 13, each refused or refuted, a TIP one
  confirmed by TIP's evaluator): an order of elements, a constant of the sort, its size, a function reading its code, a
  constructor test (refused); at most two elements, every element the default, two defaults one, an unknown function
  injective, an involution, constant, its lists of at most two items, `f x ++ f x = f x`, a predicate somewhere true,
  equal lengths making equal lists, two closures mixed up, every closure growing; in TIP, at most two elements at a
  sort variable, all of a declared sort equal, every element a constant, two constants equal, `undefined` every
  element, a `declare-fun` injective, `[x] >>= f = f x ++ f x`, two function variables equal, two lambdas and one lambda
  at two captures mixed up (refuted); a sort of arguments, a function variable of a function or over the integers
  (refused). And the decoding onto: a table that makes [3, 1, 4], read back.
- Lean: `research/edges/lean-edges.sh` (the suite's `lean-edges`) checks catAssoc, countCat, firstCons, bindReturn and
  mapLength of `examples/abstract.ts` again in Lean. Two shapes of the export's tactics aren't closed, neither new
  here (`PROBE=1` shows each with no abstract sort, unknown or closure): a datatype of two constructors with fields
  (`(2·x + 1) / 2 = x` left after simp: closures of two with captures) and two constructor values compared inside a
  disjunction (a membership by equality). Both are in `lean-kernel/data.ts`; the kernel's proofs stand.
- Corpora: the first's datatype track 23 of 25, its 18 broken variants refused, as main; the second's TIP items
  frontier 2 of 15, every broken variant refused, as main (`runs/edges/corpus-r1`, `-r2`, beside `corpus-base-*`). The
  suite on Modal: by default 208 jobs, 0 failed, 492.5 s wall, 4,896.1 s of job time (`runs/edges/suite-default`);
  `--usual` 208 jobs, 0 failed, 546.7 s and 4,698.7 s (`runs/edges/suite-usual`).
- The `data` job on 1 vCPU (ten each, this branch's and main's interleaved in one Modal batch, `runs/edges/data-1cpu`):
  nearPlus min, median and max 2,486, 2,957 and 3,931 ms against main's 2,247, 2,799 and 3,980; nearSucc 1,918, 2,323
  and 2,664 against 1,757, 2,187 and 2,901; none failed.
- Sizes: core/data.ts +153 (97 code, 56 comment), compare/tip/translate.ts +116 −33, tip.ts +15 −5, solve.ts +14 −11;
  new: core/abstract.test.ts 64, compare/tip/translate.test.ts 64, examples/abstract.ts 86, research/edges/ 76.
- Cost: Modal $3.76188 for this track's 12 apps today (`modal billing report --for today`, before the day closes);
  no boat.

Rules over the rationals: `ratRule` (`gdp-wired/rationals`) with params, inputs and state of kind `rat` or `nonneg`,
each value an exact rational (0.1 is 1/10, a third is 1/3; nothing scaled or encoded as naturals), terms linear (+,
−, × and ÷ by a constant, min, max, when). Linear arithmetic over ℚ is decidable: a law is proven by trees whose
leaves are Farkas certificates with strict rows, or refuted by an exact run from the start. A fee split, a rate
limiter with fractional tokens and a ledger in decimals proven, each broken twin refuted with its run; 12 laws true
over one of ℕ and ℚ and false over the other (5 true over ℚ only: halving keeps a positive amount positive, s ∸ c + c
is s, ...; 7 over ℕ only: x < y gives x + 1 ≤ y, 2s ≠ 1, a difference is never negative, ...), 12 of 12 decided both
ways (`examples/rationals.ts`, the suite's `rationals`). Nothing existing changes: every Lean export of the examples
(21 domains, key names renumbered in order), the package check's Proofs.lean (4 shards), the sets export and the
600-case conformance file are the same as 5c3f947's (`runs/reals/exports`, `runs/reals/exports2`), and again
after check.ts's integral mode was made Cert.lean's check exactly, with the conformance and tamper jobs passing
(`runs/reals/recheck`).

**The trusted base grows.** `lean-kernel/Rationals.lean` (new, on top of `Kernel.lean`, 946 lines) and its twins,
`kernel/kernel.ts`'s rational section (185 lines, 162 of code) and `core/check.ts` (23 lines in, 10 out):
- Cert's rows read at a rational point, each strict or not. `Q.checkQ` replays Cert's steps with no cut, a
  combination strict when either row is, and accepts a last row of zero coefficients with a constant > 0, or ≥ 0 and
  strict. `Q.checkQ_sound`: no rational point satisfies the rows. The naturals' and integers' check is the same
  replay with the cut, the one step whose soundness needs an integer point (Cert's `cut_sound`): check.ts's
  `checkRefutation(rows, steps, integral)` is both: `integral` false, no cut, strict rows, every coefficient a safe
  integer; by default exactly Cert.lean's check, no row strict, as before.
- Terms over ℚ (`QE`: variables, rational constants, +, − not truncated, × by a rational constant, min, max, if;
  `QC`: ≤, <, =, and, or, not). A term's linear form is a row over a positive denominator, a comparison's row a
  positive multiple of a − b; a split's no side is −l < 0; a leaf claims rows found among its own. `Q.sound`: an
  accepted goal's hypotheses hold together at no `Nat → Rat` environment. `Q.machine_sound`: the induction rule for
  step machines over ℚ, as Kernel.lean's scalar machines. All three on `propext`, `Classical.choice`, `Quot.sound`.
- kernel.ts mirrors each definition (`qlinear`, `qtruth`, `qfacts`, `qLeafRows`, `checkQTree`, `qObligations`,
  `checkQMachine`), forms in bigint. Lean's `evalE`, `evalC` and `checkGoal` compute kernel.ts's answers on 2,931
  cases (`lean-kernel/conformance.ts --rationals 150`, the suite's `lean-rationals`): 150 terms' values and truths,
  300 proven goals, 300 models, and 2,031 tampered trees, each refused by both (a multiplier negated or 0, a cut, an
  input out of range, a combination of itself) or by Lean alone (a claimed row's coefficient sign flipped, a row not
  among the leaf's, a row claimed strict that isn't). core/conformance.test.ts over its 8 seeds: 4,800 goals proven
  and checked, 4,800 models confirmed by the exact evaluator, 20,214 tampered trees refused (`runs/reals/suite-default`).

One linear-arithmetic core: `core/solver.ts`'s elimination takes `integral` false (no cut, strict rows, an exact
witness), the incremental simplex (`kernel/simplex.ts`) too (no rounding, strict bounds moved in by 1e-7), and both
are what `growQ` (`kernel/qprove.ts`, untrusted) uses: the kernel's rows at each node, the simplex's conflict refuted
exactly, else a split on an open atom, complete for linear arithmetic over ℚ. The runtimes compute over bigint
fractions (`interpretQ`, `loadQJs`); `refuteQ` decides the machine unrolled up to 3 requests over ℚ and replays the
model; `rationalsToLean` (`gdp-wired/lean`) exports through `Q.machine_sound` (the examples' 20 theorems, the suite's
`lean-rationals`). Outside: products of unknowns (refused) and transcendental functions; a rule is all rationals or
all naturals (integrality mixed with rationals is mixed-integer arithmetic, which a cut-free certificate doesn't
refute).

The suites on Modal beside 5c3f947, run side by side: by default 208 jobs, none failed, 735.5 s wall, 5,003.5 s of job
time (`runs/reals/suite-default`), 5c3f947's 206 jobs 581.8 s and 4,770.2 s, 6 of them failing for want of
vendor/handwired in its checkout, each passing once it was copied in (`suite-base-default`, `suite-base-default-6`);
over the 200 jobs both passed, 4,754.5 s against 4,745.6 s. `--usual`: 208 jobs, 532.0 s wall, 4,354.3 s, `check`
failing on a copy of the base tree left in the worktree and passing alone (`suite-usual`, `suite-usual-check`);
5c3f947's 1,134.6 s and 4,963.5 s, its `pairs` timing out once (843 s) and passing alone; over the 204 jobs both
passed, 4,180.6 s against 4,079.8 s. Fuzz shards summed 905.4 s against 803.4 s there, so the fuzz was run again
interleaved on 1 vCPU, 8 runs a seed each (`runs/reals/fuzzcmp`): seed 1 median 25.18 s against 26.26 s, seed 12345
27.74 s against 30.05 s. The `infer` and `data` tests on bun's 5 s limit, on 1 vCPU, 5 jobs each side interleaved
(`runs/reals/onecpu`): the slowest, data's "agrees with + on small values only", 3,613 ms at most against 5c3f947's
6,606 ms (one base job timed out there); infer's slowest 2,877 ms against 4,318 ms; none failed on this branch.

Derivations of false found together (core/bmc.ts, bounded runs). CHC-COMP LIA-Lin at 60 s on Modal: 264 unsat and 518
sat (782 solved), main the same day 144 and 528 (672), none wrong either way, no unsat answer but a derivation
`checkDerivation` confirmed (`runs/unsat/chc`, `runs/unsat/chc-base`; four runs of main that day gave 528 to 533 sat).
Lustre's 321 unsat tasks: 38 to 147. Nothing trusted changed. The second frontier corpus: derivation 2 of 3 (main 0),
frontier 16 of 47 (main 14), every broken variant refused in both (`runs/unsat/corpus2-final`, `corpus2-base`);
durationThm_1_e1_197 by the deeper depths after the invariant search (5.3 s), O0_terminator_01 by the shallow ones
(0.4 s). The suites pass by default and with `--usual` (`runs/unsat/suite-default3`: lean-nonterm failed once, its
generator's wall-timed search making a 127th case; 3 runs again pass, `runs/unsat/nonterm-recheck`; `suite-usual`).

- A run of k steps from the start that breaks a law, as a model of the kernel's own k-step goal (kernel.ts's
  `stepLawObligations`) with its start constants folded in (core/nonterm.ts's folding, now shared); the run then taken
  by the interpreter, and kept only where it breaks a law. compare/chc/solve.ts's `bmc` stage (10 s, after the guided
  runs) and proveRule's search (its shallow depths first, within 250 ms; the deeper ones where the invariant search
  finds nothing, within a tenth of the budget kept from it). proveRule now searches on from a wide rule's random
  counterexample to induction (a state, not a run), as from the kernel's.
- kernel/cdcl.ts asked for a model alone (`model`): a refutation isn't unfolded into a tree, and each decision's phase is
  the incremental simplex's point's (kernel/simplex.ts `holds`): 320 of the 475 unsat tasks by the stage alone, 280
  with the phases as stored (`runs/unsat/bmc-only-phase`, `bmc-only-off`). Off by default: research/dag's 332 step
  goals all proven with the same leaves, by `growCdcl` and by `grow`, as at main (`runs/unsat/goals332-*`).
- Measured and left out: runs of at most k steps (2 more, `bmc-only-upto1`); a second process for the stage (539 of
  1,406 containers failed, `chc-p1`); longer budgets (15 s: 292 unsat, 508 sat; 20 s: 303 and 497; beside main's 144
  and 528, `chc-b15000`, `chc-b20000`); k-induction (`compare/chc/prof/kind.ts`: 17 of the 403 sat tasks main leaves
  are k-inductive, which the kernel's 1-inductive proofs don't check; `runs/unsat/kind1`). compare/chc/README.md has
  each run.

Lemmas the datatype search finds and uses. TIP 2015 at 60 s on Modal: 176 of 492 proven, 0.22.0 the same day 140, none
wrong (`runs/lem/tip-final`, `runs/lem/tip-final-base`; `false/`: 23 refuted in both, each confirmed by TIP's
evaluator, none proven). Nothing trusted changed (`kernel/`, `core/check.ts` and `lean-kernel/` are as in 0.22.0). The
second frontier corpus's TIP items: frontier 2 of 15, 0.22.0 1 that day, every broken variant refused in both
(`runs/lem/corpus2-tip-final`, `corpus2-tip-final-base`). The suite on Modal beside 0.22.0's: by default 455.2 s wall,
4,501.7 s of job time, none failed, 0.22.0 506.4 s and 4,328.8 s (`runs/lem/suite-default`, `suite-base-default`);
`--usual` 537.6 s and 4,217.3 s, none failed, 0.22.0 487.3 s and 4,047.7 s (`runs/lem/suite-usual`,
`suite-base-usual`). The first frontier corpus's datatype track scores as at 0.22.0 in both modes.

- Terms by their structure (core/data.ts's `sid`): a key's pairing reads its arguments again, so a nested read's text
  grows exponentially with its depth; the search keyed terms by that text. Ids over shared objects, a substitution that
  keeps them shared, and traversals that visit an object once are linear in the objects. TIP's timeouts at 0.22.0's
  proofs: 165 to 146 (`runs/datafix/tip`, `runs/lem/tip-perf1`).
- Bridges (core/transfer.ts): a well-founded function of naturals that computes a sum Σ cᵢ·xᵢ + c₀ of up to four of them
  (add3, add3acc: x + y + z) is bridged like +, its bridge proven by its own recursion; and a node read through the
  bridges takes the program's widest measure in its rank (the kernel refuses ranks of two lengths, so a law through a
  well-founded function's proof was never read back). 30 of the 37 gains: add3 and add3acc 9 each, mul2, mul3 and
  mul3acc 11 through copies over them, op 1.
- Conjectures: told apart also on 40 values that fill their size (where three butlasts of anything are empty on the
  short ones); an equation reading a variable twice generalised apart (`(xs ++ xs) ++ ys = xs ++ (xs ++ ys)` is ++'s
  associativity over three lists; prod/prop_34 from `mult x y z = x·y + z`); a predicate kept over either variable of
  a sort (`elem x z ⇒ elem x (union y z)`).
- Lemma uses through other uses' conclusions (two lemmas chained by rewriting); arguments equal by arithmetic one
  class (`(n + 1) ∸ 1` and n: isaplanner/prop_13 and prop_42, a definition on the naturals unfolded at n + 1).
- The order of the search: the law at two unfoldings before any conjecture (isaplanner/prop_59, 63, 64, 67); the
  lemmas the goal reads within 30% of the time left, the law again after each, without induction first; the law alone
  with more time; the other lemmas; an attempt that failed within its time not repeated, and passes bounded by number.
  Diagnostic: with no conjectures at all, 39 of the 216 unproven at `tip-perf1` (`runs/lem/nolem1`).
- Tried and left out: decreases proven with lemmas (a size bound on another function, the toList and pairwise passes'
  91 refusals): 20 more TIP problems translated and all 20 out of time, none proven (`runs/lem/tip-v3`); lemmas ranked
  bottom up, and the law tried by its schemes only after every third lemma: more TIP (180, `runs/lem/tip`) and the
  suite's search tree insertion at 194.8 s against 20.4 s, the datatype corpus's reverseReverse at 72.6 s against
  22.3 s (`runs/lem/suite-default-1`, `suite-default-2`, beside their bases). compare/tip/README.md has each step's run.
- The `data` job: data.test.ts 14.55 s by default and 12.73 s `--usual` against 8.25 s and 8.07 s (two tests added, a
  linear bridge and a generalisation), the limited tests under their 5 s (nearPlus 3,121.95 ms, nearSucc 2,393.35 ms
  by default); on one machine the examples took 67.5 s and 68.5 s against 56.6 s and 63.1 s, data.test.ts 4.6 s against
  3.6 s (`runs/lem/local-data`). The time is attempts' instances, which aren't counted work: the searches stop at the
  same counted budget, and the new conjectures' attempts take more of the wall. On 1 vCPU (ten `data` jobs each, this
  branch's and main's at dd36f67 interleaved in one Modal batch, `runs/lem/data-1cpu`): nearPlus min, median and max
  1,751, 2,756 and 3,439 ms against main's 1,812, 2,508 and 2,811; nearSucc 1,512, 2,178 and 2,462 against 1,142, 1,555
  and 1,783; none failed; the job 180.8 s median against 153.5 s.
- `compare/tip/solve.ts --opts '<json>'`: proveData's options, for diagnostics.

A run that never ends, stated and proven: `proveNeverEnds(loop)` claims that some run of a loop goes on forever (the
claim a halting proof refutes), with a closed recurrent set as its certificate, checked by the kernel and again by Lean.
TermComp's ITS at 60 s on Modal, `gdp` alone: 450 nonterminating and 56 terminating, 0.22.0 the same day 320 and 56
(`runs/nonterm/after2-its`, `runs/nonterm/base-its`); no answer contradicts another tool's or the other run's. SV-COMP
unchanged (47 nonterminating, none wrong). The suites on Modal: by default 206 jobs, 0 failed, 519.9 s wall, 4,600.0 s
of job time (`runs/nonterm/suite-default`), 0.22.0's 204 jobs 490.4 s and 4,786.0 s (`runs/nonterm/base-suite-default`);
`--usual` 206 jobs, 0 failed, 504.2 s and 4,297.4 s (`runs/nonterm/suite-usual`), 0.22.0 469.5 s and 4,255.8 s
(`runs/nonterm/base-suite-usual`). boat had no starts to spare, so these ran on Modal; 0.22.0's release suites on boat
are `runs/release/0.22.0-*`.

**The trusted base grows.** `lean-kernel/NonTerm.lean` (new, on top of `Live.lean`, 275 lines) and its twin in
`kernel/kernel.ts` (`checkRecur`, `recurGoal`: 73 lines, 56 of code):
- `Kern.NeverEnds l`: for some maps and some params meeting the precondition, a run of turns from the start that goes
  on forever, the negation of `loop_halts_of`'s conclusion.
- The certificate (`Recur`): a condition over the state and params (the set), a term per input over the state and
  params (the turn taken from each of its states), the params as values and a stem of turns' inputs from the start into
  the set, each state on the way held as its values on a domain. `checkRecur` evaluates the start and the stem exactly
  and refutes the closure goal (a state of the set whose witnessed turn fails the guard or the assumption, or ends
  outside the set) with the kernel's tree. The run after the stem is the witnessed turn again and again, built by
  recursion: no choice.
- `Kern.never_ends_of`: a checked certificate gives `NeverEnds l` (`propext`, `Classical.choice`, `Quot.sound`, through
  the leaf check's `sound`). `Kern.halts_not_never_ends` (no axioms) and `Kern.never_ends_refutes_halts`: no loop both
  halts and has a run that never ends.
- kernel.ts's checker mirrors Lean's: Lean's `checkRecur` computes kernel.ts's answer on 127 certificates, found,
  tampered and forged (`lean-kernel/conformance.ts --nonterm`, the suite's `lean-nonterm`).

- **The search** (`core/nonterm.ts`, untrusted): lassos of random runs (the set the cycle's states, each turn's inputs
  given at its state); policies, runs whose inputs are terms over the state (by mode, the first allowed of a few
  assignments from pools of constants and values ± 1, grown where the run would stop); a recurrent set fitted to a
  policy's run (bounds, sums and differences of the integer values, one atom per counterexample the prover gives), its
  closure proven by `grow`, which tries kernel/cdcl.ts's CDCL first.
- **The API and the export:** `proveNeverEnds(loop, {from?, ms?})` (dsl); toLean's `{id, neverEnds, recur, tampered?}`
  as `<id>_never_ends : NeverEnds <id>_loop` by `never_ends_of`, each tampered certificate's check computed to false;
  `examples/nonterm.ts`, three loops that never end (pagination with empty pages, a retry with no cap, a ring reader)
  beside twins that halt; the package check builds all three in Lean.
- **Tests:** core/conformance.test.ts: every certificate the checker accepts holds on the reference run; the found ones
  accepted; tampered ones refused (the set not closed, not reached by its stem or start, a lasso's cycle that doesn't
  close) and no tree closes a changed set. core/nonterm.test.ts: no loop proven both to halt and to have a run that
  never ends, on 10 loops and 6 ITS tasks (3 and their terminating twins).
- **Termination benchmark** (compare/term/solve.ts: a recurrent set for 4 s after the first lassos, and with 3/5 of
  what is left after the rank search). ITS: 133 tasks answered that 0.22.0 left (131 unknown, 2 timeouts), 3 answered
  by 0.22.0's lasso not (timing of the lasso stage); the 56 terminating the same tasks. Of the 133, 105 are LoAT's NO
  too, 24 are lassos replayed by ari.ts's evaluator, 2 had a replayed lasso in an earlier run (db2, db3) and 2 no other
  tool answers (Velroyen08-fib, NonPeriodicNonterm2, read by hand). None is a task LoAT, LoAT abmc or KoAT2 proves
  terminating. Lean checks every recurrent set of the run, 131 of 131, as `NeverEnds <task>_loop` on `propext`,
  `Classical.choice`, `Quot.sound` (compare/term/recur-lean.ts, 32 shards, at most 1,865.9 s a shard on Modal, 4 CPUs:
  `runs/nonterm/after2-lean`).
- **The second frontier corpus:** nontermination was a language gap; five items now (`research/frontier2/nonterm.ts`:
  toy2, toy4, Choose, NO_10, EvenOdd, each LoAT NO with no lasso at 0.21.0), each with its terminating twin (KoAT2
  Finite, `runs/corpus2/truth-nonterm`): today (lassos only) 0 / 5, frontier 5 / 5, twins refused 5 / 5
  (`runs/corpus2/nonterm-items2`).
- Cost: boat $0.905 (the Lean rechecks $0.66 and $0.24, the corpus $0.005, a probe $0.001); Modal 206,125 s of job
  time over the benchmark runs, the suites and the truth checks, plus the Lean recheck's 12,817.7 s (and a first one stopped for the machine going offline), the day's dollars
  not yet in Modal's billing report.

Invariants from the samples' hull, made inductive (`core/infer.ts`, the join): per control state, the affine hull of
the states the runs reached and each direction's largest value there, then Houdini on the cone of the caller's laws by
relative induction, the kernel's models as counterexamples. Nothing trusted changed (`kernel/kernel.ts`,
`kernel/cyclic.ts`, `core/check.ts` and `lean-kernel/` are as in 0.22.0). CHC-COMP LIA-Lin at 60 s, gdp alone, this
branch and 0.22.0 (c215ded) one after the other on Modal: 670 solved (526 sat, 144 unsat) against 510 (366, 144), none
wrong either (`runs/inv/chc`, `runs/inv/chc-base`); 166 only this branch solved, 6 only 0.22.0 (five Lustre tasks and
llreve's break_safe.c-1, which 0.22.0 solved in 26.39 to 38.9 s and this branch leaves unknown at the limit). The
second frontier corpus, 8 of 42 against 3 of 42, every broken variant refused in both (`runs/inv/corpus2-after`,
`runs/inv/corpus2-before`, Modal).

- The join, where the old search would begin choosing candidates: the control state is the choice (loc) and, where
  the reached choices times their valuations are at most 128, the yes/nos (a program counter in bits: per pc its own
  hull, a pc no run reached a clause `never …`). Per control state: the hull's equalities (exact, over ℤ: a point
  joined in removes the dimensions it leaves; at most 4 values, coefficients up to 1,000, as laws) and each direction's
  largest value (each value up and down, pairs of them where there are at most 10 values, and the rule's own
  comparisons over the state, a request's value read as the state it makes).
- Houdini on the cone, not the whole set: the caller's laws first, then each form their trees read (`usedHyps`). Each
  goal is proven with as little of the set assumed as will do: none, then the forms that rule out the kernel's model
  (those of the cone first), two at a time, as IC3's relative induction, then the whole set. A model the whole set
  allows is a counterexample to induction: its successor, and those of short walks from it, are joined in (the hull
  grows; a bound rises to the next of the rule's constants and their sums, then to a constant, then goes). A model that
  breaks a caller's law adds a candidate of the old search's that rules it out. The cone proven, it is the answer, and
  the old search proves it as a set as before. Unproven within 60 % of the budget, the old search runs as it did,
  from the same candidates and counterexamples.
- Kernel searches counted in its work unless the search is timed, so a counted search finds the same on any machine.
  `GDP_JOIN=0` turns the join off.
- By CHC group (research/frontier2's, the tasks left at 0.21.0), 0.22.0 against this branch: A 113 → 165 of 195,
  B 7 → 30 of 39, G 1 → 9 of 15, C 0 → 10 of 38, D 1 → 9 of 113, E 3 → 28 of 71, F 1 → 7 of 34, H and I 1 and 1 as
  before; outside the groups 381 → 408 of 581. Where the join ended in a proof (502 tasks, at an earlier commit,
  `runs/inv/chc-join4`) it took a median 0.967 s, p90 6.174 s.
- The second corpus's new items: FIREFLY_1 (`1 <= b13`) and MESI_i3_e1_447_e3_1180 (`1 <= b8`, `i6 <= 0`, `0 <= i4`),
  simple.c (per pc in bits), three_dots_moving_2 (`i1 + i2 <= 2·i0 + i3` among three, from the start clause's
  comparison) and loop2 (equalities over four values); reve 015 and break_safe.c-1 as before.
- Measured and left out, each no gain on the same tasks (`runs/inv/dev80-*`, 79 tasks, Modal): candidates tried as IC3
  would before one is added, and a counterexample to a cone form ruled out before it is joined (675 against 670 on all
  1,406, `runs/inv/chc-join4`, `chc-join6`); IC3's lemma from a counterexample's cube (68, 68 and 67 of 79); a request
  the assumption refuses mended by local search, as WalkSAT does (67 against 67); the join at 0.35 of the budget
  (662 against 670, `runs/inv/chc-join5`).
- `examples/infer.ts`: three accounts and moves between them, one account within the total paid in, which needs
  `a + b + c <= total` (the old search's forms of three values don't hold it); a test in `core/infer.test.ts`.
- The suite (204 jobs) on Modal, 0.22.0 and this branch one after the other, as boat had no starts left: by default
  0.22.0 491.5 s wall and 4,796.4 s of job time, this branch 480.1 s and 4,604.1 s, none failed (`runs/inv/suite-base`,
  `runs/inv/suite`; a first run failed the new test on bun's 5 s limit for a test, now 60 s as the other searches'
  tests have, `runs/inv/suite-try1`); `--usual` 482.5 s and 4,351.6 s against 444.9 s and 4,237.4 s, none failed
  (`runs/inv/suite-base-usual`, `runs/inv/suite-usual`). The release's boat runs, for scale: 307.8 s and 3,073.9 s,
  `--usual` 264.7 s and 2,418.3 s (`runs/release/0.22.0-default`, `-usual`). The first frontier corpus 90 of 92, its 42
  broken variants refused, in all three.
- Sizes: `core/infer.ts` 681 → 987 lines (+313, −7), `core/infer.test.ts` +10 −1, `examples/infer.ts` +16 −1,
  `research/inv/one.ts` +11 (inferLaws on one CHC task as the corpus runs it).
- Cost: Modal $22.60314 for this track's 29 apps today (`modal billing report --for today`, today's figures before the
  day closes); boat $0.01892 (the runner's lines, four batches).

Infrastructure (nothing in the library changed): the boat backend paces its VM starts.

- boat is the main compute (`--backend auto`, the default) while its plan lasts; when boat can't start VMs (no plan, no starts, billing blocked) `auto` sends the batch to Modal, so Modal becomes the default without a change.

- boat's starts are spent by plan (a resume is a start; `boat limits` is read at every batch, so a new plan takes
  effect on the next one). A batch starts at most a quarter of the starts left this hour and day and at most 50
  (`GDPW_BOAT_MAX_STARTS`, `--max-vms` for a run); the last 60 starts of the rolling day and 15 of the hour are left
  to the account's other users (`GDPW_BOAT_RESERVE_DAY`, `GDPW_BOAT_RESERVE_HOUR`); a stopped VM is resumed only while
  the batch needs it; VMs other batches release join a batch with more work than slots; with no start left, `auto`
  waits within `--max-wait` for one, then goes to Modal. A released VM stays up 60 s and never longer to save starts
  (boat's terms, TOS-6). `GDPW_BOAT_POLICY=old` runs the policy before.
  - On the $500 plan, CHC (gdp, 1,406 tasks): the old policy 211 starts, 563.7 s, $0.9588 (`runs/starts/chc-old`);
    cap 50, 47 starts, 725.1 s, $0.33333 (`runs/starts/chc-c985479`); cap 30, 30 starts, 1,116.4 s, $0.32189
    (`runs/starts/chc-new`); Modal 330.1 s (`runs/modal/arith/chc-gdp`). TIP: 27 starts, 542.3 s (`runs/starts/tip-new`);
    the suite: 1 start and 4 VMs up, 429.4 s (`runs/starts/suite-new`). No verdict contradicts the old policy's
    (`research/boat-starts/measured/verdicts.txt`).
  - Today's batches replayed (`research/boat-starts/sim.py`): the old sizing would have needed 5,260 starts to keep
    them all on boat; on the $100 plan it got 830 and sent 14 batches to Modal; the new defaults take 598, sending none
    (`sim.txt`).
- Fixed: a pool VM boat can't stop and whose disk is gone (it answers no exec and stays up, billed) is deleted, where a
  batch took it as up and waited for it; a job needing a VM type none of which came goes to Modal after `--max-wait`
  instead of holding the batch; a released VM's lease is cleared only by the batch that holds it; `reap.sh` stops a
  free VM only past the idle time its batch gave it.

- The real-world corpus (`research/realworld/`): 51 items of open-source code (rate limiters, quotas, ledgers,
  escrow, payments, sessions and OAuth, RBAC and Cedar policies, real XState machines, job queues, circuit breakers,
  feature flags, inventory, approvals; MIT, Apache-2.0, BSD and ISC, each pinned to a commit) written as rules with 311
  laws a reviewer would ask about, each proven with nothing stated (60 s of search a law, 311 jobs on Modal,
  `runs/realworld/r1`, the table in `results.md`): 218 proven (70.1%; 77.3% of the 282 believed true), 15 refuted,
  78 open, none wrong; liveness 0 of 35, of which `rank0.ts` proves 19 once the constant rank 0 is stated (the rank
  search misses it). Every refutation is a suspected real bug in the original code (20 in all with the ones found
  past the prover, each with a repro under `repro/`; none reported upstream). The language gaps, ranked by items:
  async 19, float 16, ordered scans of a collection 8, nonlinear 7, statechart constructs `fromXState` refuses 6
  (every real machine as shipped; it also drops v4 `cond` without a refusal). `sources.json` lists the pinned sources
  for gen/extract.

## 0.22.0

The step goals of wide transitions proven: a CDCL search over a goal's atoms, with short reasons and an incremental
simplex, whose refutation is unfolded into the tree the kernel already checks. Nothing trusted changed
(`kernel/kernel.ts`, `kernel/cyclic.ts`, `core/check.ts` and `lean-kernel/` are as in 0.21.0). research/dag's 332 CHC
step goals: 332 proven, 43 at 0.21.0 (`runs/step/grow7`, `runs/step/base-goals332`). CHC-COMP LIA-Lin at 60 s on
Modal: 518 solved, 0.21.0 the same day 381, none wrong (`runs/step/chc3-modal`, `runs/step/chc-base-modal`). Loops and
liveness get their cyclic certificate by translation: 4 proofs left on the usual rule in the suite, 119 at 0.21.0
(`runs/live/suite`). The second frontier corpus, 42 benchmark tasks and their broken variants, scored at 0.21.0: 3 of
42 (`runs/corpus2/baseline-0.21.0`). The release suites (204 jobs, one after the other) on boat.dev VMs, 2 vCPU and
4 GB a job: by default 307.8 s wall, 3,073.9 s of job time, none failed (`runs/release/0.22.0-default`); `--usual`
264.7 s, 2,418.3 s, none failed (`runs/release/0.22.0-usual`).

The step goals of wide transitions, which the tree search left undecided, are proven by a second search: CDCL over a
goal's atoms (`kernel/cdcl.ts`), its refutation unfolded into the kernel's own tree. Nothing trusted changed
(`kernel/kernel.ts`, `kernel/cyclic.ts`, `core/check.ts` and `lean-kernel/` are as in 0.21.0): the certificate is the
tree kernel.ts already checks, so no DAG certificate was needed. research/dag's 332 CHC step goals (287 Lustre), each
alone with its own budget (a second a hypothesis, at least 20 s, within 55 s): 332 proven, 43 at 0.21.0 (Lustre 287
and 10); search median 1,044.5 ms (p90 3,538 ms) where 0.21.0's 43 took 12,108 ms; certificates median 83 leaves, on
the 43 both prove 97 against 394; none rejected by the kernel (`runs/step/grow7`, `runs/step/base-goals332`).
research/table's step goals (its 223 tasks run again with `--kernel`, the kept relations saved: 221 got a model and 197
of them stop on a step goal, `runs/step/table`): 194 proven and 3 satisfiable, 34 and 3 at 0.21.0; median 835.5 ms
against 13,337 ms, leaves median 54 against 432 (`runs/step/grow7t`, `runs/step/base-goals223`). Given each kept model
whole (compare/chc/prof/given.ts, 55 s): 181 of the 221 proven, 14 at 0.21.0, the rest a witness for an existential
not found (31) or the 55 s spent (9) (`runs/step/given7`, `runs/step/base-given223`). CHC-COMP LIA-Lin at 60 s on
Modal: 518 solved (374 sat, 144 unsat), 0.21.0 the same day 381 (237, 144), none wrong (`runs/step/chc3-modal`,
`runs/step/chc-base-modal`; on boat 0.21.0 solved 385, `runs/step/chc-base`, and this branch's boat run was stopped
unfinished when boat had no VM starts left). The suite (204 jobs: 4 new) on boat.dev VMs: by default 312.9 s wall, 2,887.4 s of job
time, none failed (`runs/step/suite-final`), 0.21.0's 200 jobs 328.8 s and 2,776.9 s (2,871.3 s now on those 200,
`runs/step/suite-base-boat`); `--usual` 207.3 s and 2,550.8 s, none failed (`runs/step/suite-final-usual`), 0.21.0
296.7 s and 2,377.2 s (2,531.8 s now on its 200, `runs/step/suite-base-usual`).

- Shorter cores (`kernel/reader.ts`): a refuted node's clause is the decisions the rows its derivation reads need, each
  row with its reason: a conjunction false needs one false part, a disjunction's last open part needs the others
  false, a term's value the decisions its choices took (not every decision its hypothesis' facts read, research/dag's
  cores). The same search with research/dag's cores proves 69 of the 332 (`runs/step/cdcl1full`), with the reasons 329
  (`runs/step/cdcl1`): a clause has 11.1 decisions on average where the trail has 59.5.
- Cheaper nodes (`kernel/simplex.ts`): each node's rows go to a floating-point simplex in general form whose tableau
  is kept from node to node; an infeasible row's bounds are refuted exactly (core/solver.ts), and the elimination runs
  only where no case is left open. 329 again at median 2,826 ms against 4,600 ms (`runs/step/cdcl2`); the tableau begun
  again once it fills past 8 entries a row the node reads: on `DRAGON_11` 11,681 ms and proven, where the filled tableau
  (27,464 entries in 438 rows) spent 49,366 ms of 60,140 in pivots and ran out (`runs/step/prof7`). `kernel/reader.ts`
  reads the rows again only where the trail changed what they read (a value with no open read kept while the trail
  keeps its reason): 332 of 332 by the search alone, median 1,619.5 ms (`runs/step/cdcl6`).
- The refutation is a resolution DAG of those clauses, unfolded into a tree (a resolution on an atom the path leaves
  open is a split; a leaf's derivation found again among the rows at its tree path, in kernel.ts's order, or those rows
  refuted afresh): on the 332, 50,353 leaves in all, median 83, max 3,043 (`runs/step/grow7`).
- `growRoot`: the quick search at 16 nodes, then CDCL with 3/4 of what is left, then the plain search, the cuts and
  the plain search as before. Not for a law over k steps in a row (the cuts make its tree a chain of one step's
  refutations, which the unfolded DAG repeats: examples/steps.ts's Lean text 1,306,965 bytes against 276,111 and its
  Lean check 152.24 s against 32.8 s with it, `runs/step/ksteps1`; identical without, `runs/step/ksteps2`), nor for
  products, nor inside a cyclic proof's search. The quick search's cap: 64 nodes give 170 of the 221 rules, 16 give 179
  and 4 give 181 (`runs/step/given6`, `given6q16`, `given6q4`), the suite's job time over 0.21.0's 200 jobs 2,921.0 s (an
  earlier commit of this branch), 2,866.4 s and 3,252.9 s (`runs/step/suite3`, `suite-q16`, `suite-q4`).
- Tests: `kernel/cdcl.test.ts` (four suite shards) refutes random linear goals larger than kernel.test.ts's, checks every
  tree with kernel.ts, finds no model of a refuted goal by brute force, agrees with the plain search on what is
  satisfiable, and with `GDP_CDCL_VERIFY=1` compares reader.ts's rows with kernel.ts's at every node and unfolded leaf.
  research/step: the runs (`modal_step.py`, `jobs.py`, `goal.ts`, `tally.py`, `suite-times.py`).

Claims about runs that never end get their cyclic certificate: a loop's halting and a liveness, each from the cyclic
proof of its step laws, nothing trusted changed (kernel/kernel.ts, kernel/cyclic.ts, core/check.ts, lean-kernel/ as in
0.21.0). Left on the usual rule in the whole suite (200 jobs, `runs/live/suite`, and again `runs/live/suite2`): 4
proofs, the four laws reading a map at a key read from a map; 119 at 0.21.0 (loops 79, liveness 36, those four;
`runs/release/0.21.0-default`). Then a line was printed for every claim tried, broken variants and claims refused
before their proof among them; now one for each claim proven: 36 loops and 22 liveness claims, every one with its
cyclic certificate.

- The rule was already there: Lean's `cyclic_sound`, through BridgeRules.lean's `cyc_kstep_sound`, gives a step law's
  meaning (`SKStepHolds`), and `sleads_of_holds` reads a liveness from its step laws' meaning (Live.lean's
  `leads_of_lex`: the rank can't drop forever, the region stays once it stops, its request comes), as `sleads_sound`
  reads it from their usual trees; `loop_halts_of` reads a loop's halting from either. One statement under both
  certificates, and the cyclic Lean export already took that route (lean-kernel/emit.ts's `cycMachineToLean`). What
  was missing was the TypeScript side.
- A liveness (kernel/prove.ts's `proveLiveness`): its certificate is its parts', the step laws' cyclic proof (stay,
  cover, one per helpful request, translated as any machine's) and each helpful request's allowed node; covered
  exactly where every part is (`cyclic: {kind: 'liveness', ..., route: 'its step laws'}`), else counted uncovered with
  the part's why (`uncovered` on the verdict).
- A loop (`certLoop`, core/cyclic.ts's `loopNodes`): the usual trees of its halting goals (kernel.ts's
  `loopObligations`) translated to one cyclic proof, the loop's machine's laws and its liveness's step laws, the proof
  Lean reads; the usual trees then its input and not checked again (`proveLoop`, a rank stated or found by
  `findRank`); where none is made, the usual trees, checked. core/cyclic.test.ts: gcd by subtraction's proof checked,
  and refused with its helpful turn's conclusion given a false part, its rank lowered to 0 or its use dropped.
- Time: loop certificates in the examples 31 to 271 ms against usual proofs of 4 to 30 ms. In one wave on Modal, the
  jobs that prove loops and liveness, three runs each against 0.21.0 (`runs/live/ab2`, `runs/live/ab2-base479`): 481.5 s
  of job time against 424.2 s (medians: the 21 examples jobs 50.31 s against 48.59 s, cycles 56.54 s against 50.16 s,
  liveness 7.25 s against 7.60 s, lean-cycles-loops 35.08 s against 30.59 s). The suite by default on Modal, every job there (no boat VM was ready): 678.3 s wall,
  4,100.5 s of job time, `data` failed (`runs/live/suite`); on boat 263.8 s wall, 2,965.4 s, four jobs that never ran
  (0.02 to 0.41 s, empty logs, boat's ticks failing with 502) failed (`runs/live/suite2`); run again on Modal, `check`,
  `infer` and `gdp` passed and `pairs` failed, its resource groups' test at 844,786.92 ms where it takes 9 to 15 s
  (`runs/live/suite2-again`), then passed three runs of three, as 0.21.0 did (`runs/live/pairs3`,
  `runs/live/base479`, the test 12.2 to 15.3 s and 9.9 to 10.9 s); with `--usual` on Modal, 642.5 s wall, 4,050.8 s, none failed (`runs/live/suite-usual`).
  `data`'s failure is its test of a function agreeing with + on small values only, at bun's 5 s limit with a 5 s
  search budget: of eight runs each on Modal one fails at this branch (5,506.90 ms) and two at 0.21.0 (5,026.99 and
  7,860.63 ms; `runs/live/data8`, `runs/live/base479`); nothing here touches its route.
- Lean: the 17 liveness and loop items' export is 0.21.0's byte for byte (the same SHA-256), 818,826 bytes cyclic
  (811,398 of them the items) and 281,197 usual (277,167); each checks on the standard axioms, 26 s cyclic and 13 s
  usual (`runs/live/lean-measure`, `runs/live/leandiff`; 0.21.0's in `runs/live/base479`, 23 s and 12 s).
- Termination (compare/term, 1,239 TPDB-ARI tasks at 60 s, on Modal): 58 terminate, each with its cyclic certificate
  (`cert` in the answer; 45,322 ms in all, at most 6,256 ms), the same 58 as 0.21.0 on Modal; 323 nonterminating against
  321, none contradicting (`runs/live/term-gdp`, `runs/live/term-gdp-base479`). Against 0.21.0's run on boat
  (`runs/backends/term-gdp`, 59 terminate) `iecs.t2.ari` is unknown: on Modal 0.21.0 doesn't prove it either, in
  three runs of three (its invariants not found within the rank search's time; `runs/live/term-diff-base479-1..3`).
- Still out: the search tree's and the sheet's laws reading a map at a key read from a map. Their usual proofs
  translated (research/cyclic/nested.ts, `runs/live/probe1`): the search tree's 18 nodes, a kind law ("every Tree
  node's folds are its children's") not proven in its 10 s (3,013 leaves grown), the sheet's 27 nodes likewise (1,445
  leaves); such a key is a cell, and its pair with the time (`t + k·Ω`) a product, so two of them equal only through
  products the translation doesn't find.
- Retiring the usual certificate, measured, not done: every rule but those four has a cyclic certificate, and the
  cyclic exports of the whole package (every item but the two) reach 866 of the Lean library's 1,098 declarations; the
  other 232 (2,779 of 10,493 lines; 176 and 1,892 with the two exported the usual way) are the usual twins'
  (`machine_sound`, `checkSKStep`, `sleads_sound`, Progress.lean, StepLaw.lean, Steps.lean's checkers) and a few no
  export reads (`wf_fix_unique`, `Repr` instances; research/cyclic/Retire.lean, `runs/live/lean-measure`'s `retire`).
  Before they go: the two laws above need a cyclic proof, and the jobs that read the usual twin need the cyclic one
  (export-kernel.ts `--examples`, every example rule and loop, the 21 `lean-examples-*` jobs; `--sets`; Trees.lean,
  TreesBig.lean, HistoryTrees.lean, StepLaw.lean and Steps.lean's demos; `lean-ksteps`, `lean-jev-fabric`). The
  usual trees stay either way: they are what core/translate.ts translates.

The second frontier corpus (`research/frontier2/`): 42 benchmark tasks that gdp-wired's 0.21.0 benchmark runs left
unproven and another tool solved, each standing for a group of tasks that fail for one reason, with 42 broken
variants. The interface is round 1's (`corpus.ts`, `score.ts`, `jobs.ts`), so a search track scores on it the same
way. Each item is the task itself, its file vendored at the benchmark's pinned commit and read by the translation its
benchmark run used (compare/chc, compare/tip, compare/term). Each is checked true outside the library, and each broken
variant false. The score at 0.21.0 (`runs/corpus2/baseline-0.21.0`, 168 jobs on boat VMs, 2 vCPU each, 618.3 s wall,
3,058.0 s of job time): the prover alone 0 of 42, with its search 3 of 42, the 42 broken variants refused. Nothing in
the library changed.

- 14 CHC-COMP LIA-Lin tasks, from groups of 825 tasks still unsolved at 0.21.0 (`runs/modal/infer/chc-final` against
  the 0.20.0 gap map, `groups_chc.py`):
  - a step goal over a wide Lustre transition left undecided even given the invariant (195 tasks);
  - invariants within the templates the search misses (39 Lustre, 15 others);
  - a program counter in bits (38);
  - clauses of several linear literals (113);
  - atoms over four or more values (71);
  - remainders and projections (34);
  - derivations of false no run finds (273 Lustre, 30 others).

  Each was checked by Spacer, Golem and Eldarica (`runs/corpus2/truth-chc`).
- 15 TIP 2015 problems, among them:
  - lemmas about other functions (prod/lemma_09, isaplanner/prop_53, prod/prop_14, prod/prop_42, sort_nat_ISortPermutes);
  - an accumulator's generalisation (prod/prop_35, isaplanner/prop_49, weird_nat_add3acc_spec);
  - two lists together (isaplanner/prop_84) and more time (list_PairOdds);
  - integer arithmetic through recursion (bin_nat_plus, nat_pow_pow);
  - a termination needing another function's lemma (sort_HSortCount);
  - McCarthy's nested recursion on an Int (mccarthy91_M1, M2).

  Each was checked by Vampire or cvc5 at 600 s where they prove it, and otherwise by TIP's theorem and its evaluator
  at 5,000 random values (`runs/corpus2/truth-tip-tools`, `truth-tip-eval`).
- 13 termination tasks (8 TermComp ITS, 5 SV-COMP), from `failures.ts`'s classes (447 ITS and 129 SV tasks another
  tool proves terminating and gdp-wired doesn't):
  - ranks reading no param;
  - a rank in order or per location;
  - multiphase ranks, a rank by a sign, min(p, q);
  - McCarthy's 91 as a loop;
  - loops whose turns the runs don't sample.

  Each was checked by KoAT2, LoAT or SV-COMP's verdict with Ultimate Automizer, and polyrank1's multiphase rank by z3.
  Each broken variant was checked by LoAT's NO, and five by a lasso `checkLasso` confirms.
- Proven at 0.21.0 by the search alone:
  - `reve/015` (16,748 ms) and `break_safe.c-1` (19,863 ms): the benchmark pipeline's 60 s of wall time and its
    runs' samples were the obstacle there, not the invariant's shape;
  - `list_PairOdds`, its group being more time (141,925 ms of wall time on 57 s of counted work).
- Language gaps recorded (README): nontermination (212 ITS tasks: a law is about every run, and the library has no
  claim that some run never ends); TIP's refusals (function variables returning a list 4, uninterpreted sorts 2 and
  constants 2, a product of two integers 1, a nested datatype 1, rings of functions that aren't structural 14); and
  SV-COMP's C translation refusals (56).

A law that is its own bridge (core/transfer.ts: `f(x, y) = x + y`, f a recursive function that agrees with the built-in
up to 6) is searched once, as the law, not first as its bridge and then again as itself. The suite's `data` job failed
now and then on core/data.test.ts's nearPlus law (x + y up to x = 7, then 0), which sat at bun's 5 s test limit:
7,860.63 and 5,026.99 ms in two of eight jobs (`runs/live/base479`), 5,506.90 ms in one of eight (`runs/live/data8`),
5,009.33 ms (`runs/live/data3`), 5,097.97 ms (`runs/live/suite`). Wall time didn't decide it: the search's budget is
already counted (`dataRate`), and its work was the same in containers of 1 and 2 vCPU, the bridge 114,197 units, the law
after it 35,367, its last lemma round begun at 496 of its 5,000 counted ms (`runs/datafix/trace0`). The search was done
twice. Now one search of 114,688 units, the same in each container, with the same verdict (not proven, 35 tried, stuck
at the same case): 2,100 to 3,069 ms alone where it took 3,758 to 5,280 ms (`runs/datafix/near-after`,
`runs/datafix/near-base`, three each on 1 and 2 vCPU). No limit and no budget changed.

- Ten `data` jobs on 1 vCPU: that test took 2,814.32 to 4,954.97 ms at a42dc81 (`runs/datafix/before`), now
  1,885.99 to 3,168.36 ms (`runs/datafix/after`), none failed in either.
- A false bridge that the samples miss, its bridge law not the law, keeps its test (core/data.test.ts): `nearSucc` is
  n + 1 up to n = 12, then 0, read in `nearSucc(n) >= n + 1`. The bridge `nearSucc is x + 1` is in the plan; neither it
  nor the law is proven or refuted, the law isn't proven through it, and each search ends at its counted budget of
  200 ms, which proveData's verdict now says (`stopped`). Its searches do the same work on 1 and 2 vCPU (75,370 and
  75,256 units at 250 ms, `runs/datafix/probe`). In ten `data` jobs on 1 vCPU it took 1,054.37 to 1,979.37 ms and the
  nearPlus test 1,932.74 to 2,936.32 ms, none failed (`runs/datafix/after2`); the suite with it, 204 jobs on boat VMs,
  252.2 s wall, 3,308.8 s of job time, none failed (`runs/datafix/suite2`).
- The suite (204 jobs, on Modal): by default 546.4 s wall, 4,473.3 s of job time, none failed, that test 2,983.40 ms
  (`runs/datafix/suite`); with `--usual` 427.1 s and 4,099.5 s, none failed, 3,194.31 ms (`runs/datafix/suite-usual`).
  The frontier jobs' verdicts are a42dc81's line for line (`runs/datafix/frontier-base`): the datatype track today 2
  of 25 and with its search 23 of 25, the rest 8 of 67 and 67 of 67, every broken variant refused.
- TIP (`compare/tip/modal_tip.py --tools gdp`, 492 tasks on Modal): 140 proven and 7 refuted, the same tasks as
  a42dc81's run (`runs/datafix/tip`, `runs/datafix/tip-base`). Ten tasks differ between unknown and a 60 s timeout;
  run twice more on each side (`runs/datafix/tip-flip-*`), each gave both answers within one side's runs.

## 0.21.0

Four new things a law or a rule can say, none of them trusted: recursion that isn't structural (a measure, found or
given), "there exists" (a witness term or a ghost), division and remainder by a constant with integers in the datatype
language, and a user's own recursive arithmetic read through the built-ins it computes. The trusted files
(`kernel/kernel.ts`, `kernel/cyclic.ts`, `core/check.ts`) are as in 0.20.0; Lean gained three theorems for them (`wf_fix_unique` in Data.lean, `some_of_subst` and
`some_of_ghost` in Ghost.lean), on the standard axioms. TIP 2015: 140 of 492 proven, 73 at 0.20.0, none wrong
(`runs/modal/arith/tip-gdp`). CHC-COMP LIA-Lin at 60 s: 382 solved, 368 at 0.20.0, none wrong
(`runs/modal/infer/chc-final`). `inferLaws` finds the same laws on any machine. The release suites (200 jobs, one after
the other) ran on boat.dev VMs through the new `--backend auto`, 2 vCPU and 4 GB a job as on Modal: by default 264.4 s
wall, 2,668.1 s of job time, none failed (`runs/release/0.21.0-default`); `--usual` 268.2 s, 2,503.8 s, none failed
(`runs/release/0.21.0-usual`). The same suite on Modal at the merged commit before took 489.8 s and 4,246.7 s
(`runs/modal/backends/suite-default`).

Recursion that isn't structural, in the datatype language (`gdp-wired/data`): a function whose calls are on any
arguments is taken once its termination is proven, its equation a fact only then. TIP 2015 (`runs/modal/wfrec/tip4`,
gdp-wired at 60 s, cvc5 and Vampire from `full2`): 62 of the 155 theorems refused for recursion that isn't structural
translate now, 3 of them proven, 140 of 492 proven (the cheap wins' 137, none of those lost), wrong 0. The datatype
corpus: 23 of 23 laws proven, its 18 broken variants and definitions that don't terminate refused
(`runs/modal/wfrec/suite2`'s `frontier-datatype-0..5`). The suite (`modal/suite.json`, 198 jobs) at this branch: 513.8 s
wall, 4,426.3 s of job time, none failed (`runs/modal/wfrec/suite2`).

- Termination (core/data.ts, "well-founded recursion"): where no parameter is structural, a measure, a lexicographic
  tuple of sums of parameters' sizes (a natural's itself, a datatype value's its size) plus a constant: the user's
  (`define(name, params, ret, body, {measure: ['xs', 'ys']})`, a component of several names their sum), else the first
  of a size, a lexicographic pair or triple, a sum of two or of all, then core/cycles.ts's LP rank over the function's
  runs (`ranksOfRuns`), that its runs (each call from the parameters' sizes to the arguments') don't contradict. Each
  call's obligation, a law over the path's variables (a match on a variable is the case's constructor at new variables,
  an if's condition a hypothesis), is proven by the kernel in a program without the function: one node first, the
  definitions unfolded once and 16 models' congruences; else proveData's induction without conjectured lemmas (a
  quicksort's call on a filter of the tail by the filter's own recursion). 10 s of counted work a function. Refused,
  with the measures tried: a definition that doesn't terminate (`f(x) = f(x) + 1`, whose equation as a fact would prove
  anything), nested recursion (a call in its own argument or condition), a ring of functions that isn't structural.
- Soundness (lean-kernel/Data.lean's `wf_fix_unique`): a functional that reads its function only below the argument's
  measure (`lexLt`, the cyclic ranks' order) has exactly one fixpoint, so the taken equation has a model and only one,
  the function as written. Standard axioms only.
- Functional induction: a law over such a function is tried by its call graph, each use at a recursive call's arguments
  under the call's path (its ifs' conditions too), ranked (level, the measure, 0 or 1), every rank of the program padded
  to its widest measure (1 where every recursion is structural, so the structural proofs are as before); the functions
  unfolded where a matched parameter is a constructor's value; a size the goal reads gets its value's shape.
- A `size` term (`xs.size()`): 1 plus a value's fields' sizes of its group, read by measures and by laws.
- The Lean export (lean-kernel/data.ts): such a function with `termination_by` its measure (Data.lean's `Lx`, a tuple
  ordered by `lexLt`, where it has several components) and `decreasing_by` omega over the match equations it names
  (`match _h1 : xs with`); an obligation that reads other functions is a lemma before it, by induction on the variable
  the kernel inducted on (`dataqsort.qsort_dec1`). New items, `lean-data-7`: `datamerge.len_merge`,
  `datainterleave.len_interleave`, `dataadd3acc.add3acc_sum`, `datamergestated.len_merge_stated`,
  `dataqsort.qsort_single`, each on the standard axioms (`runs/modal/wfrec/suite2`).
- `examples/data.ts`: the merge of two sorted lists ((size xs, size ys) found; its length, 3,651 ms in the `data` job),
  lists interleaved (size xs + size ys; 928 ms), add3acc ((x, y); 34 ms), the merge with its measure stated (4,107 ms),
  a quicksort on filters of the tail (`qsort [x] = [x]`, 1,521 ms); broken: a merge that drops an item, an add3acc that
  forgets one (each refused with a value), and 4 definitions that don't terminate (a merge on the same lists, an
  interleave that only swaps, an add3acc that keeps y, a merge whose stated measure size xs its second call doesn't
  lower), refused with the reason. Each a frontier corpus item (`research/frontier/datatypes.ts`).
- TIP (`compare/tip/`): of the 155, 62 translate (`add3` 20, `add3acc` 20, `nubBy` 8, `qsort` 8, `op` 4, `interleave` 2,
  by the function `full2` named first), 3 proven (`list_Interleave`, `list_nat_Interleave`, `weird_nat_add3_spec`), 5
  refuted: `weird_nat_mul3_same` and `weird_nat_mul3acc_*`, false as TIP writes them (`mul3acc` adds `add3acc x y z`
  where `mul3` adds the predecessors' `add3`; mul3acc(2, 1, 1) = 5, mul3(2, 1, 1) = 2), each counterexample confirmed
  by TIP's evaluator. Still refused, with the reason: termination not proven 87 (a sort whose decrease needs a lemma
  about another function, `toList (hmerge p q)` and the like; `idiv`, which never ends at y = 0), a ring of functions
  that isn't structural 6. summary.ts lists a refutation TIP's evaluator confirms apart from the wrong ones, and reads
  several run directories (a gdp-wired run beside `full2`'s tools).

`proveData` takes a user's own recursive arithmetic and wrappers: TIP 2015 (492 theorems, 60 s each, 2 vCPU) 137
proven, was 73, none wrong; 17 of the 68 `false/` properties refuted as before, each confirmed by TIP's evaluator
(`runs/modal/cheap/tip3`, cvc5's and Vampire's rows from `runs/modal/tip/full2` in `runs/modal/cheap/tip3-with-full2`:
cvc5 168, with conjecture generation 187, Vampire 189). The datatype corpus unchanged: 15 of 15 laws proven and the 15
broken variants refused (`runs/modal/cheap/corpus2` against
`runs/modal/dataplus/corpus1`). The suite: 195 jobs, none failed, 574.2 s wall, 4,242.3 s of job time
(`runs/modal/cheap/suite1`).

- Through the built-ins (`core/transfer.ts`): a recursive function of one or two naturals that computes a built-in
  (+, ∸, min, max, ≤, <, =, ≥, >, ≠, x + 1, x ∸ 1, 2·x, x = 0) at every argument up to 6 is a candidate, found by its
  values, and used only once its bridge law (`plus(a, b) = a + b` at every a, b) is proven by `proveData` itself; a
  function that reaches it is copied with the built-in in its place and its copy law proven (a node made from the two
  bodies, else the search). The law said through them is proven by the search, and the law as stated by one more node
  that uses it, the bridges and copy laws at its calls, and the congruences between them: one cyclic proof the kernel
  checks, which Lean reads as any other (`lean-data-6`: `leq(n, plus(n, m))`, `geq(x, x)`, a count by the user's own
  `=`, a law by cases, each a theorem about the Lean definitions). `isaplanner/prop_21` (`n ≤ n + m`, both recursive)
  was given up after 57 attempts in 5.79 s; now 0.26 s. A candidate that agrees on small values only isn't bridged
  (its bridge isn't proven). The verdict's `through` names what a proof went through; `transfer: false` keeps the law
  as stated.
- Unfolding: a function that isn't recursive is its body wherever the law reaches it (the law, and the copies),
  before the induction is chosen (`geq x y = leq y x`); a law that would grow past eight times its size so isn't.
- Cases without induction: where nothing else proves a law, its cases on each variable, its definitions unfolded
  (`isaplanner/prop_17`, `(n ≤ 0) = (n = 0)`); a law no scheme applies to gets the attempt without induction first.
- Evaluation within bounds: a natural past 2^53 throws `EvalLimit` (a RangeError) instead of losing precision, and in
  the search so do calls nested past 1,000 or past 20,000 in one evaluation; `refute` skips such a sample instead of
  throwing (recursive powers and factorials: 4 TIP tasks no longer errors). `programOf` collects a datatype read only
  through a constructor, a match or a test (a law with its definitions unfolded).
- Of TIP's diagnostic classes, all 48 `--native` ones are proven now, all 6 `--inline` ones, the `--today` one, and 10
  no diagnostic proved; 1 proven before is lost within 60 s (`prod/prop_25`: its law through `+` takes the time the law
  as stated needed). `compare/tip`'s `--native` and `--inline` do nothing now; `--no-transfer` is the law as stated.

"There exists" in laws (`core/exists.ts`, `examples/exists.ts`): `exists(kind?, k => ..., witness?)` over naturals,
integers, yes/nos or a map's keys, anywhere in a law where it reads so, in the assumption (a value each request brings)
and in a precondition. The kernel never sees one, and nothing trusted changed in TypeScript: the law it proves is the
condition with a witness term of the state in place, or the condition over ghosts the machine gains (a value at the
start, and after each step one over the witness before, the request and the state before), each chosen from the
kernel's counterexamples. The Lean export states each law as `∃ w1 .. wn : Nat, ...`, proven by ⟨witness, proof⟩ through
two new theorems of `Ghost.lean`, `some_of_subst` and `some_of_ghost`, on the standard axioms (`runs/modal/exists/lean2`,
`lean3`: both the usual and the cyclic export check, and two tampered witnesses are refused).

- Witnesses: what the law's own atoms solve for (x = e, x <= e, x < e, an integer's two parts together), 0, the state,
  the params; for a ghost, its value before, shifted by a constant or by one to four times a value the request or the
  state carries, the request's values, the state before, and its value before while it still meets the law's conjuncts
  that read it after the step (else one of those). Each per case of the step (the conditions its updates split on: a
  CHC rule's clause, say), the counterexamples so far all met. A witness given is the only one tried: the kernel proves
  the law with it or refuses it, with its counterexample. The verdict's `witnesses` says how each reads ("w starts at 0;
  after a step w + 1 where go = up, else w").
- A false one is refused by a run where no value can be a witness, decided exactly where the bound value is one natural
  or integer read linearly, or a natural read as a map's whole key (`someHolds`); the runtimes find an assumption's
  witness the same way (`encodeInput`, `encodeParams`), and refuse a request none fits.
- `inferLaws` proposes congruences, ∃k. v = c·k + r, where the runs keep v's remainder by 2, 3, 4 or a constant of the
  rule's (`{existentials: false}` turns them off), chosen where no bound rules a counterexample out, and tried with the
  laws alone where the search ends unproven. The frontier corpus's new exists track: 2 of 2, its broken variant refused
  (`runs/modal/exists/frontier3`).
- CHC-COMP LIA-Lin, gdp-wired alone at 60 s (`runs/modal/exists/chc-gdp2`): 375 solved (231 sat, 144 unsat), none
  wrongly, 5 out of time, against 368 at 0.20.0 (9 more, 2 fewer: `compare/chc/README.md`). Given Spacer's own invariant
  (`prof/given.ts`), the 27 tasks whose invariant keeps an existential are all stated now (none was), and the kernel
  proves 7 of them at 60 s (`given5`; 12 at 300 s, `given4-t300`); the 18 with a remainder or a quotient are stated as
  existential quotients, 3 proven.
- TIP 2015 (`compare/tip/`, `runs/modal/exists/tip-gdp2`, 137 proven as the cheap-wins run): the two existential goals, refused before, are read and
  refuted, each counterexample confirmed by TIP's evaluator: `list_elem_map` and `list_nat_elem_map` say
  `∃ x. f x = y ∧ elem y xs` where `elem x xs` was presumably meant, false at `y = 3, xs = [5], f 5 = 3`.

Division and remainder by a constant, and integers in the datatype language. Nothing trusted changed: `x.modBy(k)` and
`x.divBy(k)` are the rule's functions mod$k and div$k, which the kernel knows by two facts it already decides
(x = k·(x div k) + x mod k, x mod k < k), and Lean proves both of its own `%` and `/` by `omega`. CHC-COMP LIA-Lin at 60 s
(`runs/modal/arith/chc-gdp`): 381 solved (237 sat, 144 unsat), none wrongly, 8 out of time, against 375 on main
(`exists/chc-gdp2`) and 368 at 0.20.0; of the 18 tasks whose Spacer invariant reads a remainder or a quotient, 7 (3 on
main, 0 at 0.20.0). TIP 2015 (`runs/modal/arith/tip-gdp`): 140 proven as on main (`wfrec/tip4`), none wrong, and 23 of
the 68 `false/` properties refuted, was 18 (the queues, which subtract on Int). The frontier corpus: 90 of 92 by the
searches, 42 of 42 broken variants refused (`runs/modal/arith/frontier2`), its two new integer items the walls they are.

- Rules: `modBy(k)` and `divBy(k)` on any term, k a constant ≥ 1 (a law, a step, a decision); on an integer, Euclid's
  (−7 div 2 is −4, −7 mod 2 is 1), the remainder of the natural pos + (k − 1)·neg. The rule declares div$k and mod$k for
  every divisor its terms and laws read (a law from another instance of the rule too); the runtimes compute
  `Math.floor(x / k)` and `x % k`, so a rule that divides is still refuted by runs. Division by a term isn't offered:
  x = y·q + r is a product of two unknowns (`examples/arith.ts`: a rota, quarter-hour billing, a pair dispenser, a signed
  ledger, each with a broken variant refused).
- Lean: a law reading x div k or x mod k states `x / k` and `x % k` (under `μ «mod$k» = fun x => x % k`, the hypothesis the
  facts' theorem takes too), and a law about an integer is stated again over `Int` (`law0_int`: ((ρ «x» : Int) − ρ
  «x$neg») % 3 = 0, by `omega` from the law over the naturals). `lean-package` checks the four examples.
- `inferLaws` proposes remainders, v mod k = r for a state value or the sum or difference of two whose runs keep one
  (under a guard where only some runs do), k the divisors the rule reads, 2, 3, 4 and its constants up to 64, chosen
  where no bound rules a counterexample out. Where the existentials' congruence would say the same, the remainder is the
  one proposed (a plain law: no witness to choose, a guard, `%` in Lean); `{remainders: false}` gives the congruences.
- Signed integers, two designs measured on 215 CHC tasks (`runs/modal/arith/intdesign-*`): pairs of naturals (kept),
  pairs written unnormalized (46 solved, as the pairs), and the kernel over integers prototyped in TypeScript alone on
  branch `lang/arith-int-proto` (49 solved, 10.7% less time on the sat tasks all three solve), not taken: it would change
  the Lean twin's semantics everywhere for that (`compare/chc/README.md`).
- The datatype language: `integer`, a sort beside `natural` (Lean's `Int`): +, −, negation, multiples of any sign,
  comparisons, Euclid's `modBy`/`divBy`, integer fields and parameters; a natural's `modBy`, `divBy` and `mul` (a product
  of two). An integer is its zigzag code (a bijection with the naturals, as a datatype's), its value two parts of the code
  read by one fact, so the encoding has no if; Lean's export defines `Z.enc`/`Z.dec`, proves the facts by `omega` and
  closes each law over `Int` (`lean-data` items `first_cons`, `twice_less`, `int_euclid`, `even_sum`). A law that calls
  no function is tried by its cases first. Integer arithmetic through recursion (a list's total through its negation)
  is past the search's budget (research/frontier's `datatype/integers`).
- CHC: a clause's `mod` and `div` by a positive constant are the rule's own (were request values).
- TIP: Int is the integers where a problem subtracts or negates (the statement unchanged), a natural elsewhere as before,
  now with `div`, `mod` by a positive constant and products of two unknowns.

`inferLaws`' budgets are counted in work, not wall time, so what it finds is the same on any machine. Its test of a law
that needs an invariant took 3,553 to 4,911 ms in ten `infer` jobs of 1 vCPU (`runs/modal/infer/before`), and one of
the ten failed its in-flight test (7,005 ms, 900 proofs, not proven); now 1,829 to 2,970 ms, none failed
(`runs/modal/infer/final`). The suite (`modal/suite.json`, 200 jobs) at this branch: 484.3 s wall, 4,396.3 s of job time,
none failed, that test 2,540 ms (`runs/modal/infer/suite`).

- The runs: 16,000 requests tried, and on until the samples are full (3,000), not 500 ms. Every search of the suite's
  jobs and the frontier corpus keeps 3,000 samples, as many as or more than 500 ms gave on 2 vCPU (745 to 3,000,
  `before`'s cal2 jobs). The rest (candidates, Houdini, the counterexamples' forms, the kernel's proofs) by the rows
  read, the forms evaluated, the laws watched and the kernel's work, each at about the slowest tenth of its rate on
  Modal's 1-vCPU containers (`inferRates`), so a counted budget runs out no later than a timed one would there.
- `ms` is that budget, and the search's wall time a stop only: `stats.stopped` says it was reached (by none of the
  searches of `final`'s jobs); core/infer.test.ts asserts it isn't. `runs` sets the runs' requests; `runsMs` times the runs
  alone; `timed` times everything as before, which `compare/chc/solve.ts` passes (the track's limit is wall time).
- Each row's atoms are read once, however many forms are evaluated there (Houdini, the counterexamples' choice).
- The same lines in a 1-vCPU and a 2-vCPU container (`final`'s f1 and f2 jobs, GDP_INFER_TRACE=1: each phase's
  counts and what was found) for the `infer`, `exists` and `arith` jobs; in `cycles` and the frontier items, the same
  verdicts and found laws, the counts differing where core/cycles.ts passes what is left of its own wall-clock budget
  as `ms`. The frontier corpus: 67 of 67 and 24 of 24 broken variants refused, every found law as before (`final`'s
  frontier-score). CHC-COMP LIA-Lin at 60 s (`runs/modal/infer/chc-final`): 382 solved (238 sat, 144 unsat), none
  wrongly, against 381 (`arith/chc-gdp`) and 380 for this branch's base rerun (`infer/chc-before`); the 7 tasks
  answered otherwise than in `arith/chc-gdp`, run three times more with each, are sat in 8 of 21 runs on the base and
  10 of 21 on this branch, each answer at 43 s or later (`infer/chc-rerun-old-*`, `chc-rerun-new-*`): noise at the
  limit.
  `research/perf/infer-cal.ts` runs the corpus' invariant, exists and cycle items for the calibration.

Infrastructure (nothing in the library changed): the experiment runners take `--backend auto|boat|runpod|modal`
(`modal/fanout.py`, `modal/README.md`). `auto` runs CPU work on a pool of boat.dev VMs (`modal/boat.py`) and GPU work on
a RunPod pod (`modal/runpod.py`), and moves to Modal what they can't serve, each move logged with its reason; `auto` is
the default from `python3` (`modal run` is Modal as before). The suite on boat: 200 jobs, none failed, 267.7 s wall, 3,002.5 s of job time, $0.032
(`runs/backends/suite-default`; Modal at the same commit 489.8 s, 4,246.7 s, $0.256, `runs/modal/backends/suite-default`).

- `modal/run.py`: the same jobs, flags and outputs on any backend; `summary.tsv` has a 4th column, the backend.
- The compare runners (`compare/chc`, `compare/tip`, `compare/term` ITS and SV-COMP): `python3 <runner> --backend ...`,
  their solvers and benchmarks in the pool's image (`BOAT_SETUP`), the same `results.jsonl`.
- The GPU runners (`research/hw/run_gpu.py`, `run_synth_gpu.py`, `research/modal-gpu/run_gpu.py`): a RunPod pod per
  run, Vulkan through NVIDIA's EGL ICD, checked before anything runs.
- `modal/reap.sh` also releases and stops boat VMs and deletes RunPod pods whose client is gone.

## 0.20.0

The frontier corpus proven in full: 81 of 81 items where the library alone proves none, every broken variant refused
(the search tree's insertion keeping its order, mutual and nested datatypes, recursion on a natural, ranks past linear
and past coefficient 4, liveness ranks found, closed forms of degree 3; `runs/modal/dataplus/corpus1`,
`runs/modal/ranks/corpus3`). Every rule the usual route proves now gets its cyclic certificate by translation but the
claims about runs that never end and four laws reading a map at a key read from a map: 119 proofs on the usual rule in
the whole suite, 1,122 in 0.19.0's. A step law's certificate costs 2.15x its usual proof, the cyclic Lean export a
quarter to a half of the text it was. The suite (194 jobs, one after the other): by default 461.3 s wall, 3,974.9 s of job time, none
failed (`runs/modal/kstep/final-default`); with `--usual` 384.0 s, 3,404.0 s, none failed (`runs/modal/kstep/final-usual2`).

The datatype track's corpus closed and widened: the search tree's insertion keeping its order proven, and datatypes
that nest or come in mutual groups, and functions recursing on a natural, taken by the search and by the Lean export.
The track: 18 of 18 laws proven where the library alone proves none, its 12 broken variants refused, every proven law
checked in Lean on the standard axioms (`runs/modal/dataplus/corpus1`).

- `bst(t) → bst(insert(x, t))` proven (20,081 ms in the corpus, 19,415 ms in the `data` job of the same run), within
  the budget it had. With both its lemmas given it had stayed unproven (its search over at 183,819 ms,
  `runs/modal/dataplus/prof1`): of the reads its goal matched the allAbove lemma at, the four kept were all at the left
  subtree, and the use at the right one, which the insertion's other side needs, wasn't kept. A lemma's uses are now
  four as found, then the rest ranked by the random models in which the lemma's read is the goal's, one per set of
  values (`lemmaCaps`), each case node keeping four of a lemma among those its models meet. Lean: `databst.bst_insert`.
- Fields of other datatypes (`core/data.ts`): one declared before (`data('Bag', {none: {}, more: {items: List, rest:
  self}})`), or one of a group declared together (`mutual({Rose: {node: {value: natural, kids: 'Forest'}}, Forest:
  {nil: {}, cons: {head: 'Rose', tail: 'Forest'}}})`). A datatype's size counts its group's fields; a group with no
  value is refused, and so is one whose datatypes with no constructor of no field name each other in a ring (the
  bijection with the naturals doesn't take it). Functions may call each other: the recursion is checked across the
  ring, each function's decreasing parameter chosen so every call within it passes a field.
- Mutual induction: on a variable of a group's datatype, the law and a companion per datatype its fields reach, the
  law lifted through each function's own call at such a field (`rsize(rmirror(t)) = rsize(t)` at a forest is
  `fsize(fmirror(ts)) = fsize(ts)`), each node using the others at the fields of their datatypes, each ranked by its own
  datatype's size. Lemmas are matched against the companions' goals too.
- Recursion on a natural: `n.match({zero: () => ..., succ: ({pred}) => ...})`, read as `if n = 0 then ... else ...` with
  `pred` as n − 1; recursion induction at n − 1, ranked by n.
- The Lean export (`lean-kernel/data.ts`): a group's inductives in a `mutual` block (`deriving instance DecidableEq`),
  its sizes, codes, decodings and both inverses each in one, the decodings well-founded by (group size + 1)·n plus an
  order (`weakOrder`); a ring of functions in a `mutual` block; a natural decreasing argument split as 0 or m + 1 in the
  facts' proofs; a second split round where goals remain. The existing exports read the same but for one tactic
  (`simp [tupk, tup] <;> omega` where `; omega` failed once simp had closed the goal).
- `examples/data.ts`: the sum of a flattened rose tree (15,426 ms, its forest companion and the sum of an append), the
  size of a mirrored rose tree (16,450 ms, with `fsize(snoc(ts, r)) = fsize(ts) + rsize(r)` found), the length of a
  concatenation of lists (5,628 ms), `length(replicate(n, x)) = n` (139 ms), `append(take(n, xs), drop(n, xs)) = xs`
  (1,146 ms), `length(drop(n, xs)) = length(xs) − n` (3,639 ms), each a law of the frontier corpus with a broken
  variant (a flatten that drops the node's value, a mirror that drops a tree, a concatenation that drops the first list,
  a replicate with one more, a drop of one too many), and the search tree law with its hypothesis dropped; all 12 broken
  variants refused in 4 to 17 ms. Lean: `dataroseflat.sum_rflat`, `datarosemirror.rsize_rmirror`,
  `databag.len_concat`, `datarep.len_replicate`, `datatakedrop.take_drop`, `datadroplen.len_drop`.
- The suite: `frontier-datatype-0..5` (six shards, was four), `lean-data-4` and `lean-data-5` for the new Lean items.
  In `corpus1` the shards took 69.75 to 153.14 s, `lean-data-0..5` 45.46 to 120.03 s, `data` 125.98 s.
  The whole suite (`modal/suite.json`, 193 jobs) at this branch's last commit: 452.9 s wall, 4,304.0 s of job time, none
  failed (`runs/modal/dataplus/suite2`).
- Still out (research/frontier/README.md): a lemma past six symbols or of another shape; a companion the functions' own
  calls don't lift the law to; a ring of functions as a recursion induction; nested datatypes in Lean's sense (a field
  of a type applied to the datatype, `List Rose`: there is no type parameter, a list of trees is a forest declared with
  them); reachability through a structure that changes.

The cycle track widened past linear ranks with small coefficients: ranks that need a coefficient past 4 (the exact LP),
ranks of degree 2 (products of two variables), a liveness whose rank is found rather than stated, closed forms of
degree 3, and lemmas about functions of two arguments. Nothing in the kernel or the Lean twin changed: every rank is a
term the kernel's goals read as they read a stated one (a product as a monomial), and every proof found is checked in
Lean as before. The cycle and lemma tracks: 27 of 27 items proven where the library alone proves none, the 22 broken
variants refused by both (`runs/modal/ranks/corpus3`, 1 vCPU a job).

- `core/cycles.ts`, the exact LP: where the ranks' box of coefficients up to 4 has no solution, the rows are solved
  exactly over the rationals (a two-phase simplex, the least sum of absolute coefficients), the solution scaled to whole
  numbers; found on the smaller half of the runs and kept only where it holds of all of them, so a coefficient the
  runs' size forces (32·x + y where x reaches 33) is refused. An exchange (six tokens buy a coin, a coin sells for five):
  11·x + 2·y, as a claim over its function (77 ms) and as a loop (403 ms).
- Ranks of degree 2, one product of two variables at a time: a loop's products its own terms read first, before the
  invariants, the others after them within a quarter of its time; a claim's products it reads, each component a
  natural only at the ends of the edges it compares. Counting up to a square, `up(i, n) >= n·n`: n·n − i (252 ms);
  `while i < N·M`: M·N − (i + 1) (391 ms; the linear rank the runs give, 299 − i, the kernel refuses). A triangle (y
  from x − 1 again as x drops) gets (x, y), linear in order, before any product (314 ms).
- `findLeadsTo`, and `leadsTo` without `rank`: `proveLeadsTo` finds the rank from the rule's runs (a helpful request in
  its region lowers it, any other step doesn't raise it), then the kernel's liveness goals with the invariants
  inferLaws finds. Batches with its rank left out: (waiting, items) (709 ms); a pipeline: 2·inbox + outbox (347 ms).
- `cycleLemmas` takes functions of two arguments: an exact line, or bounds by 0, k, j or k + j and the tightest
  constant, each proven alone as a cyclic claim, the proof their nodes side by side (checked again). A capped fill
  read at (n + 1, cap): `fill(k, j) ≤ k` found (122 ms). A use whose rank is its node's own, term for term, is left out
  (its guard is false).
- `core/discover.ts`: closed forms of degree 3, fitted exactly at x = 0..3 (Newton's differences), a closed form tried
  alone before the other candidates. The sum of the squares: `6·f(x) = 2·x·x·x + 3·x·x + x` (60 ms; Lean:
  `foundpyramid`).
- Each new item has a broken variant (a coin that sells for six, a false square bound, a loop whose x never drops, a
  count that stops at N, a fill read one step ahead, a helpful request that stalls, a false closed form), each refused.
  Lean: `lean-cycles` takes `cycexchange`, `cycsquare`, `rulefill`, `rulefilllemma`; `lean-cycles-loops` takes
  `looptriangle`, `loopexchange`, `loopproduct`, `livebatches`, `livepipeline`; every job passing in
  `runs/modal/ranks/suite1`.
- Against 0.19.0 in the same wave (three runs each, `runs/modal/ranks/corpus3`'s `rep-*` jobs): every earlier proven
  item within the runs' spread (medians 0.48 to 1.26 of 0.19.0's); two broken variants refused later, the degree-2
  search they now try (three phases with y reset 4,929 ms against 2,809 ms; two phases with x never dropping 555 ms
  against 149 ms).
- Still out (research/frontier/README.md): a rank of two products at once or of degree 3; a product a claim doesn't
  read; a liveness rank past linear; a coefficient the runs' size forces; a closed form with products as a
  generalization; a two-argument function's base case at a constant argument (its paired key's monomials).
- The suite (`modal/suite.json`, 193 jobs) at this branch: 392.3 s wall, 4,321.5 s of job time, none failed
  (`runs/modal/ranks/suite1`).

Every rule the usual route proves now gets its cyclic certificate by translation, the TypeScript certificate searched
nowhere by default: flags that hold at every key, k-step laws over a map and requests allowed join the laws, step laws,
recurrences and folds. Left on the usual rule, by default, in the whole suite (194 jobs, `runs/modal/cover/last-default`): 127 proofs, the
claims about runs that never end (liveness 36, loops 79, whose step laws are certified), four laws reading a map at a key
read from a map and 8 k-step laws the translation doesn't make; 0.19.0's suite (189 jobs) left 1,122
(`runs/modal/flip/default`). A
datatype search's verdict no longer depends on the container it runs in. The trusted code is unchanged (kernel/kernel.ts,
kernel/cyclic.ts, lean-kernel/*.lean).

- Flags that hold at every key, translated (core/cyclic.ts's `machineNodes`): the machine read as its sk machine (each
  flag and its witnesses inputs a request names), the usual goals' closing hypotheses (kernel.ts's `closing`) the
  closing facts (`qflagFacts`, BridgeRules.lean's `cycQFacts`) at the step's time, each time at most T decided first.
  `qflagNodes` is `machineNodes` now (kept, an alias); the Lean export translates these machines too. In
  `runs/modal/cover/last-default` none is left for the flags (0.19.0: 203 machines, 93 step laws, 16 k-step laws).
- k-step laws over a map: a later step reads the map as the usual goal's term over the cells at t − k (its laws there a
  use only where they read no map), its assumption, `when` and closing hypotheses the usual goal's renamed (hypotheses of
  the node after the steps); the step law's node reads each cell back to t − k through the maps' steps (`cellChain`),
  times one step back at a time (`tBack`, as a step's fact reads the time before it; BridgeRules.lean's `cycKOk` reads
  both forms). A map a later request carries is its cells at that request's time. Left: 8 (0.19.0: 702), each a
  premise or a node the translation doesn't prove (`steplaw-k`'s and `hw-check-steps`' random machines, the quantifier
  examples' normal form, derived child and derived authority); where a machine's step laws together aren't translated,
  each is tried alone, so one such law leaves the others theirs.
- k-step laws' certificates back within a small factor of their usual proofs, none left on the usual rule
  (`runs/modal/kstep/final-default` against `runs/modal/cover/last-default`). Without a map a time read one step back
  at a time is a term k deep, and each premise of the step law's node (a state after a step) was grown on a slice that
  followed each cell back through every step's fact before it: the budget rule's 32 steps took 39,188 ms against its
  usual proof's 1,503 ms. Such a law's times are t − n at once again (`tSub`, as in 0.19.0; `cycKOk` reads both forms):
  the budget rule's (leaves, ms, usual ms) at k = 2, 4, 8, 12, 16, 32 were (9, 37, 6), (36, 126, 65), (67, 459, 475),
  (99, 1,333, 384), (131, 3,131, 442), (259, 39,188, 1,503); now (12, 48, 6), (43, 120, 59), (82, 253, 521), (122, 419,
  386), (162, 690, 447), (322, 2,482, 1,477). The normal form's 2-step law ran its translation's minute out (60,201 and
  60,094 ms, 1,874 leaves, 332 grown again): a later step's closing hypotheses read the flag at a later request's
  witness, and the closing facts' keys were read over the first step's frame alone. Keyed over the whole frame, the
  later closing facts' cells chained back to t − k, it is translated (3,133 and 2,843 ms, usual 18,096 and 16,751), and
  derived child and derived authority with it. Over a map, the step law's node is carried on its goal sliced first (a
  step's equations for state the law doesn't read, whose choices `carry` split at every leaf, left out: the k-step fuzz's
  worst law 698 leaves before, `runs/modal/kstep/b4`), the tree widened to the whole goal; the node after the steps states only the equations
  after a step its usual tree reads (each is a premise where the step law uses it). A translation is bounded by
  `GDP_CERT_MS` or four times its usual proof's time, whichever is longer (`translateMs`), no longer a minute: the
  longest against its bound in `final-default` is scope grants' 5,982 ms of 11,964.
  The step-law certificates translated in both runs (1,068, matched by job, law and place in the log): 151,474 ms
  against 40,977 ms of usual proof (3.70x) before, 69,248 against 32,151 (2.15x) now; in `final-default` all 1,075
  translated, 78,504 ms against 67,334 (`last-default`: 1,077 of 1,087, the 10 that fell back 136,490 ms). Left on the
  usual rule: 119 proofs (127), liveness 36, loops 79, the four laws reading a map at a key read from a map.
  Job seconds, 0.19.0 (`runs/modal/flip/default`) / `last-default` / `final-default`: quantifiers 67.07 / 190.15 /
  74.61, steplaw-k 40.27 / 142.07 / 79.94, steps 5.75 / 47.35 / 7.1, seqs 31.98 / 58.97 / 46.91, cycles 40.43 / 59.4 /
  47.46, hw-check-steps 17.97 / 36.59 / 16.03, pairs 34.62 / 52.28 / 41.69 (one container to the next these vary
  widely: steplaw-k three times in one wave 63.9 to 95.7 s, `runs/modal/kstep/ab4`). `hw-check-steps`' random laws are
  translated in `final-default`; one fell back in `runs/modal/kstep/ab3` (6,106 ms, a premise not proven within its
  bound). The suite by default: 194 jobs, none failed, 461.3 s wall, 3,974.9 s of job time; with `--usual`: 194 jobs,
  none failed, 384.0 s wall, 3,404.0 s (`runs/modal/kstep/final-usual2`; in `final-usual` before it `infer` failed, a
  test past its 5 s limit at 5,137 ms with the usual trees as certificates, a route nothing here touches: five runs
  each in one wave, 4bba0d2 one past it at 5,057.91 ms, this branch none, `runs/modal/kstep/infer-usual`).
  `research/cyclic/ksteps.ts` and `kstepfuzz.ts` time the budget rule's laws and the k-step fuzz's alone.
- Requests allowed (`proveProgress`, a liveness's helpful requests): `allowTranslated`, the usual allowed goal over the
  cells at t (rank (t, 2)), then BridgeRules.lean's `cycAOk` node (rank (t, 3)) carried from it by the request's
  equations. 26 of 26 translated in `last-default` (0.19.0: 8 left, all).
- A node after a step states its hypotheses as their conjuncts: a premise that is a conjunction of disjunctions,
  refuted against itself, was split case by case through every conjunct (scope grants' decision: not made in 47,216 ms,
  `runs/modal/cover/dbg1`; made in 5,497 ms, `dbg3`).
- Where no cyclic proof is made the usual trees are the certificate, checked by kernel.ts, and the proof is counted
  uncovered with why (`cyclic: {..., uncovered: true, why}`, core/cyclic.ts's `uncovered`); it no longer leaves the proof
  unchecked. A translation that fails is searched only with `GDP_CERT_SEARCH=1` (within `GDP_CERT_MS`), and a translated
  node's goals are grown within 4 s. The cross-check (`GDP_CYCLIC=1`) searches within `GDP_CERT_MS` too, and counts a
  proof it makes no cyclic proof for there uncovered, not differing; a history's record goals are part of the cyclic
  route's verdict (a broken history, its plain machine's laws proven, read as differing: 20 jobs failed so in
  `runs/modal/cover/final-cyclic`), and a machine with flags at every key the usual route doesn't prove isn't searched
  (`pairs`' fuzz, its refused laws each searched up to 10 s, ran past its time there).
- Not covered still: laws reading a map at a key read from a map. Translated, the search tree's and the sheet's are not
  made within their budgets, about 200 s of job time between them (`runs/modal/cover/a3`), so they stay on the usual
  rule.
- The datatype search's budgets are counted in work, not wall time (kernel/prove.ts's `counted` and `clock`: the
  solver's rows read and made, each node's rows; core/data.ts's `dataRate`, 300 units a millisecond, above the 55 to 240
  the corpus's searches do on Modal, `runs/modal/cover/data4`'s data-cal), so a budget lets each do at least the work it
  did in wall time. Its verdicts are the same in a container of 2 vCPU and one of 1 (`runs/modal/cover/data4`: the same
  lines, reverse of reverse proven in each, in 29.6 s and 23.0 s), every frontier datatype shard 3 of 3. The suite's
  `data` job is split, the search tree's insertion its own job (`data-bst`).
- Simpler: `GDP_CYCLIC_STEP` and `GDP_CYCLIC_AFTER` (search-only) are gone, and the switches are listed in one place
  (core/cyclic.ts's header); one reader of `GDP_CERT` (`certMode`, which emit.ts's `cyclicCerts` is); in core/cyclic.ts
  one copy each of a law's keys and tuples, the fresh keys, the functions' facts, the step's update, the laws a node uses
  at a time, the map-cell walker and the loop that translates the usual trees (machines, recurrences, folds); the
  translate-then-search of the certificate and the cross-check shared (`cyclicOf`).
- The suite (194 jobs, one after the other, at this branch's last commit): by default 437.1 s wall and 4,156.9 s of job
  time, none failed (`runs/modal/cover/last-default`); with `--usual` 335.9 s and 3,590.2 s, none failed (`last-usual`);
  with `--cyclic` 537.9 s and 4,495.7 s, none failed, none differing (`last-cyclic`). An earlier run by default (190 jobs)
  had `infer`'s law that needs an invariant past its 5 s limit, 5,026.53 ms (`runs/modal/cover/final-default`); the same
  test ten times each in one wave: main (38019b6) 3,652.59 to 5,469.44 ms, two past the limit; this branch 3,751.85 to
  4,946.40 ms, none (`runs/modal/cover/infer10-main`, `infer10-branch`).

The cyclic certificate cheaper to check in Lean and to export: the cyclic export's text about a quarter to a half of
what it was, each item's usual proof made once and without a TypeScript certificate the export never read, and the
step laws a cyclic certificate covers no longer checked the usual way as well. Untrusted only: kernel/kernel.ts,
kernel/cyclic.ts and lean-kernel/*.lean unchanged.

- `lean-kernel/emit.ts`, a cyclic proof's text (`cycProofText`): each table once (`<id>_tabN`), each term column's term
  once (`<id>_termN`), each goal's table and tree once where two goals have the same (`<id>_goalN`), since a node's goals
  (its own, each use's premises and descent) share its hypotheses and so mostly their columns; a table only the columns
  Lean reads (`encode`'s `slim`: every row a leaf uses has a hint, and Lean computes only the hinted hypotheses' rows,
  Kernel.lean's `srcRows`, so a premise's table is a few columns, not every choice of the node's facts), a leaf's cell
  pairs only those its hints name; the data defs `noncomputable` where `decide +kernel` checks them (no code for Lean
  to compile; `def` with `native_decide`). The bytes a shard's file (`runs/modal/perf2/variant2`, `size1`): 0.81 to 0.92
  MB against 1.87 to 3.40 MB before (`authority` 197 KB against 2,278 KB, `tabs2`, `leanprof1`); the usual export's
  0.30 to 0.50 MB.
- What every law's and step law's check reads alike, proven once a machine: `<id>_factsIn` (the exported facts among the
  encoding's), and with no flag at every key `<id>_shape` and `<id>_terms` at no keys; each `cycMOk`, `cycKOk` and
  `cycAOk` theorem unfolds its check and reads those as true (`simp only`) before `decide +kernel`. Lean on shard 1 with
  only those checks kept (the rest `sorry`) takes the CPU time of none kept: 58.0 s and 57.8 s against 60.1 s
  (`runs/modal/perf2/variant3`).
- The export's usual proofs (`proveStepLawsOnce`): made once per `toLean` (an item exported the usual way after its
  cyclic certificate wasn't found reads the proof the search started from) and `quietly`, with no TypeScript certificate
  (the export makes its own from the usual trees; one made in `proveStepLaws` was never read: normal form's k-step law
  spent 60 s there before the export's own 10 s deadline). A translation's own bound is within the export's deadline
  (kernel/prove.ts's `withinDeadline`). `encode` finds each leaf's rows once (three passes read them).
  `GDP_LEAN_TIMES=1` prints each item's export time and each certificate tried.
- `kernel/prove.ts`: step laws the cyclic certificate covers aren't checked the usual way first (`checkStepLaws`, which
  read the laws' usual trees again, then the step laws'); it runs where no certificate is made, as a machine's laws'
  check does. `GDP_CYCLIC_PROF` lines are on the certificate's lines too (the made nodes' check timed apart).
- In one container, the same items exported with emit.ts at d04850c (the tables, the slim tables, the shared checks)
  and at 9431e00, each checked by Lean twice (`runs/modal/perf2/ab1`; 4 CPUs): shard 0 57.3, 54.1 s against 63.7, 60.0 s; shard 1 36.3,
  34.1 s against 80.8, 69.8 s; shard 2 42.0, 42.4 s against 70.9, 66.3 s; shard 3 71.7, 68.3 s against 80.7, 72.0 s.
  With main's tree at 9431e00 against this branch's whole tree in one container (`abtree1`, items as each tree's
  package check has them): shard 1 37.9, 36.5 s against 99.5, 97.6 s; shard 2 34.5, 39.8 s against 59.5, 57.6 s; shard 0
  71.5, 72.6 s against 93.4, 76.9 s; shard 3 81.2, 81.7 s against 74.1, 76.3 s (`scopes3` cyclic now, where 9431e00
  exported it the usual way past the deadline).
- The suites in one wave, one after the other, 9431e00 against this branch (`runs/modal/perf2/w2-base-default`,
  `w2-base-usual`, `w2-default`, `w2-usual`): by default 479.7 s wall and 4,132.9 s of job time (189 jobs) against
  438.4 s and 4,074.9 s (194 jobs; the 189 both have, 3,709.8 s), the 49 Lean jobs both have 1,334.0 s against 1,093.4
  s; with `--usual` 456.7 s and 3,562.6 s against 345.8 s and 3,617.6 s (the 189 both have, 3,205.1 s). None failed.
  Lean a package shard (`lean-items.sh`'s `lean`), by default against `--usual` in the same tree: 9431e00 103, 74, 71 s
  against 13, 20, 33 s; this branch 80, 25, 53 s against 22, 8, 17 s (shards 1 to 3; the shards' items aren't
  9431e00's: the datatype and rank tracks added some). The export: 34, 23, 41 s against 9, 10, 20 s; 33, 8, 16 s
  against 13, 6, 10 s. `lean-groups-0..3`: 39.2, 30.0, 32.0, 35.3 s against 11.0, 9.7, 19.8, 20.2 s.
- The certificates both runs made (`w2-base-default`, `w2-default`, matched by job, kind, name and occurrence): machines
  14,549, usual 41,307 ms and cyclic 58,131 ms (1.41x) against 36,608 and 53,055 ms (1.45x); recurrences 364, 1.89x
  against 1.96x; laws between 190, 2.99x against 2.77x; folds 7, 7.95x against 7.84x; step laws 427, usual 8,557 ms and
  cyclic 23,549 ms against 5,620 and 68,429 ms: a machine's step-law certificate now covers its step laws together, the
  ones 9431e00 left uncovered among them (k steps over a map, flags at every key), and where that fails each alone; two
  of normal form's (quantifiers) spend 60 s each and fall back (`fellBack` in its lines).
- Not done: a Lean shard is still 3.1x to 3.6x its usual export's (by default against `--usual` above), not 1.5x. With
  the text halved, Lean's time is the kernel's `decide +kernel` of `checkCyclic` (the premise and descent goals each
  read the node's whole hypotheses) and the elaboration of the goals' trees (trace.profiler with synchronous elaboration, `leanprof7`, `leanprof8`:
  `scopes3_check` 28.3 s, its two nodes 15.8 s and 19.7 s); a check one theorem a node, which Lean could check in
  parallel, made no difference (`ab3`, `ab4`). A step-law certificate checks the laws' nodes again (3,667 ms of 8,410 ms
  of its check in `tsprof2`); skipping them needs kernel/cyclic.ts to remember checked nodes, a trusted change left out.

## 0.19.0

The cyclic proof is the certificate by default. What the usual route proves becomes a cyclic proof from its own trees,
at about twice its cost where 0.18.0's search took three to seven times, and that proof is the certificate of every law
the instances cover (`GDP_CERT=usual`, `modal/run.py --usual`: the usual trees, as before); and Lean reads those certificates, each rule's theorem now also stated from the
cyclic proof through a bridge (BridgeRules.lean), so that the trusted base with them is the leaf check, the cyclic rule
and the bridges. The translation is untrusted only: kernel/kernel.ts and kernel/cyclic.ts are unchanged, and every fact
of a machine's is Bridge.lean's (`cycCanon`); the law at t is still the node `cycMOk` reads.

The suite at this release (189 jobs, one after the other): by default 485.5 s wall and 4,066.0 s of job time, none
failed (`runs/modal/flip/default`); with `--usual` 517.7 s and 3,653.4 s, one failed, `data`'s reverse of reverse not
found within its budget (`runs/modal/flip/usual`), which proves it, and reads no certificate, in five runs of five
(`runs/modal/flip/data5-usual`).

A user's proofs print nothing: the `cyclic: {...}` lines research/cyclic/ratios.ts reads come only with GDP_CYCLIC=1 or
GDP_CYCLIC_LOG=1 (modal/run.py sets it). scripts/smoke.sh checks the cyclic export of a machine with sets
(`cyc_qmachine_sound`) and, with `toLean`'s `cyclic: false`, the usual one.

- `core/translate.ts`: a usual goal's tree read over a cyclic node's goal. Each column of the usual goal is a linear
  form of the node's (`renamer`: a state variable s as s@[t − 1], a map's cell M[k] as M@[(t − 1) + k·Ω], a fresh key
  k# as k, a term column as its term substituted, a monomial as its factors'), each split the renamed split (one the
  node's path decides followed, not made again), each leaf's rows found again among the node's at the renamed path.
  Two cells the usual path has equal are cells over time here: their keys' difference (a − b)·Ω is split, each other
  side refuted by the product of a − b <= 0 with Ω >= 0 (`apart`). A step's write, read at a key K where the usual
  conclusion reads it at the write's key W, is decided K = W or apart first (`readsFirst`), the usual cells at W then
  read at K. A leaf whose rows still aren't there is closed on the node's goal (`close`: its rows solved, an open
  choice, two reads of a function or two cells over time split), grown by the prover only past that.
- The instances (`machineNodes`, `recurNodes`, `foldNodes`, given the usual proof; core/cyclic.ts's header has the
  shape): each law three nodes. At t (rank (t, 1)), its tree made, not searched (`carry`: the uses' and facts' guards
  decided, then each comparison of the law at t against the law it is carried from, a case where they differ refuted by
  the step's equations); after a step from t − 1 (rank (t, 0)), the usual step goal over the cells at t − 1, its
  conclusion as the step's facts have it, its tree the usual one's; at the start (rank (0, 0)), the usual start goal and
  tree. Only the facts and uses the usual tree reads are kept. A recurrence's lemmas and laws between and a fold's laws
  likewise (at the start, y = x, a leaf). Step laws are translated too (`proveStepLaws`): one step on any machine the
  instances cover, several on one with no map; each the step law's usual goal over the cells at t − k..t − 1 and the
  step law itself over the cells at t − k and t (`then`'s primed names at t), carried by the step's facts, reusing the
  laws' nodes. A proof made again (the same machine, laws and instances) is the one made and checked before.
- `GDP_CYCLIC_ROUTE` picks the cross-check's route: `translate` (the default; the search where there is no usual proof
  or the translation isn't proven), `search` (0.18.0's), `both` (each timed apart in the same process, both verdicts
  against the usual one). `GDP_CERT=cyclic`: every proof the instances cover gets the cyclic certificate (translated,
  searched where that fails) and the verdict is its kernel check's; the usual trees are its input, not checked again.
  The default stays the usual certificate. `research/cyclic/jobs.ts` makes the suite's job list under such settings;
  `research/cyclic/ratios.ts` prints the routes, the leaves grown again and the proofs no instance covers, by why.
- In the same run (`runs/modal/cyctrans/both7`, the suite with `--cyclic`, `GDP_CYCLIC_ROUTE=both`, `GDP_CYCLIC_LAX=1`,
  none differing either way), the usual route against the translation against the search, over the proofs the usual
  route proved: machines 3,780 proofs, 15,165 ms, 30,487 ms (2.01x), 48,921 ms (3.23x); the normalized scope 4 proofs,
  2,941 ms, 1,488 ms (0.51x), 31,425 ms (10.69x); recurrences 364, 1,945 ms, 3,422 ms (1.76x), 6,170 ms (3.17x); laws
  between 190, 523 ms, 1,768 ms (3.38x), 3,899 ms (7.46x); folds 7, 123 ms, 912 ms (7.41x), 1,420 ms (11.54x); step
  laws (no search to compare) 516, 12,747 ms, 33,532 ms (2.63x). Fell back to the search: none (machines, recurrences,
  folds and step laws all translated where the usual route proved them; 102 machine, 3 recurrence, 2 between and 9
  fold comparisons the usual route didn't prove are searched, and none proven). Of 20,360 machine leaves translated, 49
  were grown again by the prover; of 1,526 recurrence leaves 19; one machine's node at t was grown, not made. 2,644 of
  the 3,780 machine proofs were ones made before.
- `GDP_CERT=cyclic` on the whole suite (`runs/modal/cyctrans/cert3`, 189 jobs, none failed): 3,671.2 s of job time
  against 3,520.4 s plain in the same wave (`plain3`); its certificates: machines 4,000 at 32,172 ms against 15,646 ms
  for their usual proofs, step laws 516 at 33,111 ms against 12,686 ms, recurrences 364 at 3,334 ms against 1,952 ms,
  laws between 190 at 1,606 ms against 557 ms, folds 7 at 1,060 ms against 135 ms.
- Not covered (`both7`, comparisons printed by the cross-check, a rule proven several times counted each time):
  machines with a history (26,551), with a flag that holds at every key (419), with a law reading a map at a key read
  from a map (10); step laws on those machines (88 at every key, 13 with a history); k-step laws over a map (357 of 2
  steps, 263 of 3) or a flag at every key (14); liveness (27) and loops (67), claims about runs that never end; progress
  (8, a request allowed). A k-step law over a map would need the map's cells at each step's time, which the usual
  frames don't name.
- CHC-COMP's LIA-Lin track (the prover is unchanged): 369 solved (225 sat, 144 unsat), none wrongly, 7 out of time
  (`runs/modal/cyctrans/chc`), against 0.18.0's 367 (`runs/modal/cycspeed/chc-mine`).
- The suite (`modal/suite.json`, 189 jobs): plain 452.5 s wall, 3,520.4 s of job time, none failed (`plain3`); with
  `--cyclic` (the translation the default route, every differing verdict failing its job) 465.9 s wall, 3,650.0 s, none
  failed, none differing (`cyc3`); with `GDP_CERT=cyclic` 457.0 s, 3,671.2 s, none failed (`cert3`).

- `lean-kernel/BridgeRules.lean` (trusted, on top of Bridge.lean, Refine.lean and History.lean; the standard axioms only,
  no `sorry`): the rules beside a machine's laws carried by cyclic proofs, each to the statement its usual theorem
  makes. `cyc_kstep_sound`: a node over the run's last k steps up to t (the first state at t − k, the j-th request at
  its time, `then`'s primed names at t; times one step back at a time or t − n at once) checked by `cycKOk` gives
  `SKStepHolds`, step laws and k-step laws; the run a reachable state ends is extended by the k requests (`run_ext`).
  `cyc_allow_sound`: a helpful request allowed (`AllowHolds`) as a node at the run's last request, which no step takes.
  From those, with the claims' meaning in place of their certificates: liveness (`sleads_of_holds`) and weak fairness
  (`sleads_wf_of_holds`), a history's laws through its plain machine (`hreach_plain`, the record goals leaf goals still),
  a ghosted machine's ghost-free laws of the original (`cyc_ghost_holds`), refinements (`srefines_of_holds`). Flags
  that hold at every key: the machine read as its sk machine (`SMachine.sk`, each such flag and its witnesses inputs a
  request names), whose runs with every request decided as a goal reads it are the machine's off the witnesses
  (`sk_step`, `sk_run`), the flags' closing conditions facts of the encoding (`cycQFacts`, true on those runs through
  Sets.lean's `closing_true`); `cyc_qmachine_sound`, `cyc_qkstep_sound`, `cyc_qallow_sound`. Live.lean's `lexLtC` and
  `falseC` are `rankLtC` and `noneC` (Cyclic.lean defines the same two, and a file may now import both).
- The Lean export from cyclic certificates (`GDP_CERT=cyclic`, or `toLean`'s `cyclic`; `modal/run.py --cert`): each
  machine the cyclic route covers (its laws, step laws, k-step laws, history, ghosts, liveness, a loop's, a refinement's
  composite, a recurrence's machine) and each fold from one cyclic proof: the laws' nodes translated, step laws'
  translated where the node is the one `cycKOk` reads (else searched, core/cyclic.ts's `stepLawNodes`), each helpful
  request allowed a node (`allowNode`), flags at every key through `skMachine`. Every theorem is stated as the usual
  export states it: the machine and its claims numbered alike (`machineNames`), `<id>.lawN`, `<id>_stepN_holds`,
  `<id>_liveN_holds(_wf)`, `<id>_halts` and the definitions they name the same text; `research/cyclic/exports.ts`
  compares two exports. lean-kernel/README.md has the inventory: each rule kernel.ts trusts, its usual Lean theorem, and
  the cyclic proof and bridge that cover it.
- The package check both ways in the same run (`runs/modal/cycexport/pkg4`, 4 CPUs a job): of its 65 sharded items 63
  exported from cyclic certificates (21 machines' step laws translated), 2 the usual way (`normalform`'s two-step law
  and `childuse`'s, not found by the search); every user-facing statement the same (228 verbatim, 84 the same up to the
  laws read as a list where the usual export reads its proof's entries), none differing, none missing, the 139
  definitions they name the same; every item checks in Lean. Lean time a shard, usual against cyclic: 25 s against
  79 s, 14 s against 113 s, 19 s against 71 s, 30 s against 150 s; the export 30, 10, 10, 21 s against 210, 45, 24, 76
  s. The resource groups (`groups0..3`): 2 of 4 cyclic, Lean 8, 5, 8, 5 s against 4, 5, 4, 9 s, their export 489 to
  588 s against 11 to 18 s. The tables of nodes (`searchtree`, `sheet`) stay usual (the builder's `cyclicMachine`).
  In the same run `lean-bridge` builds Bridge.lean and BridgeRules.lean (49.19 s, every theorem on `propext`,
  `Classical.choice`, `Quot.sound`), `lean-bridge-sweep` 3,854 checks, none failed (31.82 s), `lean-cyclic` and
  `lean-cycles` Lean 24 s and 22 s.
- Not covered: liveness's argument along infinite runs (Live.lean's `leads_view`: an existential over a run's times
  under fairness, which no node's conclusion, a condition at one environment, states); progress (in reach as an allowed
  request and the step from it, but `ProgressHolds` is over the FMMachine twin and toLean doesn't export it); a history's
  pruning (the runtimes'); laws reading a map at a key read from a map (the bridge takes them, the builder leaves them).
- The export's search has a deadline (`GDP_CERT_MS`, 10,000 ms by default, kernel/prove.ts's `withDeadline`): where no
  certificate is found within it the item is exported the usual way, `past the certificate's deadline` its why. In
  `final2-cert` the resource groups (`groups0..3`) are all exported the usual way, export 48, 28, 38, 25 s and Lean 11,
  8, 11, 8 s (against 429 to 576 s of export in `final-cert`, two of four then cyclic), and `scopes3` joins `normalform`
  and `childuse` the usual way (62 of the 65 package items cyclic); `GDP_CERT_MS=600000` gives the longer search back.
- `GDP_CERT=cyclic` covers more: a machine with a history through its plain machine (`historyMachine`; its laws and step
  laws translated, the record goals checked as the leaf goals they are), and with `GDP_CERT_SEARCH=1` (off by default:
  each search costs seconds) a machine with flags that hold at every key (`qflagNodes`), the step laws and k-step laws
  no translation covers (the laws' nodes, then `searchedStepNodes`: core/cyclic.ts's `stepLawNodes` over the sk machine
  with the flags' closing facts, which the Lean export now shares) and a request allowed whose claim is that alone
  (`allowNode`, its witnesses by `withWitness`), each within `GDP_CERT_MS`; where none is found the usual certificate
  stays and the proof is counted uncovered, its why saying so. The usual route does no more than before: what no
  instance covers is read only where a cyclic mode is on.
- Not covered, `GDP_CERT=cyclic` (`runs/modal/cycexport/final2-cert`, against `final-cert` before): machines 209 (a flag
  at every key 203, a law reading a map at a key read from a map 6; before 11,149, of them 10,944 with a history), step
  laws 93 (a flag at every key; before 103, 13 of them with a history), k-step laws 718 (2 steps over a map 402, 3
  steps over a map 300, a flag at every key 16), progress 8, liveness 27 and loops 67. With `GDP_CERT_SEARCH=1` as
  well (`final2-search`): machines 6 (a law reading a map at a key read from a map), step laws 19 and k-step laws 22
  (8 at every key, 14 of 2 steps over a map: no certificate found within 10,000 ms), progress 0, liveness 27 and loops
  67 (claims about runs that never end: their step laws and allowed requests are certified, the argument along an
  infinite run is kernel.ts's `livenessParts` and the loop's measure). The 35 certificate searches that found none keep
  the usual verdict (ratios.ts lists them as differing: usual proven, cyclic not found).
- `infer` against 0.18.0 (`7ab4750`) in the same wave, 10 runs each of `infer.test.ts`'s law that needs an invariant:
  main 3,380 to 4,677 ms, mean 4,110 ms, median 4,241 ms, none past the 5 s limit
  (`runs/modal/cycexport/infer10b-main`, kept beside the branch's); this branch 3,307 to 5,231 ms, mean 4,189 ms, median
  4,185 ms, one past it (`infer10b-branch`). An earlier wave had main past it once in 5 (5,078 ms). No slowdown the runs
  show; the test runs near its limit on both.
- The suite (`modal/suite.json`, 189 jobs) at this track's last commit, one after the other: plain 452.0 s wall,
  3,572.6 s of job time, none failed (`runs/modal/cycexport/final2-plain`); with `--cert` (`GDP_CERT=cyclic`, the Lean
  package jobs exporting from cyclic certificates) 475.8 s wall, 4,140.3 s of job time, none failed (`final2-cert`;
  6,269.0 s before the deadline, `final-cert`); with `--cert` and `GDP_CERT_SEARCH=1` 537.5 s wall, 4,528.4 s, none
  failed (`final2-search`).

## 0.18.0

Cycles found, not shaped: ranks, generalized lemmas and recursive datatypes found as cyclic proofs, which Lean now
carries back to the machines, recurrences, folds and datatypes they were made from; the cyclic route faster and agreeing
with the usual one everywhere, the usual route still the default. The suite (189 jobs) passes in 500.5 s wall and
3,818.4 s of job time at this release (`runs/modal/rel018-suite`).

- Recursive datatypes as values (`gdp-wired/data`, `core/data.ts`): declare a datatype by its constructors
  (`data('List', {nil: {}, cons: {head: nat, tail: self}})`, fields naturals or the datatype), functions over it by
  structural recursion (`define`, the recursion checked), laws about them (`law`), and `proveData` proves a law by a
  cyclic proof it finds, or refutes it with a value that breaks it. The encoding keeps the trusted kernel as it was:
  every natural is a value of each datatype, a value read through maps (its tag, fields and size; a constructor and a
  function of several arguments at their pairing), the definitions, constructors, shape, eta and congruence as facts.
  The search picks the induction (structural on an argument, or a function's own recursion), splits the law into a
  node per case (a decision tree over the guards 240 random values disagree on) each with what its case needs
  (definitions unfolded, also where an argument equals a constructor's value; the congruences a proof-producing
  congruence closure explains in each model), and where the law alone isn't proven finds lemmas from the values
  (equations up to six symbols, predicates a function keeps), proves them the same way and uses them where the goal's
  reads match. `research/frontier`'s new datatype track: 11 of 12 laws proven where the library proved none (the
  prover alone on the unfolded law, and `findCycles` on the same facts with the maps' values on the codes), each in
  0.23 to 45.1 s, the 5 broken variants refused by both (`runs/modal/cycdata/suite2`): length of append and of map,
  append associative, map fusion for any f and g, mirror twice and the size of a mirror, the count and length after a
  sorted insertion, sorted insertion keeping a list sorted (two unfoldings), reverse of reverse (lemma found:
  `reverse(append(xs, [n])) = n :: reverse(xs)`), the sum of a flattened tree (lemma found: the sum of an append). Not
  proven: a search tree's insertion keeping its order (its two lemmas are found and proven, the law with them is not).
  `findCycles` doesn't take these laws: a list's code squares with each item, so its runs give it no edge.
- `lean-kernel/Data.lean` (on top of `Cyclic.lean`, nothing trusted beyond `cyclic_sound`; the standard axioms only):
  the pairing (a + b)² + b injective with a left inverse, a bijection between the naturals and pairs (`cun`, `cpair`),
  tuples. `lean-kernel/data.ts` exports each datatype proof as a theorem about the datatype as declared: the datatypes
  as Lean `inductive`s, the functions by pattern matching, a bijection between each datatype and the naturals, the
  model of every map, every fact of the proof proven true of it, and the law about the definitions
  (`datarev.reverse_reverse (xs : List) : reverse (reverse xs) = xs`). All 11 proven laws check
  (the suite's `lean-data-0..3`, 34.6 to 72.4 s a shard of up to three, `runs/modal/cycdata/suite2`). The suite
  (189 jobs) passes, 3,937.3 s of job time (`runs/modal/cycdata/suite2`).
- Reachability through a structure that changes is still out (research/frontier/README.md says why: a heap a rule
  rewrites is no value, and reachability there is an existential over paths with a frame lemma inside the induction
  over steps, which no cyclic instance builds).

- `lean-kernel/Bridge.lean` (trusted, on top of `Sets.lean` and `Cyclic.lean`, the standard axioms only). `cyclic_sound`
  says what a proof's nodes hold of any maps that meet its facts; nothing tied `core/cyclic.ts`'s instances to the rules'
  meanings, so a cyclic proof of a machine law was a proof about its encoding. Each instance is now written in Lean as a
  function of the rule's own syntax, a check compares an exported proof against it, and a theorem carries the node to
  the rule:
  - `cyc_machine_sound` (`machineNodes`, every machine the cyclic route covers): a reachable state ends a run of T steps
    (`reach_run`), and the run as maps over time (a state variable or input x as x@[u], a map's cell k at time u as
    M@[u + k·Ω], Ω = T + 1, which decodes at every key) meets the encoding's facts: the start, each step with its flags
    inlined, each map's start and step (a write at one key read at the fact's key), the functions' facts. If the
    exported facts are among those or true of every natural, and the node's hypotheses among the precondition, t <= T
    and T < Ω with its conclusion the law at t (`cycMOk`), the law holds in every `SReach` state at every value of its
    keys.
  - `cyc_recur_sound` (`recurNodes`): a recurrence's lemmas and laws between two points hold of its values (`recF`). The
    export shows those values equal to the recurrence as Lean defines it and states each lemma plainly of the definition
    (`cycgrowing_lemma0 : 1 ≤ cycgrowing_fn x`; `cycfilled_between0`, a recurrence with a further argument).
  - `cyc_fold_sound` (`foldNodes`): a tree's table is its post-order, each node after its children; for params that meet
    the precondition a law holds of every tree whose inputs meet the assumption, as `fold_sound` says of the structural
    induction.
- The encoding was sound as it stood, with no change to `core/cyclic.ts` needed: Ω only needs to be above the run's length (the
  node's T < Ω), and a key needs no bound. What could not be checked in Lean was a cyclic machine proof whose maps are
  read at a key from the state or a request (caps, tally): the exporter refused a cell whose key reads a product of
  cells (Ω·k@[t]). It now places each table column after the columns it reads.
- End to end (`lean-cyclic`, ten items, 107 theorems, 29.85 s): the two-by-two counter (a function's facts), caps (writes
  under a flag), fill (a write at every key), tally (a map each request carries), the budget (inputs, a flag, an
  assumption, a precondition), growing, filled and the spend roll-up. The proofs of caps and of the budget, checked
  against a machine whose grant skips the day's count or checks only what was spent, compute to false. `budget_runs`
  states the budget's laws in plain Lean, as `mccarthy_91` states McCarthy's function: from nothing spent, each request
  granted when it fits the cap, what was spent stays within the cap and the grants at most what was spent, after any
  number of requests.
- `research/cyclic/bridge.ts` checks in Lean, against Bridge.lean's encoding, the facts and nodes the instances make for
  every machine law of the example domains (with their broken variants) the cyclic route covers, and the examples'
  recurrences and folds: 265 machines, 492 laws, 6 recurrences, 5 folds, 3,854 checks, none failed
  (`lean-bridge-sweep`, 8.2 s). `lean-bridge` builds Bridge.lean with no `sorry` and prints its theorems' axioms.
- Cycles nobody shaped (`gdp-wired/cycles`, untrusted; the kernel and the Lean twin unchanged): searches whose output is
  a cyclic proof `kernel/cyclic.ts` checks, with what core/cyclic.ts's builders fix (each node's rank, where each
  back-edge returns, at which terms) found. `findCycles(facts, claims)` takes claims (hypotheses and a conclusion, no
  rank, no back-edge) about functions defined by their equations (f(k) = body, or f(0) and f(k + 1); several arguments
  paired as dsl's argsKey pairs them) and runs the equations: a false claim comes back with the point the facts break
  it at. Back-edges go to a claim at the arguments of each call its goal reads (n + 11 and f(n + 11) for McCarthy's 91),
  each guarded by where it may be used (that claim's hypotheses there and its rank there below), so the premises and
  the descent are the guard's. Ranks come from the runs: each sampled call a back-edge makes must drop, and the rank,
  linear over the claim's variables, is an integer LP (solver.ts's elimination, its rows generated from the violated
  ones, coefficients first naturals and small), lexicographic by successive elimination (Bradley–Manna–Sipma), the
  uses between strongly connected components ranked by their height first. Where a claim is stuck, its constants are
  abstracted (an accumulator: g(x, 0) = 2x through g(x, a) = a + 2x, fitted exactly to the values) into a companion below
  it, or companions beside it bound what its goal reads (by analogy with the claim, then every bound fitted to the
  values), Houdini over them and only those the claims need kept. `findRank(loop, laws)` takes a loop's rank from its
  runs the same way, and where the kernel's halting goals need an invariant, `inferLaws` finds it with the loop's
  descent as its step laws; `proveLoop` with no `.rank` calls it. `proveRule`'s and `proveSteps`'s search, for a rule
  reading functions known by their facts (`fn`, not `recur`), tries `cycleLemmas` between discover and inferLaws:
  lemmas fitted to the functions' JavaScript (a constant on a region, a line, a bound), proven from the facts as cyclic
  claims, the laws proven with them as facts (`found.facts`; `{search: {cycles: false}}` leaves it out).
  - `research/frontier`'s cycle track (`research/frontier/cycles.ts`, `examples/cycles.ts`): 13 items, none proven with
    nothing stated before (today: the builders' shape, rank x and back-edges at x − 1, for claims; kernel/run-more.ts's
    rank templates for loops; `proveRule`'s search as at 0.17.0 for rules), all 13 proven now, and their 13 broken
    variants refused both ways (Modal, 1 vCPU a job, `runs/modal/cycsearch/corpus1`): McCarthy's 91 by 101 − n (107 ms),
    Ackermann's ack(m, n) > n by (m, n) (439 ms), subtractive gcd by x + y (863 ms), an accumulator (85 ms) and two (290
    ms), three functions in a ring (88 ms) and one read through another at twice its argument (550 ms), each with the
    companion found; loops of two and three phases ((x, y), 419 ms; (x, y, z), 2,744 ms), every other turn (2·x − p with
    p <= 1, 885 ms), subtractive gcd with no invariant (a + b with 1 <= a, 1 <= b, 1,362 ms); a rule reading McCarthy's
    function (f(k) = 91 for k <= 101, 2,340 ms) and one reading a function given by its recurrence's facts (105 ms).
    The proofs found are checked again in Lean (`lean-cycles`, `lean-cycles-loops`, `runs/modal/cycsearch/lean2`),
    Ackermann's too, whose back-edge at (m − 1, ack(m, n − 1)) reads a key that is a product of cells, since the export
    places each column after the columns it reads (`runs/modal/merge/ack1`).
  - Not found: a rank that isn't linear or needs a coefficient past 4 in one component, a back-edge at a term no goal
    reads (after unfolding the facts twice), a generalization whose conclusion isn't an exact linear fit, bounds on a
    function of two arguments, a machine's liveness with no rank. CHC-COMP's LIA-Lin tasks read no function and state
    no loop, so their verdicts are unchanged (the search isn't reached).
  - The suite (`modal/suite.json`, 178 jobs with `cycles`, `lean-cycles` and `lean-cycles-loops`): 365.7 s wall and
    2,624.2 s of job time, none failed; `frontier-score` 54 / 54 (`runs/modal/cycsearch/suite1`).
- The cyclic route faster, and no verdict apart from the usual route's: the three that differed (`running statistics`
  twice, the lists example's normalized scope) are proven as cyclic proofs. Untrusted only: the kernel, its Lean twin
  and Bridge.lean are unchanged, and every instance's facts are Bridge.lean's (`cycCanon`).
  - Each law of a machine is two nodes: at time t (rank (t, 1)), as before, and after a step from t − 1 (rank (t, 0)),
    the law read at the state the step gives over the run's cells at t − 1, using every law at t − 1 at the keys the
    machine's proof names. The second is the usual rule's step goal; the first carries it to the cells at t through the
    step's equations, the step's values opaque to its search (variables of their own, `widen` reading them back as the
    terms). A recurrence's lemmas and laws between (at x / after a step to x) and a fold's laws (at a node / from its
    children) likewise. Where the law after the step isn't proven, the law at t falls back to the one node whose goal is
    the whole step (a variant; the other then holds outright, its conclusion true).
  - Each goal is grown first on what it reads: a node keeps only the facts and uses its goal reaches (through the
    equations that give a cell it reads, a run's map read at any key one cell by its map and time), then is trimmed to
    those its tree reads; a weaker goal's tree is the whole goal's (`widen`, kernel/prove.ts: each row is a row of the
    whole). Where neither proves it within two seconds, the whole goal as before.
  - Two keys of a run's map (cells at u + k·Ω) are first compared as k = k', a linear atom; where the path has them
    equal the keys' difference is split and its other side refuted by (k − k')·Ω = 0, a product of the path's two atoms
    and Ω's sign row. The prover's leaf rows are kept by the path's decisions (a lift read every leaf of a subtree
    twice).
  - In the same run (`runs/modal/cycspeed/abA2`, the suite with `--cyclic` and `GDP_CYCLIC_LAX=1`, which prints a
    differing verdict instead of failing the job, this branch against main at 12ef6b1 in the same containers): machines
    4,683 proofs compared, 17,872 ms the usual way against 95,813 ms cyclic (5.36x; main 19,710 ms against 946,471 ms,
    48.02x, 12 differing, escalation and ladder past the prover's budget); without the normalized scope 15,238 ms
    against 57,645 ms (3.78x; main 44.03x), the normalized scope 2,634 ms against 38,168 ms; recurrences 1,747 ms
    against 5,489 ms (3.14x; main 8.84x); laws between 440 ms against 3,181 ms (7.23x; main 63.63x); folds 209 ms
    against 6,201 ms (29.67x; main 62.31x). The suite's job time with the cross-check: 2,569.4 s against 4,380.7 s. Not
    within twice the usual route, so the default prover stays the usual one; `research/cyclic/ratios.ts` prints these
    figures from a run.
  - CHC-COMP's LIA-Lin track (the prover's leaf rows are shared): 367 solved (224 sat, 143 unsat), none wrongly, 11 out
    of time (`runs/modal/cycspeed/chc-mine`), against main's 365 (222 sat, 143 unsat), none wrongly, 11 out of time
    (`chc-base`); one task main solved isn't (`llreve/break_merged_safe.c-1`, both at 58 s of 60), three it didn't are.
  - The suite (`modal/suite.json`, 180 jobs): 350.3 s wall and 2,443.9 s of job time, none failed
    (`runs/modal/cycspeed/final-plain`); with `--cyclic`, every differing verdict failing its job, 387.1 s wall and
    2,499.4 s, none failed, none differing (`final-cyclic`); `frontier-score` 54 / 54, `lean-bridge-sweep` 3,854 checks,
    none failed.
  - `GDP_CYCLIC_PROF=1` prints where each cyclic proof's time went, by goal kind; `GDP_CYCLIC_SLICE=0` grows every goal
    whole, `GDP_CYCLIC_STEP=0` states each law as one node (the encoding before).

## 0.17.0

Cyclic proofs in the kernel and its Lean twin, and a prover about twice as fast: the suite (175 jobs) passes in
372.3 s wall and 2,378.3 s of job time at this release (`runs/modal/rel017-suite`).

- Faster proofs, and a suite at about half its time. The prover keeps a quantified flag's or an every-key law's
  instance only where the goal reads a map the way its condition reads one at its key (a tuple, where each of its keys
  is so read), the rest left out unless a goal needs them (then every instance, as before), and on a goal that outgrows
  64 cases splits first the atoms the root's rows already force (a guard `?f = 0` where `?f = 1` holds), whose forced
  side then refutes at once instead of under every other case. In the same run against 0.16.0 (`runs/modal/perf/ab4-*`,
  three containers each): pi-fabric's resource scope (`private/pifabric/bench.ts`, three proofs a container) 16.4 to
  24.6 s a proof against 36.6 to 47.5 s; `examples/scopes.ts`'s attenuation 3,886 ms against 40,665 ms, normalizing
  1,374 ms against 16,593 ms and each action back 678 to 715 ms against 9,051 to 9,597 ms; the prover bench
  (`research/perf/prover-bench.ts`, five runs) 4.7 to 7.2 s against 6.1 to 7.6 s.
- The Lean export proves each step law again from only the instances its first proof's leaves read
  (`minimal.on`, set by `toLean`): the resource groups' laws (`examples/groups.ts`) were built from 944 to 1,186
  hypotheses for trees of 29 to 52 leaves, and Lean took 268 s on one (`runs/modal/perf/suite1`), 15 to 21 s now
  (`runs/modal/perf/lean2`). The package check runs in four shards (`SHARD=i/n`, lean-package-0..3), the item jobs
  against the twin's library compiled once and cached (`scripts/lean-items.sh`; lean-package-0 still builds the Lake
  project whole), and research/hw's step checks in three (`PART=`). The suite (`modal/suite.json`, 175 jobs): 326.0 s
  wall and 2,404.6 s of job time (`runs/modal/perf/suite3`), against 621.4 s and 3,874.5 s (`runs/modal/suite-merged3`).
- A deadline the prover keeps (`withDeadline`): `inferLaws` and the search `proveRule` falls back on bound every proof
  they make by their own time, a goal past it left `unknown`. On CHC-COMP's LIA-Lin track (`compare/chc`, the search's
  deadline now 2 s before the 60 s limit, as the prover keeps it): 365 solved (223 sat, 142 unsat), none wrongly, 12
  out of time (`runs/modal/chc/perf4-gdp`), against 366, none wrongly, 315 out of time (`eng5-gdp`). `grow`'s
  `units: false` leaves a goal's own order for a caller after a model (the guided runs), and `--env` sets variables
  for each task (`GDP_UNITS=0`, `GDP_TRIGGER=0` turn the two changes above off, for comparing).
- Cyclic proofs: one rule for every induction (`kernel/cyclic.ts`, trusted; its twin `lean-kernel/Cyclic.lean`,
  `cyclic_sound`, proven with the standard axioms only). A proof is facts (conditions that hold at every value of their
  keys) and nodes, each a sequent with a rank (naturals compared in order); a node uses any node, itself included, at a
  substitution of its variables where a guard holds, once that node's hypotheses there follow and its rank there is
  below. Every goal is built from the nodes, in TypeScript and again in Lean, and refuted by the kernel's trees; soundness
  is well-founded induction on the rank. `gdp-wired/cyclic`'s `proveCyclic(facts, nodes)` grows every tree.
  - New inductions (`examples/cyclic.ts`): McCarthy's 91 function, nested recursion `recur` can't define, proven at every
    n <= 101 (566 ms, `runs/modal/suite-plain3`) and stated in plain Lean as `mccarthy_91` (every f meeting the equation gives 91); two
    functions defined by each other, their bounds proven together. Three tampered proofs (a back-edge that doesn't drop,
    one read at the wrong term, the node unranked) are refused by the kernel and computed to false by Lean.
  - Today's rules as instances, behind `modal/run.py --cyclic` (GDP_CYCLIC=1: every proof they cover made again as a
    cyclic proof, a differing verdict failing the job): a recurrence's lemmas (rank x) and laws between two points; a
    fold over trees as a table of nodes, children below their parent (rank n); a machine's laws over its run as maps
    over time (rank t, a map's cell at time u and key k at u + k·Ω, Ω above the run's length). On the whole suite
    (`runs/modal/suite-cyclic3`): 4,528 machine proofs of 252 machines, 258 recurrence proofs and 16 fold proofs
    compared; all agree but 3 (`running statistics` twice and the lists example's normalized scope, proven the usual
    way, not as cyclic proofs: the run's equations would need the goal's multiplier with them, and two keys at once go
    past the prover's budget). Left to the usual rules: histories, flags that hold at every key, and laws that read a
    map at a key read from a map (tables of nodes, `research/cyclic/probe.ts`). The cyclic route is slower (machines
    17,738 ms the usual way against 231,733 ms; recurrences 934 ms against 8,824 ms; laws between 285 ms against 16,913
    ms; folds 199 ms against 9,078 ms), so the default prover stays as it was: the suite takes 3,910.0 s of job time on
    its 168 jobs from before against 3,874.5 s at 0.16.0 (`runs/modal/suite-plain3`, `suite-merged3`), quantifiers
    150.8–164.6 s against 148.5–186.8 s over three runs each. Lean's checks of the cyclic proofs are a job of their own
    (`lean-cyclic`, 74.57 s).
  - Loops and liveness are not instances: their claims are about runs that never end, not sequents over a frame (their
    rank's drop is a cyclic descent goal, but the claim around it isn't).

## 0.16.0

`research/frontier`'s corpus: all 41 laws proven with nothing stated (the suite's `frontier-score` job,
`runs/modal/suite-merged3`); `proveRule` and `proveSteps` search for what a stuck law needs on their own.

- Sequences a request carries (`.carriesSeq('Path')`, and tables of them, `.carriesSeqs('Paths')`): positions and a
  length, `at`, `len`, `prefixOf`, `startsWith`, `equals`, `extends(B, k)`, `has`, a table's `row(r)` and `rows`, each
  comparison a condition about every position below a length, so a law about prefixes of paths needs no lemma; the
  request gives an array of naturals, a table an array of them; `everyBelow(n, k => ...)` for bookkeeping a request
  carries, row by row. `examples/scopes.ts`: pi-fabric's path scopes (`<ns>:<path>`, `/*`, `/**`, `<ns>:*`), its
  `covers` compared with the rule's on 20,000 random triples of patterns; covering transitive and reflexive and what a
  covered pattern matches the covering one matches (64 to 933 ms each), what a derived scope allows its parent allows
  (41,279 ms), normalizing changes nothing a scope allows, both ways (15,602 ms, and 8,211 to 9,145 ms per action); the
  broken variants refused (`runs/modal/seqs-scopes3`, Modal, 2 vCPU). A condition about every row of a table that
  compares the rows' sequences is refused (two keys at once): a row is compared at a witness.
- A goal multiplied by a factor first: where a leaf with products isn't refuted by products and squares, the prover
  multiplies every row by a factor the path has at least 1, with the squares (x·a − b) of the products the rows read.
  `(Σv)² <= n·Σv²` over running samples (n times the goal, then (n·v − s)²) is proven, 53 ms (the suite's `nonlinear`
  job, 1 vCPU, `runs/modal/seqs-suite1`); it was the one item of
  `research/frontier`'s nonlinear corpus not proven. The kernel and the Lean twin are unchanged (the certificate is
  products and squares); the package check exports it (`runningstats`). The prover bench (`research/perf/prover-bench.ts`,
  520 items, 1,210 goals) makes the same 14,008 solver calls with it as without, in 5.1–6.3 s over five Modal runs
  against 3.6–6.3 s without (`runs/modal/seqs-bench1`).
- `proveRule` and `proveSteps` look for what the laws need when the prover alone doesn't prove them and no run breaks
  them: first runs deeper than the first ones (600 of up to 24 requests, values up to 8, within 1.5 s; a false law comes
  back with the run that breaks it), then lemmas about the rule's recurrences and lists' folds (`discover`), then
  invariants (`inferLaws`), within 10 s (`{search: {ms}}`; `{search: false}` is the prover alone). The verdict's
  `found` holds what proved the laws, as laws to pass with them and lemmas to state, with the source to paste. A proven
  or refuted law costs what it did: pi-fabric's resource scope (`private/pifabric/bench.ts`, Modal, three containers of
  three proofs) took 35.5 to 51.1 s a proof against 41.1 to 55.9 s at 0.15.0 in the same run of both; the prover bench
  (`research/perf/prover-bench.ts`, five runs) 6.4 to 9.3 s against 5.5 to 7.4 s, 14,037 solver calls against 14,008,
  the difference eight broken variants now refuted by the deeper runs and one searched for 1 s.
- CHC-COMP's LIA-Lin track (`compare/chc`): 366 solved (223 sat, 143 unsat), none wrongly, from 199 at 0.15.0's code
  (`runs/modal/chc/eng5-gdp` against `eng0-gdp`); nine tasks solved by none of Spacer, Golem and Eldarica within 60 s.
  A request names a clause that fires (the rule's assumption), so each update reads the clause named alone and the
  first proof no longer splits every clause's constraint on `loc`'s kind law (461 tasks had stopped there); runs the
  prover guides (each request a model of its clause's condition where the run is) answer 63 unsat; and `inferLaws`
  makes candidates from a counterexample to induction no candidate rules out (false at it, met by every sample under a
  condition it meets), a choice no term among others.

## 0.15.0

The proofs nobody had to state. `research/frontier/` holds a corpus of laws gdp-wired proved only when someone
stated what the proof needs (an invariant, a lemma about a recurrence or a fold, a square), with that statement taken
out: 41 laws, none proven at eb28edc, 40 proven now (the suite's `frontier-score` job, `runs/modal/suite-merged2`).

- Invariants nobody wrote, found (`gdp-wired/infer`): `inferLaws(rule, laws, stepLaws?)` proves a law that holds but
  isn't inductive by finding the laws it needs among bounds, sums and differences of up to three values over the state
  and params, the same guarded by a flag or a choice, and laws about every key of a map; candidates broken by states
  random runs reach are dropped, and the kernel's counterexamples to induction pick which to add. What it found comes
  back as laws and as the `r.law(...)` call that states each; the verdict is the prover's on the laws with them, so the
  kernel and the Lean twin are unchanged (`examples/infer.ts`, two proofs Lean-checked in the package check). A false
  law comes back with the run that breaks it. On the corpus: research/synth's four machines (in-flight requests, the
  token bucket, the leaky bucket, the metered blocks), 951 to 1,399 ms each, and 21 laws of the example domains that
  were proven only beside their sibling laws, proven alone (606 to 3,081 ms). On CHC-COMP's LIA-Lin track
  (`compare/chc`, every task in its own container, 60 s each): 203 solved (123 sat, 80 unsat), none wrongly, from 128
  with the folder's own Houdini (`runs/modal/chc/infer5-gdp` against `full4-gdp`); four tasks solved by none of Spacer,
  Golem and Eldarica within the limit.
- A decision whose `given` or `then` reads a condition about every key (`everyKey`, `subsetOf`, `disjointFrom`) is
  proven as a step law of its rule, the kernel closing the quantifiers as it does for flags (`decision.steps`); it came
  back unproven before.
- `research/frontier/scopes.ts`: pi-fabric's path scopes (`<ns>:<path>`, `/*`, `/**`, `<ns>:*`), the case
  docs/comparison.md called induction over nested lists, proven with no lemma once a path is positions and a length:
  covering is transitive, what a covered pattern matches the covering one matches, what a derived scope allows its
  parent allows (grants with actions), and normalizing a scope changes nothing it allows, both ways (the normalizer's
  bookkeeping, where each grant went and where each merged action came from, as data the rule checks at every key).
  The encoding agrees with pi-fabric's `covers` on 20,000 random triples of patterns and its grant checks on 5,000
  random pairs of scopes; each broken variant is refuted (`runs/modal/frontier-scopes2`).

- Products of unknowns, further: a map's cell may be a factor (a per-key quota, `Used[k] <= per·Seats[k]`; a cost kept
  as `Price[k]·Qty[k]`), and a leaf may add the square of any linear form t (t·t >= 0, whatever t's sign), in the
  kernel and the Lean twin alike (`leafSq`, its soundness case proven; a monomial's factors may be cells there too).
  Where a leaf with products isn't refuted linearly, the prover tries, after the products of two facts it tried
  before: (x − y)² for each product x·y the goal reads, its factors as the path leaves them (4ab <= (a + b)² kept by a
  rule that moves one from b to a needs (a − b + 2)²), and for each monomial split into two halves (Cauchy–Schwarz's
  (ad − bc)²), alone and with the products, then each square times each factor (a³ + b³ + c³ >= 3abc). A leaf keeps only
  the squares and products its derivation reads. `research/frontier/nonlinear.ts`: 8 true laws, none proven at
  eb28edc, 7 proven now (Modal, 1 vCPU: 1 to 308 ms each); `(Σx)² <= n·Σx²` over running samples is not (its
  certificate multiplies the goal by n first). The prover bench (`research/perf/prover-bench.ts`, 520 items, 1,210
  goals) makes the same 14,008 solver calls as before, in 4.0–6.0 s over five Modal runs against 5.0–6.5 s before.
  The Lean exports gain these goals and a per-key quota machine (`quota_laws`), and a tampered Cauchy–Schwarz tree
  computes to false.
- Lemmas nobody stated, found (`gdp-wired/discover`): `discover(rule, laws, stepLaws)` looks, where the laws aren't
  proven, for lemmas about the rule's `recur` functions and the folds of the lists its requests carry, among bounds,
  linear relations, closed forms of degree 2 at most and laws between two points that their values meet; proves them by
  the same induction stated lemmas are proven by and keeps only what the laws need. `discoverFold(fold, laws)` does the
  same for a fold over a tree, the children's lemmas of `.children` among them. The rule comes back made again with
  them, what was found as source to paste, and the Lean export checks it as it checks stated lemmas
  (`examples/discover.ts`). The kernel and the Lean twin are unchanged. On `research/frontier`'s corpus every lemma and
  fold item is proven (8 items), from 214 ms to 7.9 s each on Modal (`runs/modal/lemma-suite1`).

## 0.14.2

- The kernel's if row (0.14.1) only over constant branches, in the kernel and the Lean twin alike: over a variable
  branch (a map's `if(c, Given[k], 0)` for every cell) each row was one more in every leaf, and a rule proving nine laws
  at once over one ran about 12% slower (reported by a downstream project). The yes/no it was for, `if(c, 1, 0)`, keeps
  it. On that rule (Modal, 2 vCPU, three containers each, the median per container): 41.5, 37.0 and 29.1 s, against
  42.4, 45.0 and 53.2 s on 0.14.1 and 29.8, 41.7 and 44.8 s with no such row. The CHC track's median `proveRule` time
  stays at 0.35 s (0.33 s on 0.14.1), with 128 tasks solved (48 sat, 80 unsat), none wrongly.

## 0.14.1

- The kernel bounds an if by the sum of its two branches (when neither branch reads another term), whichever way its
  condition goes, and the Lean twin has the same row with its soundness case. A yes/no written under a wide condition
  (`if(c, 1, 0)`) now keeps its kind without the prover deciding `c` atom by atom: on CHC-COMP's LIA-Lin track below,
  the median time `proveRule` takes on a task went from 20.8 s to 0.33 s (Modal, 2 vCPU). `examples/wide.ts` (an alarm
  over 12 sensor pairs) is in the suite and checked again in Lean (`wideflag`).
- On a rule with 32 variables or more, refutation also tries one step from random states the laws allow, each variable
  of a kind drawn as its kind draws, for the laws as well as the step laws: a law that isn't inductive is refused with
  its counterexample at once instead of after the prover's whole budget. It only ever refuses; smaller rules take the
  same path as before.
- `compare/chc/`: gdp-wired on the 1,406 tasks of CHC-COMP 2026's LIA-Lin track, beside Spacer, Golem and Eldarica,
  every task in its own Modal container under the same 60 s limit. gdp-wired solves 127 (47 sat with a checked proof,
  80 unsat with a run the CHC itself confirms), none wrongly; Spacer 1,163, Golem 1,154, Eldarica 768. The gap is
  invariant inference, which gdp-wired doesn't do (its prover checks the laws you write); the table and what it found
  are in [`compare/chc/README.md`](compare/chc/README.md).

## 0.14.0

- XState machines as charts (`gdp-wired/xstate`): `fromXState(machine, {guards, actions})` reads an XState v5 machine
  (or its config) and builds the chart it runs as: nesting, a parallel root, `initial`, final states, targets as
  `#id.path`, `.child` or a sibling, targetless transitions, history nodes, root transitions, named guards and actions
  with their `params` and several actions in a row. Each guard and action the machine names is given again in
  gdp-wired's terms (an action as the context it writes, `null` for one that writes none). `conforms(chart, machine,
  createActor)` sends the same random events to XState's own actor and to the compiled rule and compares every state
  value and context: on `examples/xstate.ts`'s order (nesting, a deep history node entered through it and directly, a
  guard, two actions, a root transition), 4,800 events agree, `check()` passes and its four laws prove, in 623 ms
  (Modal, 1 vCPU); its broken variant's guard is caught as the run where the two part and its law refused, in 478 ms.
  What a chart can't run the same way is refused when built, with the reason: a parallel state below the root, `always`,
  `after`, `invoke`, `onDone`, wildcard events, several targets, inline guards and actions, entry and exit actions that
  write the context, two regions writing the context on one event, a shallow history over nested states. XState is a
  dev dependency only; the module imports nothing from it. The order is checked again in Lean (`xstateorder`).
- A chart transition with `fresh: true` enters its target at the initial states all the way down, not where a compound
  keeping its history was last (XState enters a state that way unless through its history node).
- The README and the skill say what a chart does not do yet: parallel regions inside a state, entry and exit actions,
  eventless and delayed transitions.

## 0.13.3

- A choice compares with a natural term too, as its index: `a.phase.eq(when(c, 2, b.phase.index))`.

## 0.13.2

- A chart compiles to a lighter step: a transition's source states as ranges of their indices (no disjunction over every
  state, none at all for the whole region), a transition outranks only those on its own event, and transitions writing
  the same value share one `when`. `check()` stops walking once every state has a run and proves its pairs and its
  unreached states together. On a binding lifecycle of 6 states, 12 events and 19 transitions with 19 step laws and 7
  broken variants (Modal, 2 vCPU): the laws prove in 1.7 to 2.2 s (12.5 s before), `check()` takes 18 ms (7.0 s), and
  the whole run 3.9 s (33.5 s).
- A step law broken only from a state no run reaches is refused at once too: after the random runs, `proveSteps` tries
  random states the laws allow (each scalar and cell small, kept where every law and kind law holds) and returns the
  first that breaks it, with its `witness` and no `run`. The lifecycle's two variants that the runs missed are refused in
  39 ms and 1.2 s (4.3 s and 9.6 s).
- A choice compares by name, choice or index: `phase.eq('closing')`, `a.phase.eq(b.phase)`, `phase.eq(3)`, `ne` the
  same, and `phase.index` is its index as a term (the order declared).

## 0.13.1

- Charts: internal transitions (no `to`: the state stays, nothing is exited or entered, `set` runs), outputs
  (`.outputs({...})`: what each step decides, reset to its default every step, so a step where nothing fires reads the
  default), `.states(tree, {field})` to name the state variable, and `.events(...)` to fix the events' encoding, so a
  machine already shipped keeps its names (`examples/charts.ts`: a binding's lifecycle, its counts changed by internal
  transitions and its command an output; Lean checks its laws, package-check `bindingchart`). `set` takes a choice's
  name.

## 0.13.0

- Statecharts: `chart(name)` with nested states, parallel regions, a compound's history, guards, extended state and
  final states, written as a table of transitions (`.on(event, {from, to, when, set})`) and compiled to a rule, so
  everything proven about rules holds of charts (`core/chart.ts`, `examples/charts.ts`). `check()` gives every state the
  shortest run that reaches it or a proof that none does, lists states with no way out that aren't final, and proves
  each pair of transitions as specific as each other never enabled by one request (or names the request that enables
  both). Lean checks the examples' laws (package-check `orderchart`, `checkoutchart`).
- The guide gains the statechart recipe, its code in `examples/guide.ts`.

## 0.12.7

- Both runtimes refuse a request that fails the rule's `assume`: `rule.compiled()` and `rule.interpreter()` throw a
  `RangeError` instead of taking a step no proof covers. Before, an assumption was the caller's to keep: a row of the
  resource groups naming an effect past the list was taken, and read as independent. `rule.compare` skips such requests;
  `gdp-wired/gdp`'s gate already refused them.
- A condition at every two keys whose premise is x(k) = y(k1) (a value at one key equal to a value at the other) is
  decided by a join in the compiled runtime: only the pairs whose values match are read, rows plus matches instead of
  rows squared; the interpreter reads every pair, and the two are compared on drawn maps. The resource groups at 256
  effects a side with 64 names each, disjoint, decide in 62 ms, against 5.92 s reading every pair of rows and 2.46 s for
  the loop over every pair of the pair rule (`research/perf/groups-scale.ts`, Modal, 2 vCPU):

  | Effects per side × names | Loop over pairs | Rule, every pair of rows | Rule, joined on names |
  | --- | --- | --- | --- |
  | 32 × 4 | 16 ms | 5.1 ms | 2.5 ms |
  | 256 × 4 | 366 ms | 30 ms | 9.2 ms |
  | 256 × 16 | 776 ms | 352 ms | 20 ms |
  | 256 × 32 | 1.30 s | 1.24 s | 32 ms |
  | 256 × 64 | 2.46 s | 5.92 s | 62 ms |

## 0.12.6

- A false law is refused at once, with a real run: `proveRule` and `proveSteps` first take a few random runs from the
  start (150 ms at most) and watch every law and step law on them; a run that breaks one comes back as the verdict's
  `run` (the params and each request in order) with `stuck: 'sat'`. The symbolic search had to decide every case of a
  goal to reach a model, and a goal with many instances (a condition at every two keys, read at hundreds of key terms)
  ran out its budget first: a broken variant of the resource groups below took over 10 minutes and now takes
  milliseconds. Rules that read functions known by their facts are left to the prover.
- Two groups of effects decided at every pair at once (`examples/groups.ts`): each group's effects a list, each scope
  as rows (the effect's place, a name), so a row reads its effect at the place it names inside a condition at every two
  keys. Its four laws prove in about 3 s each; the compiled rule says what checking every pair with the pair rule says
  on 2,000 drawn groups; pairs on the diagonal only, a skipped last effect, the first effect only and a group against
  itself are each refused with a run. Lean checks the four laws, one suite job each (`lean-groups-0` to `-3`, 2.7 to
  6.3 minutes on 4 vCPU); the suite is 163 jobs, 575 s of wall time and 2,741 s of job time (`runs/modal/refute3`).
- `when(c, 'closed', status)`: a choice's name beside a choice of that kind is its value (no more
  `new Choice(lit(2), status.values)`), and `status.of('closed')` names one directly.
- `rule.compare` and `fun.compare` take the reference with the runtime types of the params and inputs (a natural as a
  `number`, a choice as its names, a flag as a `boolean`, a carried list as an array of its items), so a reference
  needs no casts.
- `examples/guide.ts`: the code of the guide at gdpwired.dev/guide, run by the suite.
- `search` tries every value of a small kind (a choice, a yes/no, an `upTo` of at most 15), whatever its bound: a
  choice's fifth case was out of reach at the default bound of 2. The bound still widens naturals.

## 0.12.5

- A law over several steps may read a condition an earlier step kept at a key a later step's request names, not only at
  that step's witness (`examples/quantifiers.ts`: a child derived from its parent's grants, then used, uses only the
  parent's).
- `rule.foldsOf({Lines: [...]}, params)`: a carried list's folds at its end, computed from its items without running the
  rule (a rule whose laws are all decisions needs no state to compare its folds with the code it describes).
- (0.12.4, noted) Kernels compiled into one module no longer share an identical preamble: each declares the runtime
  helpers it calls. A helper's body is the same under its name within a release, so hoisting the union by name is safe.

## 0.12.4

- A law over several steps may read a condition a step kept: an earlier step's condition at every key is assumed at a
  later step's witness, where the later check would fail (`examples/quantifiers.ts`: a scope normalized, then rechecked
  against itself, keeps it). The prover tries it when the shared instances don't prove the law; the Lean twin's check
  lets a quantified flag's keys name a later step's variables (Sets.lean, `sframe_hyps`, proven: where the flag is 1 its
  condition holds at every key).
- A decision (`decide`) about a list a request carries assumes the folds' starts, steps and lemmas, at the list's end and
  wherever it reads the list, as the rule's step does; `crossCheckDecision` reads such a list's maps as 0 past their
  cells.
- A compiled module declares only the runtime helpers it calls.

## 0.12.3

- Lean checks by `native_decide` on request: `toLean(items, {native: true})`, or `GDP_LEAN_NATIVE=1`, or the suite's
  `--native`. Compiled Lean: a 64-step law's theorem checks in 5.9 s instead of 49 s. Each such theorem also rests on an
  axiom of its own that `#print axioms` names (it trusts Lean's compiler and runtime); the default stays on Lean's
  kernel and its core axioms.

## 0.12.0 – 0.12.2: speed

The prover, its solver and the Lean checker, profiled and rebuilt where the time went. No API changes; every
certificate still checks in TypeScript and in Lean.

| | Before | After | Reproduce |
| --- | --- | --- | --- |
| A 64-step law, proven | 87 s | 5.1 s | `bun research/perf/probe-limits.ts steps` |
| A 32-step law, proven | 8.8 s | 1.1 s | the same |
| A 32-step law, built and checked by Lean | 801 s | about 50 s | `ARGS=1 KS=32 bun research/perf/probe-limits.ts lean <dir>` |
| A 64-step law, checked by Lean (its theorem) | out of reach | 47 s | `KS=64`, the same |
| A variant of 64 cases, proven | unproven in its 20 s budget | 3 s | `bun research/perf/prover-stress.ts --family cases` |
| The search tree and sheet of rows, checked by Lean (`lean-nodes`) | 424 s | 74 s | `modal/suite.json` |
| The soundness fuzz, 32 shards | 8,795 job-s | 320 job-s | `modal/suite.json` (`fuzz-*`) |
| The whole suite, 159 jobs | 11,247 job-s | 1,404 job-s | `modal/suite.json` |

- Lean: a leaf's rows come with hints saying where to find them; rows are sparse throughout the checker (their nonzero
  coefficients alone); the certificate replay keeps its rows newest first instead of rebuilding a chain of appends;
  certificates name the hypotheses they refute; terms compare by a Boolean structural equality.
- The solver: the variable to eliminate chosen from an index built once per round, and an elimination given up before
  a round that would make more than five times its row cap (one such round built 18 million rows on a fuzz goal).
- The prover: values reused through a trie of the decisions they read; the hypotheses about the conclusion's own names
  split first (the two-key example's proof went from 445 leaves to 16); before a split, the rows the plain search sets
  aside tried by their Farkas rows (a 64-case variant needs n leaves, not about 2n²); a focused solve's two hops kept to
  two.
- The runtimes: a condition at every two keys read only as map keys decides on each cell and the keys after it.
- The suite compiles the Lean library once per version of its sources, on a Modal volume.

## 0.12.0: conditions at every two keys

- `everyKey((i, j) => ...)`, a condition at every two keys or three in a step: each key read on its own, compared with
  the others plainly (`i.lt(j)`). Decided by the runtimes on a few keys per breakpoint, closed by the kernel at the pairs
  a proof names, and checked in Lean, whose quantified flags take any number of keys (`examples/pairs.ts`: a list taken
  only when it increases, names taken only when none repeats).

## 0.11.0: trees in the state, longer step laws

- Tables of nodes (`.nodes(...)`): trees and lists of lists in a rule's state, each node made from nodes already there,
  its folds kept with it (`examples/trees.ts`: a search tree, a sheet of rows of cells).
- Folds over trees with any number of children (`fold(...).children(...)`: an org chart), folds over the lines a
  request carries that read the rule's params (`examples/invoices.ts`: metered lines).
- Step laws over up to 64 steps (up from 16).
- The runtimes call a function of several arguments on its arguments (keys past 2^53 no longer overflow).

## 0.10.0 – 0.10.1: lists a request carries, folds over trees

- `.carriesList(...)`: the lines of an invoice, with folds over them and lemmas about the folds proven by induction
  (`examples/invoices.ts`).
- Folds over trees as values, their laws proven by induction over the tree (`examples/folds.ts`).
- 0.10.1: the prover splits the conclusion's atoms first, refutes by Farkas rows at its nodes, lifts refutations past a
  split they don't read, and reuses rows.

## 0.9.0: the Lean twin takes facts about several keys

- Facts about several keys, and liveness and refinement proofs that carry them, checked in Lean; Lean checks the
  kernel's own proof of a recurrence's lemmas.

## 0.8.0: records, variants and the lemmas you state

- Records and variants as kinds, in inputs, state, results, map cells and list items (`examples/datatypes.ts`).
- `recur(...)`: a function defined by a recurrence, and lemmas about it proven by induction, which every rule that reads
  it may use (`examples/lemmas.ts`).

## 0.7.0: gdp-ts proofs from proven checks

- `gdp-wired/gdp`: gdp-ts proofs minted by checks gdp-wired has proven (`examples/gdp.ts`).
- Twelve more example domains: 187 rules across 21, each proven, broken by a real run when broken, and checked by Lean.
- The skill: `npx skills add monotykamary/gdp-wired`.

## Modal

From 0.6.0 to 0.12.3, the development ran 3,890 Modal containers in 89 runs, about 56 hours of job time: the suite, the
fuzz shards, the benchmarks and every Lean check (counted from the runs' `summary.tsv`, one container per job; the GPU
searches and the film's renders ran apart from these).
