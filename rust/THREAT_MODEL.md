# `gdp-wired` Rust Workspace Claim & Threat Model

This document states the exact verification **CLAIM**, per-crate **Trusted Computing Base (TCB)**
status, **statement-faithfulness boundaries**, **stated assumptions**, and **explicit non-goals**
across every crate in [`rust/crates/`](crates/).

The architecture follows a strict **zero-solver-trust** design: untrusted solvers, discoverers,
synthesizers, and FFI transports may produce arbitrary candidate proofs or counterexamples, but
**no proof claim is accepted** unless it is independently verified by `gdp-wired-kernel`
(or cross-checked by the standalone `gdp-wired-check` binary / TypeScript `kernel/kernel.ts` /
Lean 4 replay).

---

## Top-Level Claim

> **CLAIM:** When a `gdp-wired` verification run produces a clean [`TrustReport`]
> (`report.is_clean() == true` and zero entries in `unproved`), every entry listed under `proved`
> has an explicit proof artifact accepted by `gdp-wired-kernel` (`check`, `check_laws`,
> `check_step_laws`, `check_k_induction`, `check_big`, `check_q_tree`, `check_cyclic`, or
> `check_rup`) under the exact assumptions recorded in `trusted` and the per-layer boundaries
> enumerated below.

Machine-readable equivalents of this table are exported by
`TrustReport::default_claim_boundaries()` and `TrustReport::default_threat_summary()`.

---

## Per-Crate Trust & Claim Boundary Matrix

| Crate / Layer | Trust Role | Soundness Impact if Buggy | Exact Verified Claim | Key Assumptions & Verification Guards |
| :--- | :--- | :--- | :--- | :--- |
| **`gdp-wired-ir`** | **TCB** (Core IR & Arithmetic) | **High** (in TCB) | Exact arbitrary-precision `BigInt`/`BigRat`, canonical `Lin`/`BigLin`, AST (`E`, `C`, `QE`, `QC`, `Machine`, `Law`, `StepLaw`, `Goal`, `Tree`, `BigTree`), and deterministic reference evaluator (`eval_e`, `eval_c`, `step_state`, `eval_law`). | `rustc` codegen & target ABI; overflow-checked safe-integer arithmetic (`<= 2^53 - 1`) in fast paths and exact `BigInt` in arbitrary-precision paths. |
| **`gdp-wired-kernel`** | **TCB** (Proof Checker) | **High** (in TCB) | Independently validates linear/integer/rational refutations (`check`, `kernel`, `obligations`, `big_kernel`, `qkernel`), cyclic induction (`cyclic`), counted/ghosted maps (`counts_ghost`), 64-bit word division (`word_division`), and bit-vector RUP/DRAT/SAT certificates (`rup`). | Correctness of `gdp-wired-ir` and `rustc`/target ABI. Zero solver/search dependencies; cross-tested 1:1 against TypeScript `kernel/kernel.ts` and Lean 4 replay. |
| **`gdp-wired-interchange`** | **Frontend / Codec Boundary** | **Medium** (statement faithfulness) | Decodes/encodes v1.0/v1.1 JSON certificates (`from_interchange`, `to_interchange`, `check_document`, `goals_of`, standalone `gdp-wired-check` CLI). | Enforces canonical `same_json` round-trip guard; rejects unknown fields, non-canonical encodings, and tampered proof leaves; delegates all proof checking to `gdp-wired-kernel`. |
| **`gdp-wired-gdp`** | **Runtime / Type Boundary** | **Medium** (enforcement bridge) | Zero-cost lifetime-branded `Named<'id, T>` / `Brand<'id>`, sealed zero-sized `Proof<Tag, Names>`, and fail-closed `Guard<Tag>` / `Gate<Tag>` constructors. | Relies on `rustc` invariant lifetime branding & module privacy; refuses empty laws, missing flags, failed `pre`/`assume`, unchecked verdicts (`checked == false`), or non-empty `verdict.assumes`. |
| **`gdp-wired-macros`** | **Frontend / Statement-Faithfulness Boundary** | **Medium** (compiled Rust vs IR fidelity) | Expands `gdp_rule!`, `gdp_fun!`, `gdp_chart!`, and `#[derive(GdpChoice)]` into both compiled native Rust code and symbolic `gdp-wired-ir` (`Machine`, `Law`, `StepLaw`). | Soundness of proofs *about the compiled Rust code* depends on semantic equivalence between generated Rust execution and generated IR — held to differential tests comparing compiled steps against `gdp_wired_ir::step_state`. |
| **`gdp-wired-workflows::unsafe_safety`** | **Frontend / Statement-Faithfulness Boundary** | **Medium** (AST extraction & Tier-1 `unsafe`) | Stage-1 `syn 2` Rust bounds/overflow/div-zero extractor (`check_rust_safety`) + Tier-1 proof-carrying `unsafe` primitives (`RingBuffer`, `CheckedSlice`, `InitSlot`). | Closed-world Stage-1 AST scope with fail-closed refusals; relies on `rustc` borrow checker for safe slice/array validity & non-aliasing, plus Miri dynamic UB checks on Tier-1 primitives and counterexample replays. |
| **`gdp-wired-workflows::prophecy`** | **Frontend / Statement-Faithfulness Boundary** | **Medium** (RustHornBelt `&mut` encoding) | RustHornBelt `(now, fin)` prophecy-variable `&mut` borrow verifier (`verify_prophecy_rust`, `verify_prophecy_module`) handling reborrows, modular callee contracts, struct `&mut` fields, and `&mut`-returning functions (`pick_max`). | **Relies on `rustc`'s borrow checker** for `&mut` uniqueness (exclusivity) and lifetime validity; models unsigned arithmetic in mathematical naturals `N` with explicit `-`/`-=` underflow checks; every `Goal` is strictly checked by `gdp-wired-kernel::check`; fail-closed refusals on raw pointers, interior mutability, `unsafe`, floats, signed ints, recursion, and loops without invariants. |
| **`gdp-wired-workflows` (other modules)** | **Untrusted Search / Runtime Audit** | **None** for proofs; **Medium** for `PolicyShield`/`emit_rs` runtime code | Guard synthesis (`synth`), rule evolution/migration (`evolve`), conflict analysis (`conflicts`), hygiene audit (`inspect`), contracts (`contracts`), keyed liveness (`keyed_live`), quorum (`quorum`), relational tables (`tables`), charts (`chart`), authz (`authz`), trace replay (`trace`), runtime `PolicyShield` (`shield`), Rust codegen (`emit_rs`), and `TrustReport` (`trust_report`). | All proof claims checked by `gdp-wired-kernel`; `TrustReport` refuses any `checked == false` verdict into `unproved`; `emit_rs` held to differential testing + `sha256` provenance digest. |
| **`gdp-wired-solver`** | **Untrusted** | **Zero** | Simplex (`Simplex`, `ExactSimplex`), Fourier-Motzkin projection, CDCL(T) (`grow_cdcl`), EPR (`decide_epr`), split-tree prover (`grow`, `grow_big`, `grow_q`), and bit-vector Tseitin bit-blaster + RUP CDCL SAT (`bv`). | Not trusted. A bug can only cause `Unknown`, a counterexample, or a proof rejected by `gdp-wired-kernel`. |
| **`gdp-wired-discover`** | **Untrusted** | **Zero** | Houdini invariant inference, k-induction, BMC, Craig interpolation, cyclic proof search, rank synthesis, liveness/nontermination search, segment acceleration, and counterexample minimization. | Not trusted. Every proof is checked by `gdp-wired-kernel`; every counterexample is replayed by `gdp-wired-ir::eval`. |
| **`gdp-wired`** | **Facade / Re-Export Layer** | **None** (thin wiring) | Ergonomic top-level API & `prelude` wiring `gdp-wired-solver` and `gdp-wired-discover` into `gdp-wired-kernel`, `gdp-wired-gdp`, and `gdp-wired-workflows`. | Adds zero new trusted checking logic. |
| **`gdp-wired-ffi`** | **Untrusted Transport** | **Zero** | C-ABI (`bun:ffi`) / standard `wasm32` JSON RPC bridge (`gdp_wired_alloc`, `gdp_wired_free`, `gdp_wired_call`) with `catch_unwind` panic barrier. | Not trusted for proof validity: interchange certificates returned over FFI/WASM can be re-verified independently by `gdp-wired-check` or TypeScript `kernel/kernel.ts`. |

---

## Detailed Trust Boundaries

### 1. Trusted Computing Base (TCB)
A soundness bug in any of the following can cause an invalid proof to be accepted:
1. **`gdp-wired-ir`**: Exact integer/rational arithmetic (`BigInt`, `BigRat`, `Lin`, `BigLin`) and AST semantics.
2. **`gdp-wired-kernel`**:
   - `check`: linear & cutting-plane refutation replay (`check_refutation`, `check_refutation_big`).
   - `kernel` & `big_kernel`: split-tree traversal, leaf constraint assembly, monomial/product/square lemmas, and naturality.
   - `obligations`: translation of `Machine`/`Law`/`StepLaw`/`KInduction`/`Loop`/`Fold` into kernel `Goal`s.
   - `qkernel`: exact rational split-tree checker (`BigRat`, zero integer cuts).
   - `cyclic`: cyclic induction global trace descent checker (`check_cyclic`, `refuse_cyclic`).
   - `counts_ghost` & `word_division`: counted-map and 64-bit word-division obligation checkers.
   - `rup`: propositional RUP/DRAT refutation and SAT witness verifier for fixed-width bit-vectors.
3. **Host toolchain & platform**: `rustc`, LLVM/Cranelift codegen, standard library, and target ABI.

### 2. Untrusted Search & Transport Layers (Zero Soundness Impact)
`gdp-wired-solver`, `gdp-wired-discover`, `gdp-wired-ffi` RPC, and search/synthesis modules in
`gdp-wired-workflows` are **outside the TCB**. Every claim they emit must pass through
`gdp-wired-kernel` before `checked == true` or `kernel_checked == true` is ever set. Any tampered or
unchecked verdict is explicitly rejected by `TrustReport` (`record_verdict`, `record_bv_verdict`,
`record_safety`, `record_prophecy`) and `Guard`/`Gate`/`PolicyShield` constructors.

### 3. Frontend & Statement-Faithfulness Boundaries
Even with a bug-free kernel, a proof only means what the frontend encoded into `gdp-wired-ir`:
- **`gdp-wired-macros` & `emit_rs`**: Fidelity between generated native Rust code and the verified
  `Machine` IR. Mitigated by deterministic codegen, `sha256` machine digests, and differential tests
  against `gdp_wired_ir::step_state`.
- **`gdp-wired-interchange`**: Fidelity between external JSON certificates and internal `Certificate`
  ASTs. Mitigated by strict schema validation and the `same_json` canonical round-trip guard.
- **`gdp-wired-workflows::unsafe_safety`**: Closed-world Stage-1 `syn 2` extraction of bounds,
  overflow, and division-by-zero obligations. Mitigated by fail-closed refusals on raw pointers,
  `transmute`, inline `asm!`, FFI, unions, mutable statics, and unbounded `unsafe` loops, plus Miri
  replay harnesses for broken sites and Tier-1 primitives.
- **`gdp-wired-workflows::prophecy`**: RustHornBelt `(now, fin)` encoding of `&mut` borrows.
  Relies directly on **`rustc`'s borrow checker** to enforce `&mut` exclusivity (no aliasing) and
  lifetime validity — verified source files MUST compile under safe Rust. Unsigned integers are
  modeled in mathematical $\mathbb{N}$ with explicit `-`/`-=` underflow proof obligations; upper-bound
  word overflow is intentionally out of scope for linear prophecy verification (combine with
  `prove_bv` or `check_rust_safety`). Unsupported constructs (raw pointers, interior mutability
  `Cell`/`RefCell`/`UnsafeCell`/`Mutex`/`RwLock`/`OnceCell`/`OnceLock`/`Atomic*`, `unsafe`
  blocks/fns, floats, signed integers, recursion, closures, unknown calls, and loops without
  invariants) are refused fail-closed.

---

## Explicit Non-Goals

`gdp-wired` does **not** protect against or claim verification of:
1. **Hostile build environments**: malicious `build.rs` scripts, compromised `Cargo.toml` / cargo
   caches, trojanized `rustc` binaries, or tampered proc-macro dependencies.
2. **Hardware, CPU, or OS faults**: cosmic-ray bit flips, speculative execution / microarchitectural
   side channels, DMA corruption, or hostile OS kernels.
3. **Raw-pointer aliasing & arbitrary `unsafe` outside Stage-1 refusals**: pointer provenance,
   concurrent data races, inline assembly, FFI callee behavior, or `transmute` invariants (refused
   fail-closed rather than silently assumed).
4. **Unverified builds or bypassed gates**: deploying code when verification was skipped, when
   `TrustReport::is_clean()` is `false`, when `ProphecyReport::all_proven` is `false`, or when
   external `unsafe` code forges/transmutes private `gdp-wired-gdp` proof tokens.
5. **Runtime machine-word overflow in unbounded-$\mathbb{N}$ models**: linear `Nat` machines and
   prophecy contracts prove mathematical natural arithmetic (runtime `PolicyShield`/`Gate` enforce
   `SAFE_MAX = 2^53 - 1` fail-closed; fixed-width wrapping/overflow requires `prove_bv` or
   `check_rust_safety`).
