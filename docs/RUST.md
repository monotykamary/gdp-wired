# Rust Core, Native Rust SDK & Frontier Verification (`rust/`)

`gdp-wired` ships a full 10-crate Rust workspace ([`rust/Cargo.toml`](../rust/Cargo.toml)) that mirrors the TypeScript
kernel 1:1 (including the v1.0/v1.1 JSON interchange format), provides first-class native Rust proc-macro DSLs and
zero-cost Ghosts of Departed Proofs (`gdp-wired-gdp`), adds frontier verification capabilities (Beyond-Cedar
hierarchies, proof-carrying `unsafe` / Stage-1 safety, fixed-width BV SAT + RUP/DRAT, RustHornBelt `(now, fin)`
prophecy `&mut` borrow verification, and unified `TrustReport`s), and exposes a zero-dependency native FFI / standard
WebAssembly bridge for TypeScript ([`core/rust-bridge.ts`](../core/rust-bridge.ts)).

Every proof claim obeys **zero solver trust**: untrusted solvers, discoverers, synthesizers, and FFI transports can
never make `gdp-wired` accept a proof unless `gdp-wired-kernel` independently verifies it. See
[`rust/THREAT_MODEL.md`](../rust/THREAT_MODEL.md) for the exact per-crate TCB matrix, statement-faithfulness
boundaries, and explicit non-goals.

---

## Workspace layout

| Crate | Purpose | Trust role |
| --- | --- | --- |
| [`gdp-wired-ir`](../rust/crates/gdp-wired-ir/) | Exact `BigInt`/`BigRat`, `Lin`/`BigLin`, AST (`Machine`, `Law`, `StepLaw`, `Goal`, `Tree`), `RuleBuilder`, reference evaluator (`eval_e`, `eval_c`, `step_state`, `eval_law`), `search` | **TCB** |
| [`gdp-wired-kernel`](../rust/crates/gdp-wired-kernel/) | Zero-solver-trust proof checkers (`check`, `check_laws`, `check_step_laws`, `check_k_induction`, `check_big`, `check_q_tree`, `check_cyclic`/`refuse_cyclic`, `counts_ghost`, `word_division`, `rup::check_rup`) | **TCB** |
| [`gdp-wired-interchange`](../rust/crates/gdp-wired-interchange/) | v1.0/v1.1 JSON certificate codec (`to_interchange`, `from_interchange`, `check_document`, `goals_of`) + standalone `gdp-wired-check` CLI binary | Codec boundary |
| [`gdp-wired-gdp`](../rust/crates/gdp-wired-gdp/) | Zero-cost invariant-lifetime `Named<'id, T>`, `Brand<'id>`, 0-byte `Proof<Tag, Names>`, `define_proof!`, fail-closed `Guard<Tag>` / `Gate<Tag>` | Runtime / type boundary |
| [`gdp-wired-macros`](../rust/crates/gdp-wired-macros/) | Native proc-macro DSLs: `gdp_rule!`, `gdp_fun!`, `gdp_chart!`, `#[derive(GdpChoice)]` | Frontend boundary |
| [`gdp-wired-solver`](../rust/crates/gdp-wired-solver/) | Untrusted Simplex, Fourier–Motzkin, CDCL(T), EPR, split-tree prover, and Tseitin BV bit-blaster + RUP CDCL SAT (`bv`) | Untrusted |
| [`gdp-wired-discover`](../rust/crates/gdp-wired-discover/) | Untrusted Houdini `infer_laws`, `prove_k_induction`, BMC (`find_bounded_run`), cyclic proofs (`machine_to_cyclic`), `find_rank`, `find_never_ends`, `minimize_run` | Untrusted |
| [`gdp-wired-workflows`](../rust/crates/gdp-wired-workflows/) | `synthesize_guard`, `repair_rule`, `audit_rule`, `bounds_of`, `diff_rules`, `prove_migration`, `contracts`, `check_conflicts`, `keyed_live`, `quorum`, `tables`, `PolicyShield`, `conform_trace`, `emit_rust`, `authz`, `unsafe_safety`, `prophecy`, `TrustReport` | Untrusted search / runtime audit |
| [`gdp-wired`](../rust/crates/gdp-wired/) | Top-level facade (`use gdp_wired::prelude::*;`) wiring default solver+kernel helpers (`prove_rule`, `prove_steps`, `prove_bv`, `guard`, `gate`, `shield`) | Thin facade |
| [`gdp-wired-ffi`](../rust/crates/gdp-wired-ffi/) | C-ABI (`cdylib`) / standard `wasm32` 3-symbol JSON RPC bridge (`gdp_wired_alloc`, `gdp_wired_free`, `gdp_wired_call`) with `catch_unwind` | Untrusted transport |

Run the workspace tests locally or via `supercomputer`:

```sh
cargo test --manifest-path rust/Cargo.toml
```

Build the release FFI shared library and standalone `gdp-wired-check` binary:

```sh
bun scripts/build-rust-core.ts
```

On Linux x86-64 outside CI, this script prefers [Forge v0.2.3](https://github.com/0xtlt/forge/releases/tag/v0.2.3)
when its installer alias `$FORGE_HOME/bin/rforge` exists and reports that version. The default home is
`~/.forge`. Other versions, platforms and CI use Cargo. The script never installs a compiler.
Set `GDP_RUST_BUILDER=cargo` to force Cargo or `GDP_RUST_BUILDER=forge` to require the tested Forge version.
Forge runs with LLVM fallback disabled. A failed build stays visible. Direct Cargo commands are unchanged.

**Production vs. dev split:** keep `gdp-wired` in `[dev-dependencies]` when you emit zero-dependency standalone Rust
with `emit_rust` (including `#![no_std]` targets), or depend on the lightweight runtime crates (`gdp-wired-ir`,
`gdp-wired-macros`, `gdp-wired-gdp`) in `[dependencies]` and run full proof suites in tests/CI.

---

## Native Rust DSLs: `gdp_rule!`, `gdp_fun!`, `gdp_chart!`, `#[derive(GdpChoice)]`

`gdp_rule!` expands into **both** zero-overhead compiled native Rust (`Budget::new`, `.flags(&inp)`, `.step(inp)`,
`.state()`, `.params()`) **and** symbolic IR (`Budget::machine()`, `Budget::laws()`, `Budget::step_laws()`), checking
law/flag/input scoping at compile time:

```rust
use gdp_wired::prelude::*;

gdp_rule! {
    crate = ::gdp_wired::ir; // omit if `gdp-wired-ir` is a direct Cargo dependency
    pub rule Budget {
        params { b: Nat, m: Nat }
        inputs { c: Nat }
        state  { s: Nat = 0 }
        pre    { b <= 1000 }
        assume { c <= 500 }
        flags  { admit = s < b; }
        step   { s = if flag::admit { s + min(c, m) } else { s }; }
        law bounded("spend stays within b + m") { s <= b + m }
        step_law bounded_inc("each step increases s by at most m") {
            then { s_next <= s + m }
        }
    }
}

let v = prove_rule(&Budget::machine(), &Budget::laws());
assert!(v.proven && v.checked);
let vs = prove_steps(&Budget::machine(), &Budget::laws(), &Budget::step_laws());
assert!(vs.proven && vs.checked);
```

- **Maps, finite choices & quantifiers:** derive `#[derive(GdpChoice)]` on C-like unit enums with contiguous 0-based
  discriminants (`COUNT`, `NAMES`, `as_u64`, `try_from_u64`), declare `maps { status: Map<Nat, Nat> = 0 }`, and write
  quantified laws (`law single_use("...") forall t { uses[t] <= 1 }`).
- **Stateless decisions (`gdp_fun!`):** compiles `<Name>::run(&inp)` plus `<Name>::machine()` / `<Name>::laws()`
  referencing `out.<field>`, proved with `prove_decision`.
- **Statecharts (`gdp_chart!`):** compiles `<Name>Phase`, `.phase()`, `.step(inp)`, and symbolic `Machine`/`Law`s.
- **No-macro dynamic builder (`RuleBuilder`):** construct any rule programmatically (`RuleBuilder::new`, `.param`,
  `.input`, `.state`, `.map`, `.pre`, `.assume`, `.flag`, `.set_state`, `.set_map`, `.law`, `.forall_law`,
  `.step_law`, `.build()`).
- **Refutation & discovery:** `search` + `minimize_run`, `find_bounded_run` (BMC), `infer_laws` / `prove_rule_auto`
  (Houdini), `prove_k_induction`, `prove_liveness`, `prove_leads_to_for_all`, `machine_to_cyclic` + `refuse_cyclic`,
  `find_rank`, `find_never_ends`.
- **Workflows & shipping:** `synthesize_guard` / `repair_rule`, `audit_rule`, `bounds_of`, `diff_rules`,
  `prove_migration`, `prove_contract` / `prove_with_contracts`, `check_conflicts` (Owicki–Gries interference),
  runtime `PolicyShield` (`shield(...)`, `.enforce(...)`, `.snapshot()` / `.restore()`, `.to_trace_jsonl()` +
  `conform_trace`, `red_team`), zero-dep `emit_rust` (with `sha256:` canonical digest and optional `no_std`), and
  standalone `gdp-wired-check [--json] [--goals <out.json>] <cert.json>`.

---

## Zero-cost Ghosts of Departed Proofs (`gdp-wired-gdp`)

`gdp-wired-gdp` enforces proven checks at compile time using invariant lifetime branding (`Named<'id, T>`,
`Brand<'id>`, `name` / `name2` / `name3`) and **0-byte** (`size_of == 0`, `align_of == 1`, `Send + Sync`) sealed
`Proof<Tag, Names>` tokens:

```rust
mod doc_authority {
    use gdp_wired::prelude::*;

    define_proof!(
        /// Private `CanRead::prover()` cannot be forged outside `doc_authority`.
        pub struct CanRead;
    );

    pub fn build_guard(m: Machine, laws: Vec<Law>) -> Result<Guard<CanRead>, Unproven> {
        guard(CanRead::prover(), m, "permit", Env::new(), laws)
    }
}

fn read_secret<'a, 'b, 'u, 'd>(
    user: &'a Named<'u, String>,
    doc: &'b Named<'d, u64>,
    _proof: Proof<doc_authority::CanRead, (&'a Named<'u, String>, &'b Named<'d, u64>)>,
) -> String {
    format!("{}:doc#{}", user.value(), doc.value())
}
```

- Calling `name2(user, doc, |u, d| ...)` gives `u` and `d` distinct invariant lifetimes so proofs can never be swapped
  between values or across calls.
- `Guard<Tag>` covers stateless proven policies (`.mint(&req, (&u, &d))` or `(u.brand(), d.brand())`).
- `Gate<Tag>` covers stateful proven machines (`gate(...)`, `.request(&req, &tok)`, `.step(&req)`, `.state()`,
  `.restore_state(st)`).
- Both fail closed on empty laws, missing flags, failing `pre`/`assume`, `> SAFE_MAX`, `checked == false`, or (on
  `Guard`) non-empty `verdict.assumes`.

---

## Beyond-Cedar Entity Hierarchies & Policy Analysis (`authz`)

`gdp-wired-workflows::authz` compiles three hierarchy models and Cedar SymCC-style policy analyses straight into
standard `gdp-wired-ir` with **zero changes to `gdp-wired-kernel`**:

1. **Euler-tour tree hierarchies (`TreeHierarchy`, `TreeIndex`):** encodes `child in ancestor` as
   `enter[ancestor] <= enter[child] && exit[child] <= exit[ancestor]` — arbitrary depth, zero quantifiers, O(1)
   runtime checks, reflexivity and transitivity proved directly in QF_LIA (`prove_qf_goal`).
2. **Arbitrary entity DAGs (`EntityDag`, `EntitySchema`):** models Cedar's full `e1 in e2` relation via a 2-arity
   tuple-keyed 0/1 map `in_rel[tup(x, y)]` with reflexivity, transitivity, optional antisymmetry, and schema
   parent-type rules.
3. **Stateful / mutable hierarchies (`MutableHierarchyBuilder`) — beyond Cedar:**
   - `MutableHierarchyBuilder::monotonic_dag(...)`: exact quantifier-free `MapUpdate::Each` transitive-closure edge
     grants (`add_edge`), with optional cycle rejection (`.enforce_acyclic(true)`).
   - `MutableHierarchyBuilder::layered("org_layered", ["User", "Team", "Dept", "Org"]).with_quota("budget", "cost")`:
     per-layer direct edge maps supporting exact **grant AND revoke**, composed with kernel-proven spending quotas and
     immediate post-revocation denial (`prove_steps`).
4. **Policy analyses (`PolicySpec`):** default-deny + forbid-overrides-permit semantics with
   `always_allows_obligation`, `never_allows_obligation`, `subsumption_obligation`, `equivalence_obligation`,
   `disjointness_obligation`, and beyond-Cedar `two_request_noninterference_obligation`, all kernel-checked with zero
   SMT solver trust (`verify_policy_obligation(&ob, prove_machine_laws)`).

---

## Proof-Carrying `unsafe` Rust & Stage-1 Safety (`unsafe_safety`)

- **Tier 1 — Zero-cost proof-carrying `unsafe` primitives (built on `gdp-wired-gdp`):**
  - `RingBuffer<T>` (`ring_buffer_machine()`): kernel-proves `len <= cap`, `head < cap`, `tail < cap`,
    `len == 0 => head == tail`, and `(head + len == tail) || (head + len == tail + cap)` to gate internal
    `MaybeUninit` / unchecked slot access behind 0-byte `InBounds`, `HasSpace`, and `NonEmpty` tokens.
  - `CheckedSlice<'a, T>` (`slice_bounds_machine()`): mints 0-byte `Proof<SliceInBounds, (Brand<'i>, Brand<'s>)>`
    for zero-check `CheckedSlice::unsafe_get_unchecked`.
  - `InitSlot<T>` (`init_slot_machine()`): proves `SlotPhase::{Uninit, Init, Dropped}` lifecycle invariants (no
    double-init, no read-before-init, no double-drop) behind 0-byte `SlotUninit`, `SlotInitialized`, `SlotDropped`.
- **Tier 2 — Stage-1 `syn 2` Rust safety extractor (`extract_rust_safety_obligations`, `check_rust_safety`):**
  Tracks local primitive integer bounds, SSA reassignments, and branch/assert path conditions to prove or refute
  `UncheckedIndex`, `SliceGetUnchecked`, `UncheckedArithmetic`, `DivOrRemByZero`, `UnreachableUnchecked`, and
  `SignedOverflow` sites (`SiteStatus::{Proven, Broken, Unproven, Refused}`). Broken sites include an actionable
  `MiriReplayPlan` (`cargo +nightly miri test` harness + counterexample).
- **Honest fail-closed boundary:** raw pointer derefs/casts/arithmetic, `transmute`, inline `asm!`, `extern` FFI,
  `union`, mutable `static`, `from_raw_parts`/`set_len`/`assume_init`, and unbounded loops containing `unsafe` are
  explicitly refused in `refusals` (never silently assumed). Use Miri, Kani, or Verus past this boundary.

---

## Fixed-Width Bit-Vector SAT + RUP/DRAT Kernel (`bv` + `kernel::rup`)

For fixed-width (`1..=64` bit) wrapping, overflow, shift, and bitwise arithmetic outside unbounded $\mathbb{N}$:

```rust
let a = BvExpr::u32_var("a");
let b = BvExpr::u32_var("b");
let safe_avg = BvExpr::checked_add(
    a.clone(),
    BvExpr::udiv(BvExpr::checked_sub(b.clone(), a.clone()), BvExpr::konst(2, 32)),
);
let claim = BvCond::implies(
    BvCond::ule(a.clone(), b.clone()),
    BvCond::and(BvCond::ule(a, safe_avg.clone()), BvCond::ule(safe_avg, b)),
);
let verdict = prove_bv("safe_average_u32", &claim, true);
assert!(matches!(verdict, BvVerdict::Proven { checked: true, .. }));
```

- `prove_bv` (wrapping `gdp_wired_solver::prove_bv_law`) bit-blasts via Tseitin encoding into a RUP-certifying CDCL
  SAT solver.
- **Zero solver trust:** `BvVerdict::Proven { checked: true, .. }` is only returned after
  `gdp_wired_kernel::rup::check_rup` (~200 LOC, panic-free 2-watched-literals RUP/DRAT checker) independently verifies
  the refutation. Replacing `a + (b - a) / 2` with `(a + b) / 2` returns
  `BvVerdict::Counterexample { trapped: true, .. }` verified by `check_sat_model` and `eval_bv_cond`.

---

## RustHornBelt `(now, fin)` Prophecy `&mut` Verification (`prophecy`)

Inspired by Rattle / RustHornBelt / RefinedRust, `verify_prophecy_rust` encodes `&mut` borrows as `(x$now, x$fin)`
prophecy pairs directly in linear arithmetic with **zero separation logic** and **zero new kernel code** (every
obligation is independently checked by `gdp_wired_kernel::check`):

```rust
let report = verify_prophecy_rust(r#"
    /// requires: amt <= from.now
    /// ensures: from.fin + to.fin == from.now + to.now && to.fin >= to.now
    pub fn transfer(from: &mut u64, to: &mut u64, amt: u64) {
        *from -= amt;
        *to += amt;
    }

    /// ensures: (a.now >= b.now => result.now == a.now && a.fin == result.fin && b.fin == b.now)
    ///       && (a.now < b.now  => result.now == b.now && b.fin == result.fin && a.fin == a.now)
    pub fn pick_max<'a>(a: &'a mut u64, b: &'a mut u64) -> &'a mut u64 {
        if *a >= *b { a } else { b }
    }

    /// ensures: a.fin + b.fin == a.now + b.now + 1
    pub fn bump_max(a: &mut u64, b: &mut u64) {
        *pick_max(a, b) += 1;
    }
"#);
assert!(report.all_proven && report.refusals.is_empty());
```

- Handles conditional `&mut` return reborrows (`pick_max`), chained reborrows, `&mut Struct` fields and `impl` methods,
  `std::mem::swap`, modular callee contract verification (`CallPrecondition`), and explicit `-`/`-=` underflow checks
  (`NoUnderflow`). Broken contracts return `ProphecyStatus::Refuted` with concrete counterexample witnesses.
- **Explicit boundaries:** relies on `rustc`'s borrow checker for `&mut` uniqueness and lifetime validity (source must
  compile as safe Rust) and models unsigned ints in mathematical $\mathbb{N}$ (combine with `prove_bv` or
  `check_rust_safety` for upper-bound overflow). Refuses fail-closed on raw pointers, interior mutability
  (`Cell`/`RefCell`/`UnsafeCell`/`Mutex`/`RwLock`/`OnceCell`/`OnceLock`/`Atomic*`), `unsafe`, floats, signed integers,
  recursion, closures, unknown calls, and loops without invariants.

---

## Unified `TrustReport` & `THREAT_MODEL.md`

`TrustReport` ([`trust_report.rs`](../rust/crates/gdp-wired-workflows/src/trust_report.rs)) aggregates every
verification signal into five transparent buckets—`proved`, `runtime_checked`, `tested_only`, `trusted`, and
`unproved` (`report.is_clean()` is `true` iff `unproved` is empty):

```rust
let mut report = TrustReport::new();
report
    .record_verdict("Budget", "kernel:check_laws", &budget_v)
    .record_bv_verdict("safe_average_u32", &safe_bv)
    .record_audit(&audit_rep)
    .record_safety(&safety_rep)
    .record_prophecy(&prophecy_rep)
    .record_conflicts(&conflict_rep)
    .record_policy_shield(&live_shield, "Runtime fail-closed budget enforcement")
    .record_trace_conformance("shield_trace", &trace_rep);

assert!(report.is_clean());
println!("{}", report.render_text()); // or `report.to_json()`
```

Any `checked == false` verdict, counterexample, broken/refused safety site, dirty hygiene finding, or multi-rule
conflict is routed directly into `unproved` (`is_clean() == false`). Machine-readable threat-model boundaries
(`TrustReport::default_claim_boundaries()`, `TrustReport::default_threat_summary()`) mirror
[`rust/THREAT_MODEL.md`](../rust/THREAT_MODEL.md) 1:1.

---

## TypeScript Native FFI & WASM Bridge (`core/rust-bridge.ts`)

TypeScript projects can accelerate proving, certificate checking, and access Rust-only frontier verifiers (`prove_bv`,
`check_rust_safety`, `verify_prophecy_rust`, `emit_rust`) via [`core/rust-bridge.ts`](../core/rust-bridge.ts):

- **Two zero-dependency transports** over the exact same 3-symbol ABI (`gdp_wired_alloc`, `gdp_wired_free`,
  `gdp_wired_call`):
  1. `loadNativeBridge(libPath?)` — `bun:ffi` `dlopen` against `rust/target/release/libgdp_wired_ffi.{so,dylib,dll}`
     (built with `bun scripts/build-rust-core.ts`, override path via `GDP_WIRED_RUST_LIB`).
  2. `loadWasmBridge(wasmBytes)` — pure standard `WebAssembly.instantiate` (`wasm32-unknown-unknown`, zero
     `wasm-bindgen` glue; works in Bun, Node, Deno, and browsers).
- **Cross-kernel proof portability:** `rustProveLaws` and `rustProveStepLaws` return interchange certificates and
  hydrated `LawsProof` / `StepProof` values that re-verify independently in TypeScript's trusted
  `kernel/kernel.ts` (`checkLaws`, `checkStepLaws`) and `interchange/check.ts` (`checkDocument`)—so the FFI/WASM
  transport adds zero trust.
- **Measured latency** (`core/rust-bridge.test.ts`, local release build):
  - `checkDocument` (interchange certificate suite): **8.36 ms (TS) -> 2.62 ms (Rust FFI)**
  - Prove suite (`budget` + `uncapped` + `one_time_tokens` + `quota`): **92.83 ms (TS) -> 9.32 ms (Rust FFI)**
  - `prove_bv` u32 `average`: **17.11 ms** (safe, RUP-checked) / **0.27 ms** (broken overflow trap)

## Reproducing the compiler comparison

From a source checkout with supercomputer configured, run the following jobs on separate fresh machines.

```sh
supercomputer run --jobs supercomputer/forge.json --out runs/sc/forge --timing
supercomputer run --jobs supercomputer/forge-bench.json --out runs/sc/forge-bench --timing
```

The first job runs the native bridge and Rust workspace tests with each compiler. The second times
release builds of the FFI library from scratch, without changes, after a comment and after adding an
exported function. The edits happen on the remote machine. It also builds the original source for
`wasm32-unknown-unknown`. Each backend solves a capped and an uncapped budget 100 times per sample.
The harness checks the verdicts and replays a certificate in TypeScript. It reports the median of
seven samples after one warmup. This measures end-to-end bridge latency for those rules, including
serialization. It does not measure cross-machine cache reuse.
