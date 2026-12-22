# Frontier Rust Verification & TypeScript Rust Core Bridge

Every capability below compiles down to `gdp-wired-kernel` (linear/rational/cyclic or `kernel::rup`) with **zero solver trust** and **zero changes to the core arithmetic kernel**. For the full TCB & threat-model matrix, see [`rust/THREAT_MODEL.md`](../../../rust/THREAT_MODEL.md).

---

## 1. Beyond-Cedar Entity Hierarchies & Policy Analysis (`authz`)

All items are re-exported in `gdp_wired::prelude::*` (source: `gdp-wired-workflows::authz`).

### Three hierarchy representations

1. **Tree / forest hierarchies (`TreeHierarchy`, `TreeIndex`) — Euler-tour intervals:**
   Encodes `child in ancestor` as `enter[ancestor] <= enter[child] && exit[child] <= exit[ancestor]`: arbitrary depth, **zero quantifiers**, O(1) runtime lookup, reflexivity & transitivity automatic in QF_LIA.
   ```rust
   let index = TreeIndex::from_edges(&[(2, 1), (3, 1), (4, 2), (5, 4)])?;
   let tree = TreeHierarchy::default(); // maps "enter", "exit"
   assert!(index.is_descendant(5, 1));
   assert!(prove_qf_goal(&tree.reflexivity_goal()).proven);
   assert!(prove_qf_goal(&tree.transitivity_goal()).proven);
   ```
   Populate states/requests via `index.populate_state(&mut st, &tree)` or `index.to_request_maps(&tree)`. Rejects multi-parent DAGs (`TreeError::MultipleParents`) and cycles (`TreeError::CycleDetected`).

2. **Arbitrary entity DAGs (`EntityDag`, `EntitySchema`) — 2-arity tuple relation:**
   Models Cedar's full `e1 in e2` over diamonds/DAGs via `in_rel[tup(x, y)]` plus optional `entity_type[x]` and `EntitySchema` parent-type rules:
   ```rust
   let schema = EntitySchema::new(["User", "Team", "Org"])
       .allow_parent("User", "Team")
       .allow_parent("Team", "Org");
   let dag = EntityDag::default()
       .with_antisymmetry(true)
       .with_schema("entity_type", schema);
   ```
   Provides `register_maps`, `populate_dag_state`, `in_dag(child, ancestor)`, `has_type(entity, id)`, `boolean_law()`, `reflexivity_law()`, and `transitivity_law()`.

3. **Stateful / mutable hierarchies (`MutableHierarchyBuilder`) — beyond Cedar:**
   - **Monotonic DAG edge grants:** `MutableHierarchyBuilder::monotonic_dag("...", dag)` emits an exact quantifier-free `MapUpdate::Each` transitive-closure update (`MutableHierarchyBuilder::monotonic_add_edge_update`) updating all reachable `(x, y)` pairs in one step, with optional `.enforce_acyclic(true)`.
   - **Layered schema DAG (grant AND revoke) + spend quotas:**
     ```rust
     let spec = MutableHierarchyBuilder::layered("org_layered", ["User", "Team", "Dept", "Org"])
         .with_quota("budget", "cost")
         .build();
     // Requests: MutableHierarchySpec::grant_layer_request(layer, child, parent),
     //           MutableHierarchySpec::revoke_layer_request(layer, child, parent),
     //           spec.spend_layered_request(user, org, &[team, dept], cost)
     let v = prove_steps(&spec.machine, &spec.laws, &spec.step_laws);
     assert!(v.proven && v.checked);
     ```

### Cedar SymCC-style + two-request policy analysis (`PolicySpec`)

Default-deny + forbid-overrides-permit semantics (`policy.permit(...)`, `policy.forbid(...)`, `policy.with_tree_hierarchy(&tree)`). Build kernel-checked obligations and discharge with `verify_policy_obligation(&ob, prove_machine_laws)` (or evaluate concretely with `check_policy_obligation_at`):

- `always_allows_obligation(&policy)` / `never_allows_obligation(&policy)`
- `subsumption_obligation(&p1, &p2)` / `equivalence_obligation(&p1, &p2)` / `disjointness_obligation(&p1, &p2)`
- `two_request_noninterference_obligation(&policy, &["public_input"])` (proves secret inputs never change the permit/forbid decision)

---

## 2. Full-Stack Rust `unsafe` Verification (`unsafe_safety`, `fast_primitives`, `unsafe_bv`, `unsafe_loops_and_structs`, `unsafe_mir`, `unsafe_concurrency`)

Every layer compiles down to `gdp-wired-kernel` (`check`, `check_laws`, `check_step_laws`, `check_k_induction`, or `rup::check_rup`) with zero solver trust and zero changes to the core kernel:

### Tier 1: Zero-cost proof-carrying `unsafe` primitives (built on `gdp-wired-gdp`)

Each primitive gates internal `unsafe` (`get_unchecked`, `MaybeUninit::{write, assume_init_ref, assume_init_read, assume_init_drop}`) behind sealed 0-byte `Proof<Tag, ...>` tokens or invariant lifetimes backed by kernel-proven state machines:

- **`GhostToken<'id>` / `GhostCell<'id, T>`** (`gdp-wired-gdp::ghost_cell`): zero-cost invariant-lifetime interior mutability (`size_of::<GhostToken>() == 0`, `#[repr(transparent)]`, `as_slice_of_cells`) for cyclic/graph structures without `RefCell` panics or raw-pointer aliasing UB.
- **`RingBuffer<T>` & `FastRingBuffer<T>`** (`ring_buffer_machine()`): kernel-proves `len <= cap`, `head < cap`, `tail < cap`, `len == 0 => head == tail`, and wraparound invariants (`FastRingBuffer<T>` eliminates hot-path `Gate`/`Env` overhead).
- **`PowerOfTwoRingBuffer<T>`** (`fast_primitives`): bitwise `& (cap - 1)` wraparound backed by RUP-checked `verify_power_of_two_mask_bv()`.
- **`CheckedSlice<'a, T>`** (`slice_bounds_machine()`): mints 0-byte `Proof<SliceInBounds, (Brand<'i>, Brand<'s>)>` via `check(&slice_n, &idx_n)` for zero-check `CheckedSlice::unsafe_get_unchecked(slice_n, idx_n, proof)` (or ergonomic `.get(idx)`).
- **`InitSlot<T>`** (`init_slot_machine()`): `SlotPhase::{Uninit, Init, Dropped}` lifecycle proving no double-init, no read-before-init, and no double-drop.
- **`VerifiedSmallVec<T, N>`** (`small_vec_machine(N)` with `init: Map` ghost) & **`VerifiedSlab<T>`** (`slab_machine()`): stack-allocated unwind-safe small-vector and index-based arena backed by kernel-proven invariants.

### Tier 2: Stage-1 `syn 2` Rust safety extractor (`check_rust_safety`)

- `extract_rust_safety_obligations(source) -> SafetyExtraction` parses Rust items with `syn 2`, tracks local integer bounds, SSA updates, and branch/assert path conditions, and emits a `gdp_wired_ir::Goal` per site (`SafetySiteKind::{UncheckedIndex, SliceGetUnchecked, UncheckedArithmetic, DivOrRemByZero, UnreachableUnchecked, SignedOverflow}`).
- `check_rust_safety(source) -> SafetyReport` (or `check_rust_safety_with`) classifies every site as `SiteStatus::{Proven, Broken, Unproven, Refused}` and attaches a `MiriReplayPlan` (`command`, `counterexample`, `harness_source`, `is_miri_available()`, `run_if_available()`) on any `Broken` site.

### Exact 64-bit BV+RUP `unsafe` verifier (`unsafe_bv::check_rust_bv_safety`)

- Proves exact `1..=64`-bit unchecked arithmetic & signed overflow (no `2^50` cap), power-of-two bitmask slice indexing (`i & (arr.len() - 1)`), alignment math, `NonZero*::new_unchecked`, `char::from_u32_unchecked` (including `0xD800..=0xDFFF` surrogates), `Layout::from_size_align_unchecked`, and `#[repr(u*)]` unit-enum discriminant `transmute`, independently verified by `gdp_wired_kernel::rup::check_rup`.

### Inductive `while`/`loop` & struct/`MaybeUninit`/unwind safety (`unsafe_loops_and_structs`)

- `check_rust_loop_safety(source)`: lowers `while`/`loop` blocks (including binary search `lo + (hi - lo) / 2`, strided scans, and two-pointer loops) into kernel-checked `Machine`s with targeted pairwise Houdini invariant inference and k-induction.
- `verify_unsafe_struct_rust(source)`: proves `struct` representation invariants, `MaybeUninit` `init` bitmaps across constructors and `&mut self` methods (`set_len`, `assume_init_*`), and panic/unwind safety at potentially-panicking calls (`UnwindInvariantSafety`).

### Stage-2 stable `rustc --emit=mir` pointer verifier (`unsafe_mir::check_rust_mir_safety`)

- Compiles Rust through stable `rustc --emit=mir` (failing closed on type/borrow errors) and verifies structured single-allocation raw pointers `(alloc_id, offset, alloc_len)` across `ptr::add`/`sub`, derefs, `ptr::read`/`write`, `copy_nonoverlapping` (bounds + same-allocation interval disjointness), `slice::from_raw_parts`, and `get_unchecked`.

### Concurrent `unsafe` protocols (`unsafe_concurrency::verify_concurrent_protocol`)

- Kernel-proves invariants + Owicki–Gries interference freedom for `spsc_ring_protocol`, `arc_refcount_protocol`, `rwlock_protocol`, and `once_lock_protocol` under `Acquire`/`Release`/`SeqCst` synchronization assumptions.

### Honest fail-closed boundary

- Arbitrary raw-pointer parameters/provenance (Tree/Stacked Borrows across unknown allocations), non-POD/unknown `transmute`, inline `asm!`, `extern` FFI, `union`, mutable `static`, and `Ordering::Relaxed` weak-memory atomics remain explicitly refused fail-closed. Pair with Miri, Kani, or Verus past this boundary.

---

## 3. Fixed-Width Bit-Vector SAT + RUP/DRAT Kernel (`bv` + `kernel::rup`)

For fixed-width wrapping/overflow/bitwise claims (`1..=64` bits) outside unbounded mathematical $\mathbb{N}$:

- Build expressions with `BvExpr` (`u8_var`/`u16_var`/`u32_var`/`u64_var`/`var`/`konst`, `add`/`sub`/`mul`/`udiv`/`urem`, `checked_add`/`checked_sub`/`checked_mul`, `bit_and`/`bit_or`/`bit_xor`/`bit_not`, `shl`/`lshr`/`ashr`, `zero_ext`/`sign_ext`/`extract`, `ite`) and conditions with `BvCond` (`eq`/`ne`/`ult`/`ule`/`ugt`/`uge`/`slt`/`sle`/`sgt`/`sge`, `and`/`or`/`not`/`implies`, `no_overflow`).
- Prove via `prove_bv(name, &claim, check_traps)` (or `gdp_wired_solver::prove_bv_law`): Tseitin bit-blasting + RUP-certifying CDCL SAT.
- **Zero solver trust:** `BvVerdict::Proven { checked: true, clauses, rup_steps, proof }` is NEVER returned unless `gdp_wired_kernel::rup::check_rup(&cnf, &proof)` (~200 LOC, panic-free 2-watched-literals RUP/DRAT checker) independently verifies the refutation. Counterexamples are checked by both `check_sat_model` and concrete `eval_bv_cond`.

```rust
let a = BvExpr::u32_var("a");
let b = BvExpr::u32_var("b");
let safe_avg = BvExpr::checked_add(
    a.clone(),
    BvExpr::udiv(BvExpr::checked_sub(b.clone(), a.clone()), BvExpr::konst(2, 32)),
);
let safe_claim = BvCond::implies(
    BvCond::ule(a.clone(), b.clone()),
    BvCond::and(BvCond::ule(a, safe_avg.clone()), BvCond::ule(safe_avg, b)),
);
// Proven & RUP-checked (~17.11 ms); `(a + b) / 2` returns Counterexample { trapped: true, .. } (~0.27 ms)
let verdict = prove_bv("safe_average_u32", &safe_claim, true);
```

---

## 4. RustHornBelt `(now, fin)` Prophecy `&mut` Verification (`prophecy`)

Inspired by Rattle / RustHornBelt / RefinedRust: because `rustc`'s borrow checker guarantees `&mut T` exclusivity, mutable borrows compile to linear `(x$now, x$fin)` prophecy pairs with **zero separation logic** and **zero new kernel code** (every obligation is checked by `gdp_wired_kernel::check`):

```rust
let report = verify_prophecy_rust(r#"
    /// ensures: (a.now >= b.now => result.now == a.now && a.fin == result.fin && b.fin == b.now)
    ///       && (a.now < b.now  => result.now == b.now && b.fin == result.fin && a.fin == a.now)
    pub fn pick_max<'a>(a: &'a mut u64, b: &'a mut u64) -> &'a mut u64 {
        if *a >= *b { a } else { b }
    }

    /// ensures: a.fin + b.fin == a.now + b.now + 1
    /// ensures: max(a.fin, b.fin) == max(a.now, b.now) + 1
    pub fn bump_max(a: &mut u64, b: &mut u64) {
        *pick_max(a, b) += 1;
    }
"#);
assert!(report.all_proven && report.refusals.is_empty());
```

- **Contracts & features:** doc/line comments `/// requires:` and `/// ensures:` (accepting `x.now`/`x.fin` or `now(x)`/`fin(x)`, `result.now`/`result.fin`), conditional `&mut` reborrow returns (`pick_max`/`pick`), chained reborrows, `&mut Struct` fields and `impl` methods, `std::mem::swap`, modular callee contract verification (`CallPrecondition` without inlining), and explicit `-`/`-=` underflow checks (`NoUnderflow`, whereas `saturating_sub` uses exact monus). Programmatic IR entry points: `verify_prophecy_module`, `verify_prophecy_function`.
- **Fail-closed refusals & boundaries:** relies on `rustc`'s borrow checker for `&mut` uniqueness (source must compile under safe Rust) and models unsigned integers in mathematical $\mathbb{N}$ (pair with `prove_bv` or `check_rust_safety` for upper-bound word overflow). Refuses raw pointers, interior mutability (`Cell`, `RefCell`, `UnsafeCell`, `Mutex`, `RwLock`, `OnceCell`, `OnceLock`, `Atomic*`), `unsafe` blocks/fns, floats, signed integers, recursion, closures, unknown calls, and loops without invariants.

---

## 5. Unified `TrustReport` & `ClaimBoundary` (`trust_report`)

Aggregate every verification signal in a build into five transparent buckets (`proved`, `runtime_checked`, `tested_only`, `trusted`, `unproved`):

```rust
let mut report = TrustReport::new();
report
    .record_verdict("Budget", "kernel:check_laws", &budget_v)
    .record_bv_verdict("safe_average_u32", &safe_bv)
    .record_audit(&audit_rep)
    .record_safety(&safety_rep)
    .record_bv_safety(&bv_safety_rep)
    .record_loop_safety(&loop_safety_rep)
    .record_unsafe_struct(&struct_rep)
    .record_mir_safety(&mir_rep)
    .record_concurrent_protocol(&spsc_rep)
    .record_prophecy(&prophecy_rep)
    .record_conflicts(&conflict_rep)
    .record_policy_shield(&live_shield, "Runtime fail-closed budget enforcement")
    .record_trace_conformance("shield_trace", &trace_rep);

assert!(report.is_clean()); // true iff `unproved.is_empty()`
println!("{}", report.render_text());
let json = report.to_json();
```

- **Fail-closed:** any `checked == false` verdict, failed proof, counterexample, broken/refused safety site, dirty audit finding, or detected conflict is placed into `unproved` (`is_clean() == false`).
- **Machine-readable threat model:** `TrustReport::default_claim_boundaries() -> Vec<ClaimBoundary>` and `TrustReport::default_threat_summary() -> ThreatSummary` mirror [`rust/THREAT_MODEL.md`](../../../rust/THREAT_MODEL.md).

---

## 6. TypeScript Native/WASM Rust Core Bridge (`core/rust-bridge.ts`)

Run the Rust core engine from TypeScript with zero IPC overhead via `bun:ffi` or pure standard WebAssembly (zero `wasm-bindgen`, works in Bun, Node, Deno, and browsers):

1. **Build the native library & standalone checker (Prism Forge + `cargo-portable`):**
   ```sh
   # Local host release build (requires Prism Forge on Linux x86-64 / macOS; set GDP_RUST_BUILDER=cargo to opt out)
   bun scripts/build-rust-core.ts
   # Produces rust/target/release/libgdp_wired_ffi.{so,dylib,dll} and gdp-wired-check

   # Portable 6-target cross-build + audit + WASM (Prism Forge + cargo-portable)
   bun scripts/build-rust-core.ts --all-targets --audit --wasm
   ```
2. **Load native FFI or WASM transport** (both use the 3-symbol ABI `gdp_wired_alloc`, `gdp_wired_free`, `gdp_wired_call`):
   ```ts
   import {
     bv, loadNativeBridge, loadWasmBridge,
     rustCheckDocument, rustProveLaws, rustProveBv, rustVerifyProphecy, rustCheckRustSafety,
   } from './core/rust-bridge.ts'
   import {checkLaws} from './kernel/kernel.ts'

   // Default singleton resolves `GDP_WIRED_RUST_LIB` or `rust/target/release/libgdp_wired_ffi.*`:
   const verdict = rustProveLaws(budget.machine, [bounded])
   // Cross-kernel portability: re-check Rust's proof directly in TS's trusted kernel!
   expect(checkLaws(budget.machine, [bounded], verdict.proof!)).toBe(true)

   // Or load standard wasm32-unknown-unknown bytes anywhere:
   // const bridge = await loadWasmBridge(wasmBytes)
   ```
   Full convenience API: `rustVersion`, `rustCheckDocument`, `rustGoalsOf`, `rustProveLaws`, `rustProveStepLaws`, `rustProveLiveness`, `rustProveKInduction`, `rustProveLoop`, `rustProveFold`, `rustInferLaws`, `rustSearch`, `rustSynthesizeGuard`, `rustAuditMachine`, `rustBoundsOf`, `rustDiffMachines`, `rustProveMigration`, `rustCheckConflicts`, `rustProveBv` (with `bv.*` builders), `rustCheckRustSafety`, `rustVerifyProphecy`, `rustEmitRust`, and `sanitizeMachineForRust` (plus `gdp-wired-ffi` RPC ops `check_rust_bv_safety`, `check_rust_loop_safety`, `verify_unsafe_struct`, and `check_rust_mir_safety`).

3. **Measured latency (`core/rust-bridge.test.ts`):**
   - `checkDocument` (interchange certificate suite): **8.36 ms (TS) -> 2.62 ms (Rust FFI)**
   - Prove suite (`budget` + `uncapped` + `one_time_tokens` + `quota`): **92.83 ms (TS) -> 9.32 ms (Rust FFI)** (~10× speedup)
   - `prove_bv` u32 `average`: **17.11 ms** (safe, RUP-checked) / **0.27 ms** (broken overflow trap)
