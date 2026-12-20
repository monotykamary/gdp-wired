# Where it fits

## Quick comparison across verification tools

| Tool | Primary strength | Proof effort | Trust model | Use instead of `gdp-wired` when |
|---|---|---|---|---|
| **`gdp-wired` (TS & Rust)** | Automatic proofs of stateful rules (budgets, quotas, ledgers, workflows, hierarchies, liveness, migrations, multi-rule interference), plus fixed-width BV (`prove_bv`), Stage-1 bounds/overflow (`check_rust_safety`), and RustHornBelt `(now, fin)` `&mut` borrows (`verify_prophecy_rust`). | None (or doc contracts for `prophecy`) | **Zero solver trust**: small kernel (`kernel/kernel.ts` / `gdp-wired-kernel` + `rup`), Lean 4 replay, `TrustReport`. | — |
| **Cedar** | Production stateless authorization language (`e1 in e2` hierarchies, SymCC SMT analyses, Lean spec). | None | SMT solver trusted (or SymCert check) + Lean semantics | You want AWS's standalone policy language & Amazon Verified Permissions ecosystem. `gdp-wired`'s `authz` now matches tree/DAG hierarchies and adds stateful grant/revoke + quotas + two-request noninterference without trusting an SMT solver. |
| **CleverLang** | Clean-slate verified systems language with BV SAT + RUP/DRAT checking and per-build trust ledgers. | Annotations / contracts | RUP/DRAT checker + compiler | You are adopting a standalone verified language rather than verifying rules/code inside existing TypeScript or Rust projects. (`gdp-wired` brings RUP-checked `prove_bv` + `TrustReport` directly into Rust & TS.) |
| **Rattle (AnTT)** | Whole-program MIR/AnTT verifier for safe Rust with deep refinement types and borrow verification. | Refinement annotations | MIR extraction + AnTT kernel | You need full MIR-level Rust program verification across complex data structures, traits, and generics. `gdp-wired` adds unbounded state-machine liveness, multi-rule interference, distributed/quorum laws, incremental adoption (TS + Rust + comment extraction), and lightweight `syn 2` `(now, fin)` prophecy checks (`prophecy`). |
| **Kani** | Bit-precise CBMC bounded model checking on compiled Rust MIR (handles arbitrary `unsafe`, raw pointers, FFI stubs up to unwind bounds). | Proof harnesses + unwind bounds | CBMC/SAT + MIR lowering | You must check arbitrary `unsafe` Rust (raw-pointer provenance, `transmute`, FFI, custom allocators) up to bounded loops/inputs—outside `gdp-wired`'s Stage-1 refusals. |
| **Verus** | Deductive SMT-backed verification of real Rust systems code (ghost permissions, `PCell`/raw pointers, concurrent protocols, unbounded loops). | Proof blocks & ghost lemmas | Rust borrow checker + Z3 SMT | You are proving large low-level Rust systems (OS kernels, lock-free structures, pointer-heavy `unsafe` crates) requiring custom ghost proofs and full Rust generics. |
| **Creusot** | Deductive RustHornBelt prophecy verifier for Rust compiled to Why3/SMT (traits, loops, iterators, rich ghost specs). | Pearlite contracts & proof hints | Why3 + SMT solvers + Rust borrow checker | You need full MIR/trait/loop prophecy verification across a Rust crate rather than fast zero-solver-trust QF_LIA contract checks on arithmetic/`&mut` functions. |
| **Lean 4** | General mathematics and arbitrary proofs (human or proof agent). | Hand proof or agent proof behind axiom gate | Lean kernel (standard axioms) | Deep induction nobody stated, nonlinear arithmetic, or arbitrary math past `gdp-wired`'s wall. Every `gdp-wired` kernel proof exports to Lean 4. |
| **Bend** | Programming language whose programs carry their proofs and compile to parallel CPU/GPU code. | Proofs written inside the program | Bend checker / BendTT Lean kernel | You want to compile and run an arbitrary algorithm directly from its proof-carrying source. |

Measured budget rule (`s <= b + m`, `compare/README.md`, one Modal run, median of 5, whole command):
`gdp-wired` 1 line (`proveRule`), 25 ms; Lean 8 proof lines, 488 ms; Bend 84 proof lines, 137 ms.

## Use `gdp-wired` for

- **Stateful rules in TS or Rust:** budgets, caps, quotas, rate limits, sliding windows, ledgers, escrows, workflows,
  approvals, quorum/BFT protocols, relational tables, and runtime `PolicyShield`s.
- **Authorization & mutable hierarchies:** Cedar-style `TreeHierarchy` / `EntityDag` / `PolicySpec` analyses plus
  stateful grant/revoke and spending quotas (`authz`).
- **Linear laws over $\mathbb{Q}$ (`ratRule`):** fractional fees, decimals, exact rates.
- **Temporal, relational & evolution laws:** invariants, per-key laws, 1-step and k-step laws, histories, orderings at
  any distance (ghosts), liveness under fairness, refinement, two-run noninterference, `diffRules`, `proveMigration`,
  and Owicki–Gries `checkConflicts`.
- **Targeted Rust safety & bit-vector arithmetic:** Tier-1 zero-cost proof-carrying primitives (`RingBuffer`,
  `CheckedSlice`, `InitSlot`), Tier-2 Stage-1 bounds/overflow/div-zero checks (`check_rust_safety`), RUP-checked
  fixed-width BV arithmetic (`prove_bv`), and lightweight `&mut` prophecy contracts (`verify_prophecy_rust`).

## Honest `unsafe` Rust boundaries

Do **not** treat `gdp-wired` as a full `unsafe` Rust verifier:

- **What it proves:** Tier-1 primitives gate `get_unchecked` / `MaybeUninit` behind sealed 0-byte `gdp-wired-gdp` proofs backed by kernel-checked state machines; Tier-2 `check_rust_safety` proves closed-world Stage-1 `syn 2` bounds, overflow, and div-by-zero obligations for slices/arrays/primitives and emits `MiriReplayPlan` harnesses for counterexamples.
- **What it refuses fail-closed:** raw pointer dereferences/casts/arithmetic (`ptr::read/write/offset/copy`), `transmute`, inline `asm!`, FFI, `union`, mutable `static`, `from_raw_parts`/`set_len`/`assume_init`, interior mutability (`UnsafeCell`/`RefCell`/`Cell`/`Mutex`/`Atomic*` in `prophecy`), and unbounded loops containing `unsafe`.
- **What to use past that boundary:** pair with **Miri** (dynamic UB checks), **Kani** (bounded MIR/pointer checking), or **Verus** (deductive pointer/concurrency proofs). See [`rust/THREAT_MODEL.md`](../../../rust/THREAT_MODEL.md).

## Pair with `gdp-ts` and `gdp-wired-gdp`

`gdp-ts` (TypeScript) and `gdp-wired-gdp` (Rust, 0-byte invariant-lifetime `Proof<Tag, Names>`) hold every call site to
a check; `gdp-wired` proves the check. Mint proofs from a proven `guard` or `gate` ([with gdp-ts](gdp-ts.md),
[Rust native](rust-native.md)): the policy is kernel-proven, and no caller can forge or bypass it.

## Pair with finite model checkers (Everystate and TLA-ts)

`gdp-wired/tla` exports rules, charts, and machines to TLA+ (`toTla`) and integrates optionally with two zero-JVM
finite model checkers. Keep the boundary strict:

| Tool | Use it for | Never use it for |
|---|---|---|
| **`gdp-wired`** | Unbounded symbolic proofs of stateful rules (all inputs, all trace lengths, kernel + Lean 4 checked). | Arbitrary imperative JS glue or unstated deep induction (hand off to Lean). |
| **Everystate** (`checkWithEverystate`, `falsify*`, `findLasso*`, `conform*`, `sampleStates*`) | Fast synchronous in-prover falsification, liveness/loop lasso seeding, browser/Web Worker WASM checks, and production JSONL trace conformance. | Treating a finite `status: 'ok'` as an unbounded proof. |
| **TLA-ts** (`checkWithTlaTs`, `replayTlaTsTrace`, or standalone `npx tla`) | Zero-JVM SANY-strict / multi-worker Node TLC cross-checking of `toTla` specs, verified counterexample replay, or bounded interleaving checks on surrounding JS/TS orchestration outside `gdp-wired`'s fragment. | Supplying proof evidence to `gdp-wired`'s kernel, mirroring `everystate`'s synchronous in-prover hooks, or acting as a `gdp-wired` TypeScript reader. |

Always verify finite counterexamples with `replayEverystateTrace` or `replayTlaTsTrace` (and `recordInputs: true`) before
passing them to `minimizeRun` or `runToEvents`.

## Pair with coding and Lean agents

- **Inner loop (`gdp-wired-agent-consult` / `proveRule` / `prove_rule`):** consult `gdp-wired` first for budgets, caps,
  quotas, workflows, ledgers, and policies—it verifies or falsifies in milliseconds with zero tokens and produces real
  counterexample traces.
- **Escalation at the wall:** only when a claim genuinely crosses the wall below should an agent drop into Lean 4, and
  always behind a statement-pinned, `pp.fullNames` axiom-audited check (`leanchecker --fresh`).

## Hand off to Lean or Bend

- Induction the prover would have to invent (a recursive structure whose proof needs an unstated lemma). A recurrence on
  one natural whose lemma you can state stays here: `recur` proves the lemma by induction.
- Products of unknowns beyond what products of facts and sums of squares give (integer arithmetic with induction or
  products is undecidable; no automatic prover closes all of it).
- Nonlinear reals (products of unknowns, roots, polynomial signs) and transcendental functions (`exp`, `log`, `sin`).
  Linear laws over $\mathbb{Q}$ stay here (`ratRule`, `gdp-wired/rationals`).
- Shipping an arbitrary algorithm as its proved source: Bend compiles the proved program itself; `gdp-wired` ships the
  rule as JS/TS or emitted Rust.

Each "does not" has a route: a ghost (sums across a map's keys), a bound with skips (spec steps that vary), an encoding
(strings, datatypes as numbers), or Lean itself ([Lean handoff](lean-handoff.md)).

## Trust

The kernels (`kernel/kernel.ts`, `core/check.ts` in TS; `gdp-wired-ir` and `gdp-wired-kernel` including `rup.rs` in Rust)
are the only proof-checking TCB; solvers, discoverers, synthesizers, FFI/WASM transports, and GPU searches are untrusted
and checked against them. The kernel's Lean twin is proven sound with the standard axioms only. See
[`rust/THREAT_MODEL.md`](../../../rust/THREAT_MODEL.md) and [`docs/comparison.md`](../../../docs/comparison.md).
