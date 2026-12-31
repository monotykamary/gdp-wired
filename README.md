<picture>
  <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/monotykamary/gdp-wired/main/static/banner-dark.svg">
  <img src="https://raw.githubusercontent.com/monotykamary/gdp-wired/main/static/banner-light.svg" alt="gdp-wired: an automatic prover for stateful rules" width="100%">
</picture>

# gdp-wired

An **automatic, kernel-checked prover for stateful rules in TypeScript, Rust, and ISO C23 (+ FTLC)**—budgets, caps, rate limits,
workflows, access policies, and distributed protocols. Write the rule and its laws with no proof to write:
`gdp-wired` proves them automatically, checks every proof tree in a small trusted kernel, exports them for Lean 4
to check again, and refutes false laws with concrete counterexample runs. Use it as a dev dependency in tests and CI,
ship plain compiled JavaScript, native Rust, or compile-time verified C23/C++26 via FTLC, or check existing code in 11 languages via the CLI.

Docs and interactive guide: [gdpwired.dev](https://gdpwired.dev) · [Guide](https://gdpwired.dev/guide) ·
[C23 & FTLC SDK](https://gdpwired.dev/c-sdk) · [Multi-language CLI](https://gdpwired.dev/languages) ·
[Rust SDK](docs/RUST.md)

## Prove a stateful rule (TypeScript & Rust)

New to formal verification? [The guide](https://gdpwired.dev/guide) takes a rule from ordinary TypeScript to a proof in
seven steps, with recipes for limits, workflows, permissions and orders with line items.

```sh
npm install --save-dev gdp-wired typescript   # or: npm install gdp-wired
```

```ts
import {min, nat, proveRule, rule, when} from 'gdp-wired'

// A request of cost c is admitted while spend s is under budget b; each request is capped at m.
const budget = rule('budget')
  .params({b: nat, m: nat})
  .inputs({c: nat})
  .state({s: 0})
  .step(({b, m, c, s}) => ({s: when(s.lt(b), s.plus(min(c, m)), s)}))
const bounded = budget.law('spend stays within b + m', ({s, b, m}) => s.atMost(b.plus(m)))

proveRule(budget, [bounded]) // {proven: true, checked: true}
```

And the same rule in the native Rust SDK (`rust/crates/gdp-wired/`, [`docs/RUST.md`](docs/RUST.md)):

```rust
use gdp_wired::prelude::*;

gdp_rule! {
    pub rule Budget {
        params { b: Nat, m: Nat }
        inputs { c: Nat }
        state  { s: Nat = 0 }
        flags  { admit = s < b; }
        step   { s = if flag::admit { s + min(c, m) } else { s }; }
        law bounded("spend stays within b + m") { s <= b + m }
    }
}

let v = prove_rule(&Budget::machine(), &Budget::laws());
assert!(v.proven && v.checked);
```

Names are typed: `({s, bb}) => …` or a law that reads the request `c` is a TypeScript error, not a runtime surprise.
Forget the cap (`s.plus(c)`) and the kernel refuses the proof; a search from the start turns it into a real run:
`{params: {b: 1, m: 0}, trace: [{c: 2}]}`. `bun examples/budget.ts` runs all of it, including the generated JavaScript,
and `examples/domains/` holds 187 rules from 21 domains (finance, access control, public services, operations,
protocols, commerce, supply chains, games, education, healthcare, energy, networking, AI agents, cloud, ad tech,
governance, insurance, bookings, safety and IoT, mobility, media), each checked three ways: the kernel proves every law
and refutes every broken variant, random runs of both runtimes agree, and Lean checks the trees.

### GPU counterexample search

Use the budget above with the cap removed to see which backend runs.

```ts
import {searchAsync} from 'gdp-wired'

const uncapped = budget.step(({c, s, b}) => ({s: when(s.lt(b), s.plus(c), s)}))
const {run, backend, fallbackReason} = await searchAsync(uncapped.machine, bounded)
console.log(backend, fallbackReason, run)
```

The npm package includes Handwired. Search uses browser WebGPU or the optional Node `webgpu` runtime.
It falls back to CPU if no hardware adapter is available, the model or bounds are unsupported, or GPU
execution or interpreter replay fails. On WSL the Linux environment needs a working GPU adapter.
Pass `{backend: 'cpu'}` to skip detection or install with `npm install --omit=optional gdp-wired` to omit Dawn.

The defaults are `{depth: 3, bound: 2}`. As in `search()`, small explicit upper bounds take precedence.
GPU search uses a uniform bound and up to 2³² − 1 candidates. Equally short counterexamples may differ.
Every GPU hit is replayed. An empty result says only that the bounded search found no counterexample.

`proveMachineAsync` in `gdp-wired/worker` also tries a bounded GPU search when the initial proof fails
under default options. Synchronous `search()`, `proveRule()`, the CLI and kernel checking stay on CPU.

[![How gdp-wired works: certificates, the kernel, the frontier (15 min)](https://raw.githubusercontent.com/monotykamary/gdp-wired/main/static/explainer.jpg)](https://gdpwired.dev/#explainer)

How it works, in 15 minutes: what a certificate is, why the kernel is small, and the frontier. [Watch it on gdpwired.dev](https://gdpwired.dev/#explainer), with captions.

The experimental [Boolean array comparison API](docs/polyregular.md) checks whether two TypeScript
copying pipelines agree for every finite Boolean list. It emits a replayable certificate and a Lean theorem
about the extracted operations. The TypeScript translation remains unchecked.

If a model is intentionally used at runtime, `fun(...).run()` interprets supported terms without dynamic code generation.
`fun(...).compiled()` explicitly opts into generated JavaScript. User-supplied JavaScript helper source requires that opt-in;
arithmetic terms, library `divBy`/`modBy` helpers, and source-free `recur` equations work with the default interpreter.

For native builds from the [source repository](https://github.com/monotykamary/gdp-wired), run
`bun scripts/build-rust-core.ts` with Cargo. The npm packages require no compiler for ordinary
TypeScript use. See the [Rust build guide](https://github.com/monotykamary/gdp-wired/blob/main/docs/RUST.md).

## Check existing TypeScript in CI (without a separate model)

For supported TypeScript decisions, you can also put `// gdp: law ...` comments directly on plain source and check it
in CI with **no duplicate model and no runtime dependency**. Save [this example](examples/billing.ts) as `billing.ts`:

```ts
// gdp: law never overspend: result <= limit
export function charge(spent: number, cost: number, limit: number): number {
  return Math.min(spent + cost, limit)
}
```

```sh
npx gdp-wired-cli check billing.ts
```

The kernel checks the proof for all inputs of the integer model. The CLI reports **source translation
sampled** separately. It ran the TypeScript on samples to check agreement with the model. Use safe
integer inputs and intermediates. Fractions, infinities, `NaN` and overflowing arithmetic fall outside
this example's contract.

Remove the cap by returning `spent + cost`, then run `npx gdp-wired-cli check billing.ts --emit-test`.
When native replay finds a violation, the CLI writes a failing test beside the source. Run
`bun test ./billing.ts.charge-never-overspend.test.mjs` before and after restoring the cap.

For code outside the reader's subset, keep the model in tests and compare it with the implementation.
The [CI-only guide](docs/ci-only.md) covers reader selection, source evidence, exhaustive finite input comparisons,
mutation checks, regression tests, and explicit runtime opt-in. A comparison is a test, not a proof.
Standalone record arguments must be immutable plain-data snapshots with stable own data properties: accessors
and Proxies are outside the contract, even if their TypeScript types match (see the guide's record-argument section).
The [checker comparison](compare/tla/README.md) runs the same rules through symbolic proof,
Everystate and TLA-ts.

## 0.77.0: Native ISO C23 + FTLC SDK, DagCert v1.2, Proof-Reflex HL & Effect Workflows

Building on `0.73.0`–`0.76.0` (full proof-carrying Rust `unsafe` + 64-bit BV+RUP, WebGPU counterexample search,
transitive MIR/TS effect inference, proof-aware ordinary functions, incremental proof cache, and first-class
Effect v4/v3 durable workflow verification — see [`CHANGELOG.md`](CHANGELOG.md)), **`0.77.0`** adds:

- **Native ISO C23 SDK & FTLC 0.5.9 compiler integration ([`docs/C_FTLC.md`](docs/C_FTLC.md),
  [`docs/C_SDK_COVERAGE.md`](docs/C_SDK_COVERAGE.md), [`gdpwired.dev/c-sdk`](https://gdpwired.dev/c-sdk)):**
  - Zero-dependency ISO C23 trusted kernel (`c/include/gdp_wired.h`, `c/src/gdp_wired_kernel.c`, `c/src/gdp_wired_check.c`)
    verifying Interchange v1.0/v1.1/v1.2 (`goals`, `dagGoals`, `qgoals`, `laws`, `sos`, `rup`) with bounded arenas,
    checked 64/128-bit math, pure-C23 SHA-256, sealed `gdp_proof_t`, and `gdp_policy_shield_t`. Compiles under `ftlc -O3`
    in **104.8 ms** into a **226 KB static binary** and verifies `pebbling-18` in **298.7 ms avg** (2.9× faster than Rust
    release, 1.7× faster than Bun TS, 19.8× faster than Python).
  - Full native C23 workflow SDK (`c/src/gdp_wired_ffi_bridge.c`) with Zero-Transport-Trust local kernel re-verification
    covering `check_conflicts`, detailed prove/refutation counterexamples, `infer_laws`, `synthesize_guard`, `audit_machine`,
    `diff_machines`, `prove_migration`, `prove_step_laws`, `prove_k_induction`, `prove_liveness`, `bounds_of`, and exact
    64-bit `prove_bv`.
  - Native FTLC compiler plugin (`c/ftlc-plugin/gdp_plugin.cpp`) with compile-time `__load`/`__import` verification, direct
    `.gdpspec` proving & refutation diagnostics (**7.7 ms** fail-fast with minimal counterexample + weakest guard repair),
    compile-time `.gdpconflicts` multi-rule conflict gating (**9.0 ms**), whole-program `[[gdp::verified]]`/`[[gdp::shield]]`
    enforcement emitting `gdp_trust_report.json`, C++26 contracts, and a surgical FTLC 0.5.9 patch unlocking native strict C23
    `__import` (**10.8 ms** warm compile → **3.1 KB** binary).
  - Verified C23 codegen (`gdp-wired/emit-c`, Rust `emit_c`) and `ftlc --facts` effect auditor (`gdp-wired/ftlc-facts`,
    Rust `effect_ftlc`, **46.1 ms** across 422 functions).
- **Lemma-indexed DAG proof certificates (`DagCert` v1.2) & `SosLeaf` quadratic SOS kernel:** Lean-first `Kern.dag_sound`
  and `SosLeaf.lean` (zero `sorry`, standard axioms only) with TS/Rust/C23/Python parity, collapsing exponential tree blowup
  (`pebbling-24`: 3,404 DAG nodes vs ≥16.7M tree leaves), plus `SortedArray`-backed order-book primitives.
- **Zero-token Proof-Reflex HL (`gdp-wired/proof-reflex`) & sub-exponential solver upgrades:** `reflex-v2-champion` (1:1 TS/Rust
  SHA-256 parity `bde05878...`) proving **8/8 IC3Syn** (including `learning_switch_i4` & `learning_switch`) and **7/10 DuoAI**
  with 0 false positives; three-tier arithmetic fallback (randomized-pivot Simplex, exact `BigRat` facial-reduction Farkas LP,
  exact LLL branching); orbit-canonical symmetry quotienting, treewidth views, $O(n)$ PB cutting-planes quorums,
  predicate-abstracted parity/energy game synthesis, and pure zero-Mathlib Lean 4.37.1 foundations ([`docs/MATH_FOUNDATIONS.md`](docs/MATH_FOUNDATIONS.md)).

## 0.72.0: Rust Core, Native Rust SDK & Frontier Capabilities

`gdp-wired` now ships a 10-crate Rust workspace ([`rust/Cargo.toml`](rust/Cargo.toml)) mirroring the trusted TypeScript
kernel 1:1, with native Rust DSLs, zero-cost compile-time proofs, frontier verification modules, and a zero-dependency
native FFI / standard WebAssembly bridge for TypeScript ([`docs/RUST.md`](docs/RUST.md),
[`rust/THREAT_MODEL.md`](rust/THREAT_MODEL.md), [`docs/comparison.md`](docs/comparison.md)):

- **Native Rust DSLs & workflows (`gdp-wired`):** `gdp_rule!`, `gdp_fun!`, `gdp_chart!`, `#[derive(GdpChoice)]`, and
  `RuleBuilder` compile both native Rust execution and symbolic IR for `prove_rule`, `prove_rule_auto`, `prove_steps`,
  `prove_decision`, `prove_liveness`, `prove_k_induction`, `synthesize_guard`, `audit_rule`, `bounds_of`, `diff_rules`,
  `prove_migration`, `check_conflicts`, runtime `PolicyShield`, standalone `#![no_std]`-capable `emit_rust`, and the
  zero-solver `gdp-wired-check` binary.
- **Zero-cost Rust GDP (`gdp-wired-gdp`):** compile-time invariant lifetime branding (`Named<'id, T>`, `Brand<'id>`,
  `name`/`name2`/`name3`) with 0-byte sealed `Proof<Tag, Names>` tokens minted solely by kernel-checked `Guard`/`Gate`.
- **Beyond-Cedar hierarchies (`authz`):** Euler-tour `TreeHierarchy`/`TreeIndex` (0 quantifiers, O(1)), 2-arity
  `EntityDag`/`EntitySchema`, stateful `MutableHierarchyBuilder` (`MapUpdate::Each` transitive-closure grants +
  layered grant/revoke + spend quotas), and zero-SMT-trust `PolicySpec` analyses including two-request noninterference.
- **Proof-carrying `unsafe` Rust & Stage-1 safety (`unsafe_safety`):** Tier-1 zero-cost `RingBuffer<T>`,
  `CheckedSlice<'a, T>`, and `InitSlot<T>` plus Tier-2 `syn 2` bounds/overflow/div-zero checking (`check_rust_safety`)
  with `MiriReplayPlan` harnesses and fail-closed refusals on raw pointers/`transmute`/`asm!`/FFI.
- **Fixed-width BV SAT + RUP/DRAT kernel (`bv` + `kernel::rup`):** `prove_bv` bit-blasts 1..=64-bit arithmetic and
  checks every refutation in `gdp-wired-kernel::rup::check_rup` (~200 LOC, zero SAT-solver trust).
- **Rattle-inspired RustHornBelt `(now, fin)` prophecy `&mut` verification (`prophecy`):** `verify_prophecy_rust` checks
  `/// requires:` / `/// ensures:` contracts across reborrows, conditional `&mut` returns (`pick_max` + `bump_max`),
  struct `&mut` fields, and modular callees in `gdp-wired-kernel::check` with fail-closed refusals.
- **Unified `TrustReport` & `THREAT_MODEL.md`:** aggregates `proved`, `runtime_checked`, `tested_only`, `trusted`, and
  `unproved` entries plus machine-readable `ClaimBoundary` tables matching [`rust/THREAT_MODEL.md`](rust/THREAT_MODEL.md).
- **TypeScript FFI / WASM Rust core bridge ([`core/rust-bridge.ts`](core/rust-bridge.ts)):** build once with
  `bun scripts/build-rust-core.ts` (`loadNativeBridge` via `bun:ffi` or zero-`wasm-bindgen` `loadWasmBridge`). Returned
  proofs re-verify directly in TypeScript's `kernel/kernel.ts` (zero transport trust). Measured latency
  (`core/rust-bridge.test.ts`): `checkDocument` **8.36 ms → 2.62 ms**, prove suite (budget + uncapped + tokens + quota)
  **92.83 ms → 9.32 ms**, and `prove_bv` u32 `average` **17.11 ms** (safe, RUP-checked) / **0.27 ms** (overflow trap).

## Security policy candidates

`gdp-wired check src/handler.ts --security --no-propose` proposes authorization, tenant
write/read isolation, workflow-order, quota and ledger laws over the extracted names.
Candidates are **not accepted policy**: review the requirement and authentication boundary,
then state the intended law with the printed `gdp: law` comment. Broken candidates are shown,
not silently discarded. Requests remain arbitrary; concurrent laws use the existing `gdp: env`
isolation model. [`research/security/README.md`](research/security/README.md) documents the
public `gdp-wired/security` templates, their limits, and the pinned public-advisory recall protocol.
The initial real-code seed set is currently refused by the readers; this is not a claim of
security-vulnerability recall or universal handler support.

## Security checks in GitHub Actions

The existing Action can opt into the same review-required security candidates as the
CLI. Install the source language's toolchain and project dependencies first, as for
ordinary stated-law checks:

```yaml
- uses: actions/checkout@v5
- uses: monotykamary/gdp-wired@main
  with:
    paths: src/handlers.ts
    security: true
    args: --no-propose
```

`security` defaults to `false`; omitted, the Action's command and behavior are unchanged.
When `true`, it adds `--security`. The CLI labels candidates **NOT accepted policy** and
prints broken candidates for review. Candidates never change the exit code or fail the
build. To enforce a reviewed requirement, state it as a `gdp: law` comment in the source:
a broken stated law exits 1, while unreadable stated laws or unsupported security
extraction exit 2. This input does not authenticate caller-supplied identities or certify
a handler secure. `args` and the optional npm `version` input continue to work as before.

Dependency-layout limitation (also present without `security`): npm-exec can omit
TypeScript from its temporary package tree when it finds TypeScript in the caller's
project, leaving the temporary `gdp-wired` unable to import it. Install `gdp-wired` and
TypeScript together in one package tree, or use the standalone `gdp-wired-cli` when that
layout occurs. The clean-workspace Action fixture does not fix or waive this limitation.

[The Action fixture workflow](.github/workflows/security-action.yml) tests the candidate
package against a temporary Git repository: default mode, review-only candidates and an
expected failing stated law. Its sources are synthetic, not upstream findings.

## First proof in your language

The rules already in your code (Python, Ruby, Elixir, Java, Kotlin, Go, Rust, Swift, C, C++, TypeScript, Effect,
XState) are read with nothing to write: the language, the class or functions, and what other code is answered or left
out are inferred.

```sh
npx gdp-wired-cli check src/limiter.py     # or .rb .ex .java .kt .go .rs .swift .c .cpp .ts (Effect, XState), a Go package, a crate, a Swift package
```

It prints the rule in the code's names, checks it against the code by running both, and proposes laws from the rule's
own comparisons, each proven, broken (with the run, as calls of your code) or unknown, with the comment that states it.
State a law with one comment over the code's names; on the line above a method it is a law of that method's step:

```python
class Limiter:
    def __init__(self, limit: int):
        self.limit, self.used = limit, 0

    # gdp: law a counted hit adds its cost: result implies used == old(used) + cost
    # gdp: law used never passes the limit: used <= limit
    def hit(self, cost: int) -> bool:
        if cost <= 0 or self.used + cost > self.limit:
            return False
        self.used += cost
        return True
```

```
limiter.py: Limiter (Python)
  checked against the code: 2154 requests from the start, 400 from drawn states, 2 from the prover's witnesses, 3 of 3 branch arms
  the entry inferred: Limiter, the class whose public methods write its state (hit; the others read it)
  names (the code's, then the rule's):
    limit         state     limit_
    used          state     used
    limit         made with limit
    hit(cost)     request   cost
    hit() result  result    hit_result
  laws stated in the code:
    proven   a counted hit adds its cost  (limiter.py:5)
    broken   used never passes the limit  (limiter.py:6)
             used <= limit
             run: made with limit = -3
                  hit(cost=-3)
  laws proposed (nothing written; state one with the comment under it):
    proven   used is never negative
             # gdp: law used is never negative: used >= 0
    ...
```

From code, the same in every language: one import, the file (a path or a URL; a Go package or a Rust crate by any file
of it), a law. The class, service or machine is inferred (`{entry}` names one), and Effect and XState run on the
packages the file's own project has:

```ts
import {extractEffect, proveRule} from 'gdp-wired/effect'     // or extractPython from 'gdp-wired/extract-py', extract, ...
const x = extractEffect('./limiter.ts')
proveRule(x.rule!, [...x.invariants ?? [], x.rule!.law('never below zero', ({tokens}) => tokens.atLeast(0))])
```

A law comment is `#` or `//` as the language has it, or an annotation (`@GdpLaw`, `@gdp_law`, `#[doc = "gdp: law ..."]`).
Its expression reads the code's own names: fields after the step, `old(x)` before it, arguments by name, `result`,
`failed`, map lookups, `forall k in m: ...`. Anything it can't read is refused with the reason, never dropped.
Modelling choices go in a `gdp.toml` beside the code. Laws about two runs (secrets, tenant isolation, migrations),
durations and business days, and citing a law to a regulation's clause are covered in
[docs/law-comments.md](docs/law-comments.md).

The exit code is 1 when a stated law is broken and 2 when one couldn't be checked, so
`uses: monotykamary/gdp-wired@main` with `paths:` runs it in CI.

For C, opt-in safety checking (`// gdp: safety`, or `--safety`) proves there is no out-of-bounds table access, signed
overflow or division by zero in the functions it covers, and replays every failure under Clang's sanitizers. It names
exactly which functions it covered and which compiler, flags and headers the proof assumes, and it refuses anything
outside that: macros that reach into system headers, aliases, function pointers, and code it can't attribute. The full
list of premises is in [docs/FRONTENDS.md](docs/FRONTENDS.md#opt-in-c-safety-stage-1).

## Where it fits

<img src="https://raw.githubusercontent.com/monotykamary/gdp-wired/main/static/venn.svg" alt="What Lean, Bend and gdp-wired each cover, and where they overlap" width="640" />

Lean proves anything you write the proof for. Bend runs programs that carry their proofs. gdp-wired proves one kind of
claim, laws about stateful rules, with no proof to write, and hands every proof to Lean as a theorem. Where a proof needs
more than it decides, the proof is Lean's: a function you define and prove there, which the rule then uses.
[`docs/comparison.md`](docs/comparison.md) goes through each region, compares the three side by side, and measures them
on the same rules.

## What it proves

All of these are proven automatically, and each proof is also a Lean theorem.
[docs/what-it-proves.md](docs/what-it-proves.md) has the details and the example behind each.

| Claim | For example |
| --- | --- |
| Invariants | spend stays within the budget |
| Laws at every key of a map, set or list | no day passes its cap |
| Step laws, and laws over up to 64 steps in a row | a balance only goes down |
| Histories: sums and queries over a log | a sliding-window rate limit |
| Statecharts, and XState machines | every state reached or shown unreachable, none stuck |
| Ordering at any distance | a refund never follows a release |
| Liveness, including under fairness | every ticket issued is served |
| Refinement | the implementation behaves like a simpler spec |
| There exists | x is even |
| Two runs side by side | the secret never changes the answer; tenants are isolated |
| Functions known by their facts, and recurrences with your lemmas | a backoff delay never passes 64 |
| Runs that never end | pagination that accepts an empty page loops forever |
| Exact rationals | a fee split in decimals |
| Recursive datatypes, records and variants | a law over every list or tree, by induction |

When the prover alone doesn't get there, it searches: it looks for the lemmas and invariants a law needs, proves them,
and hands them back as source to paste. When a law is false, it finds a real run that breaks it, and shrinks that run
until every request matters.

**What it leaves to Lean or Bend.** Proofs it would have to invent (induction that needs a lemma nobody stated and the
search doesn't find, or arithmetic with products of unknowns beyond what it decides), and shipping an arbitrary
algorithm as its proved source. The full scope is in [docs/comparison.md](docs/comparison.md#gdp-wireds-scope-in-detail).

## Why you can trust a proof

A small kernel checks every ordinary prover proof; the prover that finds them is untrusted, and the kernel's twin in Lean is proven sound.
The separate, off-by-default [`gdp-wired/lean-aggregate`](docs/lean-aggregate.md) entry returns a different verdict: **checked in Lean, not by the kernel**.

| Part | Trusted? | What it does |
| --- | --- | --- |
| `kernel/kernel.ts`, `core/check.ts` | **Yes** | Turns a rule and its laws into goals, and checks a proof tree for each: case splits on linear facts, then a linear refutation at each leaf |
| `kernel/cyclic.ts` | **Yes** | Cyclic proofs: builds each node's goals (its own, and for each node it uses, that node's hypotheses and that the rank drops) and checks each tree with kernel.ts's check. Its twin is `lean-kernel/Cyclic.lean` (`cyclic_sound`), and `lean-kernel/Bridge.lean` carries a cyclic proof of a machine's law, a recurrence's lemmas or a fold's law back to the rule itself |
| `kernel/prove.ts`, `kernel/cdcl.ts` | No | Find the proof trees: case splits, and CDCL over a goal's atoms whose refutation is unfolded into a tree. If they're wrong, the kernel rejects the tree |
| `lean-kernel/` | Optional | The kernel's twin in Lean 4.37.1, every rule proven sound there with the standard axioms only. The exporter sends the kernel's real trees; tampered ones compute to false |
| `research/search/`, `research/synth/`, `research/hw/` | No | The GPU searches for breaking runs, and invariant and rank synthesis. Every hit is replayed or proven before it counts |
| `core/dsl.ts`, `core/compose.ts`, the runtimes | No | The builders and combinators compile to the kernel's plain values; the runtimes are held to a reference evaluator |

The untrusted parts are held to the trusted ones by the test suite:

- **Builders**: every law, step law, flag, update and decision in the examples is run again on concrete runs, its
  callback's answer computed by the builders' own arithmetic (each term carries its value beside its expression) against
  what the interpreter makes of the expression that was proven (`rule.crossCheck`, `crossCheckDecision`). A builder that
  writes a different expression than it means is caught, even where the kernel would still prove the law it wrote.
- **Encodings**: `fun.compare(reference)` and `rule.compare({init, step})` run the rule against the code it describes,
  on drawn and edge inputs (strings, decimals and choices as themselves), field by field.
- **Types**: strict TypeScript and a lint that denies warnings; every switch over operations is exhaustive, so a new
  operation fails to compile wherever it's missing.
- **Conformance**: random terms through every evaluator (interpreter, generated JavaScript, the kernel, the GPU search,
  Lean's own evaluator) against the reference one.
- **Examples**: every law proven and re-checked in Lean, every rule run at random, every broken variant broken by a real
  run.
- **Tampering and mutation**: broken proofs must be rejected; every one-operator change to the kernel is run against the
  tests, and the few that survive are equivalent (`kernel/MUTANTS.md`).
- **Fuzz**: the kernel never accepts a refutation of something that has a model.

## With gdp-ts

[gdp-ts](https://github.com/rauchg/gdp-ts) makes every call site present a proof that a check ran on exactly these
values, and trusts the module that performs the check. `gdp-wired/gdp` proves that check: the trusted module hands its
private prover to a `guard` (a function's condition) or a `gate` (a rule's flag), which proves the laws when the module
loads, refuses to load if one fails, and mints a proof only where the proven condition holds. gdp-ts then holds every
call site to it: the policy is proven, every caller is held to it, and Lean checks the proof again.

```ts
// proofs/can-set-protection.ts (trusted: the only module that can mint this proof)
import {defineProof, type Named, type Proof} from '@gdp-ts/core'
import {fun, no, oneOf} from 'gdp-wired'
import {guard} from 'gdp-wired/gdp'

const canSet = fun('can set password protection')
  .inputs({role: oneOf('owner', 'member', 'viewer', 'none'), plan: oneOf('free', 'pro', 'enterprise')})
  .returns(({role, plan}) => ({allow: role.is('owner').or(role.is('member')).and(plan.is('free').not())}))
const laws = [canSet.law('the free plan never has protection', ({plan}, out) => [plan.is('free'), out.allow], () => no)]

const CanSetProtection = defineProof('CanSetProtection') // not exported
export interface CanSetProtection<U, P> extends Proof<'CanSetProtection', [U, P]> {}
const mint = guard(CanSetProtection, canSet, 'allow', {laws}) // proven here, or the module doesn't load

export async function canSetProtection<U, P>(user: Named<U, UserId>, project: Named<P, ProjectId>): Promise<CanSetProtection<U, P> | null> {
  return mint({role: await db.role(user.value, project.value), plan: await db.plan(project.value)}, user, project)
}
```

A `gate` does the same for a rule with state: each request takes the rule's step, and a proof is minted when the step
takes the flag (a one-time token redeemed, a sign-in while the account is unlocked, an email within the hourly cap).
Requests outside what was proven (a failed `assume`, a history read out of order) mint nothing and leave the state as it
was. `examples/gdp.ts` runs gdp-ts's own example this way; `@gdp-ts/core` is an optional peer dependency.

## Writing laws

A rule declares its params, the request's inputs, its state and one step. Laws are callbacks over those names, typed,
so a law that reads a name the rule doesn't have is a compile error:

```ts
import {forall, nat, bool, proveSteps, rule} from 'gdp-wired'

const caps = rule('caps')
  .params({d: nat})
  .inputs({acct: nat, day: nat, ok: bool})
  .maps({Acct: 0, Day: 0})
  .flags(({ok, acct, day, d, Acct, Day}) => ({granted: ok.and(Acct.at(acct).lt(1), Day.at(day).lt(d))}))
  .step(({acct, day, granted, Acct, Day}) => ({Acct: Acct.bump(acct, granted), Day: Day.bump(day, granted)}))

const dayCap = caps.law('day cap', ({Day, d}) => forall(k => Day.at(k).atMost(d)))
const onlyUp = caps.stepLaw('no count goes down', ({Day}, after) => forall(k => Day.at(k).atMost(after.Day.at(k))))
proveSteps(caps, [dayCap], [onlyUp]) // {proven: true, checked: true}
```

[docs/writing-laws.md](docs/writing-laws.md) covers the rest: kinds (naturals, integers, decimals, strings, choices,
optional values, records and variants), maps, sets and lists, histories, recurrences and their lemmas, liveness, pure
functions and two-run laws, loops, the Lean export and composition.

## Numbers

On Modal CPUs (2 vCPU), generated JavaScript, the answers checked against the interpreter:

| Machine | 1k | 10k | 100k | 1M |
| --- | --- | --- | --- | --- |
| Per-key caps (`research/perf/grant-scale.ts`), requests | 0.3 ms | 2.5 ms | 29 ms | 267 ms |
| Window limit, pruned (`research/perf/window-scale.ts`), events | 0.8 ms | 3.1 ms | 16 ms | 136 ms |

Pruned, the window limit holds about 35 records whatever the event count; unpruned, each request scans every record kept
(76 ms at 10k events). The interpreter copies its maps each step (it's the reference, and searches branch from it):
1.6 s for 10k requests of the caps rule.

Measured against Bend and Lean on the same three rules ([`compare/`](compare/README.md)), gdp-wired's proofs are one
or two lines and check in 25–44 ms, against 74–117 lines of hand proof and 137–161 ms in Bend and 8–30 lines and
488–571 ms in Lean. Running each tool's proved code over 100,000 requests (whole command, Modal, 2 CPUs):

| | budget | caps | window |
| --- | --- | --- | --- |
| gdp-wired | 44 ms | 59 ms | 2.6 s |
| Bend | 92 s | 75 s | over 300 s |
| Lean | 8 ms | 205 ms | 8.7 s |

The proved Bend and Lean rules keep lists and scan them; gdp-wired runs maps and a log (unpruned in this window rule).
Lean, compiled natively, wins where the state stays small. Details in [`docs/comparison.md`](docs/comparison.md).

Proving and checking: a law over 64 steps proves in about 5 s, and Lean checks its theorem in 47 s (6 s by
`native_decide`); a law over 32 steps proves in about a second. What changed since the first release, and by how much:
[`CHANGELOG.md`](CHANGELOG.md).

## Layout

| Path | What |
| --- | --- |
| `core/` | Machines, the interpreter and JS compiler, the builders, composition (`compose.ts`), the linear solver and its checker, Houdini invariants, models, the first Lean export |
| `kernel/` | The trusted kernel and the untrusted prover, with soundness fuzz (`kernel.test.ts`, `history.test.ts`) |
| `rust/` | 10-crate Rust workspace twin (`gdp-wired-ir`, `gdp-wired-kernel` + `rup.rs`, `gdp-wired-interchange` + `gdp-wired-check`, `gdp-wired-solver` + `bv.rs`, `gdp-wired-discover`, `gdp-wired-workflows`, `gdp-wired-gdp`, `gdp-wired-macros`, `gdp-wired`, `gdp-wired-ffi`) and [`rust/THREAT_MODEL.md`](rust/THREAT_MODEL.md) |
| `lean-kernel/` | The kernel's Lean twin, its soundness proofs, and the exported trees |
| `examples/` | The builders at work: `domains/` (187 rules across 21 domains, each with laws and broken variants), one file per feature (`budget.ts`, `liveness.ts`, `lemmas.ts`, `invoices.ts`, ...), `readme.ts` and `guide.ts` (the docs' code, kept proven), and `jev-fabric/` (a Bend project's 59 proven laws, ported) |
| `docs/` | [RUST.md](docs/RUST.md) (Rust workspace, DSLs, zero-cost GDP, Beyond-Cedar, `unsafe` safety, BV RUP, prophecy borrows, `TrustReport`, TS FFI/WASM bridge), [what-it-proves.md](docs/what-it-proves.md), [writing-laws.md](docs/writing-laws.md) and [law-comments.md](docs/law-comments.md) (the reference behind this README), [ARCHITECTURE.md](docs/ARCHITECTURE.md) (the trust boundaries and what guards each), [FRONTENDS.md](docs/FRONTENDS.md) (how a language's reader plugs in), [xstate.md](docs/xstate.md) (XState machines and model-based testing with `@xstate/graph`), [minimize.md](docs/minimize.md) (shrinking refuting runs with `minimizeRun`), [interchange.md](docs/interchange.md) (certificates as JSON, for checkers in other languages), the [comparison](docs/comparison.md) with Bend, Lean, Cedar, CleverLang, Rattle, Kani, Verus, and Creusot |
| `compare/` | The same three rules in gdp-wired, Bend and plain Lean, checked and measured |
| `research/` | Everything around the library ([`research/README.md`](research/README.md)): the GPU searches (`search/`, `hw/`, `modal-gpu/`), invariant and rank synthesis (`synth/`), relational laws and guard synthesis (`next/`), bit-vector laws (`sat/`), the enumeration and benchmarks (`enum/`, `gpu/`, `perf/`), the first Lean checker (`lean/`) and the first prototype, the audit path (`audit/`) |
| `supercomputer/` | Everything above as jobs on instabox boxes through [supercomputer](https://github.com/monotykamary/supercomputer): `suite.json` is the regression suite, `setup.sh` the boxes' image |
| `scripts/` | The package build, the smoke test of the packed tarball, the Lean library generator, the diagram |
| `vendor/handwired` | [monotykamary/handwired](https://github.com/monotykamary/handwired), branch `u32-words`: Cheng Lou's Handwired with exact u32 word circuits and word stages in loop programs |
| `vendor/gdp-ts` | [rauchg/gdp-ts](https://github.com/rauchg/gdp-ts) |

The npm package is built from `core/`, `kernel/` and `lean-kernel/` alone; nothing in it imports `research/`.

## Running

The npm package is the library. Its entry points:

| Import | What |
| --- | --- |
| `gdp-wired` | The builders, `proveRule` and the other provers, `minimizeRun`, plus re-exports of the TypeScript workflow subpaths below |
| `gdp-wired/synth`, `gdp-wired/shield`, `gdp-wired/evolve`, `gdp-wired/inspect`, `gdp-wired/conflicts` | Guard synthesis (`synthesizeGuard`), runtime policy shields (`createShield`, `redTeam`), rule diffing & migration proofs (`diffRules`, `proveMigration`), hygiene audits & tight bounds (`auditRule`, `boundsOf`), and multi-rule conflict detection (`checkConflicts`) |
| `gdp-wired/contracts`, `gdp-wired/tables`, `gdp-wired/keyed-live`, `gdp-wired/quorum` | Modular assume-guarantee contracts (`contract`, `proveWithContracts`), relational tables & grouped aggregates (`relationalRule`, `table`, `sumBy`, `countBy`), per-key liveness (`leadsToForAll`), and quorum/BFT intersection theories (`quorum`, `quorumTheory`) |
| `gdp-wired/machine` | The runtimes: the interpreter, generated JavaScript, `search`, `searchAsync` |
| `gdp-wired/extract`, `gdp-wired/effect`, `gdp-wired/xstate` | Rules read from TypeScript, Effect services and XState machines (need `typescript`; Effect needs `effect`) |
| `gdp-wired/trace` | Offline JSONL trace conformance against a rule or chart (`conformTrace`, `gdp-wired conform`) |
| `gdp-wired/tla` | Zero-dep TLA+ emission (`toTla`) and optional untrusted Everystate (`checkWithEverystate`, `falsify*`, `conform*`, `replayEverystateTrace`) and TLA-ts (`checkWithTlaTs`, `replayTlaTsTrace`) integration |
| `gdp-wired/infer`, `gdp-wired/discover` | Invariants and lemmas nobody stated |
| `gdp-wired/compose`, `gdp-wired/minimize` | Composition; shrinking a breaking run |
| `gdp-wired/lean` | The Lean export |
| `gdp-wired/kernel`, `gdp-wired/prove`, `gdp-wired/check`, `gdp-wired/solver` | The kernel, the prover, the derivation checker and the solver |
| `gdp-wired/interchange` | Certificates as JSON; `npx -p gdp-wired gdp-wired-check cert.json` checks one with the kernel alone |

The examples, comparisons, Lean twin and standalone GPU benchmarks run from a clone with
[Bun](https://bun.sh); Lean 4.37.1 for `lean/` and `lean-kernel/`, and a WebGPU runtime for the GPU parts.

```sh
git clone --recursive https://github.com/monotykamary/gdp-wired && cd gdp-wired
bun examples/budget.ts
bun test core/compile.test.ts core/runtime.test.ts kernel/history.test.ts
cd kernel && bun run-kernel.ts && bun test kernel.test.ts
```

The whole suite runs on instabox boxes through [supercomputer](https://github.com/monotykamary/supercomputer)
([`supercomputer/README.md`](supercomputer/README.md)):

```sh
supercomputer run --jobs supercomputer/suite.json --out runs/sc/suite
```

Each directory's README has its own runs and results.

Releases: bump `version` in `package.json` and push to main; `.github/workflows/publish.yml` gates it and publishes it
with npm provenance.

## The skill

Coding agents can also consult the data-only [agent-consult MCP / library](docs/agent-consult.md):
`gdp-wired-agent-consult` exposes `prove`, `why_not`, `suggest`, `check_change`, and `status`
without importing project code. Checked model proofs are not native conformance; counted accounting remains provisional.

`npx skills add monotykamary/gdp-wired` installs a skill that guides coding agents (and people) through writing a rule
the way the code does it, stating its laws, reading a refused proof and handing a claim to Lean:

- [**Workflow & Track Selector**](skills/gdp-wired/SKILL.md#workflow): progressive-disclosure entry point routing TypeScript, Rust, and comment-extraction projects.
- [**Writing rules (TypeScript)**](skills/gdp-wired/references/writing-rules.md): kinds, maps, step and k-step laws, histories,
  liveness, decisions, two-run laws, loops.
- [**Rust native SDK**](skills/gdp-wired/references/rust-native.md): 10-crate workspace, `gdp_rule!`/`gdp_fun!`/`gdp_chart!`,
  provers, workflows, `PolicyShield`, `emit_rust`, and 0-byte `gdp-wired-gdp`.
- [**Frontier Rust & TS Bridge**](skills/gdp-wired/references/frontier-rust-and-bridge.md): Beyond-Cedar `authz`,
  `unsafe_safety`, BV SAT+RUP `prove_bv`, RustHornBelt prophecy `&mut` verification, `TrustReport`, and `core/rust-bridge.ts`.
- [**Reading verdicts**](skills/gdp-wired/references/reading-verdicts.md): a bug or a missing invariant, and what to
  change.
- [**Shipping**](skills/gdp-wired/references/shipping.md): running the proven rule, and holding existing code to it.
- [**The Lean handoff**](skills/gdp-wired/references/lean-handoff.md): exporting the proofs, and functions proven in Lean.
- [**Where it fits**](skills/gdp-wired/references/where-it-fits.md): gdp-wired, Cedar, CleverLang, Rattle, Kani, Verus,
  Creusot, Lean, Bend, Everystate, and TLA-ts.

## Credits

[gdp-ts](https://github.com/rauchg/gdp-ts) by Guillermo Rauch (Ghosts of Departed Proofs for TypeScript) is where the
audit path starts, and what `gdp-wired/gdp` mints proofs for; [Handwired](https://github.com/chenglou/handwired) by Cheng Lou is the circuit and GPU runtime this
builds on, through a fork; [Bend](https://github.com/bendlang/bend) is the language the laws were first written in,
and the yardstick for the benchmarks.

## License

MIT
