---
name: gdp-wired
description: "Prove, synthesize, audit, diff, compose, and ship stateful rules in TypeScript or Rust with gdp-wired (an automatic zero-solver-trust kernel-checked prover with Lean 4 replay and zero proof files), or check laws in other languages via `npx gdp-wired-cli check`. Use when adding, changing, repairing, migrating, or auditing budgets, caps, quotas, rate limits, sliding windows, workflows, ledgers, relational tables, quorum/multisig protocols, AI-agent runtime policy shields, or Beyond-Cedar authorization hierarchies; when proving Rust proof-carrying `unsafe` (`GhostCell`, `FastRingBuffer`, `VerifiedSmallVec`, `VerifiedSlab`), Stage-1 bounds, exact 64-bit BV+RUP `unsafe`, inductive loops & struct/`MaybeUninit`/unwind safety, Stage-2 `rustc --emit=mir` single-allocation pointers, Owicki-Gries concurrent `unsafe` protocols, fixed-width BV SAT+RUP arithmetic, Rattle-style RustHornBelt `(now, fin)` prophecy `&mut` borrows, or emitting a build `TrustReport`; when checking multi-rule conflicts; when code imports `gdp-wired` (TS/Rust), XState, Effect, or `gdp-ts`; when consulting `gdp-wired-agent-consult`; or when deciding between gdp-wired, Cedar, CleverLang, Rattle, Kani, Verus, Creusot, Lean, or Bend."
---

# gdp-wired

Automatic, zero-solver-trust verification for stateful rules, authorization policies, and Rust safety properties. Every proof is independently checked by a small kernel (`kernel/kernel.ts` / `gdp-wired-kernel`, with Lean 4 replay); false laws return minimized counterexample runs.

## Choose your track

| Project / Task | Default Track | Load these references |
|---|---|---|
| **TypeScript / JS project** | Native TS API (`npm install gdp-wired`: `rule()`, `fun()`, `chart()`, `relationalRule()`, `createShield()`, optional ~10× faster Rust FFI/WASM engine via `core/rust-bridge.ts`). | **TypeScript native** + **Shared** only. (Add `frontier-rust-and-bridge.md` if using `core/rust-bridge.ts`.) |
| **Rust project** | Native Rust crates (`gdp-wired`: `gdp_rule!`, `gdp_fun!`, `gdp_chart!`, `#[derive(GdpChoice)]`, 0-byte `gdp-wired-gdp` `Named`/`Proof`/`GhostCell`/`Guard`/`Gate`, `PolicyShield`, `emit_rust`, `authz`, full-stack `unsafe` verification, `prove_bv`, `verify_prophecy_rust`, `TrustReport`). | **Rust native & Frontier** + **Shared** only. Skip TS-only references. |
| **Existing Python, Go, Ruby, Elixir, Java, Kotlin, Swift, C, C++, Solidity** (or unmigrated TS/Rust) | Comment-law extraction: `npx gdp-wired-cli check <file\|dir>` with `# gdp: law ...` / `// gdp: law ...`, differential runtime check, `gdp: env`, `gdp.toml`. | `reading-verdicts.md` and `where-it-fits.md` only. |

## Quickstart

**TypeScript** (`npm install gdp-wired`):

```ts
import {min, nat, proveRule, rule, when} from 'gdp-wired'
import {search} from 'gdp-wired/machine'

const budget = rule('budget')
  .params({b: nat, m: nat}).inputs({c: nat}).state({s: 0})
  .step(({b, m, c, s}) => ({s: when(s.lt(b), s.plus(min(c, m)), s)}))
const bounded = budget.law('spend stays within b + m', ({s, b, m}) => s.atMost(b.plus(m)))

proveRule(budget, [bounded]) // {proven: true, checked: true}
// Break it (drop `min(c, m)`) -> search(uncapped.machine, bounded) => {params: {b: 1, m: 0}, trace: [{c: 2}]}
```

**Rust** (`use gdp_wired::prelude::*;`):

```rust
gdp_rule! {
    crate = ::gdp_wired::ir; // omit if `gdp-wired-ir` is a direct Cargo dependency
    pub rule Budget {
        params { b: Nat, m: Nat } inputs { c: Nat } state { s: Nat = 0 }
        flags  { admit = s < b; }
        step   { s = if flag::admit { s + min(c, m) } else { s }; }
        law bounded("spend stays within b + m") { s <= b + m }
    }
}
let v = prove_rule(&Budget::machine(), &Budget::laws());
assert!(v.proven && v.checked);
```

## Workflow

1. **Model the rule directly.** Author params, inputs, state, maps/tables, flags, and one step (`rule`/`fun`/`chart`/`relationalRule` in TS; `gdp_rule!`/`gdp_fun!`/`gdp_chart!`/`RuleBuilder` in Rust).
2. **State reviewer-grade laws.** Invariants (`law`), 1-step/k-step transitions (`stepLaw`/`step_law`), liveness (`leadsTo`/`prove_liveness`), decisions, and two-run noninterference.
3. **Prove, audit, and check bounds.** Require `proven && checked` (and no untrusted `assumes`). Run `auditRule`/`audit_rule` (dead flags, vacuous triggers, shadowed arms) and `boundsOf`/`bounds_of`.
4. **Diagnose before editing.** On `stuck: 'sat'` at `@step`, run `search` + `minimizeRun`/`minimize_run` to confirm a real bug, or `inferLaws`/`infer_laws`, `prove_rule_auto`, `prove_k_induction`, or `synthesizeGuard`/`synthesize_guard` for missing invariants/guards. Never weaken a real requirement to make a proof pass.
5. **Verify evolution & composition.** Use `diffRules`/`diff_rules`, `proveMigration`/`prove_migration`, `checkConflicts`/`check_conflicts` (Owicki–Gries interference), and modular `contract`/`proveWithContracts`/`prove_with_contracts`.
6. **Ship the proven rule & keep a broken regression test.** Ship via compiled/interpreter runtimes, `createShield`/`PolicyShield`, `emitRule`/`emit_rust`, or `guard`/`gate` (`gdp-ts` / 0-byte `gdp-wired-gdp`), and assert a broken variant is refuted.
7. **Escalate cleanly at the wall.** Hand deep induction or nonlinear arithmetic to Lean 4 via `lean-handoff.md` (`emitFactObligation`/`verifyFactProof`).

## Progressive disclosure: load only the reference you need

### TypeScript native

| Reference | Load when |
|---|---|
| [`references/writing-rules.md`](references/writing-rules.md) | Authoring TS rules: kinds, decimals, maps, sets, lists, histories, charts, XState, Effect, recurrences, datatypes, two-run laws, loops, TLA+/Everystate/TLA-ts. |
| [`references/ts-workflows.md`](references/ts-workflows.md) | TS guard synthesis (`synthesizeGuard`, `repairRule`), `createShield`/`redTeam`, `diffRules`/`proveMigration`, `auditRule`/`boundsOf`, and `gdp-wired-agent-consult` MCP. |
| [`references/multi-rule-and-tables.md`](references/multi-rule-and-tables.md) | TS `checkConflicts`, modular `contract`/`proveWithContracts`, `relationalRule`/`table`/`sumBy`/`countBy`, `leadsToForAll`, and `quorum`/`quorumTheory`. |
| [`references/gdp-ts.md`](references/gdp-ts.md) | Minting `@gdp-ts/core` proofs from proven TS checks (`guard`, `gate`, `createShield().mint`). |
| [`references/shipping.md`](references/shipping.md) | Shipping TS rules (`compiled`, `interpreter`, `emitRule`), runtime encoding, `crossCheck`, `compare`, and offline `conformTrace`. |

### Rust native & Frontier

| Reference | Load when |
|---|---|
| [`references/rust-native.md`](references/rust-native.md) | Rust 10-crate workspace, `Cargo.toml` prod/dev split, `gdp_rule!`/`gdp_fun!`/`gdp_chart!`/`#[derive(GdpChoice)]`/`RuleBuilder`, provers, discovery, workflows, `PolicyShield`, `emit_rust`, `gdp-wired-check`, and 0-byte `gdp-wired-gdp` (`Named`/`Proof`/`GhostCell`/`Guard`/`Gate`). |
| [`references/frontier-rust-and-bridge.md`](references/frontier-rust-and-bridge.md) | Beyond-Cedar `authz` hierarchies, full-stack Rust `unsafe` verification (`GhostCell`, `fast_primitives`, Stage-1 `check_rust_safety`, 64-bit BV+RUP `unsafe_bv`, inductive loops & struct/`MaybeUninit`/unwind `unsafe_loops_and_structs`, Stage-2 `rustc --emit=mir` `unsafe_mir`, Owicki–Gries `unsafe_concurrency`), BV SAT+RUP `prove_bv`, RustHornBelt `(now, fin)` prophecy `&mut` verification (`verify_prophecy_rust`), `TrustReport`/`ClaimBoundary`, TS `core/rust-bridge.ts` (native FFI & WASM), and Prism Forge + `cargo-portable` builds. |

### Shared / Verification / Escalation

| Reference | Load when |
|---|---|
| [`references/reading-verdicts.md`](references/reading-verdicts.md) | Interpreting `stuck: 'sat'`, `stuck: 'unknown'`, `assumes`, witnesses, and counterexample search results. |
| [`references/lean-handoff.md`](references/lean-handoff.md) | Exporting proofs to Lean 4 (`toLean`, `leanProject`), statement-pinned `.fns` discharge (`emitFactObligation`, `verifyFactProof`), and `recur`/`discover`. |
| [`references/where-it-fits.md`](references/where-it-fits.md) | Deciding between `gdp-wired`, Cedar, CleverLang, Rattle, Kani, Verus, Creusot, Lean 4, Bend, Everystate, and TLA-ts (including `unsafe` Rust boundaries). |

## CLI, MCP & cross-checking notes

- **TS subpath shortcut:** `gdp-wired` re-exports core builders, provers, and workflow subpaths (`synth`, `shield`, `evolve`, `contracts`, `tables`, `keyed-live`, `quorum`, `inspect`, `conflicts`); specialized imports live at `gdp-wired/{machine,gdp,compose,relational,infer,discover,cycles,data,rationals,trace,tla,xstate,effect,emit,minimize,browser,worker,lean,lean-handoff,interchange,agent-consult}`.
- **Agent consult MCP:** `gdp-wired-agent-consult` exposes data-only stdio tools (`prove`, `why_not`, `suggest`, `check_change`, `audit`, `bounds`, `synthesize_guard`, `check_conflicts`, `status`, `check`).
- **Standalone checker:** `gdp-wired-check [--json] [--goals <out.json>] <cert.json>` (both TS and Rust binary) verifies v1.0/v1.1 JSON certificates with zero solver code.
