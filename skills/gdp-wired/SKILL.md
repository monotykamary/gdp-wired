---
name: gdp-wired
description: "Prove, synthesize, audit, diff, compose, and ship stateful rules in TypeScript with gdp-wired (an automatic kernel-checked prover with Lean 4 replay and zero proof files), or check laws in other languages via `npx gdp-wired-cli check`. Use when adding, changing, repairing, migrating, or auditing budgets, caps, quotas, rate limits, sliding windows, workflows, ledgers, relational tables, quorum/multisig protocols, AI-agent runtime policy shields, or access policies; when checking conflicting rules across a codebase; when code imports from 'gdp-wired' or uses XState, Effect, or gdp-ts; when consulting `gdp-wired-agent-consult`; or when deciding between gdp-wired, Lean, or Bend."
---

# gdp-wired

**In TypeScript the native API is the default, and the proven rule is what ships.** `npm install gdp-wired`; author rules with `rule()`, `fun()`, `chart()`, or `relationalRule()`; state laws with `.law`, `.stepLaw`, `.stepsLaw`, `.leadsTo`, `.leadsToForAll`, and `.decide`; prove with `proveRule`, `proveSteps`, and `proveLeadsTo` (`{from: 'any'}` wherever state is reloaded, requiring `proven && checked && !assumes`); synthesize missing guards (`r.synthesizeGuard` / `r.repairGuard`), audit hygiene/bounds (`r.audit`, `r.bounds`), diff/migrate versions (`r.diff`, `proveMigration`), check multi-rule conflicts (`checkConflicts`) or modular contracts (`contract`, `r.assumesContract`, `proveWithContracts`); and ship the proven rule directly (`rule.interpreter()`, `rule.compiled()`, `r.shield()`, `relationalRule.runtime()`, `emitRule()`, or `gdp-ts` `guard`/`gate`).

```ts
import {min, nat, proveRule, rule, when} from 'gdp-wired'
import {search} from 'gdp-wired/machine'

const budget = rule('budget')
  .params({b: nat, m: nat})
  .inputs({c: nat})
  .state({s: 0})
  .step(({b, m, c, s}) => ({s: when(s.lt(b), s.plus(min(c, m)), s)}))
const bounded = budget.law('spend stays within b + m', ({s, b, m}) => s.atMost(b.plus(m)))

proveRule(budget, [bounded]) // {proven: true, checked: true}

const uncapped = budget.step(({b, c, s}) => ({s: when(s.lt(b), s.plus(c), s)}))
proveRule(uncapped, [bounded]) // {proven: false, goal: '... @step', stuck: 'sat', witness: {...}}
search(uncapped.machine, bounded) // {params: {b: 1, m: 0}, trace: [{c: 2}]}
```

---

## Core workflow

1. **Write the rule as the code does it.** Declare params, inputs, state, maps/tables, flags, and one step (`rule`, `chart`, `fun`, `ratRule`, `relationalRule`). Use kinds (`nat`, `int`, `bool`, `oneOf`, `maybe`, `decimal(0..38)`, `str`, `record`, `variant`).
2. **State the laws a reviewer would ask about.** Invariants (`law`), 1-step/k-step laws (`stepLaw`, `stepsLaw`), liveness (`leadsTo`, `leadsToForAll`), request decisions (`decide`), and two-run laws (`noninterference`, `isolation`, `agreement`).
3. **Prove & audit.** Require `proven && checked`. Run `auditRule` to catch dead flags, vacuous triggers, or shadowed branches, and `boundsOf` to check whether bounds are tight.
4. **Read verdicts before editing.** `stuck: 'sat'` at `@step` means either a real bug (`search` / `minimizeRun` finds a breaking run) or a missing helper invariant (`inferLaws` / `discover`, or `synthesizeGuard` to derive the weakest missing guard). Never weaken a real requirement to make a proof pass.
5. **Check evolution & multi-rule interactions.** On rule changes, run `diffRules` and `proveMigration`. Across multiple rules sharing state or policies, run `checkConflicts` (Owicki–Gries interference, schema/init, satisfiability, decision diffs, cross-rule dead flags) or modular `contract` + `proveWithContracts`.
6. **Ship the proven rule & keep the broken variant.** Run `rule.interpreter()`, `rule.compiled()`, `createShield()`, `gdp-wired-cli emit`, or `gdp-ts` `guard`/`gate`, and keep a broken variant asserted to be refuted as a regression test.
7. **Escalate cleanly at the wall.** For custom functions past linear/degree-2/cyclic/datatype induction, use `recur` + `discover`, or hand off to Lean with statement-pinned `emitFactObligation` / `verifyFactProof` (`gdp-wired/lean-handoff`).

---

## Progressive disclosure: load only the reference you need

| Reference | Load when |
|---|---|
| [`references/writing-rules.md`](references/writing-rules.md) | Authoring rules: kinds, decimals, maps, sets, lists, histories, charts, XState, Effect, recurrences, datatypes, two-run laws, loops, TLA+/Everystate/TLA-ts. |
| [`references/ts-workflows.md`](references/ts-workflows.md) | Guard synthesis (`synthesizeGuard`, `repairRule`), runtime policy shields (`createShield`, `redTeam`), rule diffing & migrations (`diffRules`, `proveMigration`), hygiene audits & tight bounds (`auditRule`, `boundsOf`), and `gdp-wired-agent-consult` MCP tools. |
| [`references/multi-rule-and-tables.md`](references/multi-rule-and-tables.md) | Multi-rule conflict detection (`checkConflicts`), modular assume-guarantee contracts (`contract`, `proveWithContracts`), relational tables & grouped aggregates (`relationalRule`, `table`, `sumBy`, `countBy`), per-key liveness (`leadsToForAll`), and quorum/BFT theories (`quorum`, `quorumTheory`). |
| [`references/reading-verdicts.md`](references/reading-verdicts.md) | Interpreting `stuck: 'sat'`, `stuck: 'unknown'`, `assumes`, `found`, witnesses, and search results. |
| [`references/shipping.md`](references/shipping.md) | Shipping proven rules (`compiled`, `interpreter`, `emitRule`), encoding runtime values, `crossCheck`, `compare`, and offline `conformTrace`. |
| [`references/gdp-ts.md`](references/gdp-ts.md) | Minting `@gdp-ts/core` proofs from proven checks (`guard`, `gate`, `createShield().mint`). |
| [`references/lean-handoff.md`](references/lean-handoff.md) | Exporting proofs to Lean (`toLean`, `leanProject`), statement-pinned `.fns` discharge (`emitFactObligation`, `verifyFactProof`), and `recur`/`discover`. |
| [`references/where-it-fits.md`](references/where-it-fits.md) | Deciding whether a claim belongs to `gdp-wired`, Lean, Bend, Everystate, or TLA-ts. |

---

## Subpath map

| Import | Purpose |
|---|---|
| `gdp-wired` | Builders (`rule`, `fun`, `chart`, `loop`, `fold`), kinds, provers, plus re-exports of `emit`, `minimize`, `assumptions`, `synth`, `shield`, `evolve`, `contracts`, `tables`, `keyed-live`, `quorum`, `inspect`, `conflicts`. |
| `gdp-wired/synth` | `synthesizeGuard`, `repairRule`, `synthesizeMachineGuard`, `replaceFlag`, `projectLinear`. |
| `gdp-wired/shield` | `createShield`, `redTeam`, `ShieldDenied`, `serializeShieldState`, `deserializeShieldState`. |
| `gdp-wired/evolve` | `diffRules`, `proveMigration`. |
| `gdp-wired/contracts` | `contract`, `proveContract`, `proveWithContracts`. |
| `gdp-wired/tables` | `table`, `sumBy`, `countBy`, `relationalRule`. |
| `gdp-wired/keyed-live` | `leadsToForAll`, `proveLeadsToForAll`. |
| `gdp-wired/quorum` | `quorum`, `quorumTheory`, `proveQuorumPigeonhole`. |
| `gdp-wired/inspect` | `auditRule`, `auditMachine`, `boundsOf`, `boundsOfMachine`. |
| `gdp-wired/conflicts` | `checkConflicts`, `checkMachineConflicts`. |
| `gdp-wired/gdp` | `@gdp-ts/core` proof minting (`guard`, `gate`, `Unproven`). |
| `gdp-wired/compose`, `gdp-wired/relational` | `product`, `interleave`, `refinement`, `ghost`, `steps`; `noninterference`, `isolation`, `agreement`, `proveTwoRuns`. |
| `gdp-wired/infer`, `gdp-wired/discover`, `gdp-wired/cycles`, `gdp-wired/data`, `gdp-wired/rationals` | Invariant/lemma/cycle discovery, recursive datatypes, exact rationals. |
| `gdp-wired/trace`, `gdp-wired/tla`, `gdp-wired/xstate`, `gdp-wired/effect` | Offline JSONL trace conformance, TLA+/Everystate/TLA-ts companions, XState MBT, Effect services/schedules/Schema. |
| `gdp-wired/emit`, `gdp-wired/minimize`, `gdp-wired/browser`, `gdp-wired/worker` | Zero-dep TS emission, counterexample minimization, pure zero-dep browser & Web Worker core. |
| `gdp-wired/lean`, `gdp-wired/lean-handoff`, `gdp-wired/interchange` | Lean 4.34.0 export, statement-pinned `.fns` handoff, standalone JSON certificates (`gdp-wired-check`). |
| `gdp-wired/agent-consult` | Data-only stdio MCP server (`gdp-wired-agent-consult`: `prove`, `why_not`, `suggest`, `check_change`, `audit`, `bounds`, `synthesize_guard`, `check_conflicts`, `status`, `check`). |

## Other languages (when requested)

`npx gdp-wired-cli check <file|dir>` reads existing Python, Ruby, Elixir, Java, Kotlin, Go, Rust, Swift, C, C++, Solidity, or plain TypeScript code with `# gdp: law ...` / `// gdp: law ...` comments, checks extractions differentially against the real runtime, and supports `gdp: env` concurrency tags and `gdp.toml` configuration. Only use comment-extraction when working on non-TS code or explicitly asked; prefer the native TypeScript API above.
