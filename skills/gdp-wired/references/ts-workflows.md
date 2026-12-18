# TypeScript Workflows: Synthesis, Shields, Evolution, Audits & Agent-Consult

Read this when synthesizing guards, shipping a runtime policy shield, diffing or migrating rules, auditing rule hygiene or tight bounds, or calling `gdp-wired-agent-consult`.

All APIs below are exported from both `'gdp-wired'` and their dedicated subpaths, with zero runtime dependencies (and pure browser/worker support via `'gdp-wired/browser'`). Every proof is checked by the existing trusted kernel.

---

## 1. Guard synthesis & rule repair (`gdp-wired/synth`)

Derive the **weakest (most permissive) guard** for a named flag over allowed `reads` using Fourier–Motzkin projection, then verify the repaired rule through `proveSteps` and check tightness against relaxed guards.

```ts
import {min, nat, rule, synthesizeGuard, repairRule, when, yes} from 'gdp-wired'

const draft = rule('budget')
  .params({b: nat, m: nat})
  .inputs({c: nat})
  .state({s: 0})
  .flags(() => ({admit: yes}))
  .step(({m, c, s, admit}) => ({s: when(admit, s.plus(min(c, m)), s)}))

const bounded = draft.law('spend <= b + m', ({s, b, m}) => s.atMost(b.plus(m)))

// Guard cannot observe incoming cost `c` -> synthesizes `({s, b}) => s.atMost(b)`
const res = draft.synthesizeGuard('admit', [bounded], {reads: ['s', 'b', 'm']})
// res: { proven: true, checked: true, guardSource, rule, weakest: true, tightWitness }

// Or throw unless kernel-proven:
const safeRule = draft.repairGuard('admit', [bounded], {reads: ['s', 'b', 'm']})
// Standalone functions `synthesizeGuard(draft, ...)` and `repairRule(draft, ...)` are equivalent.
```

Also available: `synthesizeMachineGuard(machine, flag, laws, opts)` for data-only `Machine` ASTs, and `replaceFlag(rule, flag, cond)`.

---

## 2. Provable TypeScript runtime policy shields (`gdp-wired/shield`)

Turn a proven `Rule` into a fail-closed runtime gate with multi-flag routing, `@gdp-ts/core` proof minting, JSON-serializable state snapshots, `gdp-wired/trace`-compatible JSONL audit logs, and pre-deploy red-teaming.

```ts
import {defineProof, name} from '@gdp-ts/core'
import {createShield, redTeam, ShieldDenied} from 'gdp-wired/shield'
import {conformTrace} from 'gdp-wired/trace'

// Pre-deploy audit: returns { safe: true } or minimized counterexample attacks
const report = redTeam(policy, laws, stepLaws)

// Boot-time proof (throws Unproven if any law fails) — also available as `createShield(policy, ...)`
const shield = policy.shield({laws, stepLaws, params: {budget: 100}})

// Multi-flag enforcement & proof minting
shield.enforce('allowPay', {tool: 'pay', cost: 40, humanApproved: false}, () => { /* side effect */ })
const PayPermitted = defineProof('PayPermitted')
const proof = name({id: 'req-1'}, req => shield.mint(PayPermitted, 'allowPay', input, req))

// Persist/resume state as plain JSON & re-verify logs offline
const snap = shield.snapshot()
shield.restore(snap)
conformTrace(policy, shield.toTraceJsonl(), {laws: [...laws, ...stepLaws]})
```

---

## 3. Semantic rule diffing & live-state migration safety (`gdp-wired/evolve`)

Compare two revisions of a rule and verify live production state migrations before rollout.

```ts
import {diffRules, proveMigration} from 'gdp-wired/evolve'

// Classify behavioral delta on a decision flag ('equivalent' | 'strictly_tighter' | 'strictly_looser' | 'incomparable')
const diff = quotaV1.diff(quotaV2, {
  compare: 'allow',
  oldLaws: [v1Inv],
  stateMap: ({used, cap}) => ({remaining: cap.minus(used)}), // fully inferred, optional schema refactor mapping
})
// diff.newlyAllowed: { possible, proven, checked, witness? }
// diff.newlyDenied:  { possible, proven, checked, witness? }

// Prove: (1) v1 invariants hold, (2) migrate(s) lands in v2 invariants + preserves, (3) v2 invariants hold `{from: 'any'}`
const mig = proveMigration(quotaV1, quotaV2, {
  v1Laws: [v1Inv],
  v2Laws: [v2Inv],
  migrate: ({used, cap}) => ({remaining: cap.minus(used)}),
  preserves: ({used, cap}, next) => next.remaining.plus(used).eq(cap),
})
```

---

## 4. Rule hygiene audits & tight extremal bounds (`gdp-wired/inspect`)

Go beyond pass/fail verdicts to detect vacuous/dead logic and compute tight provable bounds.

```ts
import {auditRule, boundsOf} from 'gdp-wired/inspect'

// Kernel-checked hygiene audit: unsatisfiable pre/assume, dead/always-true flags, vacuous stepLaws, shadowed `if` arms
const audit = pricing.audit([capLaw], {stepLaws})
// audit: { clean, preUnsatisfiable, assumeUnsatisfiable, deadFlags, alwaysTrueFlags, vacuousStepLaws, shadowedArms }

// Compute tightest provable linear upper/lower bound over basis params + witness run achieving it
const bounds = budget.bounds(({s}) => s, {over: ({b, m}) => [b, m], direction: 'upper'})
// bounds.upper: { text: 'b + m', proven: true, checked: true, tight: true, tightWitness }
```

---

## 5. Consulting `gdp-wired-agent-consult` (MCP)

The data-only stdio MCP server (`gdp-wired-agent-consult`) accepts scalar natural and 1-key map `Machine` ASTs (including optional `step.flags` and `{op: 'flag', name}` conditions) under counted budgets:

| Tool | Use when | Key output |
|---|---|---|
| `prove` | Checking invariants + optional 1-step `stepLaws` | Only `proven && checked` is proven; returns `assumptions` + `escalation` hints |
| `why_not` | A law fails or needs a concrete counterexample | Shortest trace within reported finite depth/value bounds |
| `suggest` | Finding missing helper invariants or testing near-misses | Checked `inferLaws` support sets + bounded near-miss counterexamples |
| `check_change` | Comparing two revisions of one rule | `stillHold`, `newlyBroken` (with trace), `lostProof`, refinement check |
| `audit` | Checking rule hygiene before shipping | Kernel-proven `deadFlags`, `vacuousStepLaws`, `shadowedArms`, `preUnsatisfiable` |
| `bounds` | Discovering exact worst-case bounds | Kernel-proven linear `upper`/`lower` bound + `tightWitness` |
| `synthesize_guard` | Deriving a missing admission guard for a flag | Kernel-proven `guard` AST, `guardSource`, `weakest`, `tightWitness` |
| `check_conflicts` | Checking 2..8 rules across a codebase for conflicts | Schema/init, satisfiability, Owicki–Gries interference, cross-rule dead flags |
| `status` | Reading local checked evidence for an exact `(unit, revision)` | Observed process evidence only; never accepts caller-supplied labels |
| `check` | Running CLI extraction on server-configured trusted workspace roots | Disabled by default when no roots are configured |
