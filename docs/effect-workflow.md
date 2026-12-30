# Effect Workflow verification (`gdp-wired/effect-workflow` & `gdp-wired/effect`)

First-class formal verification, static replay-determinism auditing, proof-carrying `Activity` gates, deadlock-freedom
liveness, and safe in-flight evolution for both:

- **Effect 4 (`effect/workflow`, tested on `effect@4.2.3`)**
- **Effect 3 (`@effect/workflow@0.19.1`, tested on `effect@3.22.6`)**

Effect remains completely optional: neither the compiled JavaScript nor the emitted `.d.ts` files import `effect` or
`@effect/workflow`.

---

## 1. Canonical Workflow Models & Saga Verification (`workflowRule`, `proveWorkflow`)

Model workflows built from `Activity.make` (memoized, guarded, irreversible, compensatable via
`Workflow.withCompensation`), `DurableClock.sleep`, and `DurableDeferred.await` (with optional clock timeouts), or
extract them directly from Effect v3/v4 TypeScript source via `extractWorkflow`:

```ts
import {
  proveCrashReplayEquivalence,
  proveWorkflow,
  proveWorkflowLiveness,
  workflowRule,
} from 'gdp-wired/effect-workflow'

const orderSaga = workflowRule({
  name: 'OrderCheckout',
  steps: [
    {kind: 'activity', name: 'reserve_inventory', canFail: true, compensation: true, resourceAmount: 10},
    {kind: 'activity', name: 'charge_card', requiresGuard: true, irreversible: true, canFail: true, compensation: true, resourceAmount: 25},
    {kind: 'sleep', name: 'fraud_cooldown', durationMs: 300},
    {kind: 'await', name: 'manual_review', timeoutMs: 5000, onTimeout: 'escalate'},
    {kind: 'activity', name: 'ship_order', irreversible: true, canFail: true},
  ],
})

proveWorkflow(orderSaga)                 // {proven: true, checked: true}
proveCrashReplayEquivalence(orderSaga)   // {proven: true, checked: true} (two-run stuttering product)
proveWorkflowLiveness(orderSaga)         // {deadlockFree: true, proven: true, checked: true} (Live.lean)
```

Canonical laws generated and kernel-checked automatically:
- **At-most-once execution across crashes:** `act_<name>_execs <= 1` and `act_<name>_execs == act_<name>_done`.
- **Irreversible guard safety:** guarded activities never fire without their guard holding.
- **Deferred gating:** no step after `DurableDeferred.await(d)` fires before `d` resolves.
- **Strict LIFO saga compensations & resource conservation:** compensations run at most once, only for completed
  activities, in strict reverse order, conserving net reserved resources to `0` on failure/rollback.
- **Crash-at-any-step replay equivalence:** builds a two-run stuttering product (`gdp-wired/relational`'s `twoRuns`)
  comparing a crash-capable workflow (which can crash at any `pc` and replay from `pc = 0`) against an uninterrupted
  workflow, proving inductively that all durable state, activity execution counts, compensations, and terminal outcomes
  are identical.

---

## 2. Static Replay-Determinism Audit (`auditWorkflowDeterminism`)

Audits Effect v4 (`effect/workflow`) and Effect v3 (`@effect/workflow` and subpaths) handlers before deploy:

```ts
import {auditWorkflowSourceDeterminism} from 'gdp-wired/effect-workflow'

const report = auditWorkflowSourceDeterminism(sourceCode)
if (!report.clean) {
  for (const v of report.violations) console.log(v.kind, v.location, v.callChain, v.message)
}
```

Checks:
- `clock-outside-activity`: `Date.now()`, `new Date()`, `Clock.*`, `Effect.sleep`, `DateTime.now*` outside `Activity.make`
- `nondeterminism-outside-activity`: `Math.random()`, `crypto.randomUUID()`, `Random.*` outside `Activity.make`
- `io-outside-activity`: `fetch`, `fs.*`, `process.env`, `HttpClient.*`, `FileSystem.*`, `Command.*` outside `Activity.make`
- `global-state-outside-activity`: outer-scoped variable/container/globalThis mutation outside `Activity.make`
- `service-outside-activity`: non-workflow services in `Effect<A, E, R>` outside `Activity.make`
- `nested-compensation`: `Workflow.withCompensation` nested inside `Activity.make({ execute })` (silently unsupported by Effect)
- `duplicate-durable-name` & `dynamic-durable-name`: duplicate or nondeterministic activity/clock/deferred names
- `nondeterministic-schedule`: `Clock` / `Date.now` / `Random` inside `Activity.retry({ schedule })` callbacks
- Follows local helper calls transitively (cycle-safe) with full `callChain` witnesses, while sandboxing effects inside
  `Activity.make({ execute })`.

---

## 3. Proof-Carrying `Activity` Gates (`createWorkflowShield`, `shieldedActivity`, `gatedActivity`)

Wrap sensitive `Activity.make` steps so they require a kernel-proved `PolicyShield` flag or a 0-byte `@gdp-ts/core`
`Proof` minted only when the proven rule admits the step:

```ts
import {defineProof, name} from '@gdp-ts/core'
import {Effect} from 'effect'
import {Activity} from 'effect/workflow'
import {createWorkflowShield} from 'gdp-wired/effect-workflow'

const Approved = defineProof('Approved')
const shield = createWorkflowShield(budgetRule, {laws: [budgetLaw], params: {cap: 500}})

const charge = name(amount, namedAmount =>
  shield.gatedActivity({Effect, Activity}, Approved, {
    name: 'charge_card',
    flag: 'allow',
    input: {amount},
    about: [namedAmount],
    execute: proof => Effect.sync(() => callStripe(amount, proof)),
  }),
)
```

Works identically with Effect v4 (`effect` + `effect/workflow`) and Effect v3 (`effect` + `@effect/workflow`):
- Policy evaluation runs strictly inside `Activity.make({ execute })`, so normal workflow replays reuse the memoized
  activity exit without double-stepping the shield.
- `DurableShieldStore` (`memoryShieldStore()` or a SQLite/Redis implementation using `.serialize()`/`.restore()`)
  checkpoints shield state + per-idempotency-key decisions so crashes between stepping the shield and committing the
  activity exit never double-spend quota.

---

## 4. Safe In-Flight Workflow Evolution (`proveWorkflowMigration`)

Verify upgrades while v1 workflows are parked on a `DurableClock` or `DurableDeferred`:

```ts
import {proveWorkflowMigration} from 'gdp-wired/effect-workflow'

const migration = proveWorkflowMigration(v1, v2, {compareFlag: 'active'})
// migration.journalCompatible: checks renamed/removed/reordered/inserted steps before suspension points
// migration.proven && migration.checked: proves every reachable v1 state lands inside v2's inductive invariants
```

---

## 5. Differential Runtime Conformance (`workflowConforms`)

Run the formal `WorkflowModel` beside real Effect v4 (`effect/workflow`) or Effect v3 (`@effect/workflow`) executions
with injected mid-workflow crashes, replays, compensations, guard denials, and timeouts:

```ts
import * as effect from 'effect'
import * as workflow from 'effect/workflow'
import {workflowConforms} from 'gdp-wired/effect-workflow'

const check = await workflowConforms(orderSaga, {effect, workflow})
// {ok: true, version: 'v4', scenariosChecked: 11, crashesReplayed: 5}
```
