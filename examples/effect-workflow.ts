// First-class Effect Workflow verification (`gdp-wired/effect-workflow`, also re-exported on `gdp-wired/effect`):
//   1. Canonical `Activity` + LIFO compensation + `DurableClock` + `DurableDeferred` model & kernel-checked safety;
//   2. Crash-at-any-step two-run stuttering-product replay equivalence (`proveCrashReplayEquivalence`);
//   3. Deadlock-freedom liveness (`proveWorkflowLiveness`, checked by `Live.lean`);
//   4. Static replay-determinism auditing (`auditWorkflowSourceDeterminism`) & source extraction (`extractWorkflow`);
//   5. Safe in-flight workflow evolution (`proveWorkflowMigration`);
//   6. Proof-carrying `Activity` gate (`createWorkflowShield` + `@gdp-ts/core` `Proof`) & differential runtime
//      conformance (`workflowConforms`) on live Effect 4 (`effect/workflow`).
import {defineProof, name, type Proof} from '@gdp-ts/core'
import * as effect from 'effect'
import {Effect, Layer, Schema} from 'effect'
import * as workflow from 'effect/workflow'
import {Activity, DurableDeferred, Workflow, WorkflowEngine} from 'effect/workflow'
import {nat, rule, when} from '../core/dsl.ts'
import {
  auditWorkflowSourceDeterminism,
  createWorkflowShield,
  proveCrashReplayEquivalence,
  proveWorkflow,
  proveWorkflowLiveness,
  proveWorkflowMigration,
  workflowConforms,
  workflowRule,
} from '../core/effect-workflow.ts'

const PayoutApproved = defineProof('PayoutApproved')

export const payoutV1 = workflowRule({
  name: 'PayoutWorkflow',
  steps: [
    {kind: 'activity', name: 'reserve_funds', canFail: true, compensation: true, resourceAmount: 100},
    {kind: 'sleep', name: 'fraud_cooldown', durationMs: 250},
    {kind: 'await', name: 'compliance_approval', timeoutMs: 3000, onTimeout: 'compensate'},
    {kind: 'activity', name: 'wire_transfer', requiresGuard: true, irreversible: true, canFail: true},
  ],
})

export const payoutV2 = workflowRule({
  name: 'PayoutWorkflowV2',
  steps: [
    ...payoutV1.spec.steps,
    {kind: 'activity', name: 'emit_receipt'},
  ],
})

// Kernel-proved budget shield that mints a 0-byte `@gdp-ts/core` Proof before allowing a wire transfer.
const budgetRule = rule('wire-budget')
  .params({cap: nat})
  .inputs({amount: nat})
  .state({spent: 0})
  .flags(({cap, amount, spent}) => ({allow: amount.gt(0).and(spent.plus(amount).atMost(cap))}))
  .step(({amount, spent, allow}) => ({spent: when(allow, spent.plus(amount), spent)}))

const budgetLaw = budgetRule.law('spent never exceeds cap', ({spent, cap}) => spent.atMost(cap))

if (import.meta.main) {
  const results: [string, boolean, boolean][] = []

  // 1. Canonical safety + saga conservation
  const safe = proveWorkflow(payoutV1)
  results.push(['payout saga invariants & LIFO conservation proven', safe.proven && safe.checked, true])

  // 2. Crash-at-any-step two-run replay equivalence
  const eq = proveCrashReplayEquivalence(payoutV1)
  results.push(['crash-at-any-step two-run replay equivalence proven', eq.proven && eq.checked, true])

  // 3. Deadlock-freedom liveness
  const live = proveWorkflowLiveness(payoutV1)
  results.push(['bounded DurableDeferred + DurableClock deadlock-freedom proven', live.deadlockFree && live.checked, true])

  // 4. Safe in-flight v1 -> v2 evolution
  const mig = proveWorkflowMigration(payoutV1, payoutV2)
  results.push(['in-flight v1 -> v2 workflow migration proven safe', mig.safe && mig.checked, true])

  // 5. Static determinism audit catches Date.now() outside Activity.make
  const badAudit = auditWorkflowSourceDeterminism(`
    import { Effect, Schema } from 'effect'
    import { Activity, Workflow } from 'effect/workflow'
    const W = Workflow.make('Bad', { payload: { id: Schema.String }, idempotencyKey: ({ id }) => id })
    export const L = W.toLayer(Effect.fnUntraced(function* () {
      const ts = Date.now()
      yield* Activity.make({ name: 'a', execute: Effect.succeed(ts) })
    }))
  `)
  results.push(['static determinism audit rejects Date.now() outside Activity.make', badAudit.clean, false])

  // 6. Real differential conformance on Effect v4 (`effect/workflow`)
  const conf = await workflowConforms(payoutV1, {effect, workflow})
  results.push([`workflowConforms (Effect v4, ${conf.scenariosChecked} scenarios, ${conf.crashesReplayed} crash replays)`, conf.ok, true])

  // 7. Proof-carrying Activity gate running on Effect v4 WorkflowEngine.layerMemory
  const shield = createWorkflowShield(budgetRule, {laws: [budgetLaw], params: {cap: 500}})
  let wiresSent = 0
  function sendWire<A>(amount: number, _proof: Proof<'PayoutApproved', [A]>): number {
    wiresSent++
    return amount
  }

  const GatedPayout = Workflow.make('GatedPayout', {
    payload: {id: Schema.String, amount: Schema.Number},
    idempotencyKey: ({id}) => id,
    success: Schema.Number,
    error: Schema.String,
  })
  const Ready = DurableDeferred.make('ready')
  const GatedLayer = GatedPayout.toLayer(
    Effect.fnUntraced(function* (payload) {
      const sent = yield* name(payload.amount, namedAmount =>
        shield.gatedActivity({Effect, Activity}, PayoutApproved, {
          name: 'wire_transfer',
          flag: 'allow',
          input: {amount: payload.amount},
          about: [namedAmount],
          success: Schema.Number,
          execute: proof => Effect.sync(() => sendWire(payload.amount, proof)),
        }),
      )
      yield* DurableDeferred.await(Ready)
      return sent
    }),
  )

  const runGated = Effect.gen(function* () {
    const execId = yield* GatedPayout.execute({id: 'tx-1', amount: 300}, {discard: true})
    const tok = DurableDeferred.tokenFromExecutionId(Ready, {workflow: GatedPayout, executionId: execId})
    yield* DurableDeferred.succeed(Ready, {token: tok, value: undefined})
    return yield* GatedPayout.execute({id: 'tx-1', amount: 300})
  }).pipe(Effect.provide(GatedLayer.pipe(Layer.provideMerge(WorkflowEngine.layerMemory))))

  const sentVal = await Effect.runPromise(runGated)
  results.push(['proof-carrying gatedActivity executed once across replay & minted 0-byte Proof', sentVal === 300 && wiresSent === 1 && shield.values().spent === 300, true])

  for (const [label, got, want] of results) console.log(`${got === want ? 'ok  ' : 'FAIL'} ${label}: ${got}`)
  if (results.some(([, got, want]) => got !== want)) process.exit(1)
}
