// First-class `@effect/workflow` (Effect 3.22.6) and `effect/workflow` (Effect 4.2.3) verification tests:
// canonical durable-workflow models, crash-at-any-step two-run replay equivalence, deadlock-freedom liveness
// (`leadsTo` / `Live.lean`), safe in-flight migration (`proveMigration`), and differential runtime conformance
// (`workflowConforms`) on both Effect v4 and Effect v3.
import {describe, expect, test} from 'bun:test'
import * as effect4 from 'effect'
import * as workflow4 from 'effect/workflow'
import {
  WORKFLOW_STATUS,
  checkWorkflowJournalCompatibility,
  extractWorkflow,
  proveCrashReplayEquivalence,
  proveWorkflow,
  proveWorkflowLiveness,
  proveWorkflowMigration,
  workflowConforms,
  workflowRule,
} from './effect-workflow.ts'

// Load Effect v3 + `@effect/workflow@0.19.1` from the local fixture package so both share one Effect 3.22.6 instance.
const effect3 = await import(
  new URL('../fixtures/effect3-workflow/node_modules/effect/dist/esm/index.js', import.meta.url).href
)
const workflow3 = await import(
  new URL('../fixtures/effect3-workflow/node_modules/@effect/workflow/dist/esm/index.js', import.meta.url).href
)

const ORDER_SAGA = workflowRule({
  name: 'OrderCheckout',
  steps: [
    {kind: 'activity', name: 'reserve_inventory', canFail: true, compensation: true, resourceAmount: 10},
    {kind: 'activity', name: 'charge_card', requiresGuard: true, irreversible: true, canFail: true, compensation: true, resourceAmount: 25},
    {kind: 'sleep', name: 'fraud_cooldown', durationMs: 300},
    {kind: 'await', name: 'manual_review', timeoutMs: 5000, onTimeout: 'escalate'},
    {kind: 'activity', name: 'ship_order', irreversible: true, canFail: true},
  ],
})

const COMPENSATING_TIMEOUT_SAGA = workflowRule({
  name: 'EscrowRelease',
  steps: [
    {kind: 'activity', name: 'lock_funds', canFail: true, compensation: true, resourceAmount: 50},
    {kind: 'await', name: 'counterparty_sign', timeoutMs: 2000, onTimeout: 'compensate'},
    {kind: 'activity', name: 'settle_payout', irreversible: true, canFail: true},
  ],
})

describe('canonical workflow models & saga safety (proveWorkflow)', () => {
  test('proves at-most-once execution, guard safety, deferred gating, LIFO compensations, and resource conservation', () => {
    const res = proveWorkflow(ORDER_SAGA)
    expect(res.proven).toBe(true)
    expect(res.checked).toBe(true)
    expect(res.counterexample).toBeUndefined()
  }, 120_000)

  test('proves compensating-on-timeout saga conserves locked funds to zero on timeout or failure', () => {
    const res = proveWorkflow(COMPENSATING_TIMEOUT_SAGA)
    expect(res.proven).toBe(true)
    expect(res.checked).toBe(true)
  }, 120_000)

  test('refutes unmemoized activity that double-executes on crash+replay with minimized counterexample', () => {
    const broken = workflowRule({
      name: 'BrokenDoubleCharge',
      steps: [
        {kind: 'activity', name: 'charge_card', irreversible: true, unmemoized: true},
        {kind: 'sleep', name: 'wait_settlement', durationMs: 100},
      ],
    })
    const res = proveWorkflow(broken)
    expect(res.proven).toBe(false)
    expect(res.checked).toBe(false)
    expect(res.counterexample).toBeDefined()
    expect(res.counterexample!.trace.length).toBeGreaterThanOrEqual(2)
  }, 120_000)
})

describe('crash-at-any-step replay equivalence (two-run stuttering product)', () => {
  test('proves crash-capable OrderCheckout is inductively equivalent to uninterrupted execution', () => {
    const eq = proveCrashReplayEquivalence(ORDER_SAGA)
    expect(eq.proven).toBe(true)
    expect(eq.checked).toBe(true)
    expect(eq.singleRunVerdict.proven).toBe(true)
    expect(eq.twoRunVerdict.proven).toBe(true)
    expect(eq.twoRunVerdict.checked).toBe(true)
    expect(eq.counterexample).toBeUndefined()
  }, 120_000)

  test('proves crash-capable EscrowRelease is equivalent across arbitrary crashes during rollback', () => {
    const eq = proveCrashReplayEquivalence(COMPENSATING_TIMEOUT_SAGA)
    expect(eq.proven).toBe(true)
    expect(eq.checked).toBe(true)
  }, 120_000)

  test('refutes crash-replay equivalence when an activity is unmemoized', () => {
    const broken = workflowRule({
      name: 'UnmemoizedPayout',
      steps: [
        {kind: 'activity', name: 'send_payout', irreversible: true, unmemoized: true},
        {kind: 'activity', name: 'notify_user'},
      ],
    })
    const eq = proveCrashReplayEquivalence(broken)
    expect(eq.proven).toBe(false)
    expect(eq.checked).toBe(false)
    expect(eq.counterexample).toBeDefined()
  }, 120_000)
})

describe('deadlock-freedom liveness (leadsTo / Live.lean)', () => {
  test('proves bounded-timeout DurableDeferred + DurableClock workflow terminates without deadlock', () => {
    const live = proveWorkflowLiveness(ORDER_SAGA)
    expect(live.deadlockFree).toBe(true)
    expect(live.proven).toBe(true)
    expect(live.checked).toBe(true)
    expect(live.unboundedDeferreds).toEqual([])
  }, 120_000)

  test('proves timeout-to-compensate saga terminates without deadlock', () => {
    const live = proveWorkflowLiveness(COMPENSATING_TIMEOUT_SAGA)
    expect(live.deadlockFree).toBe(true)
    expect(live.proven).toBe(true)
    expect(live.checked).toBe(true)
  }, 120_000)

  test('catches deadlocking workflow with unbounded DurableDeferred and no timeout', () => {
    const deadlocking = workflowRule({
      name: 'UnboundedApproval',
      steps: [
        {kind: 'activity', name: 'prepare'},
        {kind: 'await', name: 'human_approval'},
        {kind: 'activity', name: 'execute_merge', irreversible: true},
      ],
    })
    const denied = proveWorkflowLiveness(deadlocking)
    expect(denied.deadlockFree).toBe(false)
    expect(denied.proven).toBe(false)
    expect(denied.unboundedDeferreds).toEqual(['human_approval'])

    // Under explicit fair external resolution assumption, liveness proves!
    const fair = proveWorkflowLiveness(deadlocking, {assumeFairResolution: true})
    expect(fair.deadlockFree).toBe(true)
    expect(fair.proven).toBe(true)
    expect(fair.checked).toBe(true)
  }, 120_000)
})

describe('safe in-flight workflow evolution (proveWorkflowMigration)', () => {
  const v1 = workflowRule({
    name: 'DeployPipelineV1',
    steps: [
      {kind: 'activity', name: 'build_artifact', canFail: true, compensation: true},
      {kind: 'await', name: 'qa_signoff', timeoutMs: 1000, onTimeout: 'escalate'},
      {kind: 'activity', name: 'promote_prod', irreversible: true},
    ],
  })

  test('proves safe evolution appending a post-suspension activity preserves all v2 invariants', () => {
    const v2 = workflowRule({
      name: 'DeployPipelineV2',
      steps: [
        {kind: 'activity', name: 'build_artifact', canFail: true, compensation: true},
        {kind: 'await', name: 'qa_signoff', timeoutMs: 1000, onTimeout: 'escalate'},
        {kind: 'activity', name: 'promote_prod', irreversible: true},
        {kind: 'activity', name: 'emit_audit_log'},
      ],
    })
    const res = proveWorkflowMigration(v1, v2, {compareFlag: 'active'})
    expect(res.journalCompatible).toBe(true)
    expect(res.journalIssues).toEqual([])
    expect(res.safe).toBe(true)
    expect(res.proven).toBe(true)
    expect(res.checked).toBe(true)
    expect(res.diff?.relation).toBe('equivalent')
  }, 120_000)

  test('rejects renaming an activity before an in-flight suspension point', () => {
    const v2Renamed = workflowRule({
      name: 'DeployPipelineV2Renamed',
      steps: [
        {kind: 'activity', name: 'compile_artifact', canFail: true, compensation: true},
        {kind: 'await', name: 'qa_signoff', timeoutMs: 1000, onTimeout: 'escalate'},
        {kind: 'activity', name: 'promote_prod', irreversible: true},
      ],
    })
    const res = proveWorkflowMigration(v1, v2Renamed)
    expect(res.safe).toBe(false)
    expect(res.journalCompatible).toBe(false)
    expect(res.journalIssues.some(i => i.kind === 'renamed-or-removed-step-before-suspension')).toBe(true)

    // With explicit journal key migration mapping, it proves safe!
    const migrated = proveWorkflowMigration(v1, v2Renamed, {
      renamedSteps: {build_artifact: 'compile_artifact'},
    })
    expect(migrated.safe).toBe(true)
    expect(migrated.proven).toBe(true)
    expect(migrated.checked).toBe(true)
  }, 120_000)

  test('rejects inserting a new activity before an active suspension point', () => {
    const v2Inserted = workflowRule({
      name: 'DeployPipelineV2Inserted',
      steps: [
        {kind: 'activity', name: 'build_artifact', canFail: true, compensation: true},
        {kind: 'activity', name: 'security_scan', irreversible: true},
        {kind: 'await', name: 'qa_signoff', timeoutMs: 1000, onTimeout: 'escalate'},
        {kind: 'activity', name: 'promote_prod', irreversible: true},
      ],
    })
    const issues = checkWorkflowJournalCompatibility(v1, v2Inserted)
    expect(issues.some(i => i.kind === 'inserted-step-before-suspension')).toBe(true)
    const res = proveWorkflowMigration(v1, v2Inserted)
    expect(res.safe).toBe(false)
  })

  test('rejects renaming the DurableDeferred wait point or dropping a pre-suspension compensation', () => {
    const v2BadDeferred = workflowRule({
      name: 'DeployPipelineV2BadDeferred',
      steps: [
        {kind: 'activity', name: 'build_artifact', canFail: true, compensation: true},
        {kind: 'await', name: 'vp_signoff', timeoutMs: 1000, onTimeout: 'escalate'},
        {kind: 'activity', name: 'promote_prod', irreversible: true},
      ],
    })
    expect(proveWorkflowMigration(v1, v2BadDeferred).journalIssues.some(i => i.kind === 'renamed-or-removed-suspension-point')).toBe(true)

    const v2DroppedComp = workflowRule({
      name: 'DeployPipelineV2DroppedComp',
      steps: [
        {kind: 'activity', name: 'build_artifact', canFail: true, compensation: false},
        {kind: 'await', name: 'qa_signoff', timeoutMs: 1000, onTimeout: 'escalate'},
        {kind: 'activity', name: 'promote_prod', irreversible: true},
      ],
    })
    expect(proveWorkflowMigration(v1, v2DroppedComp).journalIssues.some(i => i.kind === 'removed-compensation-for-completed-activity')).toBe(true)
  })
})

describe('differential runtime conformance (workflowConforms) on Effect v4 AND Effect v3', () => {
  test('OrderCheckout conforms to REAL Effect v4 (effect@4.2.3 effect/workflow) across happy path, crashes, failures, compensations & timeouts', async () => {
    const res = await workflowConforms(ORDER_SAGA, {effect: effect4, workflow: workflow4})
    expect(res.failure).toBeUndefined()
    expect(res.ok).toBe(true)
    expect(res.version).toBe('v4')
    expect(res.scenariosChecked).toBeGreaterThanOrEqual(8)
    expect(res.crashesReplayed).toBeGreaterThanOrEqual(4)
  }, 60_000)

  test('OrderCheckout conforms to REAL Effect v3 (effect@3.22.6 @effect/workflow@0.19.1) across happy path, crashes, failures, compensations & timeouts', async () => {
    const res = await workflowConforms(ORDER_SAGA, {effect: effect3, workflow: workflow3})
    expect(res.failure).toBeUndefined()
    expect(res.ok).toBe(true)
    expect(res.version).toBe('v3')
    expect(res.scenariosChecked).toBeGreaterThanOrEqual(8)
    expect(res.crashesReplayed).toBeGreaterThanOrEqual(4)
  }, 60_000)

  test('EscrowRelease compensating-on-timeout saga conforms on BOTH Effect v4 and Effect v3', async () => {
    for (const rt of [
      {effect: effect4, workflow: workflow4, expected: 'v4' as const},
      {effect: effect3, workflow: workflow3, expected: 'v3' as const},
    ]) {
      const res = await workflowConforms(COMPENSATING_TIMEOUT_SAGA, rt)
      expect(res.failure).toBeUndefined()
      expect(res.ok).toBe(true)
      expect(res.version).toBe(rt.expected)
    }
  }, 60_000)

  test('status constants match model decoding', () => {
    expect(WORKFLOW_STATUS.running).toBe(0)
    expect(WORKFLOW_STATUS.completed).toBe(2)
    expect(WORKFLOW_STATUS.compensated).toBe(3)
  })
})

describe('end-to-end source extraction (extractWorkflow) for Effect v4 and Effect v3', () => {
  const V4_SOURCE = `
import { Duration, Effect, Schema } from 'effect'
import { Activity, DurableClock, DurableDeferred, Workflow } from 'effect/workflow'

export const Approval = DurableDeferred.make('approval', { success: Schema.Boolean })

export const Payout = Workflow.make('Payout', {
  payload: { orderId: Schema.String },
  idempotencyKey: ({ orderId }) => orderId,
})

export const PayoutLayer = Payout.toLayer(Effect.fnUntraced(function* () {
  yield* Activity.make({
    name: 'reserve_funds',
    error: Schema.String,
    execute: Effect.sync(() => Date.now()),
  }).pipe(Payout.withCompensation(() => Effect.void))

  yield* DurableClock.sleep({ name: 'cooloff', duration: Duration.millis(500) })
  yield* DurableDeferred.await(Approval)

  yield* Activity.make({
    name: 'send_wire',
    execute: Effect.sync(() => Math.random()),
  })
}))
`

  const V3_SOURCE = `
import { Duration, Effect, Schema } from 'effect'
import { Activity, DurableClock, DurableDeferred, Workflow } from '@effect/workflow'

export const Approval = DurableDeferred.make('approval', { success: Schema.Boolean })

export const Payout = Workflow.make({
  name: 'Payout',
  payload: { orderId: Schema.String },
  idempotencyKey: ({ orderId }) => orderId,
})

export const PayoutLayer = Payout.toLayer(function* () {
  yield* Activity.make({
    name: 'reserve_funds',
    error: Schema.String,
    execute: Effect.sync(() => Date.now()),
  }).pipe(Workflow.withCompensation(() => Effect.void))

  yield* DurableClock.sleep({ name: 'cooloff', duration: Duration.millis(500) })
  yield* DurableDeferred.await(Approval)

  yield* Activity.make({
    name: 'send_wire',
    execute: Effect.sync(() => Math.random()),
  })
})
`

  test('extracts, proves safety, proves crash-replay equivalence, and proves liveness for real Effect v4 and v3 source', () => {
    for (const [label, src, version] of [['v4', V4_SOURCE, 'v4'], ['v3', V3_SOURCE, 'v3']] as const) {
      const ex = extractWorkflow(src, {
        file: `payout-${label}.ts`,
        irreversible: ['send_wire'],
        guarded: ['send_wire'],
        resourceAmounts: {reserve_funds: 100},
        deferredTimeouts: {approval: {timeoutMs: 3000, onTimeout: 'compensate'}},
      })
      expect(ex.ok).toBe(true)
      expect(ex.summary?.version).toBe(version)
      expect(ex.workflow).toBeDefined()
      expect(proveWorkflow(ex.workflow!).proven).toBe(true)
      expect(proveCrashReplayEquivalence(ex.workflow!).proven).toBe(true)
      expect(proveWorkflowLiveness(ex.workflow!).deadlockFree).toBe(true)
    }
  }, 180_000)

  test('refuses extraction by default when workflow handler has replay-breaking nondeterminism outside Activity.make', () => {
    const BAD_SOURCE = `
import { Effect, Schema } from 'effect'
import { Activity, Workflow } from 'effect/workflow'

const Broken = Workflow.make('Broken', {
  payload: { id: Schema.String },
  idempotencyKey: ({ id }) => id,
})

export const BrokenLayer = Broken.toLayer(Effect.fnUntraced(function* () {
  const now = Date.now()
  yield* Activity.make({ name: 'charge', execute: Effect.succeed(now) })
}))
`
    const ex = extractWorkflow(BAD_SOURCE, {file: 'broken.ts'})
    expect(ex.ok).toBe(false)
    expect(ex.workflow).toBeUndefined()
    expect(ex.refusals.some(r => r.what.includes('clock-outside-activity'))).toBe(true)
  })
})
