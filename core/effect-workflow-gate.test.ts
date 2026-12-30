// Durable-replay-safe Effect Workflow policy gates and 0-byte `@gdp-ts/core` Proof-carrying activities:
// integration + unit tests on BOTH Effect v4 (`effect@4.2.3` + `effect/workflow`) and Effect v3
// (`effect@3.22.6` + `@effect/workflow@0.19.1`).
import {describe, expect, test} from 'bun:test'
import {type Named, type Proof, defineProof, name} from '@gdp-ts/core'
import * as effect4 from 'effect'
import * as workflow4 from 'effect/workflow'
import {bool, nat, no, oneOf, rule, when, yes} from './dsl.ts'
import {gate} from './gdp.ts'
import {createShield} from './shield.ts'
import {
  Unproven,
  WorkflowShieldDenied,
  type WorkflowRuntime,
  createWorkflowShield,
  gatedActivity,
  isWorkflowShieldDenied,
  memoryShieldStore,
  shieldedActivity,
} from './effect-workflow-gate.ts'

// Load Effect v3 + `@effect/workflow@0.19.1` from the local fixture package so both use the same v3 Effect instance.
const effect3 = await import(
  new URL('../fixtures/effect3-workflow/node_modules/effect/dist/esm/index.js', import.meta.url).href
)
const workflow3 = await import(
  new URL('../fixtures/effect3-workflow/node_modules/@effect/workflow/dist/esm/index.js', import.meta.url).href
)

// --- Proven rule + proof-requiring sink -----------------------------------------------------------------------------

const PayAuthorized = defineProof('PayAuthorized')
interface PayAuthorized<P> extends Proof<'PayAuthorized', [P]> {}

type PaymentReq = {readonly orderId: string, readonly amount: number}

function makeBudgetPolicy(broken = false) {
  const policy = rule('workflow-payment-budget')
    .params({budget: nat})
    .inputs({
      op: oneOf('pay', 'approve'),
      amount: nat,
    })
    .state({spent: 0, approved: bool.from(false)})
    .flags(({op, amount, budget, spent, approved}) => ({
      allowPay: op.is('pay').and(approved, broken ? yes : spent.plus(amount).atMost(budget)),
      allowApprove: op.is('approve'),
    }))
    .step(({op, amount, spent, approved, allowPay}) => ({
      spent: when(allowPay, spent.plus(amount), spent),
      approved: when(op.is('approve'), yes, when(allowPay, no, approved)),
    }))

  const laws = [
    policy.law('never exceeds budget', ({spent, budget}) => spent.atMost(budget)),
  ]
  const stepLaws = [
    policy.stepLaw('payment consumes approval', ({approved, allowPay}, after) =>
      allowPay.implies(approved.and(after.approved.not())),
    ),
  ]
  return {policy, laws, stepLaws}
}

function makeSimpleCapPolicy() {
  const policy = rule('workflow-spend-cap')
    .params({cap: nat})
    .inputs({amount: nat})
    .state({spent: 0})
    .flags(({amount, cap, spent}) => ({
      allowSpend: spent.plus(amount).atMost(cap),
    }))
    .step(({amount, spent, allowSpend}) => ({
      spent: when(allowSpend, spent.plus(amount), spent),
    }))
  const laws = [
    policy.law('never exceeds cap', ({spent, cap}) => spent.atMost(cap)),
  ]
  return {policy, laws}
}

// Extract the typed failure error from an Effect v4 or v3 Exit.
function extractFailureError(exit: unknown): unknown {
  const e = exit as {_tag?: string, cause?: unknown}
  if (e._tag !== 'Failure' || !e.cause) return undefined
  // Effect v4 Cause has `reasons: [{ _tag: 'Fail', error }]`
  const c4 = e.cause as {reasons?: Array<{_tag?: string, error?: unknown}>}
  if (Array.isArray(c4.reasons)) {
    const fail = c4.reasons.find(r => r._tag === 'Fail')
    return fail?.error
  }
  // Effect v3 Cause has `_tag: 'Fail', error`
  const c3 = e.cause as {_tag?: string, error?: unknown}
  if (c3._tag === 'Fail') return c3.error
  return undefined
}

function extractDefect(exit: unknown): unknown {
  const e = exit as {_tag?: string, cause?: unknown}
  if (e._tag !== 'Failure' || !e.cause) return undefined
  const c4 = e.cause as {reasons?: Array<{_tag?: string, defect?: unknown}>}
  if (Array.isArray(c4.reasons)) {
    const die = c4.reasons.find(r => r._tag === 'Die')
    return die?.defect
  }
  const c3 = e.cause as {_tag?: string, defect?: unknown}
  if (c3._tag === 'Die') return c3.defect
  return undefined
}

// --- Version-agnostic Effect Workflow driver for v4 and v3 ----------------------------------------------------------

type EngineDriver = {
  readonly label: string
  readonly runtime: WorkflowRuntime
  readonly runtimeWithoutInstance: WorkflowRuntime
  readonly Effect: Record<string, any> // eslint-disable-line @typescript-eslint/no-explicit-any
  readonly Layer: Record<string, any> // eslint-disable-line @typescript-eslint/no-explicit-any
  readonly Schema: Record<string, any> // eslint-disable-line @typescript-eslint/no-explicit-any
  readonly Activity: Record<string, any> // eslint-disable-line @typescript-eslint/no-explicit-any
  readonly DurableDeferred: Record<string, any> // eslint-disable-line @typescript-eslint/no-explicit-any
  readonly WorkflowEngine: Record<string, any> // eslint-disable-line @typescript-eslint/no-explicit-any
  makeWorkflow(opts: {
    readonly name: string
    readonly payload: Record<string, unknown>
    readonly idempotencyKey: (payload: Record<string, any>) => string // eslint-disable-line @typescript-eslint/no-explicit-any
    readonly success?: unknown
    readonly error?: unknown
  }): Record<string, any> // eslint-disable-line @typescript-eslint/no-explicit-any
  waitForStatus(
    wf: Record<string, any>, // eslint-disable-line @typescript-eslint/no-explicit-any
    executionId: string,
    tag: 'Suspended' | 'Complete',
  ): any // eslint-disable-line @typescript-eslint/no-explicit-any
}

const v4Driver: EngineDriver = {
  label: 'Effect v4 (effect@4.2.3 + effect/workflow)',
  runtime: {
    Effect: effect4.Effect,
    Activity: workflow4.Activity,
    WorkflowInstance: workflow4.WorkflowEngine.WorkflowInstance,
  },
  runtimeWithoutInstance: {
    Effect: effect4.Effect,
    Activity: workflow4.Activity,
  },
  Effect: effect4.Effect,
  Layer: effect4.Layer,
  Schema: effect4.Schema,
  Activity: workflow4.Activity,
  DurableDeferred: workflow4.DurableDeferred,
  WorkflowEngine: workflow4.WorkflowEngine,
  makeWorkflow(opts) {
    return workflow4.Workflow.make(opts.name, {
      payload: opts.payload as never,
      idempotencyKey: opts.idempotencyKey as never,
      ...(opts.success !== undefined ? {success: opts.success as never} : {}),
      ...(opts.error !== undefined ? {error: opts.error as never} : {}),
    })
  },
  waitForStatus(wf, executionId, tag) {
    return wf.poll(executionId).pipe(
      effect4.Effect.repeat({
        until: (result: unknown) => {
          const opt = result as {_tag?: string, value?: {_tag?: string}}
          return opt._tag === 'Some' && opt.value?._tag === tag
        },
      }),
    )
  },
}

const v3Driver: EngineDriver = {
  label: 'Effect v3 (effect@3.22.6 + @effect/workflow@0.19.1)',
  runtime: {
    Effect: effect3.Effect,
    Activity: workflow3.Activity,
    WorkflowInstance: workflow3.WorkflowEngine.WorkflowInstance,
  },
  runtimeWithoutInstance: {
    Effect: effect3.Effect,
    Activity: workflow3.Activity,
  },
  Effect: effect3.Effect,
  Layer: effect3.Layer,
  Schema: effect3.Schema,
  Activity: workflow3.Activity,
  DurableDeferred: workflow3.DurableDeferred,
  WorkflowEngine: workflow3.WorkflowEngine,
  makeWorkflow(opts) {
    return workflow3.Workflow.make({
      name: opts.name,
      payload: opts.payload as never,
      idempotencyKey: opts.idempotencyKey as never,
      ...(opts.success !== undefined ? {success: opts.success as never} : {}),
      ...(opts.error !== undefined ? {error: opts.error as never} : {}),
    })
  },
  waitForStatus(wf, executionId, tag) {
    return wf.poll(executionId).pipe(
      effect3.Effect.repeat({
        until: (result: unknown) => {
          const res = result as {_tag?: string} | undefined
          return res !== undefined && res._tag === tag
        },
      }),
    )
  },
}

const DRIVERS: readonly EngineDriver[] = [v4Driver, v3Driver]

// --- Core unit tests (runtime-independent) --------------------------------------------------------------------------

describe('core/effect-workflow-gate: unit guarantees', () => {
  test('unproven rule throws Unproven eagerly at createWorkflowShield creation time (fail closed)', () => {
    const {policy, laws, stepLaws} = makeBudgetPolicy(true)
    expect(() =>
      createWorkflowShield(policy, {laws, stepLaws, params: {budget: 100}}),
    ).toThrow(Unproven)
  })

  test('memoryShieldStore serializes, clones defensively, restores, and rejects malformed JSON', () => {
    const {policy, laws} = makeSimpleCapPolicy()
    const shield = createShield(policy, {laws, params: {cap: 100}})
    const store = memoryShieldStore()
    expect(store.load()).toBeUndefined()
    expect(store.serialize()).toBe('null')

    shield.evaluate({amount: 35}, 'allowSpend')
    store.save({
      snapshot: shield.snapshot(),
      decisions: {'k1': {allowed: true, decision: 'allow'}},
    })

    // Defensive clone: mutating loaded object does not mutate store.
    const loaded = store.load()!
    loaded.snapshot.scalars.spent = 9999
    loaded.decisions.k1!.allowed = false
    expect(store.load()!.snapshot.scalars.spent).toBe(35)
    expect(store.load()!.decisions.k1!.allowed).toBe(true)

    // Serialize + restore into fresh store.
    const json = store.serialize()
    const restored = memoryShieldStore()
    restored.restore(json)
    expect(restored.load()).toEqual({
      snapshot: shield.snapshot(),
      decisions: {'k1': {allowed: true, decision: 'allow'}},
    })

    // Reject malformed payloads (fail closed).
    expect(() => restored.restore('{"bad":true}')).toThrow()
    expect(() => restored.restore('not-json')).toThrow()
    restored.restore('null')
    expect(restored.load()).toBeUndefined()
  })

  test('WorkflowShieldDenied and isWorkflowShieldDenied guard work cleanly', () => {
    const err = new WorkflowShieldDenied('charge', 'allowPay', 'deny', 'over budget', 'exec-1')
    expect(err).toBeInstanceOf(Error)
    expect(err).toBeInstanceOf(WorkflowShieldDenied)
    expect(err._tag).toBe('WorkflowShieldDenied')
    expect(err.name).toBe('WorkflowShieldDenied')
    expect(err.activity).toBe('charge')
    expect(err.flag).toBe('allowPay')
    expect(err.decision).toBe('deny')
    expect(err.detail).toBe('over budget')
    expect(err.executionId).toBe('exec-1')
    expect(isWorkflowShieldDenied(err)).toBe(true)
    expect(isWorkflowShieldDenied(new Error('other'))).toBe(false)
    expect(isWorkflowShieldDenied(null)).toBe(false)
  })
})

// --- Full Effect Workflow integration suite on BOTH Effect v4 and Effect v3 -----------------------------------------

for (const driver of DRIVERS) {
  describe(`core/effect-workflow-gate on ${driver.label}`, () => {
    const runWithLayer = <T>(
      wfLayer: any, // eslint-disable-line @typescript-eslint/no-explicit-any
      program: any, // eslint-disable-line @typescript-eslint/no-explicit-any
    ): Promise<T> => {
      const provided = program.pipe(
        driver.Effect.provide(
          wfLayer.pipe(driver.Layer.provideMerge(driver.WorkflowEngine.layerMemory)),
        ),
      )
      return driver.Effect.runPromise(provided) as Promise<T>
    }

    const runExitWithLayer = (
      wfLayer: any, // eslint-disable-line @typescript-eslint/no-explicit-any
      program: any, // eslint-disable-line @typescript-eslint/no-explicit-any
    ): Promise<unknown> => {
      const provided = program.pipe(
        driver.Effect.provide(
          wfLayer.pipe(driver.Layer.provideMerge(driver.WorkflowEngine.layerMemory)),
        ),
      )
      return driver.Effect.runPromiseExit(provided) as Promise<unknown>
    }

    test('1. allowed workflow executes proof-gated activity with valid 0-byte Proof, updates shield state, completes', async () => {
      const {policy, laws, stepLaws} = makeBudgetPolicy(false)
      const ws = createWorkflowShield(policy, {laws, stepLaws, params: {budget: 100}})

      const paidRecords: Array<{orderId: string, amount: number, proofKind: string}> = []

      // Proof-requiring sensitive sink: cannot be called without a typed `PayAuthorized<P>` proof!
      function chargeBank<P>(req: Named<P, PaymentReq>, proof: PayAuthorized<P>): number {
        paidRecords.push({
          orderId: req.value.orderId,
          amount: req.value.amount,
          proofKind: proof.kind,
        })
        return req.value.amount
      }

      const OrderWorkflow = driver.makeWorkflow({
        name: 'OrderPayAllowed',
        payload: {orderId: driver.Schema.String, amount: driver.Schema.Number},
        idempotencyKey: ({orderId}) => String(orderId),
        success: driver.Schema.Number,
      })

      const layer = OrderWorkflow.toLayer((payload: {orderId: string, amount: number}) =>
        driver.Effect.gen(function* () {
          // Step 1: record human approval through the workflow shield.
          yield* ws.activity(driver.runtime, {
            name: 'approve-payment',
            flag: 'allowApprove',
            input: {op: 'approve', amount: 0},
            execute: () => driver.Effect.void,
          })

          // Step 2: execute sensitive charge with a minted 0-byte `@gdp-ts/core` Proof.
          const charged: number = yield* name(
            {orderId: payload.orderId, amount: payload.amount} satisfies PaymentReq,
            req =>
              ws.gatedActivity(driver.runtime, PayAuthorized, {
                name: 'charge-payment',
                flag: 'allowPay',
                input: {op: 'pay', amount: payload.amount},
                about: [req],
                success: driver.Schema.Number,
                execute: (proof, ctx) => {
                  expect(proof.kind).toBe('PayAuthorized')
                  expect(ctx.decision.allowed).toBe(true)
                  expect(ctx.attempt).toBe(1)
                  expect(typeof ctx.executionId).toBe('string')
                  return driver.Effect.sync(() => chargeBank(req, proof))
                },
              }),
          )

          return charged
        }),
      )

      const result = await runWithLayer<number>(
        layer,
        OrderWorkflow.execute({orderId: 'ord-100', amount: 60}),
      )

      expect(result).toBe(60)
      expect(paidRecords).toEqual([{orderId: 'ord-100', amount: 60, proofKind: 'PayAuthorized'}])
      expect(ws.values().spent).toBe(60)
      expect(ws.values().approved).toBe(false)
    })

    test('2. denied workflow exceeding budget fails with WorkflowShieldDenied and side-effect counter stays 0', async () => {
      const {policy, laws, stepLaws} = makeBudgetPolicy(false)
      const ws = createWorkflowShield(policy, {laws, stepLaws, params: {budget: 50}})
      let sideEffects = 0

      function chargeBank<P>(req: Named<P, PaymentReq>, _proof: PayAuthorized<P>): number {
        sideEffects += 1
        return req.value.amount
      }

      const DeniedWorkflow = driver.makeWorkflow({
        name: 'OrderPayDenied',
        payload: {orderId: driver.Schema.String, amount: driver.Schema.Number},
        idempotencyKey: ({orderId}) => String(orderId),
        success: driver.Schema.Number,
      })

      const layer = DeniedWorkflow.toLayer((payload: {orderId: string, amount: number}) =>
        driver.Effect.gen(function* () {
          yield* ws.activity(driver.runtime, {
            name: 'approve-payment',
            flag: 'allowApprove',
            input: {op: 'approve', amount: 0},
            execute: () => driver.Effect.void,
          })

          return yield* name(
            {orderId: payload.orderId, amount: payload.amount} satisfies PaymentReq,
            req =>
              ws.gatedActivity(driver.runtime, PayAuthorized, {
                name: 'charge-payment',
                flag: 'allowPay',
                input: {op: 'pay', amount: payload.amount},
                about: [req],
                success: driver.Schema.Number,
                execute: proof => driver.Effect.sync(() => chargeBank(req, proof)),
              }),
          )
        }),
      )

      const exit = await runExitWithLayer(
        layer,
        DeniedWorkflow.execute({orderId: 'ord-over-budget', amount: 75}),
      )

      const err = extractFailureError(exit)
      expect(isWorkflowShieldDenied(err)).toBe(true)
      expect(err).toBeInstanceOf(WorkflowShieldDenied)
      if (isWorkflowShieldDenied(err)) {
        expect(err.activity).toBe('charge-payment')
        expect(err.flag).toBe('allowPay')
        expect(err.decision).toBe('deny')
        expect(typeof err.executionId).toBe('string')
        expect(err.event?.decision).toBe('deny')
      }
      expect(sideEffects).toBe(0)
      expect(ws.values().spent).toBe(0)
    })

    test('3. memoized replay across DurableDeferred.await does NOT double-step shield or double-execute activity', async () => {
      const {policy, laws} = makeSimpleCapPolicy()
      // Cap is 60: one spend of 40 succeeds, a double-step of 40+40=80 would violate cap & be denied!
      const shield = createShield(policy, {laws, params: {cap: 60}})
      let workflowRuns = 0
      let activityExecutions = 0

      const ApprovalDeferred = driver.DurableDeferred.make('manual-signoff', {
        success: driver.Schema.String,
      })

      const ReplayWorkflow = driver.makeWorkflow({
        name: 'ReplayMemoizedSpend',
        payload: {id: driver.Schema.String},
        idempotencyKey: ({id}) => String(id),
        success: driver.Schema.String,
      })

      const layer = ReplayWorkflow.toLayer(() =>
        driver.Effect.gen(function* () {
          workflowRuns += 1

          // Runs BEFORE suspension; on replay after DurableDeferred completes, WorkflowEngine memoizes this exit.
          const charged: number = yield* shieldedActivity(driver.runtimeWithoutInstance, {
            name: 'reserve-budget',
            shield,
            flag: 'allowSpend',
            input: {amount: 40},
            success: driver.Schema.Number,
            execute: ctx =>
              driver.Effect.sync(() => {
                activityExecutions += 1
                // Even without passing WorkflowInstance in runtime, Activity.idempotencyKey provides an executionId.
                expect(typeof ctx.executionId).toBe('string')
                return 40
              }),
          })

          // Suspend workflow until external signoff arrives, forcing a full top-to-bottom replay!
          const approver: string = yield* driver.DurableDeferred.await(ApprovalDeferred)
          return `${charged}:${approver}`
        }),
      )

      const result = await runWithLayer<string>(
        layer,
        driver.Effect.gen(function* () {
          const executionId: string = yield* ReplayWorkflow.execute(
            {id: 'replay-1'},
            {discard: true},
          )
          yield* driver.waitForStatus(ReplayWorkflow, executionId, 'Suspended')

          const token = driver.DurableDeferred.tokenFromExecutionId(ApprovalDeferred, {
            workflow: ReplayWorkflow,
            executionId,
          })
          yield* driver.DurableDeferred.succeed(ApprovalDeferred, {
            token,
            value: 'alice',
          })

          yield* driver.waitForStatus(ReplayWorkflow, executionId, 'Complete')
          return yield* ReplayWorkflow.execute({id: 'replay-1'})
        }),
      )

      expect(result).toBe('40:alice')
      expect(workflowRuns).toBeGreaterThanOrEqual(2) // Proves replay genuinely occurred!
      expect(activityExecutions).toBe(1) // Activity body ran ONCE.
      expect(shield.events.length).toBe(1) // Shield stepped ONCE.
      expect(shield.values().spent).toBe(40) // Budget spent ONCE, NOT 80!
    })

    test('4. crash-between-shield-and-activity-commit: DurableShieldStore idempotency + serialize/restore across fresh shield', async () => {
      const {policy, laws} = makeSimpleCapPolicy()
      // Cap is 50: charging 40 twice would exceed cap!
      const store1 = memoryShieldStore()
      const shield1 = createShield(policy, {laws, params: {cap: 50}})

      let attempt1Started = 0
      const CrashWorkflow1 = driver.makeWorkflow({
        name: 'CrashBeforeCommit',
        payload: {id: driver.Schema.String},
        idempotencyKey: ({id}) => String(id),
        success: driver.Schema.Number,
        error: driver.Schema.String,
      })

      const layer1 = CrashWorkflow1.toLayer(() =>
        shieldedActivity(driver.runtime, {
          name: 'charge-once',
          shield: shield1,
          store: store1,
          idempotencyKey: 'txn:crash-1:charge-once',
          flag: 'allowSpend',
          input: {amount: 40},
          success: driver.Schema.Number,
          error: driver.Schema.String,
          execute: () => {
            attempt1Started += 1
            // Simulate worker crash AFTER shield stepped & checkpointed to store, BEFORE activity exit committed!
            return driver.Effect.fail('worker-crashed-before-commit')
          },
        }),
      )

      const crashExit = await runExitWithLayer(
        layer1,
        CrashWorkflow1.execute({id: 'crash-1'}),
      )
      expect(extractFailureError(crashExit)).toBe('worker-crashed-before-commit')
      expect(attempt1Started).toBe(1)
      expect(shield1.values().spent).toBe(40)

      // Persist DurableShieldStore as plain JSON and restore into a brand-new process/store/shield instance!
      const serialized = store1.serialize()
      const store2 = memoryShieldStore()
      store2.restore(serialized)
      const ws2 = createWorkflowShield(policy, {laws, params: {cap: 50}, store: store2})
      expect(ws2.values().spent).toBe(40)

      let attempt2Executed = 0
      const RecoveryWorkflow = driver.makeWorkflow({
        name: 'CrashBeforeCommit',
        payload: {id: driver.Schema.String},
        idempotencyKey: ({id}) => String(id),
        success: driver.Schema.Number,
      })

      const layer2 = RecoveryWorkflow.toLayer(() =>
        name({orderId: 'crash-1', amount: 40} satisfies PaymentReq, req =>
          ws2.gatedActivity(driver.runtime, PayAuthorized, {
            name: 'charge-once',
            idempotencyKey: 'txn:crash-1:charge-once',
            flag: 'allowSpend',
            input: {amount: 40},
            about: [req],
            success: driver.Schema.Number,
            execute: (proof, ctx) => {
              attempt2Executed += 1
              expect(proof.kind).toBe('PayAuthorized')
              expect(ctx.decision.allowed).toBe(true)
              return driver.Effect.succeed(40)
            },
          }),
        ),
      )

      const recovered = await runWithLayer<number>(
        layer2,
        RecoveryWorkflow.execute({id: 'crash-1'}),
      )

      // Re-running with the same idempotency key replayed the stored allow decision,
      // re-minted the 0-byte Proof, did NOT double-spend quota, and left spent === 40!
      expect(recovered).toBe(40)
      expect(attempt2Executed).toBe(1)
      expect(ws2.values().spent).toBe(40)
      expect(ws2.events.length).toBe(0) // Fresh shield did NOT step again!

      // A NEW distinct charge of 20 (40 + 20 = 60 > 50) MUST now be denied (proving restored state is enforced!).
      const OverCapWorkflow = driver.makeWorkflow({
        name: 'SecondChargeOverCap',
        payload: {id: driver.Schema.String},
        idempotencyKey: ({id}) => String(id),
        success: driver.Schema.Number,
      })
      const layer3 = OverCapWorkflow.toLayer(() =>
        ws2.activity(driver.runtime, {
          name: 'second-charge',
          idempotencyKey: 'txn:crash-2:second-charge',
          flag: 'allowSpend',
          input: {amount: 20},
          success: driver.Schema.Number,
          execute: () => driver.Effect.succeed(20),
        }),
      )
      const deniedExit = await runExitWithLayer(
        layer3,
        OverCapWorkflow.execute({id: 'crash-2'}),
      )
      expect(isWorkflowShieldDenied(extractFailureError(deniedExit))).toBe(true)
      expect(ws2.values().spent).toBe(40)

      // Re-running that denied idempotency key replays the recorded denial WITHOUT double-stepping shield!
      const eventsBeforeDeniedReplay = ws2.events.length
      const DeniedReplayWorkflow = driver.makeWorkflow({
        name: 'SecondChargeOverCapReplay',
        payload: {id: driver.Schema.String},
        idempotencyKey: ({id}) => String(id),
        success: driver.Schema.Number,
      })
      const layer4 = DeniedReplayWorkflow.toLayer(() =>
        ws2.activity(driver.runtime, {
          name: 'second-charge',
          idempotencyKey: 'txn:crash-2:second-charge',
          flag: 'allowSpend',
          input: {amount: 20},
          success: driver.Schema.Number,
          execute: () => driver.Effect.succeed(20),
        }),
      )
      const deniedReplayExit = await runExitWithLayer(
        layer4,
        DeniedReplayWorkflow.execute({id: 'crash-2-replay'}),
      )
      expect(isWorkflowShieldDenied(extractFailureError(deniedReplayExit))).toBe(true)
      expect(ws2.events.length).toBe(eventsBeforeDeniedReplay)
    })

    test('5. gatedActivity Mode B works directly with core/gdp.ts Gate and preserves real defects', async () => {
      const {policy, laws} = makeSimpleCapPolicy()
      const spendGate = gate(PayAuthorized, policy, 'allowSpend', {laws, params: {cap: 30}})

      function sink<P>(req: Named<P, PaymentReq>, proof: PayAuthorized<P>): string {
        return `${req.value.orderId}:${proof.kind}:${req.value.amount}`
      }

      const GateWorkflow = driver.makeWorkflow({
        name: 'GdpGateWorkflow',
        payload: {orderId: driver.Schema.String, amount: driver.Schema.Number},
        idempotencyKey: ({orderId}) => String(orderId),
        success: driver.Schema.String,
      })

      const layer = GateWorkflow.toLayer((payload: {orderId: string, amount: number}) =>
        name({orderId: payload.orderId, amount: payload.amount} satisfies PaymentReq, req =>
          gatedActivity(driver.runtime, {
            name: 'gdp-gated-spend',
            gate: spendGate,
            flag: 'allowSpend',
            input: {amount: payload.amount},
            about: [req],
            success: driver.Schema.String,
            execute: proof => driver.Effect.sync(() => sink(req, proof)),
          }),
        ),
      )

      // First spend of 25 <= 30 succeeds with typed proof.
      const ok = await runWithLayer<string>(
        layer,
        GateWorkflow.execute({orderId: 'g-1', amount: 25}),
      )
      expect(ok).toBe('g-1:PayAuthorized:25')
      expect(spendGate.values().spent).toBe(25)

      // Second spend of 10 (25 + 10 = 35 > 30) is denied with WorkflowShieldDenied.
      const deniedExit = await runExitWithLayer(
        layer,
        GateWorkflow.execute({orderId: 'g-2', amount: 10}),
      )
      const deniedErr = extractFailureError(deniedExit)
      expect(isWorkflowShieldDenied(deniedErr)).toBe(true)
      if (isWorkflowShieldDenied(deniedErr)) {
        expect(deniedErr.activity).toBe('gdp-gated-spend')
        expect(deniedErr.flag).toBe('allowSpend')
        expect(deniedErr.decision).toBe('deny')
      }

      // Unrelated defect thrown inside execute is NOT swallowed by the denial codec.
      const {policy: p2, laws: l2} = makeSimpleCapPolicy()
      const s2 = createShield(p2, {laws: l2, params: {cap: 100}})
      const DefectWorkflow = driver.makeWorkflow({
        name: 'RealDefectWorkflow',
        payload: {id: driver.Schema.String},
        idempotencyKey: ({id}) => String(id),
      })
      const defectLayer = DefectWorkflow.toLayer(() =>
        shieldedActivity(driver.runtime, {
          name: 'boom',
          shield: s2,
          flag: 'allowSpend',
          input: {amount: 1},
          execute: () => driver.Effect.die('unexpected-boom'),
        }),
      )
      const defectExit = await runExitWithLayer(
        defectLayer,
        DefectWorkflow.execute({id: 'boom-1'}),
      )
      expect(extractFailureError(defectExit)).toBeUndefined()
      expect(extractDefect(defectExit)).toBe('unexpected-boom')
    })
  })
}
