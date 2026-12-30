import {describe, expect, test} from 'bun:test'
import {
  auditWorkflowDeterminism,
  auditWorkflowSourceDeterminism,
  inspectWorkflowSource,
} from './effect-workflow-audit.ts'

describe('core/effect-workflow-audit: Effect Workflow Determinism & Replay-Safety Auditor', () => {
  test('clean Effect v4 workflow with IO/clock/nondet inside Activity.make passes and extracts full topology', () => {
    const code = `
      import { Effect, Exit, Schema, Schedule } from 'effect'
      import { Activity, DurableClock, DurableDeferred, Workflow } from 'effect/workflow'

      const OrderWorkflow = Workflow.make('OrderFulfillment', {
        payload: { orderId: Schema.String, amount: Schema.Number },
        idempotencyKey: ({ orderId }) => orderId,
      })

      export const OrderLayer = OrderWorkflow.toLayer(
        Effect.fnUntraced(function* (payload) {
          yield* Effect.log('starting order', payload.orderId)
          const total = Math.round(payload.amount * 100) / 100
          const fixedDate = new Date(1700000000000).toISOString()

          const receipt = yield* Activity.make({
            name: 'charge-card',
            success: Schema.String,
            error: Schema.String,
            execute: Effect.gen(function* () {
              const now = Date.now()
              const nonce = Math.random()
              const id = crypto.randomUUID()
              const apiKey = process.env.STRIPE_KEY
              const res = yield* Effect.promise(() => fetch('https://pay.example/charge', {
                headers: { authorization: String(apiKey) },
              }))
              return \`\${now}-\${nonce}-\${id}-\${res.status}-\${total}-\${fixedDate}\`
            }),
          }).pipe(
            Activity.retry({ times: 3, schedule: Schedule.exponential('1 second') }),
            OrderWorkflow.withCompensation((txId, _cause) =>
              Activity.make({
                name: 'refund-card',
                execute: Effect.promise(() => fetch(\`https://pay.example/refund/\${txId}\`)),
              }),
            ),
          )

          yield* DurableClock.sleep({ name: 'fraud-cooldown', duration: '10 seconds' })

          const approval = DurableDeferred.make('manager-approval', { success: Schema.Boolean })
          const approved = yield* DurableDeferred.await(approval)

          return { receipt, approved }
        }),
      )
    `

    const report = auditWorkflowSourceDeterminism(code)
    expect(report.clean).toBe(true)
    expect(report.violations).toEqual([])
    expect(report.workflows).toHaveLength(1)

    const wf = report.workflows[0]!
    expect(wf.workflow).toBe('OrderFulfillment')
    expect(wf.version).toBe('v4')
    expect(wf.activities).toEqual(['charge-card'])
    expect(wf.clocks).toEqual(['fraud-cooldown'])
    expect(wf.deferreds).toEqual(['manager-approval'])
    expect(wf.compensations).toEqual(['refund-card'])
    expect(wf.steps).toHaveLength(3)

    expect(wf.steps[0]).toMatchObject({
      kind: 'activity',
      name: 'charge-card',
      canFail: true,
      hasCompensation: true,
      compensationName: 'refund-card',
      retryTimes: 3,
    })
    expect(wf.steps[1]).toMatchObject({
      kind: 'sleep',
      name: 'fraud-cooldown',
      durationMs: 10_000,
    })
    expect(wf.steps[2]).toMatchObject({
      kind: 'await',
      name: 'manager-approval',
    })

    // inspectWorkflowSource convenience wrapper returns the same summaries
    const inspected = inspectWorkflowSource({'order.ts': code})
    expect(inspected).toHaveLength(1)
    expect(inspected[0]!.workflow).toBe('OrderFulfillment')
    expect(inspected[0]!.steps).toHaveLength(3)
  })

  test('clean Effect v3 workflows (@effect/workflow root and subpath imports) pass with version v3', () => {
    const v3Root = `
      import { Effect, Schema } from 'effect'
      import { Activity, DurableClock, DurableDeferred, Workflow } from '@effect/workflow'

      const EmailWorkflow = Workflow.make({
        name: 'SendEmail',
        payload: { to: Schema.String },
        idempotencyKey: ({ to }) => to,
      })

      export const EmailLayer = EmailWorkflow.toLayer((payload) =>
        Effect.gen(function* () {
          yield* Activity.make({
            name: 'send-welcome',
            execute: Effect.promise(() => fetch(\`https://mail.example/\${payload.to}\`)),
          }).pipe(
            Workflow.withCompensation(() => Effect.log('compensate email')),
          )
          yield* DurableClock.sleep({ name: 'followup-delay', duration: '5 minutes' })
          yield* DurableDeferred.await(DurableDeferred.make('delivery-webhook'))
        }),
      )
    `

    const v3Subpaths = `
      import * as Effect from 'effect/Effect'
      import * as Schema from 'effect/Schema'
      import * as Workflow from '@effect/workflow/Workflow'
      import * as Activity from '@effect/workflow/Activity'
      import * as DurableClock from '@effect/workflow/DurableClock'
      import * as DurableDeferred from '@effect/workflow/DurableDeferred'
      import * as WorkflowEngine from '@effect/workflow/WorkflowEngine'

      const BillingWf = Workflow.make({
        name: 'BillingCycle',
        payload: { accountId: Schema.String },
        idempotencyKey: ({ accountId }) => accountId,
      })

      function handleBilling(payload: { accountId: string }) {
        return Effect.gen(function* () {
          yield* Workflow.withCompensation(
            Activity.make({
              name: 'invoice-account',
              execute: Effect.sync(() => Date.now()),
            }),
            () => Effect.log('void invoice'),
          )
          yield* DurableClock.sleep({ name: 'grace-period', duration: '2 hours' })
          yield* DurableDeferred.await(DurableDeferred.make('payment-settled'))
          return payload.accountId
        })
      }

      export const register = WorkflowEngine.register(BillingWf, handleBilling)
    `

    const repRoot = auditWorkflowSourceDeterminism(v3Root)
    expect(repRoot.clean).toBe(true)
    expect(repRoot.workflows).toHaveLength(1)
    expect(repRoot.workflows[0]!.workflow).toBe('SendEmail')
    expect(repRoot.workflows[0]!.version).toBe('v3')
    expect(repRoot.workflows[0]!.activities).toEqual(['send-welcome'])
    expect(repRoot.workflows[0]!.clocks).toEqual(['followup-delay'])
    expect(repRoot.workflows[0]!.deferreds).toEqual(['delivery-webhook'])
    expect(repRoot.workflows[0]!.compensations).toEqual(['send-welcome'])

    const repSub = auditWorkflowSourceDeterminism(v3Subpaths)
    expect(repSub.clean).toBe(true)
    expect(repSub.workflows).toHaveLength(1)
    expect(repSub.workflows[0]!.workflow).toBe('BillingCycle')
    expect(repSub.workflows[0]!.version).toBe('v3')
    expect(repSub.workflows[0]!.steps).toHaveLength(3)
    expect(repSub.workflows[0]!.steps[0]).toMatchObject({
      kind: 'activity',
      name: 'invoice-account',
      hasCompensation: true,
    })
    expect(repSub.workflows[0]!.steps[1]).toMatchObject({
      kind: 'sleep',
      name: 'grace-period',
      durationMs: 7_200_000,
    })
  })

  test('catches JS nondeterminism and wall clocks outside Activity.make', () => {
    const code = `
      import { Effect, Schema } from 'effect'
      import { Workflow } from 'effect/workflow'

      const Wf = Workflow.make('BadClockAndRand', {
        payload: { id: Schema.String },
        idempotencyKey: ({ id }) => id,
      })

      export const Layer = Wf.toLayer(Effect.fnUntraced(function* () {
        const t1 = Date.now()
        const t2 = new Date()
        const t3 = performance.now()
        const r1 = Math.random()
        const r2 = crypto.randomUUID()
        return { t1, t2, t3, r1, r2 }
      }))
    `

    const rep = auditWorkflowSourceDeterminism(code)
    expect(rep.clean).toBe(false)

    const byCallee = new Map(rep.violations.map(v => [v.callee, v]))
    expect(byCallee.get('Date.now')?.kind).toBe('clock-outside-activity')
    expect(byCallee.get('new Date()')?.kind).toBe('clock-outside-activity')
    expect(byCallee.get('performance.now')?.kind).toBe('clock-outside-activity')
    expect(byCallee.get('Math.random')?.kind).toBe('nondeterminism-outside-activity')
    expect(byCallee.get('crypto.randomUUID')?.kind).toBe('nondeterminism-outside-activity')
    for (const v of rep.violations) {
      expect(v.workflow).toBe('BadClockAndRand')
      expect(v.callChain).toEqual(['BadClockAndRand'])
      expect(v.location.line).toBeGreaterThan(0)
    }
  })

  test('catches Effect Clock, Effect.sleep, DateTime.now, and Random outside Activity.make', () => {
    const code = `
      import { Clock, DateTime, Effect, Random, Schema } from 'effect'
      import { Workflow } from 'effect/workflow'

      const Wf = Workflow.make('BadEffectNondet', {
        payload: { id: Schema.String },
        idempotencyKey: ({ id }) => id,
      })

      export const Layer = Wf.toLayer(Effect.fnUntraced(function* () {
        const ms = yield* Clock.currentTimeMillis
        yield* Effect.sleep('5 seconds')
        const dt = yield* DateTime.now
        const dtUnsafe = DateTime.unsafeNow()
        const r = yield* Random.next
        const rInt = yield* Random.nextIntBetween(1, 10)
        return { ms, dt, dtUnsafe, r, rInt }
      }))
    `

    const rep = auditWorkflowSourceDeterminism(code)
    expect(rep.clean).toBe(false)

    const kindsByCallee = new Map(rep.violations.map(v => [v.callee, v.kind]))
    expect(kindsByCallee.get('Clock.currentTimeMillis')).toBe('clock-outside-activity')
    expect(kindsByCallee.get('Effect.sleep')).toBe('clock-outside-activity')
    expect(kindsByCallee.get('DateTime.now')).toBe('clock-outside-activity')
    expect(kindsByCallee.get('DateTime.unsafeNow')).toBe('clock-outside-activity')
    expect(kindsByCallee.get('Random.next')).toBe('nondeterminism-outside-activity')
    expect(kindsByCallee.get('Random.nextIntBetween')).toBe('nondeterminism-outside-activity')
  })

  test('catches fetch(), process.env, fs, and Effect I/O APIs outside Activity.make', () => {
    const code = `
      import { Config, Effect, Schema } from 'effect'
      import { Workflow } from 'effect/workflow'
      import { readFileSync } from 'node:fs'
      import * as HttpClient from '@effect/platform/HttpClient'
      import * as FileSystem from '@effect/platform/FileSystem'

      const Wf = Workflow.make('BadIo', {
        payload: { id: Schema.String },
        idempotencyKey: ({ id }) => id,
      })

      export const Layer = Wf.toLayer(Effect.fnUntraced(function* () {
        const key = process.env.API_KEY
        const res = yield* Effect.promise(() => fetch('https://api.example.com'))
        const cfg = yield* Config.string('SECRET')
        const txt = readFileSync('/etc/hosts', 'utf8')
        const http = yield* HttpClient.get('https://api.example.com')
        const fsSvc = yield* FileSystem.FileSystem
        return { key, res, cfg, txt, http, fsSvc }
      }))
    `

    const rep = auditWorkflowSourceDeterminism(code)
    expect(rep.clean).toBe(false)
    expect(rep.violations.every(v => v.kind === 'io-outside-activity')).toBe(true)

    const callees = rep.violations.map(v => v.callee)
    expect(callees).toContain('process.env.API_KEY')
    expect(callees).toContain('fetch')
    expect(callees).toContain('Config.string')
    expect(callees).toContain('node:fs.readFileSync')
    expect(callees).toContain('HttpClient.get')
    expect(callees).toContain('FileSystem.FileSystem')
  })

  test('traces multi-hop transitive local helpers (and cycles) with accurate callChain witnesses', () => {
    const files = {
      'helpers.ts': `
        export function leafClock(): number {
          return Date.now()
        }
        export function leafFetch(url: string) {
          return fetch(url)
        }
        export function midHelper(url: string) {
          const ts = leafClock()
          return { ts, req: leafFetch(url) }
        }
        export function ping(n: number): number {
          return n <= 0 ? 0 : pong(n - 1)
        }
        export function pong(n: number): number {
          return n <= 0 ? Math.random() : ping(n - 1)
        }
      `,
      'workflow.ts': `
        import { Effect, Schema } from 'effect'
        import { Workflow } from 'effect/workflow'
        import { midHelper, ping } from './helpers.ts'

        const Wf = Workflow.make('TransitiveOrder', {
          payload: { url: Schema.String },
          idempotencyKey: ({ url }) => url,
        })

        export const Layer = Wf.toLayer(Effect.fnUntraced(function* (payload) {
          const info = midHelper(payload.url)
          const r = ping(2)
          return { info, r }
        }))
      `,
    }

    const rep = auditWorkflowDeterminism(files)
    expect(rep.clean).toBe(false)

    const clockV = rep.violations.find(v => v.callee === 'Date.now')
    expect(clockV).toBeDefined()
    expect(clockV!.kind).toBe('clock-outside-activity')
    expect(clockV!.callChain).toEqual(['TransitiveOrder', 'midHelper', 'leafClock'])
    expect(clockV!.location.file).toBe('helpers.ts')

    const ioV = rep.violations.find(v => v.callee === 'fetch')
    expect(ioV).toBeDefined()
    expect(ioV!.kind).toBe('io-outside-activity')
    expect(ioV!.callChain).toEqual(['TransitiveOrder', 'midHelper', 'leafFetch'])

    // Mutual recursion terminates cleanly and preserves callChain
    const randV = rep.violations.find(v => v.callee === 'Math.random')
    expect(randV).toBeDefined()
    expect(randV!.kind).toBe('nondeterminism-outside-activity')
    expect(randV!.callChain).toEqual(['TransitiveOrder', 'ping', 'pong'])
  })

  test('catches outer mutable state outside Activity.make while permitting local handler variables', () => {
    const code = `
      import { Effect, Schema } from 'effect'
      import { Workflow } from 'effect/workflow'

      let attempts = 0
      const seen = new Set<string>()

      const Wf = Workflow.make('MutableStateWf', {
        payload: { id: Schema.String },
        idempotencyKey: ({ id }) => id,
      })

      export const Layer = Wf.toLayer(Effect.fnUntraced(function* (payload) {
        // Local mutations are completely deterministic and allowed
        let localCount = 0
        const localArr: number[] = []
        for (let i = 0; i < 3; i++) {
          localCount += i
          localArr.push(i)
        }

        // Outer mutations break replay determinism
        attempts++
        seen.add(payload.id)
        ;(globalThis as Record<string, unknown>).lastOrder = payload.id
        return { localCount, localArr }
      }))
    `

    const rep = auditWorkflowSourceDeterminism(code)
    expect(rep.clean).toBe(false)
    expect(rep.violations.every(v => v.kind === 'global-state-outside-activity')).toBe(true)

    const callees = rep.violations.map(v => v.callee)
    expect(callees).toContain('attempts')
    expect(callees).toContain('seen.add')
    expect(callees.some(c => c.includes('globalThis'))).toBe(true)
    expect(callees).not.toContain('localCount')
    expect(callees).not.toContain('localArr.push')
  })

  test('catches nested Workflow.withCompensation inside Activity.make({ execute })', () => {
    const code = `
      import { Effect, Schema } from 'effect'
      import { Activity, Workflow } from 'effect/workflow'

      const Wf = Workflow.make('NestedCompWf', {
        payload: { id: Schema.String },
        idempotencyKey: ({ id }) => id,
      })

      export const Layer = Wf.toLayer(Effect.fnUntraced(function* () {
        yield* Activity.make({
          name: 'outer-step',
          execute: Effect.gen(function* () {
            yield* Effect.succeed('ok').pipe(
              Workflow.withCompensation(() => Effect.void),
            )
            yield* Effect.succeed('ok2').pipe(
              Wf.withCompensation(() => Effect.void),
            )
          }),
        })
      }))
    `

    const rep = auditWorkflowSourceDeterminism(code)
    expect(rep.clean).toBe(false)
    const nested = rep.violations.filter(v => v.kind === 'nested-compensation')
    expect(nested).toHaveLength(2)
  })

  test('catches duplicate Activity.make, DurableClock.sleep, and DurableDeferred.make names', () => {
    const code = `
      import { Effect, Schema } from 'effect'
      import { Activity, DurableClock, DurableDeferred, Workflow } from 'effect/workflow'

      const Wf = Workflow.make('DupNamesWf', {
        payload: { id: Schema.String },
        idempotencyKey: ({ id }) => id,
      })

      export const Layer = Wf.toLayer(Effect.fnUntraced(function* () {
        yield* Activity.make({ name: 'charge', execute: Effect.void })
        yield* Activity.make({ name: 'charge', execute: Effect.void })
        yield* DurableClock.sleep({ name: 'wait', duration: '1 second' })
        yield* DurableClock.sleep({ name: 'wait', duration: '2 seconds' })
        yield* DurableDeferred.await(DurableDeferred.make('ack'))
        yield* DurableDeferred.await(DurableDeferred.make('ack'))
      }))
    `

    const rep = auditWorkflowSourceDeterminism(code)
    expect(rep.clean).toBe(false)
    const dups = rep.violations.filter(v => v.kind === 'duplicate-durable-name')
    expect(dups).toHaveLength(3)
    expect(dups.map(d => d.callee)).toEqual(['charge', 'wait', 'ack'])
  })

  test('catches nondeterministic dynamic durable names while allowing deterministic template names', () => {
    const badCode = `
      import { Effect, Schema } from 'effect'
      import { Activity, DurableClock, DurableDeferred, Workflow } from 'effect/workflow'

      const Wf = Workflow.make('DynamicNameWf', {
        payload: { id: Schema.String },
        idempotencyKey: ({ id }) => id,
      })

      export const Layer = Wf.toLayer(Effect.fnUntraced(function* () {
        yield* Activity.make({
          name: \`charge-\${Date.now()}\`,
          execute: Effect.void,
        })
        yield* DurableClock.sleep({
          name: \`wait-\${Math.random()}\`,
          duration: '5 seconds',
        })
        yield* DurableDeferred.await(DurableDeferred.make(\`token-\${crypto.randomUUID()}\`))
      }))
    `

    const badRep = auditWorkflowSourceDeterminism(badCode)
    expect(badRep.clean).toBe(false)
    expect(badRep.violations).toHaveLength(3)
    expect(badRep.violations.every(v => v.kind === 'dynamic-durable-name')).toBe(true)
    expect(badRep.workflows[0]!.steps.every(s => s.dynamicName === true)).toBe(true)

    // Deterministic template names (official Effect v4 Publish retry loop pattern) are allowed cleanly
    const goodTemplateCode = `
      import { Effect, Exit, Schema } from 'effect'
      import { Activity, DurableDeferred, Workflow } from 'effect/workflow'

      let available = false
      const attempts: string[] = []

      const Publish = Workflow.make('Publish', {
        payload: { id: Schema.String },
        idempotencyKey: ({ id }) => id,
      })

      export const PublishLayer = Publish.toLayer(Effect.fnUntraced(function* () {
        for (let round = 0; round < 3; round++) {
          const exit = yield* Activity.make({
            name: \`step/\${round}\`,
            error: Schema.String,
            execute: Effect.gen(function* () {
              attempts.push(\`\${round}:\${yield* Activity.CurrentAttempt}\`)
              if (!available) return yield* Effect.fail('unavailable')
            }),
          }).pipe(Activity.retry({ times: 1 }), Effect.exit)
          if (Exit.isSuccess(exit)) return
          yield* DurableDeferred.await(DurableDeferred.make(\`publish/retry/\${round}\`))
        }
      }))
    `

    const goodRep = auditWorkflowSourceDeterminism(goodTemplateCode)
    expect(goodRep.clean).toBe(true)
    expect(goodRep.violations).toEqual([])
    expect(goodRep.workflows[0]!.steps[0]!.dynamicName).toBe(true)

    // Opting into `allowTemplateNames: false` flags even deterministic template names
    const strictTemplateRep = auditWorkflowSourceDeterminism(goodTemplateCode, {allowTemplateNames: false})
    expect(strictTemplateRep.clean).toBe(false)
    expect(strictTemplateRep.violations.some(v => v.kind === 'dynamic-durable-name')).toBe(true)
  })

  test('catches nondeterministic Activity.retry schedule callbacks reading Date.now / Clock / Random', () => {
    const code = `
      import { Clock, Duration, Effect, Random, Schedule, Schema } from 'effect'
      import { Activity, Workflow } from 'effect/workflow'

      const Wf = Workflow.make('BadScheduleWf', {
        payload: { deadline: Schema.Number },
        idempotencyKey: ({ deadline }) => String(deadline),
      })

      const mySchedule = Schedule.spaced('1 second').pipe(
        Schedule.modifyDelay(() => Duration.millis(Date.now() % 1000)),
      )

      export const Layer = Wf.toLayer(Effect.fnUntraced(function* (payload) {
        yield* Activity.make({
          name: 'step-a',
          execute: Effect.void,
        }).pipe(
          Activity.retry({
            schedule: Schedule.exponential('1 second').pipe(
              Schedule.whileInput(() => Clock.currentTimeMillis),
            ),
          }),
        )

        yield* Activity.make({
          name: 'step-b',
          execute: Effect.void,
        }).pipe(
          Activity.retry({
            schedule: mySchedule,
          }),
        )

        yield* Activity.make({
          name: 'step-c',
          execute: Effect.void,
        }).pipe(
          Activity.retry({
            until: () => Random.nextBoolean,
          }),
        )
      }))
    `

    const rep = auditWorkflowSourceDeterminism(code)
    expect(rep.clean).toBe(false)
    const schedViolations = rep.violations.filter(v => v.kind === 'nondeterministic-schedule')
    expect(schedViolations).toHaveLength(3)
    expect(schedViolations.map(v => v.callee)).toEqual([
      'Clock.currentTimeMillis',
      'Date.now',
      'Random.nextBoolean',
    ])
  })

  test('checks Effect service channel (R) outside Activity.make while allowing services inside Activity.make and allowedServices', () => {
    const code = `
      interface Effect<A, E = never, R = never> {
        readonly _A?: A
        readonly _E?: E
        readonly _R?: R
      }
      interface WorkflowEngine { readonly _tag: 'WorkflowEngine' }
      interface WorkflowInstance { readonly _tag: 'WorkflowInstance' }
      interface Database { readonly query: () => void }
      interface Metrics { readonly inc: () => void }

      declare const Workflow: {
        make: (name: string, opts: unknown) => {
          toLayer: (fn: unknown) => unknown
        }
      }
      declare function runDb(): Effect<string, never, Database | Metrics | WorkflowEngine | WorkflowInstance>

      const Wf = Workflow.make('ServiceWf', {})

      export const Layer = Wf.toLayer(
        (_payload: { id: string }): Effect<string, never, Database | Metrics | WorkflowEngine | WorkflowInstance> => {
          return runDb()
        },
      )
    `

    const rep = auditWorkflowSourceDeterminism(code)
    expect(rep.clean).toBe(false)
    const svcViolations = rep.violations.filter(v => v.kind === 'service-outside-activity')
    expect(svcViolations.map(v => v.callee)).toEqual(['Database', 'Metrics'])
    expect(rep.workflows[0]!.effectServices).toEqual(['Database', 'Metrics', 'WorkflowEngine', 'WorkflowInstance'])

    // Allowing Database & Metrics clears the service violations
    const allowedRep = auditWorkflowSourceDeterminism(code, {allowedServices: ['Database', 'Metrics']})
    expect(allowedRep.clean).toBe(true)
  })

  test('respects allowLogging, allowUnknownCalls, workflows filter, and produces deterministic reportDigest', () => {
    const code = `
      import { Console, Effect, Schema } from 'effect'
      import { Activity, Workflow } from 'effect/workflow'
      import { opaqueExt } from 'some-external-lib'

      const WfA = Workflow.make('WfA', {
        payload: { id: Schema.String },
        idempotencyKey: ({ id }) => id,
      })
      const WfB = Workflow.make('WfB', {
        payload: { id: Schema.String },
        idempotencyKey: ({ id }) => id,
      })

      export const LayerA = WfA.toLayer(Effect.fnUntraced(function* () {
        yield* Effect.log('hi')
        yield* Console.log('hello')
        console.info('info')
        const x = opaqueExt(1)
        yield* Activity.make({ name: 'a', execute: Effect.succeed(x) })
      }))

      export const LayerB = WfB.toLayer(Effect.fnUntraced(function* () {
        return Date.now()
      }))
    `

    // Default: allowLogging: true, allowUnknownCalls: true -> WfA is clean, WfB has Date.now
    const repA = auditWorkflowSourceDeterminism(code, {workflows: ['WfA']})
    expect(repA.workflows).toHaveLength(1)
    expect(repA.workflows[0]!.workflow).toBe('WfA')
    expect(repA.clean).toBe(true)

    // With allowLogging: false -> flags Effect.log, Console.log, console.info
    const repNoLog = auditWorkflowSourceDeterminism(code, {workflows: ['WfA'], allowLogging: false})
    expect(repNoLog.clean).toBe(false)
    expect(repNoLog.violations.filter(v => v.kind === 'io-outside-activity').length).toBe(3)

    // With allowUnknownCalls: false -> flags opaqueExt as unknown-call-outside-activity
    const repStrict = auditWorkflowSourceDeterminism(code, {workflows: ['WfA'], allowUnknownCalls: false})
    expect(repStrict.clean).toBe(false)
    expect(repStrict.violations.some(v => v.kind === 'unknown-call-outside-activity' && v.callee.includes('opaqueExt'))).toBe(true)

    // Deterministic reportDigest across repeated runs
    const r1 = auditWorkflowSourceDeterminism(code)
    const r2 = auditWorkflowSourceDeterminism(code)
    expect(r1.reportDigest).toBe(r2.reportDigest)
    expect(r1.reportDigest).toMatch(/^[0-9a-f]{64}$/)
  })
})
