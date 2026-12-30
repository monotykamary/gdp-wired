// Durable-replay-safe Effect Workflow policy gates and 0-byte `@gdp-ts/core` Proof-carrying activities.
//
// Zero runtime or type imports from `effect` or `@effect/workflow`: callers pass their own `{Effect, Activity}`
// runtime (Effect v4 `effect` + `effect/workflow` or Effect v3 `effect` + `@effect/workflow`), keeping
// `dist/core/effect-workflow-gate.d.ts` completely free of Effect imports and loadable when Effect is absent.
//
// Guarantees:
// 1. Fail-closed verification: `createWorkflowShield` proves all laws/stepLaws via `createShield` before returning
//    (throwing `Unproven` if any law fails).
// 2. Durable replay safety: policy evaluation runs inside `Activity.make`'s `execute`, so memoized workflow replays
//    do not double-step the shield or re-execute side effects.
// 3. Crash-window idempotency: when a `DurableShieldStore` is attached, shield state + per-key decisions are
//    checkpointed atomically before the activity body runs, preventing double-spend if a worker crashes between
//    stepping the shield and committing the activity exit to the `WorkflowEngine`.
// 4. Proof-carrying activities (`gatedActivity`): mints a 0-byte `@gdp-ts/core` `Proof<K, NamesOf<S>>` only when the
//    proven policy admits the request, making it impossible at both compile time and runtime to invoke sensitive
//    sinks without a verified policy check.
import type {Named, NamesOf, Proof, Prover} from '@gdp-ts/core'
import {type Rule, Unproven} from './dsl.ts'
import type {Gate, Mint} from './gdp.ts'
import {
  type PolicyShield,
  type SerializedShieldState,
  type ShieldDecision,
  type ShieldDecisionKind,
  type ShieldEvent,
  type ShieldOptions,
  createShield,
} from './shield.ts'

export {Unproven}

// eslint-disable-next-line @typescript-eslint/no-explicit-any
type AnyRule = Rule<any, any, any, any, any, any, any, any>
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type AnyNamed = Named<any, any>
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type FlagOf<R> = R extends Rule<any, any, any, any, infer F, any, any, any> ? keyof F & string : never
type InputOf<R extends AnyRule> = Parameters<R['encodeInput']>[0]

// eslint-disable-next-line @typescript-eslint/no-explicit-any
type Mod = Record<string, any>

// Structural runtime handle accepting Effect v4 (`effect` + `effect/workflow`) or Effect v3 (`effect` + `@effect/workflow`).
export type WorkflowRuntime = {
  readonly Effect: Mod
  readonly Activity: Mod
  readonly WorkflowInstance?: Mod
}

export class WorkflowShieldDenied extends Error {
  readonly _tag = 'WorkflowShieldDenied' as const

  constructor(
    readonly activity: string,
    readonly flag: string,
    readonly decision: ShieldDecisionKind,
    readonly detail: string,
    readonly executionId?: string,
    readonly event?: ShieldEvent,
  ) {
    super(`workflow activity "${activity}" denied by shield flag "${flag}" (${decision}): ${detail}`)
    this.name = 'WorkflowShieldDenied'
  }
}

export function isWorkflowShieldDenied(u: unknown): u is WorkflowShieldDenied {
  return (
    u instanceof WorkflowShieldDenied ||
    (typeof u === 'object' &&
      u !== null &&
      (u as {_tag?: unknown})._tag === 'WorkflowShieldDenied' &&
      typeof (u as {activity?: unknown}).activity === 'string' &&
      typeof (u as {flag?: unknown}).flag === 'string' &&
      typeof (u as {decision?: unknown}).decision === 'string' &&
      typeof (u as {detail?: unknown}).detail === 'string')
  )
}

export type ShieldRecordedDecision = {
  allowed: boolean
  decision: ShieldDecisionKind
  reason?: string
}

export type ShieldCheckpoint = {
  snapshot: SerializedShieldState
  decisions: Record<string, ShieldRecordedDecision>
}

export type DurableShieldStore = {
  load(): ShieldCheckpoint | undefined
  save(checkpoint: ShieldCheckpoint): void
  serialize(): string
  restore(json: string): void
}

function cloneSnapshot(snap: SerializedShieldState): SerializedShieldState {
  const maps: Record<string, {default: number, entries: [number, number][]}> = {}
  for (const [k, v] of Object.entries(snap.maps)) {
    maps[k] = {
      default: v.default,
      entries: v.entries.map(([ek, ev]) => [ek, ev] as [number, number]),
    }
  }
  return {
    scalars: {...snap.scalars},
    maps,
    ...(snap.history ? {history: snap.history.map(row => ({...row}))} : {}),
  }
}

function cloneCheckpoint(cp: ShieldCheckpoint): ShieldCheckpoint {
  const decisions: Record<string, ShieldRecordedDecision> = {}
  for (const [k, v] of Object.entries(cp.decisions)) {
    decisions[k] = {
      allowed: v.allowed,
      decision: v.decision,
      ...(v.reason !== undefined ? {reason: v.reason} : {}),
    }
  }
  return {
    snapshot: cloneSnapshot(cp.snapshot),
    decisions,
  }
}

function parseCheckpoint(raw: unknown): ShieldCheckpoint | undefined {
  if (raw === null || raw === undefined) return undefined
  if (typeof raw !== 'object') {
    throw new Error('Invalid DurableShieldStore checkpoint: expected JSON object or null')
  }
  const rec = raw as Record<string, unknown>
  const snap = rec.snapshot as Record<string, unknown> | undefined
  const decisions = rec.decisions as Record<string, unknown> | undefined
  if (
    !snap ||
    typeof snap !== 'object' ||
    !snap.scalars ||
    typeof snap.scalars !== 'object' ||
    !snap.maps ||
    typeof snap.maps !== 'object' ||
    !decisions ||
    typeof decisions !== 'object'
  ) {
    throw new Error('Invalid DurableShieldStore checkpoint: missing snapshot or decisions')
  }
  return cloneCheckpoint(raw as ShieldCheckpoint)
}

export function memoryShieldStore(initial?: ShieldCheckpoint): DurableShieldStore {
  let current: ShieldCheckpoint | undefined = initial ? cloneCheckpoint(initial) : undefined
  return {
    load() {
      return current ? cloneCheckpoint(current) : undefined
    },
    save(checkpoint: ShieldCheckpoint) {
      current = cloneCheckpoint(checkpoint)
    },
    serialize() {
      return JSON.stringify(current ?? null)
    },
    restore(json: string) {
      const parsed: unknown = JSON.parse(json)
      current = parseCheckpoint(parsed)
    },
  }
}

// --- Effect v3 / v4 interop helpers ---------------------------------------------------------------------------------

const DENIED_SENTINEL_PREFIX = '__gdp_wired_workflow_shield_denied__:'
const MAX_CACHED_EVENTS = 1024
const deniedEventCache = new Map<string, ShieldEvent>()
let deniedEventSeq = 0

type DeniedWirePayload = {
  activity: string
  flag: string
  decision: ShieldDecisionKind
  detail: string
  executionId?: string
  eventId?: string
}

function cacheDeniedEvent(event: ShieldEvent | undefined): string | undefined {
  if (!event) return undefined
  const id = `ev_${++deniedEventSeq}`
  if (deniedEventCache.size >= MAX_CACHED_EVENTS) {
    const oldest = deniedEventCache.keys().next().value
    if (oldest !== undefined) deniedEventCache.delete(oldest)
  }
  deniedEventCache.set(id, event)
  return id
}

function encodeDeniedSentinel(err: WorkflowShieldDenied): string {
  const eventId = cacheDeniedEvent(err.event)
  const payload: DeniedWirePayload = {
    activity: err.activity,
    flag: err.flag,
    decision: err.decision,
    detail: err.detail,
    ...(err.executionId !== undefined ? {executionId: err.executionId} : {}),
    ...(eventId !== undefined ? {eventId} : {}),
  }
  return `${DENIED_SENTINEL_PREFIX}${JSON.stringify(payload)}`
}

function decodeDeniedSentinel(defect: unknown): WorkflowShieldDenied | undefined {
  if (isWorkflowShieldDenied(defect)) return defect
  const raw =
    typeof defect === 'string'
      ? defect
      : defect instanceof Error && typeof defect.message === 'string'
        ? defect.message
        : undefined
  if (!raw || !raw.startsWith(DENIED_SENTINEL_PREFIX)) return undefined
  try {
    const parsed = JSON.parse(raw.slice(DENIED_SENTINEL_PREFIX.length)) as Partial<DeniedWirePayload>
    if (
      typeof parsed.activity !== 'string' ||
      typeof parsed.flag !== 'string' ||
      typeof parsed.decision !== 'string' ||
      typeof parsed.detail !== 'string'
    ) {
      return undefined
    }
    const event = typeof parsed.eventId === 'string' ? deniedEventCache.get(parsed.eventId) : undefined
    return new WorkflowShieldDenied(
      parsed.activity,
      parsed.flag,
      parsed.decision as ShieldDecisionKind,
      parsed.detail,
      typeof parsed.executionId === 'string' ? parsed.executionId : undefined,
      event,
    )
  } catch {
    return undefined
  }
}

function catchDefect(E: Mod, eff: unknown, onDefect: (defect: unknown) => unknown): unknown {
  if (typeof E.catchDefect === 'function') {
    return E.catchDefect(eff, onDefect)
  }
  if (typeof E.catchAllDefect === 'function') {
    return E.catchAllDefect(eff, onDefect)
  }
  throw new Error('WorkflowRuntime.Effect must provide catchDefect (Effect v4) or catchAllDefect (Effect v3)')
}

type ResolvedActivityMeta = {
  readonly attempt: number
  readonly executionId?: string
  readonly idempotencyKeyFromEngine?: string
}

function resolveActivityMeta(rt: WorkflowRuntime, activityName: string): unknown {
  const E = rt.Effect
  const A = rt.Activity

  const readAttempt = A.CurrentAttempt
    ? E.flatMap(
        catchDefect(E, E.serviceOption(A.CurrentAttempt), () => E.succeed({_tag: 'None'})),
        (opt: {_tag?: string, value?: unknown} | undefined) =>
          E.succeed(opt?._tag === 'Some' && typeof opt.value === 'number' ? opt.value : 1),
      )
    : E.succeed(1)

  const readInstanceExecId = rt.WorkflowInstance
    ? E.flatMap(
        catchDefect(E, E.serviceOption(rt.WorkflowInstance), () => E.succeed({_tag: 'None'})),
        (opt: {_tag?: string, value?: {executionId?: unknown}} | undefined) =>
          E.succeed(
            opt?._tag === 'Some' && typeof opt.value?.executionId === 'string'
              ? opt.value.executionId
              : undefined,
          ),
      )
    : E.succeed(undefined)

  const readEngineKey =
    typeof A.idempotencyKey === 'function'
      ? catchDefect(
          E,
          E.suspend(() => A.idempotencyKey(activityName)),
          () => E.succeed(undefined),
        )
      : E.succeed(undefined)

  return E.flatMap(readAttempt, (attempt: number) =>
    E.flatMap(readInstanceExecId, (instanceExecId: string | undefined) =>
      E.flatMap(readEngineKey, (engineKey: unknown) => {
        const keyStr = typeof engineKey === 'string' ? engineKey : undefined
        const meta: ResolvedActivityMeta = {
          attempt,
          ...(instanceExecId !== undefined
            ? {executionId: instanceExecId}
            : keyStr !== undefined
              ? {executionId: keyStr}
              : {}),
          ...(keyStr !== undefined ? {idempotencyKeyFromEngine: keyStr} : {}),
        }
        return E.succeed(meta)
      }),
    ),
  )
}

function wrapActivityWithDenialCodec<Eff>(
  rt: WorkflowRuntime,
  opts: {
    readonly name: string
    readonly success?: unknown
    readonly error?: unknown
    readonly interruptRetryPolicy?: unknown
  },
  innerExecute: unknown,
): Eff {
  const E = rt.Effect
  const activityOpts: Record<string, unknown> = {
    name: opts.name,
    execute: innerExecute,
  }
  if (opts.success !== undefined) activityOpts.success = opts.success
  if (opts.error !== undefined) activityOpts.error = opts.error
  if (opts.interruptRetryPolicy !== undefined) activityOpts.interruptRetryPolicy = opts.interruptRetryPolicy

  const activity = rt.Activity.make(activityOpts)
  return catchDefect(E, activity, (defect: unknown) => {
    const denied = decodeDeniedSentinel(defect)
    return denied ? E.fail(denied) : E.die(defect)
  }) as Eff
}

function resolveDecisionKey(
  explicitKey: string | undefined,
  meta: ResolvedActivityMeta,
  activityName: string,
): string {
  if (explicitKey !== undefined) return explicitKey
  if (meta.idempotencyKeyFromEngine !== undefined) return meta.idempotencyKeyFromEngine
  if (meta.executionId !== undefined) return `${meta.executionId}:${activityName}`
  return activityName
}

function evaluateWithStore<R extends AnyRule>(
  shield: PolicyShield<R>,
  flag: string,
  input: InputOf<R>,
  activityName: string,
  decisionKey: string,
  executionId: string | undefined,
  store: DurableShieldStore | undefined,
): {readonly ok: true, readonly decision: ShieldDecision<InputOf<R>>} | {readonly ok: false, readonly error: WorkflowShieldDenied} {
  let prevDecisions: Record<string, ShieldRecordedDecision> = {}

  if (store) {
    const checkpoint = store.load()
    if (checkpoint) {
      shield.restore(checkpoint.snapshot)
      prevDecisions = checkpoint.decisions
      const recorded = checkpoint.decisions[decisionKey]
      if (recorded) {
        if (!recorded.allowed) {
          return {
            ok: false,
            error: new WorkflowShieldDenied(
              activityName,
              flag,
              recorded.decision,
              recorded.reason ?? 'denied',
              executionId,
            ),
          }
        }
        const state = shield.values()
        const flags: Record<string, boolean> = {[flag]: true}
        const event: ShieldEvent<InputOf<R>> = {
          seq: shield.events.length,
          flag,
          input,
          decision: recorded.decision,
          flags,
          before: state,
          after: state,
          ...(recorded.reason !== undefined ? {reason: recorded.reason} : {}),
        }
        const decision: ShieldDecision<InputOf<R>> = {
          allowed: true,
          decision: recorded.decision,
          flag,
          flags,
          state,
          ...(recorded.reason !== undefined ? {reason: recorded.reason} : {}),
          event,
        }
        return {ok: true, decision}
      }
    }
  }

  const decision = shield.evaluate(input, flag as FlagOf<R>)
  if (store) {
    const nextDecisions: Record<string, ShieldRecordedDecision> = {
      ...prevDecisions,
      [decisionKey]: {
        allowed: decision.allowed,
        decision: decision.decision,
        ...(decision.reason !== undefined ? {reason: decision.reason} : {}),
      },
    }
    store.save({
      snapshot: shield.snapshot(),
      decisions: nextDecisions,
    })
  }

  if (!decision.allowed) {
    return {
      ok: false,
      error: new WorkflowShieldDenied(
        activityName,
        flag,
        decision.decision,
        decision.reason ?? 'denied',
        executionId,
        decision.event,
      ),
    }
  }

  return {ok: true, decision}
}

// --- Public Activity constructors -----------------------------------------------------------------------------------

export type ActivityContext = {
  readonly executionId?: string
  readonly attempt: number
}

export type ShieldedActivityOptions<
  R extends AnyRule,
  Flag extends FlagOf<R>,
  Eff = unknown,
> = {
  readonly name: string
  readonly shield: PolicyShield<R>
  readonly flag: Flag
  readonly input: InputOf<R> | ((ctx: ActivityContext) => InputOf<R>)
  readonly store?: DurableShieldStore
  readonly idempotencyKey?: string
  readonly success?: unknown
  readonly error?: unknown
  readonly interruptRetryPolicy?: unknown
  readonly execute: (ctx: {
    readonly decision: ShieldDecision<InputOf<R>>
    readonly executionId?: string
    readonly attempt: number
  }) => Eff
}

export function shieldedActivity<R extends AnyRule, Flag extends FlagOf<R>, Eff>(
  runtime: WorkflowRuntime,
  opts: ShieldedActivityOptions<R, Flag, Eff>,
): Eff {
  const E = runtime.Effect
  const innerExecute = E.flatMap(resolveActivityMeta(runtime, opts.name), (meta: ResolvedActivityMeta) => {
    const ctx: ActivityContext = {
      attempt: meta.attempt,
      ...(meta.executionId !== undefined ? {executionId: meta.executionId} : {}),
    }
    const input = typeof opts.input === 'function'
      ? (opts.input as (c: ActivityContext) => InputOf<R>)(ctx)
      : opts.input
    const key = resolveDecisionKey(opts.idempotencyKey, meta, opts.name)
    const outcome = evaluateWithStore(
      opts.shield,
      opts.flag,
      input,
      opts.name,
      key,
      meta.executionId,
      opts.store,
    )
    if (!outcome.ok) {
      return E.die(encodeDeniedSentinel(outcome.error))
    }
    return opts.execute({
      decision: outcome.decision,
      attempt: meta.attempt,
      ...(meta.executionId !== undefined ? {executionId: meta.executionId} : {}),
    })
  })

  return wrapActivityWithDenialCodec<Eff>(runtime, opts, innerExecute)
}

export type GatedActivityShieldOptions<
  R extends AnyRule,
  Flag extends FlagOf<R>,
  K extends string,
  S extends AnyNamed[],
  Eff = unknown,
> = {
  readonly name: string
  readonly shield: PolicyShield<R>
  readonly prover: Prover<K>
  readonly flag: Flag
  readonly input: InputOf<R> | ((ctx: ActivityContext) => InputOf<R>)
  readonly about: [...S]
  readonly store?: DurableShieldStore
  readonly idempotencyKey?: string
  readonly success?: unknown
  readonly error?: unknown
  readonly interruptRetryPolicy?: unknown
  readonly execute: (
    proof: Proof<K, NamesOf<S>>,
    ctx: {
      readonly decision: ShieldDecision<InputOf<R>>
      readonly executionId?: string
      readonly attempt: number
    },
  ) => Eff
}

export type GatedActivityGateOptions<
  K extends string,
  I,
  S extends AnyNamed[],
  Eff = unknown,
> = {
  readonly name: string
  readonly gate: Gate<K, I> | Mint<K, I>
  readonly flag?: string
  readonly input: I | ((ctx: ActivityContext) => I)
  readonly about: [...S]
  readonly idempotencyKey?: string
  readonly success?: unknown
  readonly error?: unknown
  readonly interruptRetryPolicy?: unknown
  readonly execute: (
    proof: Proof<K, NamesOf<S>>,
    ctx: {
      readonly executionId?: string
      readonly attempt: number
    },
  ) => Eff
}

export function gatedActivity<
  R extends AnyRule,
  Flag extends FlagOf<R>,
  K extends string,
  S extends AnyNamed[],
  Eff,
>(runtime: WorkflowRuntime, opts: GatedActivityShieldOptions<R, Flag, K, S, Eff>): Eff
export function gatedActivity<
  K extends string,
  I,
  S extends AnyNamed[],
  Eff,
>(runtime: WorkflowRuntime, opts: GatedActivityGateOptions<K, I, S, Eff>): Eff
export function gatedActivity(
  runtime: WorkflowRuntime,
  opts: Mod & {readonly name: string},
): unknown {
  const E = runtime.Effect

  if ('shield' in opts) {
    const innerExecute = E.flatMap(resolveActivityMeta(runtime, opts.name), (meta: ResolvedActivityMeta) => {
      const ctx: ActivityContext = {
        attempt: meta.attempt,
        ...(meta.executionId !== undefined ? {executionId: meta.executionId} : {}),
      }
      const input = typeof opts.input === 'function' ? opts.input(ctx) : opts.input
      const key = resolveDecisionKey(opts.idempotencyKey, meta, opts.name)
      const outcome = evaluateWithStore(
        opts.shield,
        opts.flag,
        input,
        opts.name,
        key,
        meta.executionId,
        opts.store,
      )
      if (!outcome.ok) {
        return E.die(encodeDeniedSentinel(outcome.error))
      }
      const proof = opts.prover.prove(...opts.about)
      return opts.execute(proof, {
        decision: outcome.decision,
        attempt: meta.attempt,
        ...(meta.executionId !== undefined ? {executionId: meta.executionId} : {}),
      })
    })
    return wrapActivityWithDenialCodec(runtime, opts, innerExecute)
  }

  // Mode B: Gate<K, I> or Mint<K, I> from `gdp-wired/gdp`
  const innerExecute = E.flatMap(resolveActivityMeta(runtime, opts.name), (meta: ResolvedActivityMeta) => {
    const ctx: ActivityContext = {
      attempt: meta.attempt,
      ...(meta.executionId !== undefined ? {executionId: meta.executionId} : {}),
    }
    const input = typeof opts.input === 'function' ? opts.input(ctx) : opts.input
    const flagName = opts.flag ?? opts.name
    const mintFn = typeof opts.gate === 'function' ? opts.gate : opts.gate.request
    let proof: Proof<string, unknown[]> | null
    try {
      proof = mintFn(input, ...opts.about)
    } catch (err) {
      const detail = err instanceof Error ? err.message : String(err)
      return E.die(
        encodeDeniedSentinel(
          new WorkflowShieldDenied(opts.name, flagName, 'invalid-input', detail, meta.executionId),
        ),
      )
    }
    if (!proof) {
      return E.die(
        encodeDeniedSentinel(
          new WorkflowShieldDenied(opts.name, flagName, 'deny', 'gate denied request', meta.executionId),
        ),
      )
    }
    return opts.execute(proof, {
      attempt: meta.attempt,
      ...(meta.executionId !== undefined ? {executionId: meta.executionId} : {}),
    })
  })
  return wrapActivityWithDenialCodec(runtime, opts, innerExecute)
}

// --- Convenience wrapper: `createWorkflowShield` --------------------------------------------------------------------

export type WorkflowShieldOptions<R extends AnyRule> = ShieldOptions<R> & {
  readonly store?: DurableShieldStore
}

export type WorkflowShield<R extends AnyRule> = PolicyShield<R> & {
  readonly shield: PolicyShield<R>
  readonly store: DurableShieldStore
  checkpoint(): ShieldCheckpoint
  activity<Flag extends FlagOf<R>, Eff>(
    runtime: WorkflowRuntime,
    opts: Omit<ShieldedActivityOptions<R, Flag, Eff>, 'shield' | 'store'> & {
      readonly store?: DurableShieldStore
    },
  ): Eff
  gatedActivity<Flag extends FlagOf<R>, K extends string, S extends AnyNamed[], Eff>(
    runtime: WorkflowRuntime,
    prover: Prover<K>,
    opts: Omit<GatedActivityShieldOptions<R, Flag, K, S, Eff>, 'shield' | 'prover' | 'store'> & {
      readonly store?: DurableShieldStore
    },
  ): Eff
}

export function createWorkflowShield<R extends AnyRule>(
  r: R,
  opts: WorkflowShieldOptions<R>,
): WorkflowShield<R> {
  const shield = createShield(r, opts)
  const store = opts.store ?? memoryShieldStore()

  const existing = store.load()
  if (existing) {
    shield.restore(existing.snapshot)
  } else {
    store.save({snapshot: shield.snapshot(), decisions: {}})
  }

  const syncStore = (): ShieldCheckpoint => {
    const prev = store.load()
    const next: ShieldCheckpoint = {
      snapshot: shield.snapshot(),
      decisions: prev ? prev.decisions : {},
    }
    store.save(next)
    return next
  }

  return {
    name: shield.name,
    rule: shield.rule,
    verdict: shield.verdict,
    params: shield.params,
    shield,
    store,
    evaluate(input, flag) {
      const res = shield.evaluate(input, flag)
      syncStore()
      return res
    },
    enforce(flag, input, action) {
      try {
        return shield.enforce(flag, input, action)
      } finally {
        syncStore()
      }
    },
    mint(prover, flag, input, ...about) {
      const proof = shield.mint(prover, flag, input, ...about)
      syncStore()
      return proof
    },
    values: () => shield.values(),
    snapshot: () => shield.snapshot(),
    restore(snap) {
      shield.restore(snap)
      syncStore()
    },
    get events() {
      return shield.events
    },
    toTraceJsonl: () => shield.toTraceJsonl(),
    checkpoint: () => syncStore(),
    activity(runtime, activityOpts) {
      return shieldedActivity(runtime, {
        ...activityOpts,
        shield,
        store: activityOpts.store ?? store,
      })
    },
    gatedActivity(runtime, prover, activityOpts) {
      return gatedActivity(runtime, {
        ...activityOpts,
        shield,
        prover,
        store: activityOpts.store ?? store,
      })
    },
  }
}
