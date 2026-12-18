// Provable TypeScript runtime policy shields: turn a proven `Rule` into a fail-closed runtime policy engine with
// multi-flag routing, optional `@gdp-ts/core` proof minting, JSON-serializable state snapshots, red-team counterexample
// auditing, and `gdp-wired/trace`-compatible JSONL audit logs.
//
// Nothing here is trusted: `createShield` proves every stated law and step law via `proveSteps` before returning
// (throwing `Unproven` if any law fails), and evaluates every request through the rule's own reference semantics.
import type {Named, NamesOf, Proof, Prover} from '@gdp-ts/core'
import {type ProveOptions, type Rule, type StepLaw, type Verdict, Unproven, proveSteps} from './dsl.ts'
import {type Law, type Request, type State, evalC, interpret, search} from './machine.ts'
import {allowed, requestEnv} from './watch.ts'
import {minimizeRun} from './minimize.ts'

// eslint-disable-next-line @typescript-eslint/no-explicit-any
type AnyRule = Rule<any, any, any, any, any, any, any, any>
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type AnyNamed = Named<any, any>
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type FlagOf<R> = R extends Rule<any, any, any, any, infer F, any, any, any> ? keyof F & string : never
type InputOf<R extends AnyRule> = Parameters<R['encodeInput']>[0]
type ParamsOf<R extends AnyRule> = Parameters<R['encodeParams']>[0]

export type SerializedShieldState = {
  scalars: Record<string, number>
  maps: Record<string, {default: number, entries: [number, number][]}>
  history?: Record<string, number>[]
}

export function serializeShieldState(st: State): SerializedShieldState {
  const maps: Record<string, {default: number, entries: [number, number][]}> = {}
  for (const [name, mp] of Object.entries(st.maps)) {
    maps[name] = {
      default: st.defaults?.[name] ?? 0,
      entries: [...mp.entries()].sort(([a], [b]) => a - b),
    }
  }
  return {
    scalars: {...st.scalars},
    maps,
    ...(st.history ? {history: st.history.map(row => ({...row}))} : {}),
  }
}

export function deserializeShieldState(snap: SerializedShieldState): State {
  const maps: Record<string, Map<number, number>> = {}
  const defaults: Record<string, number> = {}
  for (const [name, info] of Object.entries(snap.maps)) {
    maps[name] = new Map(info.entries)
    defaults[name] = info.default
  }
  return {
    scalars: {...snap.scalars},
    maps,
    defaults,
    ...(snap.history ? {history: snap.history.map(row => ({...row}))} : {}),
  }
}

export type ShieldDecisionKind = 'allow' | 'deny' | 'invalid-input' | 'disallowed'

export type ShieldEvent<I = Record<string, unknown>> = {
  seq: number
  flag?: string
  input: I
  decision: ShieldDecisionKind
  flags: Record<string, boolean>
  before: Record<string, unknown>
  after: Record<string, unknown>
  reason?: string
}

export type ShieldDecision<I = Record<string, unknown>> = {
  allowed: boolean
  decision: ShieldDecisionKind
  flag?: string
  flags: Record<string, boolean>
  state: Record<string, unknown>
  reason?: string
  event: ShieldEvent<I>
}

export class ShieldDenied extends Error {
  constructor(
    readonly flag: string,
    readonly decision: ShieldDecisionKind,
    readonly detail: string,
    readonly event: ShieldEvent,
  ) {
    super(`shield denied "${flag}" (${decision}): ${detail}`)
    this.name = 'ShieldDenied'
  }
}

export type RedTeamFinding = {
  law: string
  params: Record<string, number>
  trace: Request[]
  minimized: boolean
}

export type RedTeamReport = {
  safe: boolean
  verdict: Verdict
  attacks: RedTeamFinding[]
}

// Automatically audit a policy rule before deployment: prove all laws/step laws, or surface concrete minimized
// counterexample traces ("attacks") demonstrating how the policy can be bypassed.
export function redTeam<R extends AnyRule>(
  r: R,
  laws: Law[],
  stepLaws: StepLaw[] = [],
  opts: ProveOptions & {depth?: number, bound?: number} = {},
): RedTeamReport {
  const verdict = proveSteps(r, laws, stepLaws, opts)
  if (verdict.proven && verdict.checked) {
    return {safe: true, verdict, attacks: []}
  }
  const attacks: RedTeamFinding[] = []
  const depth = opts.depth ?? 6
  const bound = opts.bound ?? 6
  for (const law of laws) {
    const hit = search(r.machine, law, depth, bound)
    if (!hit) continue
    const shrunk = minimizeRun(r, law, hit, {ms: 500})
    attacks.push({
      law: law.name,
      params: shrunk.params,
      trace: shrunk.trace,
      minimized: shrunk.trace.length <= hit.trace.length,
    })
  }
  return {safe: false, verdict, attacks}
}

export type ShieldOptionsFor<P, I> = {
  laws: Law[]
  stepLaws?: StepLaw[]
  params?: P
  state?: State | SerializedShieldState
  prove?: ProveOptions
  // Record admitted steps for offline `conformTrace` verification (default true).
  recordTrace?: boolean
  // Optional callback invoked on every decision (for structured logging / telemetry).
  onEvent?(event: ShieldEvent<I>): void
}

export type PolicyShieldFor<P, I, Flag extends string, R extends AnyRule = AnyRule> = {
  readonly name: string
  readonly rule: R
  readonly verdict: Verdict
  readonly params: P
  // Step the policy machine with `input`, evaluating all flags. If `flag` is given, `allowed` reflects that flag;
  // otherwise `allowed` is true iff the request met the rule's kinds and `assume`.
  evaluate(input: I, flag?: Flag): ShieldDecision<I>
  // Enforce a named flag: steps the policy machine, invokes `action` only if `flag` held, and throws `ShieldDenied` otherwise.
  enforce<T>(flag: Flag, input: I, action: () => T): T
  // Enforce a named flag and mint a `@gdp-ts/core` proof token for `about` when allowed (returns null when denied).
  mint<K extends string, S extends AnyNamed[]>(
    prover: Prover<K>,
    flag: Flag,
    input: I,
    ...about: S
  ): Proof<K, NamesOf<S>> | null
  // Current decoded scalar state.
  values(): Record<string, unknown>
  // JSON-serializable state snapshot (including maps & history) and restore.
  snapshot(): SerializedShieldState
  restore(snap: SerializedShieldState): void
  // Recorded decision events & `gdp-wired/trace`-compatible JSONL export of admitted steps.
  readonly events: readonly ShieldEvent<I>[]
  toTraceJsonl(): string
}

export type ShieldOptions<R extends AnyRule> = ShieldOptionsFor<ParamsOf<R>, InputOf<R>>
export type PolicyShield<R extends AnyRule> = PolicyShieldFor<ParamsOf<R>, InputOf<R>, FlagOf<R>, R>

const isSerializedState = (s: State | SerializedShieldState): s is SerializedShieldState =>
  !Object.values(s.maps).some(mp => mp instanceof Map)

export function createShield<R extends AnyRule>(r: R, opts: ShieldOptions<R>): PolicyShield<R> {
  if (opts.laws.length + (opts.stepLaws?.length ?? 0) === 0) {
    throw new Error(`${r.name}: createShield requires at least one law or stepLaw`)
  }
  const verdict = proveSteps(r, opts.laws, opts.stepLaws ?? [], opts.prove)
  if (!(verdict.proven && verdict.checked)) {
    throw new Unproven(r.name, verdict)
  }

  const m = r.machine
  const flagNames = Object.keys(m.step.flags ?? {})
  const params = (opts.params ?? {}) as ParamsOf<R>
  const ps = r.encodeParams(params as never)
  if (m.pre && !evalC(m.pre, ps, {scalars: {}, maps: {}}, m)) {
    throw new Error(`${m.name}: params ${JSON.stringify(params)} do not meet precondition`)
  }

  const run = interpret(m)
  let st: State = opts.state
    ? (isSerializedState(opts.state) ? deserializeShieldState(opts.state) : opts.state)
    : run.init(ps)

  const recordTrace = opts.recordTrace !== false
  const events: ShieldEvent<InputOf<R>>[] = []
  const traceLines: string[] = []
  const initDecoded = r.decode(st)
  if (recordTrace) {
    traceLines.push(JSON.stringify({params, init: initDecoded}))
  }

  const assertFlag = (flag: string) => {
    if (!(flag in (m.step.flags ?? {}))) {
      throw new Error(`${m.name}: no flag "${flag}" (available: ${flagNames.join(', ') || 'none'})`)
    }
  }

  const evaluate = (input: InputOf<R>, flag?: FlagOf<R>): ShieldDecision<InputOf<R>> => {
    if (flag !== undefined) assertFlag(flag)
    const before = r.decode(st)
    let encoded: Request
    try {
      encoded = r.encodeInput(input as never, params as never)
    } catch (err) {
      const reason = err instanceof Error ? err.message : String(err)
      const event: ShieldEvent<InputOf<R>> = {
        seq: events.length,
        ...(flag !== undefined ? {flag} : {}),
        input,
        decision: 'invalid-input',
        flags: {},
        before,
        after: before,
        reason,
      }
      events.push(event)
      opts.onEvent?.(event)
      return {allowed: false, decision: 'invalid-input', ...(flag !== undefined ? {flag} : {}), flags: {}, state: before, reason, event}
    }

    if (!allowed(m, run, ps, st, encoded)) {
      const reason = 'request violated rule assumption or history ordering'
      const event: ShieldEvent<InputOf<R>> = {
        seq: events.length,
        ...(flag !== undefined ? {flag} : {}),
        input,
        decision: 'disallowed',
        flags: {},
        before,
        after: before,
        reason,
      }
      events.push(event)
      opts.onEvent?.(event)
      return {allowed: false, decision: 'disallowed', ...(flag !== undefined ? {flag} : {}), flags: {}, state: before, reason, event}
    }

    const reqEnv = requestEnv(m, run, ps, st, encoded)
    const flags: Record<string, boolean> = {}
    for (const f of flagNames) flags[f] = reqEnv[`?${f}`] === 1
    st = run.step(ps, st, encoded)
    const after = r.decode(st)
    if (recordTrace) {
      traceLines.push(JSON.stringify({input, state: after}))
    }

    const ok = flag === undefined ? true : flags[flag] === true
    const decision: ShieldDecisionKind = ok ? 'allow' : 'deny'
    const reason = ok ? undefined : `flag "${flag}" evaluated to false`
    const event: ShieldEvent<InputOf<R>> = {
      seq: events.length,
      ...(flag !== undefined ? {flag} : {}),
      input,
      decision,
      flags,
      before,
      after,
      ...(reason ? {reason} : {}),
    }
    events.push(event)
    opts.onEvent?.(event)
    return {
      allowed: ok,
      decision,
      ...(flag !== undefined ? {flag} : {}),
      flags,
      state: after,
      ...(reason ? {reason} : {}),
      event,
    }
  }

  return {
    name: m.name,
    rule: r,
    verdict,
    params,
    evaluate,
    enforce<T>(flag: FlagOf<R>, input: InputOf<R>, action: () => T): T {
      const res = evaluate(input, flag)
      if (!res.allowed) {
        throw new ShieldDenied(flag, res.decision, res.reason ?? 'denied by policy', res.event)
      }
      return action()
    },
    mint<K extends string, S extends AnyNamed[]>(
      prover: Prover<K>,
      flag: FlagOf<R>,
      input: InputOf<R>,
      ...about: S
    ): Proof<K, NamesOf<S>> | null {
      const res = evaluate(input, flag)
      return res.allowed ? prover.prove(...about) : null
    },
    values: () => r.decode(st),
    snapshot: () => serializeShieldState(st),
    restore(snap: SerializedShieldState) {
      st = deserializeShieldState(snap)
    },
    get events() { return events },
    toTraceJsonl: () => traceLines.join('\n'),
  }
}
