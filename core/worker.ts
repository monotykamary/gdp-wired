// Pure zero-dependency Web Worker / async protocol and client for `gdp-wired` (`gdp-wired/worker`).
//
// Works in Browser Dedicated Web Workers, MessagePorts, Bun Workers, and Node `worker_threads` with zero `node:`
// imports and zero runtime dependency on `everystate`. Composes cleanly with `everystate` WASM inside a browser
// Web Worker: initialize `everystate` WASM once inside the worker and pass `{everystateCheck, everystateConform}`
// to `attachWorker(self, runtime)` so proving, bounded falsification, lasso seeding, and log conformance all run
// off the main thread.
import {type Law, type Machine, type Request, type State, interpret} from './machine.ts'
import type {Chart} from './chart.ts'
import {type KeyedLiveness, type LoopRule, type ProveOptions, type Rule, type Verdict, verdictOf} from './dsl.ts'
import {type Inferred, type InferOptions, inferLaws} from './infer.ts'
import {type Counted, searchCounted} from './counts.ts'
import {type Ring, type RingVerdict, findRing, leadsByTerms} from './live.ts'
import {type NeverEndsOptions, type NeverEndsVerdict, findNeverEnds} from './nonterm.ts'
import {bmcFits, findBoundedRun} from './bmc.ts'
import {conjunction, proveKInduction} from './kind.ts'
import {type Loop, type StepLaw, checkRecur, sumRuntime} from '../kernel/kernel.ts'
import {proveLaws, proveLiveness, proveSetFast, proveStepLaws} from '../kernel/prove.ts'
import {type Document as InterchangeDocument, type Report as InterchangeCheckResult, checkDocument} from '../interchange/check.ts'
import {
  type CheckWithEverystateOptions,
  type CheckWithEverystateResult,
  type ConformWithEverystateOptions,
  type ConformWithEverystateResult,
  type EverystateCheckFn,
  type EverystateConformFn,
  type EverystateHook,
  type EverystateHookOptions,
  type EverystateObservation,
  type FalsifyWithEverystateResult,
  type TlaEmission,
  type TlaTarget,
  type ToTlaOptions,
  checkWithEverystate,
  conformWithEverystate,
  encodePartialObservation,
  falsifyMachineWithEverystate,
  falsifyWithEverystate,
  toTla,
} from './tla.ts'

// --- structural Web Worker / MessagePort types (browser + Bun + Node worker_threads compatible) ----------------------

export interface WorkerMessageEventLike {
  data: unknown
}

export interface WorkerPortLike {
  postMessage: (message: unknown) => void
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  addEventListener?: (type: 'message', listener: (ev: any) => void) => void
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  removeEventListener?: (type: 'message', listener: (ev: any) => void) => void
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  on?: (type: 'message', listener: (data: any) => void) => void
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  off?: (type: 'message', listener: (data: any) => void) => void
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  onmessage?: ((ev: any) => unknown) | null
}

export interface WorkerLike extends WorkerPortLike {
  terminate?: () => void | Promise<unknown>
}

// --- serializable options & protocol ---------------------------------------------------------------------------------

/** Serializable `everystate` options sent across `postMessage` (the worker supplies the `check` / `conform` WASM functions). */
export type WorkerEverystateOptions = Omit<EverystateHookOptions, 'check'>

export type WorkerProveOptions = Omit<ProveOptions, 'everystate'> & {
  /** Skip automatic WebGPU counterexample search with 'cpu'. */
  backend?: 'auto' | 'cpu'
  /** Use the worker's initialized `everystate` WASM engine (`true` for defaults, or finite bound overrides). */
  everystate?: boolean | WorkerEverystateOptions
}

export type WorkerInferOptions = Omit<InferOptions, 'progress' | 'everystate'> & {
  everystate?: boolean | WorkerEverystateOptions
}

export type WorkerLeadsToOptions = {
  ms?: number
  everystate?: boolean | WorkerEverystateOptions
}

export type WorkerNeverEndsOptions = Omit<NeverEndsOptions, 'everystate'> & {
  everystate?: boolean | WorkerEverystateOptions
}

export type WorkerTlaEmission = Omit<TlaEmission, 'project' | 'actionOf' | 'observation'>
export type WorkerCheckWithEverystateResult = Omit<CheckWithEverystateResult, 'emitted'> & {emitted: WorkerTlaEmission}
export type WorkerFalsifyWithEverystateResult = Omit<FalsifyWithEverystateResult, 'emitted' | 'states'> & {emitted: WorkerTlaEmission}
export type WorkerConformWithEverystateResult = Omit<ConformWithEverystateResult, 'emitted'> & {emitted?: WorkerTlaEmission}

export type WorkerConformOptions = Omit<ConformWithEverystateOptions, 'emitted' | 'project' | 'action' | 'actionParams' | 'print'>
export type WorkerCheckOptions = Omit<CheckWithEverystateOptions, 'print'>

export interface GdpWorkerRuntime {
  /** Optional `everystate` WASM `check` function initialized inside the worker. */
  everystateCheck?: EverystateCheckFn
  /** Optional `everystate` WASM `conform` function initialized inside the worker. */
  everystateConform?: EverystateConformFn
}

export type GdpWorkerPayload =
  | {op: 'ping'}
  | {op: 'proveMachine', machine: Machine, laws: Law[], kindLaws?: Law[], opts?: WorkerProveOptions}
  | {op: 'proveSteps', machine: Machine, laws: Law[], stepLaws: StepLaw[], kindLaws?: Law[], opts?: WorkerProveOptions}
  | {op: 'inferLaws', machine: Machine, laws: Law[], stepLaws?: StepLaw[], kindLaws?: Law[], opts?: WorkerInferOptions}
  | {op: 'proveLeadsTo', machine: Machine, laws: Law[], liveness: KeyedLiveness, kindLaws?: Law[], opts?: WorkerLeadsToOptions}
  | {op: 'refuteLeadsTo', machine: Machine, laws: Law[], liveness: KeyedLiveness, kindLaws?: Law[], opts?: WorkerLeadsToOptions}
  | {op: 'proveNeverEnds', loop: Loop, opts?: WorkerNeverEndsOptions}
  | {op: 'checkDocument', document: InterchangeDocument}
  | {op: 'toTla', machine: Machine, opts?: ToTlaOptions}
  | {op: 'checkWithEverystate', machine: Machine, opts?: WorkerCheckOptions}
  | {op: 'falsifyWithEverystate', machine: Machine, opts?: WorkerCheckOptions}
  | {op: 'conformWithEverystate', machine: Machine, opts?: WorkerConformOptions}

export interface GdpWorkerRequest {
  id: number
  payload: GdpWorkerPayload
}

export type GdpWorkerResponse =
  | {id: number, ok: true, value: unknown}
  | {id: number, ok: false, error: string}

// --- helpers ---------------------------------------------------------------------------------------------------------

// eslint-disable-next-line @typescript-eslint/no-explicit-any
type AnyRule = Rule<any, any, any, any, any, any, any, any>
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type AnyChart = Chart<any, any, any>
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type AnyLoopRule = LoopRule<any, any, any>

const isRule = (t: TlaTarget): t is AnyRule => typeof t === 'object' && t !== null && 'machine' in t
const isChart = (t: TlaTarget): t is AnyChart => typeof t === 'object' && t !== null && 'rule' in t && !('machine' in t)

function extractTarget(target: TlaTarget, laws: readonly Law[] = [], stepLaws: readonly StepLaw[] = []): {machine: Machine, kindLaws: Law[]} {
  if (isChart(target)) {
    const r = target.rule.withSumsOf([...laws], [...stepLaws])
    return {machine: r.machine, kindLaws: [...r.kindLaws(), ...target.chartLaws()]}
  }
  if (isRule(target)) {
    const r = target.withSumsOf([...laws], [...stepLaws])
    return {machine: r.machine, kindLaws: r.kindLaws()}
  }
  return {machine: target, kindLaws: []}
}

function stripEmission(e: TlaEmission): WorkerTlaEmission {
  const {project: _p, actionOf: _a, observation: _o, ...plain} = e
  void _p; void _a; void _o
  return plain
}

function shownReq(req: Request): Record<string, unknown> {
  return Object.fromEntries(Object.entries(req).map(([k, v]) => [k, typeof v === 'number' ? v : Object.fromEntries(v)]))
}

function resolveHook(opt: boolean | WorkerEverystateOptions | undefined, runtime: GdpWorkerRuntime): EverystateHook | undefined {
  if (!opt) return undefined
  if (!runtime.everystateCheck) throw new Error('gdp-wired/worker: everystate option requested, but worker runtime has no everystateCheck configured')
  return opt === true ? runtime.everystateCheck : {...opt, check: runtime.everystateCheck}
}

function mergeKindLaws(kindLaws: readonly Law[] | undefined, laws: readonly Law[]): Law[] {
  if (!kindLaws?.length) return [...laws]
  return [...kindLaws.filter(k => !laws.some(l => l.name === k.name)), ...laws]
}

function randomDrawsFor(m: Machine) {
  return {
    params: (rand: (n: number) => number, bound: number) => Object.fromEntries(m.params.map(p => [p, rand(bound + 1)])),
    input: (rand: (n: number) => number, bound: number) => ({
      ...Object.fromEntries(m.inputs.map(i => [i, rand(bound + 1)])),
      ...Object.fromEntries((m.inputMaps ?? []).map(i => [i, new Map<number, number>()])),
    }),
  }
}

function proveMachineCore(m0: Machine, laws: Law[], kindLaws: Law[] | undefined, opts: WorkerProveOptions | undefined, runtime: GdpWorkerRuntime): Verdict | (() => Verdict) {
  const m = m0.sums && Object.keys(m0.sums).length ? sumRuntime(m0) : m0
  const given = mergeKindLaws(kindLaws, laws)
  const evHook = resolveHook(opts?.everystate, runtime)

  if (m.counts && Object.keys(m.counts).length) {
    const ms = typeof opts?.search === 'object' ? opts.search.ms ?? 60_000 : 60_000
    const c: Counted = searchCounted(m, given, ms, evHook ? {everystate: evHook} : undefined)
    if (c.run) return {proven: false, checked: false, stuck: 'sat', ...(c.goal ? {goal: c.goal} : {}), ...(c.witness ? {witness: c.witness} : {}), run: c.run, ...(c.why ? {why: c.why} : {})}
    return {proven: c.proven, checked: c.proven, ...(c.why ? {why: c.why} : {}), found: {laws: c.laws.map(l => ({text: l.name}))}} as unknown as Verdict
  }

  if (evHook && opts?.from !== 'any' && !bmcFits(m, laws)) {
    const ev = falsifyMachineWithEverystate(m, laws, evHook)
    if (ev) return {proven: false, checked: false, stuck: 'sat', goal: `${ev.law} @step (a run of ${ev.depth} steps from the start)`, witness: ev.witness, run: {params: ev.params, trace: ev.trace.map(shownReq)}}
  }

  const out = (opts?.fast ? proveSetFast : proveLaws)(m, given)
  const v = verdictOf(out)
  if ((v.proven && v.checked) || opts?.search === false) {
    if (!(v.proven && v.checked) && evHook && opts?.from !== 'any') {
      const ev = falsifyMachineWithEverystate(m, laws, evHook)
      if (ev) return {proven: false, checked: false, stuck: 'sat', goal: `${ev.law} @step (a run of ${ev.depth} steps from the start)`, witness: ev.witness, run: {params: ev.params, trace: ev.trace.map(shownReq)}}
    }
    return v
  }

  // Defer CPU search so the async clients can first try a replayable GPU witness.
  return () => {
    const ms = typeof opts?.search === 'object' && opts.search.ms !== undefined ? opts.search.ms : 10_000
    const bmc = findBoundedRun(m, laws, {ms: Math.min(250, ms / 40), from: 1, steps: true})
    if (bmc) return {proven: false, checked: false, stuck: 'sat', goal: `${bmc.law} @step (a run of ${bmc.depth} steps from the start)`, witness: bmc.witness, run: {params: bmc.params, trace: bmc.trace.map(shownReq)}}
    if (evHook && opts?.from !== 'any') {
      const ev = falsifyMachineWithEverystate(m, laws, evHook)
      if (ev) return {proven: false, checked: false, stuck: 'sat', goal: `${ev.law} @step (a run of ${ev.depth} steps from the start)`, witness: ev.witness, run: {params: ev.params, trace: ev.trace.map(shownReq)}}
    }
    if (opts?.from !== 'any' && laws.length > 0 && laws.every(l => !l.forall && !l.keys?.length && !l.some?.length)) {
      const kindsOnly = (kindLaws ?? []).filter(k => !laws.some(l => l.name === k.name))
      const kd = proveKInduction(m, kindsOnly, conjunction(laws), {ms: Math.min(500, ms / 20)})
      if (kd.proven && kd.checked) return {proven: true, checked: true, k: kd.k!, assumes: {states: 'reachable', laws: []}}
    }
    if (opts?.from === 'any') return v
    const inf = inferLaws(m, given, [], {ms, first: v, ...(evHook ? {everystate: evHook} : {})})
    if (inf.proven && inf.checked) {
      const {found, stats: _s, ...verdict} = inf
      void _s
      return {...verdict, proven: true, checked: true, found: {laws: found}, ...(found.length ? {assumes: {states: 'reachable', laws: found.map(f => f.text)}} : {})}
    }
    return v
  }
}

function proveStepsCore(m0: Machine, laws: Law[], stepLaws: StepLaw[], kindLaws: Law[] | undefined, opts: WorkerProveOptions | undefined, runtime: GdpWorkerRuntime): Verdict {
  const m = m0.sums && Object.keys(m0.sums).length ? sumRuntime(m0) : m0
  const given = mergeKindLaws(kindLaws, laws)
  const evHook = resolveHook(opts?.everystate, runtime)
  if (evHook && opts?.from !== 'any' && !bmcFits(m, laws)) {
    const ev = falsifyMachineWithEverystate(m, laws, evHook, {stepLaws})
    if (ev) return {proven: false, checked: false, stuck: 'sat', goal: `${ev.law} @step (a run of ${ev.depth} steps from the start)`, witness: ev.witness, run: {params: ev.params, trace: ev.trace.map(shownReq)}}
  }
  const v = verdictOf(proveStepLaws(m, given, stepLaws))
  if ((v.proven && v.checked) || opts?.search === false) {
    if (!(v.proven && v.checked) && evHook && opts?.from !== 'any') {
      const ev = falsifyMachineWithEverystate(m, laws, evHook, {stepLaws})
      if (ev) return {proven: false, checked: false, stuck: 'sat', goal: `${ev.law} @step (a run of ${ev.depth} steps from the start)`, witness: ev.witness, run: {params: ev.params, trace: ev.trace.map(shownReq)}}
    }
    return v
  }
  if (opts?.from === 'any') return v
  const ms = typeof opts?.search === 'object' && opts.search.ms !== undefined ? opts.search.ms : 10_000
  const inf = inferLaws(m, given, stepLaws, {ms, first: v, ...(evHook ? {everystate: evHook} : {})})
  if (inf.proven && inf.checked) {
    const {found, stats: _s, ...verdict} = inf
    void _s
    return {...verdict, proven: true, checked: true, found: {laws: found}, ...(found.length ? {assumes: {states: 'reachable', laws: found.map(f => f.text)}} : {})}
  }
  return v
}

// --- universal request handler (runs inside worker or in-process) ----------------------------------------------------

export function handleWorkerRequest(req: GdpWorkerRequest, runtime: GdpWorkerRuntime = {}): GdpWorkerResponse {
  try {
    const p = req.payload
    switch (p.op) {
      case 'ping':
        return {id: req.id, ok: true, value: {ok: true, everystate: {check: !!runtime.everystateCheck, conform: !!runtime.everystateConform}}}
      case 'proveMachine': {
        const result = proveMachineCore(p.machine, p.laws, p.kindLaws, p.opts, runtime)
        return {id: req.id, ok: true, value: typeof result === 'function' ? result() : result}
      }
      case 'proveSteps':
        return {id: req.id, ok: true, value: proveStepsCore(p.machine, p.laws, p.stepLaws, p.kindLaws, p.opts, runtime)}
      case 'inferLaws': {
        const evHook = resolveHook(p.opts?.everystate, runtime)
        const {everystate: _ev, ...rest} = p.opts ?? {}
        void _ev
        const given = mergeKindLaws(p.kindLaws, p.laws)
        return {id: req.id, ok: true, value: inferLaws(p.machine, given, p.stepLaws ?? [], {...rest, ...(evHook ? {everystate: evHook} : {})})}
      }
      case 'proveLeadsTo': {
        const evHook = resolveHook(p.opts?.everystate, runtime)
        const m = p.liveness.forall && !p.machine.params.includes(p.liveness.forall) ? {...p.machine, params: [...p.machine.params, p.liveness.forall]} : p.machine
        const given = mergeKindLaws(p.kindLaws, p.laws)
        if (Array.isArray(p.liveness.rank) && !p.liveness.rank.length) {
          const draws = randomDrawsFor(m)
          const ms = p.opts?.ms ?? 10_000
          if (evHook) {
            const ring = findRing(m, given, p.liveness, draws, {ms: Math.min(2000, Math.max(200, ms / 4)), everystate: evHook})
            if (ring?.verdict.refuted) {
              return {id: req.id, ok: true, value: {proven: false, checked: false, goal: `${p.liveness.name} @liveness (refuted by fair lasso)`, stuck: 'sat', run: {params: ring.ring.params, trace: ring.ring.stem.map(shownReq)}, why: `refuted by kernel-checked fair ring (${ring.verdict.fair?.join(', ') ?? 'fair'}) seeded by everystate`}}
            }
          }
          const g = leadsByTerms(m, given, p.liveness, draws, {ms, ...(evHook ? {everystate: evHook} : {})})
          return {id: req.id, ok: true, value: {proven: g.proven, checked: g.checked, ...(g.rank ? {rank: g.rank} : {}), ...(g.goal ? {goal: g.goal, stuck: g.stuck} : {}), ...(g.witness ? {witness: g.witness} : {}), ...(g.why ? {why: g.why} : {})}}
        }
        return {id: req.id, ok: true, value: verdictOf(proveLiveness(m, given, p.liveness))}
      }
      case 'refuteLeadsTo': {
        const evHook = resolveHook(p.opts?.everystate, runtime)
        const m = p.liveness.forall && !p.machine.params.includes(p.liveness.forall) ? {...p.machine, params: [...p.machine.params, p.liveness.forall]} : p.machine
        const given = mergeKindLaws(p.kindLaws, p.laws)
        return {id: req.id, ok: true, value: findRing(m, given, p.liveness, randomDrawsFor(m), {ms: p.opts?.ms ?? 10_000, ...(evHook ? {everystate: evHook} : {})})}
      }
      case 'proveNeverEnds': {
        const evHook = resolveHook(p.opts?.everystate, runtime)
        const {everystate: _ev, ...rest} = p.opts ?? {}
        void _ev
        const f = findNeverEnds(p.loop, {...rest, ...(evHook ? {everystate: evHook} : {})})
        const checked = !!(f.recur && f.checked && checkRecur(p.loop, f.recur))
        return {id: req.id, ok: true, value: {...f, checked}}
      }
      case 'checkDocument':
        return {id: req.id, ok: true, value: checkDocument(p.document)}
      case 'toTla':
        return {id: req.id, ok: true, value: stripEmission(toTla(p.machine, p.opts))}
      case 'checkWithEverystate': {
        if (!runtime.everystateCheck) throw new Error('gdp-wired/worker: worker runtime has no everystateCheck configured')
        const res = checkWithEverystate(p.machine, runtime.everystateCheck, p.opts)
        return {id: req.id, ok: true, value: {...res, emitted: stripEmission(res.emitted)}}
      }
      case 'falsifyWithEverystate': {
        if (!runtime.everystateCheck) throw new Error('gdp-wired/worker: worker runtime has no everystateCheck configured')
        const res = falsifyWithEverystate(p.machine, runtime.everystateCheck, p.opts)
        const {states: _st, emitted, ...rest} = res
        void _st
        return {id: req.id, ok: true, value: {...rest, emitted: stripEmission(emitted)}}
      }
      case 'conformWithEverystate': {
        if (!runtime.everystateConform) throw new Error('gdp-wired/worker: worker runtime has no everystateConform configured')
        const res = conformWithEverystate(p.machine, runtime.everystateConform, p.opts)
        return {id: req.id, ok: true, value: {...res, ...(res.emitted ? {emitted: stripEmission(res.emitted)} : {})}}
      }
    }
  } catch (e) {
    return {id: req.id, ok: false, error: e instanceof Error ? e.message : String(e)}
  }
}

async function handleAsyncRequest(req: GdpWorkerRequest, runtime: GdpWorkerRuntime): Promise<GdpWorkerResponse> {
  const p = req.payload
  // Preserve explicit budgets and state semantics. Only try one bounded dispatch
  // before the usual CPU search, which remains responsible for proving laws.
  if (p.op !== 'proveMachine' || p.opts?.backend === 'cpu' || p.opts?.from === 'any' ||
      typeof p.opts?.search === 'object' || p.opts?.watchdogMs !== undefined || !p.laws.length) {
    return handleWorkerRequest(req, runtime)
  }
  try {
    const result = proveMachineCore(p.machine, p.laws, p.kindLaws, p.opts, runtime)
    if (typeof result !== 'function') return {id: req.id, ok: true, value: result}
    const m = p.machine, law = p.laws[0]!
    if (m.params.length + 6 * m.inputs.length <= 13) {
      try {
        const {gpuSearch} = await import('./gpu-search.ts')
        const run = await gpuSearch(m, law, {depth: 6, bound: 2})
        if (run) return {id: req.id, ok: true, value: {proven: false, checked: false, stuck: 'sat',
          goal: law.name + ' @step', run, why: 'WebGPU counterexample replayed by the interpreter'}}
      } catch {
        // Device unavailable, unsupported domain, or failed replay. Resume on CPU.
      }
    }
    return {id: req.id, ok: true, value: result()}
  } catch (e) {
    return {id: req.id, ok: false, error: e instanceof Error ? e.message : String(e)}
  }
}

/**
 * Attaches the `gdp-wired` message handler to a Web Worker global (`self`), `MessagePort`, or Node `parentPort`.
 * Returns a cleanup function that detaches the listener.
 */
export function attachWorker(port?: WorkerPortLike, runtime: GdpWorkerRuntime = {}): () => void {
  const target = port ?? (globalThis as unknown as WorkerPortLike)
  const onData = (data: unknown) => {
    if (!data || typeof data !== 'object' || !('id' in data) || !('payload' in data)) return
    void handleAsyncRequest(data as GdpWorkerRequest, runtime).then(res => target.postMessage(res))
  }
  if (typeof target.addEventListener === 'function') {
    const listener = (ev: WorkerMessageEventLike) => onData(ev.data)
    target.addEventListener('message', listener)
    return () => target.removeEventListener?.('message', listener)
  }
  if (typeof target.on === 'function') {
    target.on('message', onData)
    return () => target.off?.('message', onData)
  }
  target.onmessage = (ev: WorkerMessageEventLike) => onData(ev.data)
  return () => { target.onmessage = null }
}

// --- ergonomic Promise client (main thread / caller side) ------------------------------------------------------------

export interface GdpWorkerClient {
  ping: () => Promise<{ok: true, everystate: {check: boolean, conform: boolean}}>
  proveMachine: (target: TlaTarget, laws: readonly Law[], opts?: WorkerProveOptions) => Promise<Verdict>
  proveSteps: (target: TlaTarget, laws: readonly Law[], stepLaws: readonly StepLaw[], opts?: WorkerProveOptions) => Promise<Verdict>
  inferLaws: (target: TlaTarget, laws: readonly Law[], stepLaws?: readonly StepLaw[], opts?: WorkerInferOptions) => Promise<Inferred>
  proveLeadsTo: (target: TlaTarget, laws: readonly Law[], liveness: KeyedLiveness, opts?: WorkerLeadsToOptions) => Promise<Verdict>
  refuteLeadsTo: (target: TlaTarget, laws: readonly Law[], liveness: KeyedLiveness, opts?: WorkerLeadsToOptions) => Promise<{ring: Ring, verdict: RingVerdict} | undefined>
  proveNeverEnds: (target: Loop | AnyLoopRule, opts?: WorkerNeverEndsOptions) => Promise<NeverEndsVerdict>
  checkDocument: (doc: InterchangeDocument) => Promise<InterchangeCheckResult>
  toTla: (target: TlaTarget, opts?: ToTlaOptions) => Promise<WorkerTlaEmission>
  checkWithEverystate: (target: TlaTarget, opts?: WorkerCheckOptions) => Promise<WorkerCheckWithEverystateResult>
  falsifyWithEverystate: (target: TlaTarget, opts?: WorkerCheckOptions) => Promise<WorkerFalsifyWithEverystateResult>
  conformWithEverystate: (target: TlaTarget, opts?: WorkerConformOptions) => Promise<WorkerConformWithEverystateResult>
  terminate: () => void
}

function detectRuleActionNames(target: TlaTarget, opts?: ToTlaOptions): {input: string, names: string[]} | undefined {
  if (opts?.actionNames || opts?.actionInput === false) return undefined
  const r = isChart(target) ? target.rule : isRule(target) ? target : undefined
  if (!r) return undefined
  const choiceOf = (name: string): readonly string[] | undefined => {
    const pair = r.parts.inputs.find(([n]) => n === name)
    if (!pair) return undefined
    const k = pair[1] as {values?: readonly string[], vars: (n: string) => string[]}
    return Array.isArray(k.values) && k.values.every(v => typeof v === 'string') && k.vars(name).length === 1 ? k.values : undefined
  }
  if (typeof opts?.actionInput === 'string') {
    const vals = choiceOf(opts.actionInput)
    return vals?.length ? {input: opts.actionInput, names: [...vals]} : undefined
  }
  for (const preferred of ['event', 'op', 'act', 'action']) {
    const vals = choiceOf(preferred)
    if (vals?.length) return {input: preferred, names: [...vals]}
  }
  return undefined
}

function detectRuleEnums(target: TlaTarget, existing?: Record<string, readonly string[]>): Record<string, readonly string[]> | undefined {
  const r = isChart(target) ? target.rule : isRule(target) ? target : undefined
  if (!r) return existing
  const out: Record<string, readonly string[]> = {}
  const add = (name: string, kind: unknown) => {
    const k = kind as {values?: readonly string[], vars: (n: string) => string[]}
    if (Array.isArray(k.values) && k.values.length > 0 && k.values.every(v => typeof v === 'string') && k.vars(name).length === 1) {
      out[name] = [...k.values]
    }
  }
  for (const [n, k] of r.parts.params) add(n, k)
  for (const [n, k] of r.parts.inputs) add(n, k)
  for (const [n, k] of r.kindsOfState()) add(n, k)
  if (existing) Object.assign(out, existing)
  return Object.keys(out).length ? out : undefined
}

function encodeTargetTlaOpts(target: TlaTarget, opts?: ToTlaOptions): {machine: Machine, opts?: ToTlaOptions} {
  const {machine} = extractTarget(target, opts?.laws ?? [], opts?.stepLaws ?? [])
  const actionNames = detectRuleActionNames(target, opts)
  const enums = detectRuleEnums(target, opts?.enums)
  const withMeta = actionNames || enums ? {...opts, ...(actionNames ? {actionNames} : {}), ...(enums ? {enums} : {})} : opts
  if (!withMeta) return {machine}
  if (withMeta.params && !withMeta.rawParams && (isRule(target) || isChart(target))) {
    const r = isChart(target) ? target.rule : target
    return {machine, opts: {...withMeta, params: r.encodeParams(withMeta.params as never), rawParams: true}}
  }
  return {machine, opts: withMeta}
}

function buildClient(send: <T>(payload: GdpWorkerPayload) => Promise<T>, terminate: () => void): GdpWorkerClient {
  return {
    ping: () => send({op: 'ping'}),
    proveMachine: (target, laws, opts) => {
      const {machine, kindLaws} = extractTarget(target, laws)
      return send({op: 'proveMachine', machine, laws: [...laws], kindLaws, ...(opts ? {opts} : {})})
    },
    proveSteps: (target, laws, stepLaws, opts) => {
      const {machine, kindLaws} = extractTarget(target, laws, stepLaws)
      return send({op: 'proveSteps', machine, laws: [...laws], stepLaws: [...stepLaws], kindLaws, ...(opts ? {opts} : {})})
    },
    inferLaws: (target, laws, stepLaws = [], opts) => {
      const {machine, kindLaws} = extractTarget(target, laws, stepLaws)
      return send({op: 'inferLaws', machine, laws: [...laws], stepLaws: [...stepLaws], kindLaws, ...(opts ? {opts} : {})})
    },
    proveLeadsTo: (target, laws, liveness, opts) => {
      const {machine, kindLaws} = extractTarget(target, laws)
      return send({op: 'proveLeadsTo', machine, laws: [...laws], liveness, kindLaws, ...(opts ? {opts} : {})})
    },
    refuteLeadsTo: (target, laws, liveness, opts) => {
      const {machine, kindLaws} = extractTarget(target, laws)
      return send({op: 'refuteLeadsTo', machine, laws: [...laws], liveness, kindLaws, ...(opts ? {opts} : {})})
    },
    proveNeverEnds: (target, opts) => {
      const lp = 'loop' in target ? target.loop : target
      return send({op: 'proveNeverEnds', loop: lp, ...(opts ? {opts} : {})})
    },
    checkDocument: document => send({op: 'checkDocument', document}),
    toTla: (target, opts) => {
      const {machine, opts: enc} = encodeTargetTlaOpts(target, opts)
      return send({op: 'toTla', machine, ...(enc ? {opts: enc} : {})})
    },
    checkWithEverystate: (target, opts) => {
      const {machine, opts: enc} = encodeTargetTlaOpts(target, opts)
      return send({op: 'checkWithEverystate', machine, ...(enc ? {opts: enc} : {})})
    },
    falsifyWithEverystate: (target, opts) => {
      const {machine, opts: enc} = encodeTargetTlaOpts(target, opts)
      return send({op: 'falsifyWithEverystate', machine, ...(enc ? {opts: enc} : {})})
    },
    conformWithEverystate: (target, opts) => {
      const {machine} = extractTarget(target, opts?.tla?.laws ?? [], opts?.tla?.stepLaws ?? [])
      const r = isChart(target) ? target.rule : isRule(target) ? target : undefined
      let encOpts = opts
      if (opts && r) {
        const next: WorkerConformOptions = {...opts}
        const actionNames = detectRuleActionNames(target, opts.tla)
        const enums = detectRuleEnums(target, opts.tla?.enums)
        if (actionNames || enums) next.tla = {...opts.tla, ...(actionNames ? {actionNames} : {}), ...(enums ? {enums} : {})}
        if (opts.params && !opts.raw) { next.params = r.encodeParams(opts.params as never); next.raw = true }
        if (next.tla?.params && !next.tla.rawParams) next.tla = {...next.tla, params: r.encodeParams(next.tla.params as never), rawParams: true}
        if (opts.requests && !opts.raw) {
          const rp = (next.params ?? next.tla?.params ?? {}) as Record<string, number>
          next.requests = opts.requests.map(req => r.encodeInput(req as never, rp as never))
          next.raw = true
        }
        if (opts.encodeObservations && Array.isArray(opts.trace)) {
          const emitted = toTla(target, {...next.tla, ...(next.params ? {params: next.params, rawParams: true} : {})})
          next.trace = (opts.trace as readonly EverystateObservation[]).map(obs => encodePartialObservation(target, emitted, obs))
          next.encodeObservations = false
        }
        encOpts = next
      }
      return send({op: 'conformWithEverystate', machine, ...(encOpts ? {opts: encOpts} : {})})
    },
    terminate,
  }
}

/** Wraps a Browser `Worker`, Bun `Worker`, `MessagePort`, or Node `worker_threads` `Worker` in a typed async prover client. */
export function createWorkerClient(worker: WorkerLike): GdpWorkerClient {
  let nextId = 1
  const pending = new Map<number, {resolve: (v: unknown) => void, reject: (e: Error) => void}>()
  let closed = false

  const onMessage = (data: unknown) => {
    if (!data || typeof data !== 'object' || !('id' in data)) return
    const res = data as GdpWorkerResponse
    const entry = pending.get(res.id)
    if (!entry) return
    pending.delete(res.id)
    if (res.ok) entry.resolve(res.value)
    else entry.reject(new Error(res.error))
  }

  let detach: () => void
  if (typeof worker.addEventListener === 'function') {
    const listener = (ev: WorkerMessageEventLike) => onMessage(ev.data)
    worker.addEventListener('message', listener)
    detach = () => worker.removeEventListener?.('message', listener)
  } else if (typeof worker.on === 'function') {
    worker.on('message', onMessage)
    detach = () => worker.off?.('message', onMessage)
  } else {
    worker.onmessage = (ev: WorkerMessageEventLike) => onMessage(ev.data)
    detach = () => { worker.onmessage = null }
  }

  const send = <T>(payload: GdpWorkerPayload): Promise<T> => {
    if (closed) return Promise.reject(new Error('gdp-wired/worker: worker client has been terminated'))
    const id = nextId++
    return new Promise<T>((resolve, reject) => {
      pending.set(id, {resolve: resolve as (v: unknown) => void, reject})
      worker.postMessage({id, payload} satisfies GdpWorkerRequest)
    })
  }

  const terminate = () => {
    if (closed) return
    closed = true
    detach()
    for (const [, entry] of pending) entry.reject(new Error('gdp-wired/worker: worker terminated'))
    pending.clear()
    void worker.terminate?.()
  }

  return buildClient(send, terminate)
}

/**
 * In-process async client backed by `handleWorkerRequest` on a macrotask/microtask turn (same typed API as
 * `createWorkerClient`, useful for SSR, tests, or environments without Web Workers).
 */
export function createAsyncProver(runtime: GdpWorkerRuntime = {}): GdpWorkerClient {
  let nextId = 1
  return buildClient(
    <T>(payload: GdpWorkerPayload) => new Promise<T>((resolve, reject) => {
      queueMicrotask(() => {
        void handleAsyncRequest({id: nextId++, payload}, runtime).then(res => {
          if (res.ok) resolve(res.value as T)
          else reject(new Error(res.error))
        }, reject)
      })
    }),
    () => { /* in-process: nothing to terminate */ },
  )
}

export type AsyncCallTarget = {worker?: GdpWorkerClient | WorkerLike, runtime?: GdpWorkerRuntime}

function clientFor(target?: AsyncCallTarget): {client: GdpWorkerClient, owned: boolean} {
  if (target?.worker) {
    const w = target.worker
    if ('proveMachine' in w && typeof w.proveMachine === 'function') return {client: w, owned: false}
    return {client: createWorkerClient(w as WorkerLike), owned: false}
  }
  return {client: createAsyncProver(target?.runtime), owned: true}
}

export function proveMachineAsync(target: TlaTarget, laws: readonly Law[], opts?: WorkerProveOptions & AsyncCallTarget): Promise<Verdict> {
  const {worker, runtime, ...rest} = opts ?? {}
  return clientFor({worker, runtime}).client.proveMachine(target, laws, rest)
}

export function proveStepsAsync(target: TlaTarget, laws: readonly Law[], stepLaws: readonly StepLaw[], opts?: WorkerProveOptions & AsyncCallTarget): Promise<Verdict> {
  const {worker, runtime, ...rest} = opts ?? {}
  return clientFor({worker, runtime}).client.proveSteps(target, laws, stepLaws, rest)
}

export function inferLawsAsync(target: TlaTarget, laws: readonly Law[], stepLaws: readonly StepLaw[] = [], opts?: WorkerInferOptions & AsyncCallTarget): Promise<Inferred> {
  const {worker, runtime, ...rest} = opts ?? {}
  return clientFor({worker, runtime}).client.inferLaws(target, laws, stepLaws, rest)
}

export function proveLeadsToAsync(target: TlaTarget, laws: readonly Law[], liveness: KeyedLiveness, opts?: WorkerLeadsToOptions & AsyncCallTarget): Promise<Verdict> {
  const {worker, runtime, ...rest} = opts ?? {}
  return clientFor({worker, runtime}).client.proveLeadsTo(target, laws, liveness, rest)
}

export function proveNeverEndsAsync(target: Loop | AnyLoopRule, opts?: WorkerNeverEndsOptions & AsyncCallTarget): Promise<NeverEndsVerdict> {
  const {worker, runtime, ...rest} = opts ?? {}
  return clientFor({worker, runtime}).client.proveNeverEnds(target, rest)
}

export function checkDocumentAsync(doc: InterchangeDocument, opts?: AsyncCallTarget): Promise<InterchangeCheckResult> {
  return clientFor(opts).client.checkDocument(doc)
}

export function checkWithEverystateAsync(target: TlaTarget, opts?: WorkerCheckOptions & AsyncCallTarget): Promise<WorkerCheckWithEverystateResult> {
  const {worker, runtime, ...rest} = opts ?? {}
  return clientFor({worker, runtime}).client.checkWithEverystate(target, rest)
}

export function falsifyWithEverystateAsync(target: TlaTarget, opts?: WorkerCheckOptions & AsyncCallTarget): Promise<WorkerFalsifyWithEverystateResult> {
  const {worker, runtime, ...rest} = opts ?? {}
  return clientFor({worker, runtime}).client.falsifyWithEverystate(target, rest)
}

export function conformWithEverystateAsync(target: TlaTarget, opts?: WorkerConformOptions & AsyncCallTarget): Promise<WorkerConformWithEverystateResult> {
  const {worker, runtime, ...rest} = opts ?? {}
  return clientFor({worker, runtime}).client.conformWithEverystate(target, rest)
}

export type {InterchangeCheckResult, InterchangeDocument, State}
export {interpret}
