// TLA+ and Everystate integration (`gdp-wired/tla`): emit any native gdp-wired Rule, Chart or Machine as a finite
// TLA+ specification and TLC configuration for `everystate` (github.com/mattzcarey/everystate), serialize concrete
// runs as JSONL observations for `everystate conform`, and run bounded model checking, simulation, temporal liveness
// and trace conformance with zero runtime dependency on `everystate`.
//
// Everything here is untrusted (docs/ARCHITECTURE.md): proofs remain the kernel's and Lean's. `toTla` never silently
// approximates features outside its finite translation (histories, opaque JS functions without a domain table,
// multi-step or input-reading step laws): each is refused with the reason.
import {type C, type Counted, type E, type Fn, type Law, type Machine, type MapUpdate, type Request, type State, cpair, directOf, evalC, fnValue, interpret, isArithmetic, numbersOf, pairedArgs, seeded} from './machine.ts'
import type {Kind, Rule} from './dsl.ts'
import type {Chart} from './chart.ts'
import {type Liveness, type Loop, type StepLaw, boundOf, eachParts, livenessHelpful, loopLiveness, mapArities, scope, sumRuntime} from '../kernel/kernel.ts'
import {allowed, watch} from './watch.ts'

// --- structural types matching everystate's WASM/JS API (no runtime or .d.ts import from 'everystate') ---------------

export interface EverystateSimulateOptions {
  traces?: number
  depth?: number
  seed?: number
  aril?: number
}

export interface EverystateCheckInput {
  root: string
  modules: Record<string, string>
  config: string
  deadlock?: boolean
  simulate?: boolean | EverystateSimulateOptions
  print?: (line: string) => void
}

export interface EverystateTraceStep {
  action: {name: string} | null
  state: string[]
}

export interface EverystateCheckResult {
  status: 'ok' | 'invariant' | 'invariant-init' | 'deadlock' | 'action-property' | 'implied-init' | 'liveness' | 'error' | 'assumption' | 'incomplete' | 'init-error'
  name?: string
  message?: string
  code?: number
  generated: number
  distinct: number
  queue: number
  depth: number
  mode?: 'simulate'
  traces?: number
  seed?: number
  aril?: number
  loopTo?: number
  loopAction?: {name: string} | null
  trace?: EverystateTraceStep[]
}

export interface EverystateCheckOutput {
  result: EverystateCheckResult
  model: {vars: {name: string}[]}
}

export type EverystateCheckFn = (input: EverystateCheckInput) => EverystateCheckOutput

export interface EverystateObservation {
  action?: string | null
  params?: unknown[] | Record<string, unknown>
  state?: Record<string, unknown>
  [key: string]: unknown
}

export interface EverystateConformInput {
  root: string
  modules: Record<string, string>
  config: string
  trace: string | EverystateObservation[]
  hidden?: number
  stutter?: boolean
  behavior?: boolean
  constraints?: boolean
  limit?: number
  print?: (line: string) => void
}

export interface EverystateConformResult {
  status: 'conforms' | 'mismatch' | 'invariant' | 'limit' | 'trace-error' | 'assumption' | 'error'
  message?: string
  name?: string
  line?: number
  observations: number
  ignored: number
  matched: number
  candidates: number
  failed?: {index: number, line: number, observation: EverystateObservation}
  lastMatched?: {index: number, line: number, candidates: number} | null
  before?: Record<string, unknown>[]
  nearest?: {action: string | null, differs: {var: string, observed: unknown, expected: unknown}[]}[]
  enabled?: {action: string, produces: Record<string, unknown>, matchesState: boolean}[]
  enabledMore?: number
  hints?: string[]
  notes?: string[]
  vars?: string[]
  behavior?: {line: number | null, action: string | null, state: Record<string, string>}[]
}

export type EverystateConformFn = (input: EverystateConformInput) => EverystateConformResult

// --- target & options ------------------------------------------------------------------------------------------------

// eslint-disable-next-line @typescript-eslint/no-explicit-any
type AnyRule = Rule<any, any, any, any, any, any, any, any>
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type AnyChart = Chart<any, any, any>
export type TlaTarget = Machine | AnyRule | AnyChart

export type DomainBound = number | {min: number, max: number} | readonly number[]
export type TlaFairness = 'none' | 'weak' | 'strong' | 'weak-actions' | 'strong-actions' | 'helpful'

export interface ToTlaOptions {
  /** Override the emitted TLA+ module name (defaults to a sanitized identifier derived from the rule's name). */
  module?: string
  /** Concrete parameter values (encoded via `rule.encodeParams` when given a Rule or Chart, or raw naturals). */
  params?: Record<string, unknown>
  /** Pass `true` when `params` already holds encoded raw natural parameter values for a Rule or Chart. */
  rawParams?: boolean
  /** Default upper bound `0..bound` for plain natural inputs and existential law witnesses (default `3`). */
  bound?: number
  /** Per-input finite domain bounds: `n` means `0..n`, `{min, max}` means `min..max`, `number[]` means an explicit set. */
  inputs?: Record<string, DomainBound>
  /** Key count `K` (keys `0..(K - 1)`) for maps, relations, carried maps and quantifiers (default `3`), or per-map counts. */
  keys?: number | Record<string, number>
  /** Max cell value `0..V` for carried input maps (`.carries(...)`, default `1`), or per-map max values. */
  inputMapMax?: number | Record<string, number>
  /** Upper bound `0..existsBound` for existential law witnesses (defaults to `bound`). */
  existsBound?: number
  /** Finite domain upper bound `0..n` for tabulating an opaque JS function declared via `.fns(...)`. */
  fnBounds?: Record<string, number>
  /** Split `Next` into named actions along a discrete `oneOf` input (auto-detected by default; `false` for one `Step` action). */
  actionInput?: string | false
  /** Explicit action names for a discrete natural input (e.g. `system`'s `act` input). */
  actionNames?: {input: string, names: readonly string[]}
  /** Name for the single action when `Next` is not split by an event/op input (default `'Step'`). */
  stepName?: string
  /** Invariants to emit and register as `INVARIANT` in the `.cfg`. */
  laws?: readonly Law[]
  /** One-step state/map properties to emit as `[][P]_vars` and register as `PROPERTY` in the `.cfg`. */
  stepLaws?: readonly StepLaw[]
  /** Liveness claims (`from ~> to`, including keyed `leadsTo`) to emit and register as `PROPERTY` in the `.cfg`. */
  liveness?: readonly (Liveness & {forall?: string})[]
  /** Fairness added to `Spec` when `SPECIFICATION Spec` is emitted (defaults to `'weak'` if `liveness` is given, else `'none'`). */
  fairness?: TlaFairness
  /** Whether to check for deadlocks (`false` emits `CHECK_DEADLOCK FALSE` in `.cfg`). */
  deadlock?: boolean
  /** Optional TLA+ `CONSTRAINT` operator name (defined via `extraDefs`) or raw expression emitted as `StateConstraint`. */
  stateConstraint?: string
  /** Optional TLA+ `SYMMETRY` operator name (defined via `extraDefs`). */
  symmetry?: string
  /** Emit a multiset-of-key-profiles `VIEW GdpSymView` for 1-arity integer-keyed maps (non-temporal checks only). */
  symmetryView?: boolean
  /** Emit a 1-bit `gdp_tick` toggle variable so self-loop steps change `vars` during temporal/lasso checks. */
  stepToggle?: boolean
  /** Emit `EXTENDS TLC` and `INVARIANT GdpSample` (`PrintT(<<stateVars...>>)`) to harvest reachable states via `print`. */
  printState?: boolean
  /** Additional raw TLA+ definitions appended to the module before `====`. */
  extraDefs?: readonly string[]
  /** Additional `INVARIANT` names (defined in `extraDefs`) appended to `.cfg`. */
  extraInvariants?: readonly string[]
  /** Additional `PROPERTY` names (defined in `extraDefs`) appended to `.cfg` (automatically switches `.cfg` to `SPECIFICATION Spec`). */
  extraProperties?: readonly string[]
  /** Record chosen step inputs in auxiliary TLA+ variables (with `VIEW GdpView` when non-temporal) so `everystate` traces replay directly on `interpret(m)`. */
  recordInputs?: boolean
  /** Additional raw lines appended to `.cfg`. */
  extraConfig?: readonly string[]
}

/** Optional caller-supplied `everystate` configuration passed into `proveRule`, `inferLaws`, `searchCounted`, `proveLeadsTo`, `proveNeverEnds`, or `chart.check()`. */
export interface EverystateHookOptions {
  /** `everystate`'s `check` function (supplied by the caller). */
  check: EverystateCheckFn
  /** Concrete parameter instances to explore (defaults to small valid combinations meeting `m.pre`). */
  params?: readonly Record<string, unknown>[]
  /** Pass `true` when `params` already holds raw encoded natural values. */
  rawParams?: boolean
  /** Default input domain upper bound (default `3`). */
  bound?: number
  /** Per-input domain bounds override. */
  inputs?: Record<string, DomainBound>
  /** Key count for maps, relations, carried maps and quantifiers (default `3`). */
  keys?: number | Record<string, number>
  /** Max cell value for carried input maps (default `1`). */
  inputMapMax?: number | Record<string, number>
  /** Existential witness bound (defaults to `bound`). */
  existsBound?: number
  /** Tabulation bounds for opaque JS functions declared via `.fns(...)`. */
  fnBounds?: Record<string, number>
  /** Random simulation mode (`everystate`'s `simulate`) instead of exhaustive BFS. */
  simulate?: boolean | EverystateSimulateOptions
  /** Optional TLA+ `CONSTRAINT` expression or operator name. */
  stateConstraint?: string
  /** Optional TLA+ `SYMMETRY` operator name (defined via `extraDefs`). */
  symmetry?: string
  /** Opt-in integer-key multiset `VIEW GdpSymView` reduction for unordered maps. */
  symmetryView?: boolean
  /** Additional raw TLA+ definitions. */
  extraDefs?: readonly string[]
  /** Additional raw `.cfg` lines. */
  extraConfig?: readonly string[]
  /** Max distinct parameter instances to try when `params` is omitted (default `3`). */
  maxInstances?: number
}

export type EverystateHook = EverystateCheckFn | EverystateHookOptions

export interface FalsifiedRun {
  law: string
  depth: number
  witness: Record<string, number>
  params: Record<string, number>
  trace: Request[]
  states: State[]
  result: EverystateCheckResult
}

export interface TlaEmission {
  /** Root TLA+ module name. */
  module: string
  /** Complete `.tla` module source. */
  tla: string
  /** Complete TLC / `everystate` `.cfg` source. */
  cfg: string
  /** Resolved concrete raw parameter values used in `.cfg`. */
  params: Record<string, number>
  /** Key count per map/relation/carried map (`0..(K - 1)`). */
  keys: Record<string, number>
  /** Map arity (`1` plain, `> 1` tuple-keyed relation). */
  arities: Record<string, number>
  /** Mapping from machine names to emitted TLA+ identifiers. */
  names: {
    params: Record<string, string>
    scalars: Record<string, string>
    maps: Record<string, string>
    inputs: Record<string, string>
    inputMaps: Record<string, string>
    invariants: Record<string, string>
    properties: Record<string, string>
    recordedInputs?: Record<string, string>
    recordedInputMaps?: Record<string, string>
  }
  /** Emitted TLA+ variable names in declaration order (state variables first, followed by any recorded-input variables). */
  vars: string[]
  /** State-only TLA+ variable names (excluding recorded-input auxiliary variables). */
  stateVars: string[]
  /** Action names emitted in `Next`. */
  actions: string[]
  /** Action discriminator info when `Next` was split into named actions. */
  actionSplit?: {input: string, names: string[]}
  /** Project a gdp-wired runtime `State` to a JSON object matching the emitted TLA+ variables. */
  project: (st: State) => Record<string, unknown>
  /** Determine the emitted TLA+ action name for a raw encoded request. */
  actionOf: (req: Request) => string
  /** Build one `everystate conform` observation from a runtime `State` and optional raw request. */
  observation: (st: State, req?: Request) => EverystateObservation
}

export interface EverystateLasso {
  /** 0-based state index the lasso returns to, or `-1` when the lasso stutters forever on the final state. */
  loopTo: number
  /** True when `loopTo === -1` (infinite stuttering on the final state). */
  stuttering: boolean
  /** Requests from the initial state to the cycle entry (or to the stuttering state). */
  stem: Request[]
  /** Requests traversed inside the cycle (empty when stuttering). */
  cycle: Request[]
}

export interface EverystateReplayResult {
  /** True only when every step was allowed by `interpret(m)` and every replayed scalar/map cell matched `everystate`'s trace. */
  verified: boolean
  params: Record<string, number>
  requests: Request[]
  states: State[]
  /** Present for liveness counterexamples (`result.status === 'liveness'`). */
  lasso?: EverystateLasso
  mismatch?: string
}

export interface FalsifyWithEverystateResult {
  /** True ONLY when `everystate` found an invariant violation AND independent `interpret(m)` + `watch` replay confirmed it. */
  refuted: boolean
  /** True when `everystate`'s trace replayed cleanly on `interpret(m)` with every state matching (also covers liveness lassos). */
  verified: boolean
  /** Name of the refuted `Law` (when `refuted` is `true`). */
  law?: string
  params: Record<string, number>
  requests?: Request[]
  states?: State[]
  lasso?: EverystateLasso
  result: EverystateCheckResult
  model: {vars: {name: string}[]}
  emitted: TlaEmission
  mismatch?: string
}

export interface TraceOptions {
  /** Emit observations matching a `toTla` emission directly. */
  emitted?: TlaEmission
  /** Use `rule.compiled()` instead of `interpret(machine)` (default `false`). */
  compiled?: boolean
  /** Pass `true` when `params` and `requests` are already encoded raw Machine values. */
  raw?: boolean
  /** Action on a request rejected by `assume` / `pre`: `'throw'` (default) or `'skip'`. */
  onDisallowed?: 'throw' | 'skip'
  /** Custom state projector for checking against a hand-written TLA+ spec. */
  project?: (decoded: Record<string, unknown>, raw: State) => Record<string, unknown>
  /** Custom action namer for checking against a hand-written TLA+ spec. */
  action?: (req: unknown, rawReq: Request, before: State, after: State) => string | null | undefined
  /** Optional action parameters extractor for `everystate conform` (`Observation.params`). */
  actionParams?: (req: unknown, rawReq: Request) => unknown[] | Record<string, unknown> | undefined
}

export interface CheckWithEverystateOptions extends ToTlaOptions {
  /** Extra supporting TLA+ modules if referenced by `extraDefs`. */
  modules?: Record<string, string>
  /** Random simulation mode (`everystate`'s `simulate`). */
  simulate?: boolean | EverystateSimulateOptions
  /** Callback for `Print`/`PrintT`. */
  print?: (line: string) => void
}

export interface CheckWithEverystateResult {
  ok: boolean
  result: EverystateCheckResult
  model: {vars: {name: string}[]}
  emitted: TlaEmission
}

export interface ConformSpec {
  root: string
  modules: Record<string, string>
  config: string
}

export interface ConformWithEverystateOptions extends TraceOptions {
  /** External hand-written TLA+ spec. When omitted, `toTla(target, tla)` is emitted and checked. */
  spec?: ConformSpec
  /** Options passed to `toTla` when neither `spec` nor `emitted` is supplied. */
  tla?: ToTlaOptions
  /** Concrete parameter values (encoded via `rule.encodeParams` unless `raw: true`). */
  params?: Record<string, unknown>
  /** Raw external/production JSONL string or `Observation[]` log to validate directly against the spec (supports partial state, `"...": true` rest markers, `hidden`, `stutter`, `behavior`). */
  trace?: string | readonly EverystateObservation[]
  /** When `trace` is an `Observation[]` carrying decoded `Rule`/`Chart` domain values (e.g. `oneOf` strings, booleans, signed ints), encode them into emitted TLA+ variable names while keeping omitted fields partial. */
  encodeObservations?: boolean
  /** Explicit sequence of requests to replay and validate. */
  requests?: readonly unknown[]
  /** When `requests` and `trace` are omitted, generate this many seeded random runs from the start (default `25`). */
  runs?: number
  /** Steps per generated random run when `requests` and `trace` are omitted (default `10`). */
  depth?: number
  /** Seed for generated runs (default `1`). */
  seed?: number
  /** Default upper bound for randomly drawn natural inputs (default `3`, or `tla.bound`). */
  bound?: number
  /** Forwarded to `everystate`'s `conform`: allow up to N unlogged steps before each observation. */
  hidden?: number
  /** Forwarded to `everystate`'s `conform`: allow unchanged snapshots without an action. */
  stutter?: boolean
  /** Forwarded to `everystate`'s `conform`: include a matching full-state behaviour. */
  behavior?: boolean
  /** Forwarded to `everystate`'s `conform`: enforce `.cfg` `CONSTRAINT`s (default `true`). */
  constraints?: boolean
  /** Forwarded to `everystate`'s `conform`: max consistent spec states before stopping with `'limit'`. */
  limit?: number
  /** Callback for `Print`/`PrintT`. */
  print?: (line: string) => void
}

export interface ConformWithEverystateResult {
  ok: boolean
  /** Total observations matched across all checked traces. */
  checked: number
  /** Number of traces checked. */
  runs: number
  /** Last (or first failing) `everystate conform` result. */
  result: EverystateConformResult
  /** Last (or first failing) trace in JSONL form. */
  trace: string
  /** Emitted TLA+ when generated automatically. */
  emitted?: TlaEmission
  /** Human-readable failure summary when `ok` is `false`. */
  failure?: string
}

export interface TraceRecorderOptions {
  /** Pre-emitted TLA+ specification (otherwise generated from `target` and `tla`). */
  emitted?: TlaEmission
  /** Options passed to `toTla` when `emitted` is omitted. */
  tla?: ToTlaOptions
  /** External hand-written TLA+ spec (when recording against a spec other than `toTla(target)`). */
  spec?: ConformSpec
  /** Custom state projector (applied to each recorded state snapshot). */
  project?: (partialState: Record<string, unknown>) => Record<string, unknown>
}

export interface TraceRecorder {
  /** Record one state observation (partial or full decoded `Rule`/`Chart` state, or raw TLA+ state) with optional action name and params. */
  observe: (state: Record<string, unknown>, action?: string | null, params?: unknown[] | Record<string, unknown>) => EverystateObservation
  /** Recorded observations so far. */
  toObservations: () => EverystateObservation[]
  /** Recorded observations serialized as JSONL for `everystate conform`. */
  toJsonl: () => string
  /** Validate the recorded log directly with `everystate`'s `conform`. */
  conform: (everystateConform: EverystateConformFn, opts?: Pick<ConformWithEverystateOptions, 'hidden' | 'stutter' | 'behavior' | 'constraints' | 'limit' | 'print'>) => ConformWithEverystateResult
  /** Clear recorded observations. */
  reset: () => void
  /** The emitted TLA+ specification (when generated from `target`). */
  emitted?: TlaEmission
}

export interface SampleStatesOptions {
  /** Max distinct `(params, state)` samples to collect across instances (default `1500`). */
  maxStates?: number
  /** Use multiset-of-key-profiles symmetry `VIEW` for BFS (`'auto'` uses symmetry BFS on bounded 1-arity map models + simulation fallback). */
  symmetryView?: boolean | 'auto'
  /** Explicit random simulation options (`everystate`'s `simulate`). */
  simulate?: boolean | EverystateSimulateOptions
  /** Explicit TLA+ state constraint capping BFS exploration. */
  stateConstraint?: string
  /** Override parameter instances. */
  params?: readonly Record<string, unknown>[]
  rawParams?: boolean
}

export interface VetCandidatesResult {
  kept: Law[]
  dropped: {law: Law, run: FalsifiedRun}[]
}

// --- helpers ---------------------------------------------------------------------------------------------------------

const TLA_RESERVED = new Set([
  'ACTION', 'ASSUME', 'ASSUMPTION', 'AXIOM', 'BOOLEAN', 'BY', 'CASE', 'CHOOSE', 'CONSTANT', 'CONSTANTS',
  'COROLLARY', 'DEF', 'DEFINE', 'DEFS', 'DOMAIN', 'ELSE', 'ENABLED', 'EXCEPT', 'EXTENDS', 'FALSE', 'HAVE',
  'HIDE', 'IF', 'IN', 'INSTANCE', 'INT', 'LAMBDA', 'LEMMA', 'LET', 'LOCAL', 'MODULE', 'NEW', 'OBVIOUS',
  'OMITTED', 'ONLY', 'OTHER', 'PICK', 'PROOF', 'PROPOSITION', 'QED', 'RECURSIVE', 'SF_', 'STATE', 'STRING',
  'SUBSET', 'SUFFICES', 'TAKE', 'TEMPORAL', 'THEN', 'THEOREM', 'TRUE', 'UNCHANGED', 'UNION', 'USE', 'VARIABLE',
  'VARIABLES', 'WF_', 'WITH', 'WITNESS',
  // Standard module / helper / top-level names we reserve so user names never collide with emitted definitions.
  'Nat', 'Int', 'Real', 'Seq', 'Head', 'Tail', 'Len', 'Append', 'SubSeq', 'SelectSeq', 'Cardinality', 'IsFiniteSet',
  'Init', 'Next', 'Spec', 'Pre', 'vars', 'StateConstraint', 'GdpView', 'GdpSymView', 'GdpSample', 'GdpTick', 'PrintT',
  'GdpSub', 'GdpMin', 'GdpMax', 'GdpGet', 'GdpPair', 'GdpUnpair0', 'GdpUnpair1', 'GdpSum',
])

const isRule = (t: TlaTarget): t is AnyRule => typeof t === 'object' && t !== null && 'machine' in t
const isChart = (t: TlaTarget): t is AnyChart => typeof t === 'object' && t !== null && 'rule' in t && !('machine' in t)

function unwrap(target: TlaTarget): {machine: Machine, rule?: AnyRule} {
  if (isChart(target)) return {machine: target.rule.machine, rule: target.rule}
  if (isRule(target)) return {machine: target.machine, rule: target}
  return {machine: target}
}

function makeNamer() {
  const used = new Set<string>(TLA_RESERVED)
  const fresh = (raw: string, fallback = 'id', prefix = ''): string => {
    let base = `${prefix}${raw}`.replace(/[^A-Za-z0-9_]+/g, '_').replace(/^_+|_+$/g, '')
    if (!base || !/^[A-Za-z]/.test(base)) base = `${fallback}_${base || 'x'}`
    if (!used.has(base)) { used.add(base); return base }
    let i = 1
    while (used.has(`${base}_${i}`)) i++
    const out = `${base}_${i}`
    used.add(out)
    return out
  }
  return {fresh, reserve: (s: string) => used.add(s)}
}

const naturalNumber = (v: unknown, what: string): number => {
  if (typeof v !== 'number' || !Number.isSafeInteger(v) || v < 0) throw new RangeError(`${what} must be a natural number, not ${String(v)}`)
  return v
}

function resolveParams(m: Machine, rule: AnyRule | undefined, raw: Record<string, unknown> | undefined, rawParams: boolean): Record<string, number> {
  if (!m.params.length) return {}
  if (!raw) throw new Error(`toTla(${m.name}): provide concrete values for params (${m.params.join(', ')})`)
  const encoded: Record<string, number> = rule && !rawParams ? rule.encodeParams(raw as never) : Object.fromEntries(Object.entries(raw).map(([k, v]) => [k, naturalNumber(v, `param ${k}`)]))
  const out: Record<string, number> = {}
  for (const p of m.params) {
    if (!Object.hasOwn(encoded, p)) throw new Error(`toTla(${m.name}): missing value for param ${p}`)
    out[p] = naturalNumber(encoded[p], `param ${p}`)
  }
  return out
}

// Extract tight static upper bounds from `m.assume` (e.g. `x < 5`, `x <= 3`, `x < size`, `x = 0 \/ x = 1`).
function assumedBounds(c: C | undefined, params: Record<string, number>): Map<string, number> {
  const out = new Map<string, number>()
  const note = (name: string, hi: number) => {
    if (!Number.isSafeInteger(hi) || hi < 0) return
    const prev = out.get(name)
    if (prev === undefined || hi < prev) out.set(name, hi)
  }
  const constOf = (e: E): number | undefined => {
    if (e.op === 'const') return e.value
    if (e.op === 'var' && Object.hasOwn(params, e.name)) return params[e.name]
    if (e.op === 'add') { const a = constOf(e.a), b = constOf(e.b); return a !== undefined && b !== undefined ? a + b : undefined }
    if (e.op === 'sub') { const a = constOf(e.a), b = constOf(e.b); return a !== undefined && b !== undefined ? Math.max(0, a - b) : undefined }
    if (e.op === 'mul') { const a = constOf(e.a); return a !== undefined ? e.k * a : undefined }
    return undefined
  }
  const visit = (x: C | undefined): void => {
    if (!x) return
    if (x.op === 'and') { for (const y of x.xs) visit(y); return }
    if ((x.op === '<' || x.op === '<=' || x.op === '=') && x.a.op === 'var') {
      const k = constOf(x.b)
      if (k !== undefined) note(x.a.name, x.op === '<' ? k - 1 : k)
    }
    if ((x.op === '<' || x.op === '<=' || x.op === '=') && x.b.op === 'var') {
      if (x.op === '=') { const k = constOf(x.a); if (k !== undefined) note(x.b.name, k) }
    }
    if (x.op === 'or' && x.xs.length > 0) {
      const first = x.xs[0]!
      if (first.op === '=' && first.a.op === 'var') {
        const name = first.a.name
        const vals: number[] = []
        let allEq = true
        for (const y of x.xs) {
          if (y.op === '=' && y.a.op === 'var' && y.a.name === name) {
            const k = constOf(y.b)
            if (k !== undefined) { vals.push(k); continue }
          }
          allEq = false; break
        }
        if (allEq && vals.length) note(name, Math.max(...vals))
      }
    }
  }
  visit(c)
  return out
}

function domainExpr(bound: DomainBound, what: string): string {
  if (typeof bound === 'number') {
    const hi = naturalNumber(bound, what)
    return `0..${hi}`
  }
  if (Array.isArray(bound)) {
    const vals = [...new Set(bound.map(v => naturalNumber(v, what)))].sort((a, b) => a - b)
    return `{${vals.join(', ')}}`
  }
  const b = bound as {min: number, max: number}
  const lo = naturalNumber(b.min, `${what}.min`), hi = naturalNumber(b.max, `${what}.max`)
  if (lo > hi) throw new RangeError(`${what}: min (${lo}) exceeds max (${hi})`)
  return `${lo}..${hi}`
}

function domainValues(bound: DomainBound, what: string): number[] {
  if (typeof bound === 'number') {
    const hi = naturalNumber(bound, what)
    return Array.from({length: hi + 1}, (_, i) => i)
  }
  if (Array.isArray(bound)) return [...new Set(bound.map(v => naturalNumber(v, what)))].sort((a, b) => a - b)
  const b = bound as {min: number, max: number}
  const lo = naturalNumber(b.min, `${what}.min`), hi = naturalNumber(b.max, `${what}.max`)
  if (lo > hi) throw new RangeError(`${what}: min (${lo}) exceeds max (${hi})`)
  return Array.from({length: hi - lo + 1}, (_, i) => lo + i)
}

function detectActionSplit(m: Machine, rule: AnyRule | undefined, opts: ToTlaOptions): {input: string, names: string[]} | undefined {
  if (opts.actionNames) {
    const {input, names} = opts.actionNames
    if (!m.inputs.includes(input)) throw new Error(`toTla(${m.name}): actionNames.input ${input} is not an input of ${m.name}`)
    if (!names.length) throw new Error(`toTla(${m.name}): actionNames.names must be nonempty`)
    return {input, names: [...names]}
  }
  if (opts.actionInput === false) return undefined
  const kinds = rule ? rule.parts.inputs : []
  const choiceOf = (name: string): readonly string[] | undefined => {
    const pair = kinds.find(([n]) => n === name)
    if (!pair) return undefined
    const k = pair[1] as Kind<unknown> & {values?: readonly string[]}
    return Array.isArray(k.values) && k.values.every(v => typeof v === 'string') && k.vars(name).length === 1 ? k.values : undefined
  }
  if (typeof opts.actionInput === 'string') {
    const vals = choiceOf(opts.actionInput)
    if (!vals) throw new Error(`toTla(${m.name}): actionInput ${opts.actionInput} is not a oneOf input; pass actionNames instead`)
    return {input: opts.actionInput, names: [...vals]}
  }
  for (const preferred of ['event', 'op', 'act', 'action']) {
    const vals = choiceOf(preferred)
    if (vals && vals.length > 0) return {input: preferred, names: [...vals]}
  }
  return undefined
}

const isCond = (t: E | C): t is C => t.op === '<' || t.op === '<=' || t.op === '=' || t.op === 'and' || t.op === 'or' || t.op === 'not' || t.op === 'flag' || t.op === 'all'

function collectVarReads(t: E | C, out = new Set<string>()): Set<string> {
  const goE = (e: E): void => {
    switch (e.op) {
      case 'var': out.add(e.name); break
      case 'const': break
      case 'mul': case 'proj': goE(e.a); break
      case 'add': case 'sub': case 'min': case 'max': case 'prod': case 'tup': goE(e.a); goE(e.b); break
      case 'if': goC(e.c); goE(e.then); goE(e.else); break
      case 'get': goE(e.key); break
    }
  }
  const goC = (c: C): void => {
    switch (c.op) {
      case '<': case '<=': case '=': goE(c.a); goE(c.b); break
      case 'and': case 'or': for (const y of c.xs) goC(y); break
      case 'not': goC(c.x); break
      case 'flag': break
      case 'all': {
        const inner = new Set<string>()
        collectVarReads(c.c, inner)
        for (const k of boundOf(c)) inner.delete(k)
        for (const v of inner) out.add(v)
        break
      }
    }
  }
  if (isCond(t)) goC(t)
  else goE(t)
  return out
}

function collectMapReads(t: E | C, out = new Set<string>()): Set<string> {
  const goE = (e: E): void => {
    switch (e.op) {
      case 'var': case 'const': break
      case 'mul': case 'proj': goE(e.a); break
      case 'add': case 'sub': case 'min': case 'max': case 'prod': case 'tup': goE(e.a); goE(e.b); break
      case 'if': goC(e.c); goE(e.then); goE(e.else); break
      case 'get': out.add(e.map); goE(e.key); break
    }
  }
  const goC = (c: C): void => {
    switch (c.op) {
      case '<': case '<=': case '=': goE(c.a); goE(c.b); break
      case 'and': case 'or': for (const y of c.xs) goC(y); break
      case 'not': goC(c.x); break
      case 'flag': break
      case 'all': goC(c.c); break
    }
  }
  if (isCond(t)) goC(t)
  else goE(t)
  return out
}

function collectFlagReads(t: E | C, out = new Set<string>()): Set<string> {
  const goE = (e: E): void => {
    switch (e.op) {
      case 'var': case 'const': break
      case 'mul': case 'proj': goE(e.a); break
      case 'add': case 'sub': case 'min': case 'max': case 'prod': case 'tup': goE(e.a); goE(e.b); break
      case 'if': goC(e.c); goE(e.then); goE(e.else); break
      case 'get': goE(e.key); break
    }
  }
  const goC = (c: C): void => {
    switch (c.op) {
      case '<': case '<=': case '=': goE(c.a); goE(c.b); break
      case 'and': case 'or': for (const y of c.xs) goC(y); break
      case 'not': goC(c.x); break
      case 'flag': out.add(c.name); break
      case 'all': goC(c.c); break
    }
  }
  if (isCond(t)) goC(t)
  else goE(t)
  return out
}

// All Cantor-paired integer keys for an n-arity relation with each coordinate in `0..(k - 1)`.
function tupleDomainKeys(arity: number, k: number): number[] {
  if (arity <= 1) return Array.from({length: k}, (_, i) => i)
  const out: number[] = []
  const go = (i: number, acc: number[]): void => {
    if (i === arity) {
      out.push(acc.slice(0, -1).reduceRight((b, a) => cpair(a, b), acc.at(-1)!))
      return
    }
    for (let x = 0; x < k; x++) go(i + 1, [...acc, x])
  }
  go(0, [])
  return out
}

function tupleDomainTla(arity: number, k: number): string {
  if (arity <= 1) return `0..${k - 1}`
  const vars = Array.from({length: arity}, (_, i) => `k${i + 1}`)
  const expr = vars.slice(0, -1).reduceRight((b, a) => `GdpPair(${a}, ${b})`, vars.at(-1)!)
  return `{${expr} : ${vars.map(v => `${v} \\in 0..${k - 1}`).join(', ')}}`
}

// --- TLA+ emitter ----------------------------------------------------------------------------------------------------

export function toTla(target: TlaTarget, opts: ToTlaOptions = {}): TlaEmission {
  const {machine: rawMachine, rule} = unwrap(target)
  if (rawMachine.history) throw new Error(`toTla(${rawMachine.name}): machines with .log histories are not supported yet`)
  const m = rawMachine.sums && Object.keys(rawMachine.sums).length ? sumRuntime(rawMachine) : rawMachine
  const laws = opts.laws ?? [], stepLaws = opts.stepLaws ?? [], liveness = opts.liveness ?? []
  scope(m, [...laws])

  const params = resolveParams(m, rule, opts.params, opts.rawParams ?? false)
  const defaultBound = naturalNumber(opts.bound ?? 3, 'bound')
  const existsBound = naturalNumber(opts.existsBound ?? defaultBound, 'existsBound')
  const defaultKeys = typeof opts.keys === 'number' ? naturalNumber(opts.keys, 'keys') : 3
  const keysOfMap = (name: string): number => {
    if (typeof opts.keys === 'object' && opts.keys && Object.hasOwn(opts.keys, name)) return naturalNumber(opts.keys[name], `keys.${name}`)
    return defaultKeys
  }
  const inputMapMaxOf = (name: string): number => {
    if (typeof opts.inputMapMax === 'number') return naturalNumber(opts.inputMapMax, 'inputMapMax')
    if (typeof opts.inputMapMax === 'object' && opts.inputMapMax && Object.hasOwn(opts.inputMapMax, name)) return naturalNumber(opts.inputMapMax[name], `inputMapMax.${name}`)
    return 1
  }

  const arities = mapArities(m, [...laws])
  const namer = makeNamer()
  const modName = namer.fresh(opts.module ?? m.name, 'Spec')
  const paramNames: Record<string, string> = {}
  const scalarNames: Record<string, string> = {}
  const mapNames: Record<string, string> = {}
  const inputNames: Record<string, string> = {}
  const inputMapNames: Record<string, string> = {}
  const flagNames: Record<string, string> = {}
  const fnNames: Record<string, string> = {}
  const countNames: Record<string, string> = {}

  for (const p of m.params) paramNames[p] = namer.fresh(p, 'p')
  for (const s of Object.keys(m.state)) scalarNames[s] = namer.fresh(s, 's')
  for (const mp of Object.keys(m.maps ?? {})) mapNames[mp] = namer.fresh(mp, 'M')
  for (const i of m.inputs) inputNames[i] = namer.fresh(i, 'in')
  for (const im of m.inputMaps ?? []) inputMapNames[im] = namer.fresh(im, 'I')
  for (const f of Object.keys(m.step.flags ?? {})) flagNames[f] = namer.fresh(f, 'f', 'f_')
  for (const fn of Object.keys(m.fns ?? {})) if (!isArithmetic(fn)) fnNames[fn] = namer.fresh(fn, 'fn', 'GdpFn_')
  for (const cn of Object.keys(m.counts ?? {})) countNames[cn] = namer.fresh(cn, 'cnt', 'GdpCount_')

  const mapKeyCounts: Record<string, number> = {}
  for (const mp of [...Object.keys(m.maps ?? {}), ...(m.inputMaps ?? [])]) {
    const k = keysOfMap(mp)
    if (k < 1) throw new RangeError(`toTla(${m.name}): keys for ${mp} must be at least 1, not ${k}`)
    mapKeyCounts[mp] = k
  }
  const quantKeys = defaultKeys
  if (quantKeys < 1) throw new RangeError(`toTla(${m.name}): keys must be at least 1, not ${quantKeys}`)

  const varIdent = (name: string, bound: Record<string, string>, primed = false): string => {
    if (Object.hasOwn(bound, name)) return bound[name]!
    if (Object.hasOwn(paramNames, name)) return paramNames[name]!
    if (Object.hasOwn(scalarNames, name)) return primed ? `${scalarNames[name]!}'` : scalarNames[name]!
    if (Object.hasOwn(inputNames, name)) return inputNames[name]!
    if (name.endsWith("'") && Object.hasOwn(scalarNames, name.slice(0, -1))) return `${scalarNames[name.slice(0, -1)]!}'`
    throw new Error(`toTla(${m.name}): unknown variable ${name}`)
  }

  const mapIdent = (name: string, primed = false): string => {
    if (Object.hasOwn(mapNames, name)) return primed ? `${mapNames[name]!}'` : mapNames[name]!
    if (Object.hasOwn(inputMapNames, name)) return inputMapNames[name]!
    if (name.endsWith("'") && Object.hasOwn(mapNames, name.slice(0, -1))) return `${mapNames[name.slice(0, -1)]!}'`
    throw new Error(`toTla(${m.name}): unknown map ${name}`)
  }

  // Track which built-in helpers are actually referenced so generated TLA+ stays minimal and readable.
  const used = {sub: false, min: false, max: false, get: false, pair: false, unpair: false, sum: false, finiteSets: false}

  // Classify counts: state-level (read no request input or carried map) vs step-level.
  const requestVars = new Set<string>(m.inputs), requestMaps = new Set<string>(m.inputMaps ?? [])
  const stepCounts = new Set<string>()
  for (const [cn, def] of Object.entries(m.counts ?? {})) {
    const vr = collectVarReads(def.below, collectVarReads(def.body))
    const mr = collectMapReads(def.below, collectMapReads(def.body))
    if ([...vr].some(v => requestVars.has(v)) || [...mr].some(mp => requestMaps.has(mp))) stepCounts.add(cn)
  }

  // Validate and prepare functions (`m.fns`): built-in div/mod/const, recur, or explicitly tabulated via `fnBounds`.
  const fnDefs: string[] = []
  const directKinds = new Map<string, ReturnType<typeof directOf>>()
  const tabulatedFns = new Set<string>()
  const emitFnExpr = (e: E, env: Record<string, string>, uses: Record<string, Fn>): string => {
    switch (e.op) {
      case 'var': return env[e.name]!
      case 'const': return String(e.value)
      case 'add': return `(${emitFnExpr(e.a, env, uses)} + ${emitFnExpr(e.b, env, uses)})`
      case 'sub': used.sub = true; return `GdpSub(${emitFnExpr(e.a, env, uses)}, ${emitFnExpr(e.b, env, uses)})`
      case 'mul': return `(${e.k} * ${emitFnExpr(e.a, env, uses)})`
      case 'prod': return `(${emitFnExpr(e.a, env, uses)} * ${emitFnExpr(e.b, env, uses)})`
      case 'min': used.min = true; return `GdpMin(${emitFnExpr(e.a, env, uses)}, ${emitFnExpr(e.b, env, uses)})`
      case 'max': used.max = true; return `GdpMax(${emitFnExpr(e.a, env, uses)}, ${emitFnExpr(e.b, env, uses)})`
      case 'if': return `(IF ${emitFnCond(e.c, env, uses)} THEN ${emitFnExpr(e.then, env, uses)} ELSE ${emitFnExpr(e.else, env, uses)})`
      case 'tup': used.pair = true; return `GdpPair(${emitFnExpr(e.a, env, uses)}, ${emitFnExpr(e.b, env, uses)})`
      case 'proj': used.unpair = true; return `GdpUnpair${e.k}(${emitFnExpr(e.a, env, uses)})`
      case 'get': {
        const sub = uses[e.map]
        if (!sub) throw new Error(`toTla(${m.name}): recurrence references unknown helper ${e.map}`)
        return emitFnCall(e.map, sub, e.key, x => emitFnExpr(x, env, uses))
      }
    }
  }
  const emitFnCond = (c: C, env: Record<string, string>, uses: Record<string, Fn>): string => {
    switch (c.op) {
      case '<': return `(${emitFnExpr(c.a, env, uses)} < ${emitFnExpr(c.b, env, uses)})`
      case '<=': return `(${emitFnExpr(c.a, env, uses)} <= ${emitFnExpr(c.b, env, uses)})`
      case '=': return `(${emitFnExpr(c.a, env, uses)} = ${emitFnExpr(c.b, env, uses)})`
      case 'and': return c.xs.length ? `(${c.xs.map(x => emitFnCond(x, env, uses)).join(' /\\ ')})` : 'TRUE'
      case 'or': return c.xs.length ? `(${c.xs.map(x => emitFnCond(x, env, uses)).join(' \\/ ')})` : 'FALSE'
      case 'not': return `(~(${emitFnCond(c.x, env, uses)}))`
      case 'flag': case 'all': throw new Error(`toTla(${m.name}): recurrence takes no flag or quantifier`)
    }
  }
  const emitFnCall = (name: string, fn: Fn, key: E, emitArg: (e: E) => string): string => {
    const arith = /^(div|mod)\$(\d+)$/.exec(name)
    if (arith) return arith[1] === 'div' ? `(${emitArg(key)} \\div ${arith[2]!})` : `(${emitArg(key)} % ${arith[2]!})`
    const d = directKinds.get(name) ?? directOf(fn)
    if (d?.kind === 'div') return `(${emitArg(key)} \\div ${d.divisor})`
    if (d?.kind === 'mod') return `(${emitArg(key)} % ${d.divisor})`
    if (d?.kind === 'const') return String(d.value)
    if (d?.kind === 'recur') {
      const arity = fn.arity ?? 1
      const args = arity > 1 ? pairedArgs(key, arity) : [key]
      if (!args) throw new Error(`toTla(${m.name}): multi-argument recurrence ${name} read at an unpaired key`)
      return `${fnNames[name]!}(${args.map(emitArg).join(', ')})`
    }
    if (tabulatedFns.has(name)) {
      used.get = true
      return `GdpGet(${fnNames[name]!}, ${emitArg(key)}, 0)`
    }
    throw new Error(`toTla(${m.name}): opaque JS function ${name} cannot be emitted to TLA+; pass fnBounds: {${name}: <maxKey>} to tabulate it`)
  }

  for (const [name, fn] of Object.entries(m.fns ?? {})) {
    if (isArithmetic(name)) continue
    const d = directOf(fn)
    directKinds.set(name, d)
    if (d?.kind === 'div' || d?.kind === 'mod' || d?.kind === 'const') continue
    if (d?.kind === 'recur') {
      const args = ['_x', ...d.args.map((_, i) => `_a${i}`)]
      const envZero: Record<string, string> = Object.fromEntries(d.args.map((a, i) => [a, `_a${i}`]))
      const envNext: Record<string, string> = {...envZero, x: '(_x - 1)', prev: `${fnNames[name]!}(_x - 1${d.args.length ? `, ${d.args.map((_, i) => `_a${i}`).join(', ')}` : ''})`}
      const uses = Object.fromEntries(Object.entries(d.uses).map(([u, uf]) => {
        // Resolve nested recurrence names as Machine stores them (`<fn>.<u>`).
        const full = Object.hasOwn(fnNames, `${name}.${u}`) ? `${name}.${u}` : u
        return [u, {...uf, _full: full} as Fn]
      }))
      const emitUses: Record<string, Fn> = Object.fromEntries(Object.entries(uses).map(([u, uf]) => [u, uf]))
      // Map local helper names to their module-level TLA+ names when referenced inside recur.
      const prevFnNames = {...fnNames}
      for (const [u, uf] of Object.entries(uses)) {
        const full = (uf as Fn & {_full?: string})._full!
        if (Object.hasOwn(prevFnNames, full)) fnNames[u] = prevFnNames[full]!
      }
      const zeroTla = emitFnExpr(d.zero, envZero, emitUses)
      const nextTla = emitFnExpr(d.next, envNext, emitUses)
      for (const u of Object.keys(uses)) if (!Object.hasOwn(prevFnNames, u)) delete fnNames[u]
      fnDefs.push(
        `RECURSIVE ${fnNames[name]!}(${args.map(() => '_').join(', ')})`,
        `${fnNames[name]!}(${args.join(', ')}) == IF _x = 0 THEN ${zeroTla} ELSE ${nextTla}`,
      )
      continue
    }
    if (opts.fnBounds && Object.hasOwn(opts.fnBounds, name)) {
      const maxK = naturalNumber(opts.fnBounds[name], `fnBounds.${name}`)
      tabulatedFns.add(name)
      const entries = Array.from({length: maxK + 1}, (_, k) => `IF _k = ${k} THEN ${fnValue(fn, k)}`).join(' ELSE ')
      fnDefs.push(`${fnNames[name]!} == [_k \\in 0..${maxK} |-> ${entries} ELSE 0]`)
    } else {
      throw new Error(`toTla(${m.name}): opaque JS function ${name} cannot be emitted to TLA+; pass fnBounds: {${name}: <maxKey>} to tabulate it`)
    }
  }

  const emitE = (e: E, bound: Record<string, string>, primed = false): string => {
    switch (e.op) {
      case 'var': return varIdent(e.name, bound, primed)
      case 'const': return String(e.value)
      case 'add': return `(${emitE(e.a, bound, primed)} + ${emitE(e.b, bound, primed)})`
      case 'sub': used.sub = true; return `GdpSub(${emitE(e.a, bound, primed)}, ${emitE(e.b, bound, primed)})`
      case 'mul': return `(${e.k} * ${emitE(e.a, bound, primed)})`
      case 'prod': return `(${emitE(e.a, bound, primed)} * ${emitE(e.b, bound, primed)})`
      case 'min': used.min = true; return `GdpMin(${emitE(e.a, bound, primed)}, ${emitE(e.b, bound, primed)})`
      case 'max': used.max = true; return `GdpMax(${emitE(e.a, bound, primed)}, ${emitE(e.b, bound, primed)})`
      case 'if': return `(IF ${emitC(e.c, bound, primed)} THEN ${emitE(e.then, bound, primed)} ELSE ${emitE(e.else, bound, primed)})`
      case 'tup': used.pair = true; return `GdpPair(${emitE(e.a, bound, primed)}, ${emitE(e.b, bound, primed)})`
      case 'proj': used.unpair = true; return `GdpUnpair${e.k}(${emitE(e.a, bound, primed)})`
      case 'get': {
        if (m.fns && Object.hasOwn(m.fns, e.map)) return emitFnCall(e.map, m.fns[e.map]!, e.key, x => emitE(x, bound, primed))
        if (m.counts && Object.hasOwn(m.counts, e.map)) return `${countNames[e.map]!}(${emitE(e.key, bound, primed)})`
        const rawMap = e.map.endsWith("'") ? e.map.slice(0, -1) : e.map
        const dflt = m.maps && Object.hasOwn(m.maps, rawMap) ? m.maps[rawMap]! : 0
        used.get = true
        return `GdpGet(${mapIdent(e.map, primed)}, ${emitE(e.key, bound, primed)}, ${dflt})`
      }
    }
  }

  const emitC = (c: C, bound: Record<string, string>, primed = false): string => {
    switch (c.op) {
      case '<': return `(${emitE(c.a, bound, primed)} < ${emitE(c.b, bound, primed)})`
      case '<=': return `(${emitE(c.a, bound, primed)} <= ${emitE(c.b, bound, primed)})`
      case '=': return `(${emitE(c.a, bound, primed)} = ${emitE(c.b, bound, primed)})`
      case 'and': return c.xs.length ? `(${c.xs.map(x => emitC(x, bound, primed)).join(' /\\ ')})` : 'TRUE'
      case 'or': return c.xs.length ? `(${c.xs.map(x => emitC(x, bound, primed)).join(' \\/ ')})` : 'FALSE'
      case 'not': return `(~(${emitC(c.x, bound, primed)}))`
      case 'flag': return flagNames[c.name]!
      case 'all': {
        const ks = boundOf(c)
        const nextBound = {...bound}
        const binders = ks.map(k => { const id = namer.fresh(k, 'k'); nextBound[k] = id; return id })
        return `(\\A ${binders.join(', ')} \\in 0..${quantKeys - 1} : ${emitC(c.c, nextBound, primed)})`
      }
    }
  }

  const emitCountDef = (cn: string, def: Counted): string => {
    used.sum = true
    used.finiteSets = true
    const argId = namer.fresh('cx', 'cx')
    const kId = namer.fresh(def.key, 'k')
    if (def.lo && def.base) {
      const jId = namer.fresh(def.j, 'j'), loId = namer.fresh(def.lo, 'y')
      const b = {[def.j]: jId, [def.lo]: loId, [def.key]: kId}
      const belowTla = emitE(def.below, {[def.j]: jId, [def.lo]: loId})
      const bodyTla = emitE(def.body, b)
      return `${countNames[cn]!}(${argId}) == LET ${jId} == (${argId} \\div ${def.base}) ${loId} == (${argId} % ${def.base}) _n == ${belowTla} IN IF _n <= 0 THEN 0 ELSE GdpSum([${kId} \\in 0..(_n - 1) |-> ${bodyTla}], 0..(_n - 1))`
    }
    const jId = namer.fresh(def.j, 'j')
    const b = {[def.j]: jId, [def.key]: kId}
    const belowTla = emitE(def.below, {[def.j]: jId})
    const bodyTla = emitE(def.body, b)
    return `${countNames[cn]!}(${jId}) == LET _n == ${belowTla} IN IF _n <= 0 THEN 0 ELSE GdpSum([${kId} \\in 0..(_n - 1) |-> ${bodyTla}], 0..(_n - 1))`
  }

  // Emit state-level counts at module scope, and step-level counts inside Next's LET block.
  const stateCountDefs: string[] = [], stepCountDefs: string[] = []
  for (const [cn, def] of Object.entries(m.counts ?? {})) {
    const line = emitCountDef(cn, def)
    if (stepCounts.has(cn)) stepCountDefs.push(line)
    else stateCountDefs.push(line)
  }

  // State variables & Init.
  const scalarKeys = Object.keys(m.state), mapKeys = Object.keys(m.maps ?? {})
  const stateVars = [...scalarKeys.map(s => scalarNames[s]!), ...mapKeys.map(mp => mapNames[mp]!)]
  if (!stateVars.length) throw new Error(`toTla(${m.name}): machine has no state variables or maps`)

  const recordedInputs: Record<string, string> | undefined = opts.recordInputs ? {} : undefined
  const recordedInputMaps: Record<string, string> | undefined = opts.recordInputs ? {} : undefined
  const recVars: string[] = []
  if (opts.recordInputs) {
    for (const i of m.inputs) { const v = namer.fresh(i, 'in', 'gdp_in_'); recordedInputs![i] = v; recVars.push(v) }
    for (const im of m.inputMaps ?? []) { const v = namer.fresh(im, 'im', 'gdp_im_'); recordedInputMaps![im] = v; recVars.push(v) }
  }
  const tickVar = opts.stepToggle ? namer.fresh('gdp_tick', 'tick') : undefined
  if (tickVar) recVars.push(tickVar)
  const vars = [...stateVars, ...recVars]

  const initParts: string[] = [
    ...scalarKeys.map(s => `${scalarNames[s]!} = ${emitE(m.state[s]!, {})}`),
    ...mapKeys.map(mp => {
      const arity = arities[mp] ?? 1, k = mapKeyCounts[mp]!
      if (arity > 1) used.pair = true
      return `${mapNames[mp]!} = [_k \\in ${tupleDomainTla(arity, k)} |-> ${m.maps![mp]!}]`
    }),
    ...(opts.recordInputs ? m.inputs.map(i => `${recordedInputs![i]!} = 0`) : []),
    ...(opts.recordInputs ? (m.inputMaps ?? []).map(im => `${recordedInputMaps![im]!} = [_k \\in 0..${mapKeyCounts[im]! - 1} |-> 0]`) : []),
    ...(tickVar ? [`${tickVar} = 0`] : []),
  ]

  // Input domains (explicit opts.inputs override assumed bounds, which override defaultBound).
  const inferredBounds = assumedBounds(m.assume, params)
  const inputBoundOf = (name: string): DomainBound => {
    if (opts.inputs && Object.hasOwn(opts.inputs, name)) return opts.inputs[name]!
    if (inferredBounds.has(name)) return inferredBounds.get(name)!
    return defaultBound
  }

  // Step body (flags, counts, assume, state/map updates) for a given fixed action binding (if split) or helpful pin.
  const buildActionBody = (fixed?: {input: string, value: number}, pin?: {when?: C, request?: Record<string, E>, extraBound?: Record<string, string>}): string => {
    const bound: Record<string, string> = {...(pin?.extraBound ?? {}), ...(fixed ? {[fixed.input]: String(fixed.value)} : {})}
    const pinnedReq = pin?.request ?? {}
    const freeInputs = m.inputs.filter(i => (!fixed || i !== fixed.input) && !Object.hasOwn(pinnedReq, i))
    const freeInputMaps = m.inputMaps ?? []
    for (const [inp, expr] of Object.entries(pinnedReq)) {
      if (m.inputs.includes(inp)) bound[inp] = emitE(expr, pin?.extraBound ?? {})
    }
    const quantifiers: string[] = [
      ...freeInputs.map(i => `${inputNames[i]!} \\in ${domainExpr(inputBoundOf(i), `inputs.${i}`)}`),
      ...freeInputMaps.map(im => `${inputMapNames[im]!} \\in [0..${mapKeyCounts[im]! - 1} -> 0..${inputMapMaxOf(im)}]`),
    ]
    const letDefs: string[] = [
      ...stepCountDefs,
      ...Object.entries(m.step.flags ?? {}).map(([f, c]) => `${flagNames[f]!} == ${emitC(c, bound)}`),
    ]
    const conjuncts: string[] = []
    if (pin?.when) conjuncts.push(emitC(pin.when, pin.extraBound ?? {}))
    if (m.assume) conjuncts.push(emitC(m.assume, bound))
    for (const s of scalarKeys) {
      const u = m.step.state?.[s]
      conjuncts.push(u ? `${scalarNames[s]!}' = ${emitE(u, bound)}` : `${scalarNames[s]!}' = ${scalarNames[s]!}`)
    }
    for (const mp of mapKeys) {
      const w: MapUpdate | undefined = m.step.maps?.[mp]
      const M = mapNames[mp]!
      if (!w) { conjuncts.push(`${M}' = ${M}`); continue }
      if ('each' in w) {
        const arity = arities[mp] ?? 1
        if (arity > 1) {
          used.unpair = true
          const t = eachParts(w, arity)
          const kId = namer.fresh('_tk', '_tk')
          const partIds = t.names.map(n => namer.fresh(n, 'k'))
          const partBinds: string[] = []
          let cur = kId
          for (let i = 0; i < arity; i++) {
            if (i < arity - 1) {
              const tail = i + 2 === arity ? partIds[arity - 1]! : namer.fresh('_tr', '_tr')
              partBinds.push(`${partIds[i]!} == GdpUnpair0(${cur})`)
              partBinds.push(`${tail} == GdpUnpair1(${cur})`)
              cur = tail
            }
          }
          const b = {...bound, ...Object.fromEntries(t.names.map((n, i) => [n, partIds[i]!]))}
          conjuncts.push(`${M}' = [${kId} \\in DOMAIN ${M} |-> LET ${partBinds.join(' ')} IN ${emitE(t.value, b)}]`)
        } else {
          const kId = namer.fresh(w.each, 'k')
          conjuncts.push(`${M}' = [${kId} \\in DOMAIN ${M} |-> ${emitE(w.value, {...bound, [w.each]: kId})}]`)
        }
      } else {
        const kExpr = emitE(w.key, bound), vExpr = emitE(w.value, bound), dflt = m.maps![mp]!
        used.get = true
        // Guard against silently dropping a write whose key exceeds the finite map domain.
        conjuncts.push(`((${kExpr} \\in DOMAIN ${M}) \\/ (${vExpr} = GdpGet(${M}, ${kExpr}, ${dflt})))`)
        conjuncts.push(`${M}' = IF ${kExpr} \\in DOMAIN ${M} THEN [${M} EXCEPT ![${kExpr}] = ${vExpr}] ELSE ${M}`)
      }
    }
    if (opts.recordInputs) {
      for (const i of m.inputs) {
        const rhs = Object.hasOwn(bound, i) ? bound[i]! : inputNames[i]!
        conjuncts.push(`${recordedInputs![i]!}' = ${rhs}`)
      }
      for (const im of m.inputMaps ?? []) conjuncts.push(`${recordedInputMaps![im]!}' = ${inputMapNames[im]!}`)
    }
    if (tickVar) conjuncts.push(`${tickVar}' = 1 - ${tickVar}`)
    const core = conjuncts.map(x => `  /\\ ${x}`).join('\n')
    const withLet = letDefs.length ? `LET\n${letDefs.map(d => `  ${d}`).join('\n')}\nIN\n${core}` : core
    return quantifiers.length ? `\\E ${quantifiers.join(', ')} :\n${withLet}` : withLet
  }

  // Action decomposition.
  const split = detectActionSplit(m, rule, opts)
  const actionDefs: string[] = []
  const actions: string[] = []
  let actionSplit: {input: string, names: string[]} | undefined
  if (split) {
    const emittedNames: string[] = []
    for (let i = 0; i < split.names.length; i++) {
      const act = namer.fresh(split.names[i]!, 'Act')
      emittedNames.push(act)
      actions.push(act)
      actionDefs.push(`${act} ==\n${buildActionBody({input: split.input, value: i})}`)
    }
    actionSplit = {input: split.input, names: emittedNames}
  } else {
    const stepAct = namer.fresh(opts.stepName ?? 'Step', 'Step')
    actions.push(stepAct)
    actionDefs.push(`${stepAct} ==\n${buildActionBody()}`)
  }

  // Laws (invariants).
  const invNames: Record<string, string> = {}
  const invDefs: string[] = []
  for (const law of laws) {
    const id = namer.fresh(law.name, 'Inv', 'Inv_')
    invNames[law.name] = id
    const keys = [...(law.forall ? [law.forall] : []), ...(law.keys ?? [])]
    const some = law.some ?? []
    const bound: Record<string, string> = {}
    const qAll = keys.map(k => { const kid = namer.fresh(k, 'k'); bound[k] = kid; return kid })
    const qEx = some.map(s => { const sid = namer.fresh(s, 'w'); bound[s] = sid; return sid })
    let body = emitC(law.holds, bound)
    if (qEx.length) body = `(\\E ${qEx.join(', ')} \\in 0..${existsBound} : ${body})`
    if (qAll.length) body = `(\\A ${qAll.join(', ')} \\in 0..${quantKeys - 1} : ${body})`
    invDefs.push(`\\* ${law.name}\n${id} == ${body}`)
  }

  // Step laws (`[][when => then]_vars`) and Liveness (`from ~> to`).
  const propNames: Record<string, string> = {}
  const propDefs: string[] = []
  const inputSet = new Set<string>([...m.inputs, ...(m.inputMaps ?? [])])
  for (const sl of stepLaws) {
    if ((sl.steps ?? 1) !== 1) throw new Error(`toTla(${m.name}): step law "${sl.name}" spans ${sl.steps} steps; TLA+ action properties only support 1-step laws`)
    const whens = sl.when === undefined ? [] : Array.isArray(sl.when) ? sl.when : [sl.when]
    const allConds = [...whens, sl.then]
    const vReads = new Set<string>(), mReads = new Set<string>(), fReads = new Set<string>()
    for (const c of allConds) { collectVarReads(c, vReads); collectMapReads(c, mReads); collectFlagReads(c, fReads) }
    const badInput = [...vReads, ...mReads].find(n => inputSet.has(n))
    if (badInput) throw new Error(`toTla(${m.name}): step law "${sl.name}" reads request input ${badInput}, which TLA+ action properties [][P]_vars cannot reference`)
    if (fReads.size) throw new Error(`toTla(${m.name}): step law "${sl.name}" reads step flag ${[...fReads][0]!}, which TLA+ action properties [][P]_vars cannot reference`)
    const id = namer.fresh(sl.name, 'Step', 'Step_')
    propNames[sl.name] = id
    const keys = [...(sl.forall ? [sl.forall] : []), ...(sl.keys ?? [])]
    const bound: Record<string, string> = {}
    const qAll = keys.map(k => { const kid = namer.fresh(k, 'k'); bound[k] = kid; return kid })
    const thenTla = emitC(sl.then, bound)
    let body = whens.length ? `((${whens.map(w => emitC(w, bound)).join(' /\\ ')}) => ${thenTla})` : thenTla
    if (qAll.length) body = `(\\A ${qAll.join(', ')} \\in 0..${quantKeys - 1} : ${body})`
    propDefs.push(`\\* ${sl.name}\n${id} == [][${body}]_vars`)
  }

  for (const lv of liveness) {
    const id = namer.fresh(lv.name, 'Live', 'Live_')
    propNames[lv.name] = id
    if (lv.forall && !Object.hasOwn(paramNames, lv.forall)) {
      const kid = namer.fresh(lv.forall, 'k')
      const b = {[lv.forall]: kid}
      propDefs.push(`\\* ${lv.name}\n${id} == \\A ${kid} \\in 0..${quantKeys - 1} : ((${emitC(lv.from, b)}) ~> (${emitC(lv.to, b)}))`)
    } else {
      propDefs.push(`\\* ${lv.name}\n${id} == (${emitC(lv.from, {})}) ~> (${emitC(lv.to, {})})`)
    }
  }

  // Inline `Name == expr` entries in `extraInvariants` / `extraProperties` are emitted into the module and registered by name.
  const splitExtra = (items: readonly string[] | undefined): {defs: string[], names: string[]} => {
    const defs: string[] = [], names: string[] = []
    for (const item of items ?? []) {
      const mDef = /^\s*([A-Za-z_][A-Za-z0-9_]*)\s*==/.exec(item)
      if (mDef) { defs.push(item); names.push(mDef[1]!) }
      else names.push(item.trim())
    }
    return {defs, names}
  }
  const extraInv = splitExtra(opts.extraInvariants), extraProp = splitExtra(opts.extraProperties)

  const hasTemporal = propDefs.length > 0 || extraProp.names.length > 0 || opts.fairness !== undefined
  const fairness: TlaFairness = opts.fairness ?? (liveness.some(l => l.fairness === 'strong') ? 'strong' : liveness.length > 0 ? 'weak' : 'none')
  const helpfulActionDefs: string[] = []
  const helpfulFairClauses: string[] = []
  if (fairness === 'helpful') {
    for (const lv of liveness) {
      const kind = lv.fairness === 'strong' ? 'SF' : 'WF'
      const keyedFree = lv.forall && !Object.hasOwn(paramNames, lv.forall) ? lv.forall : undefined
      for (const h of livenessHelpful(lv)) {
        const hName = namer.fresh('GdpHelp', 'GdpHelp')
        if (keyedFree) {
          const kid = namer.fresh(keyedFree, 'k')
          helpfulActionDefs.push(`${hName}(${kid}) ==\n${buildActionBody(undefined, {when: lv.fairness === 'strong' ? h.when : undefined, request: h.request, extraBound: {[keyedFree]: kid}})}`)
          helpfulFairClauses.push(` /\\ (\\A ${kid} \\in 0..${quantKeys - 1} : ${kind}_vars(${hName}(${kid})))`)
        } else {
          helpfulActionDefs.push(`${hName} ==\n${buildActionBody(undefined, {when: lv.fairness === 'strong' ? h.when : undefined, request: h.request})}`)
          helpfulFairClauses.push(` /\\ ${kind}_vars(${hName})`)
        }
      }
    }
  }
  const fairClause = fairness === 'none' ? ''
    : fairness === 'weak' ? ' /\\ WF_vars(Next)'
      : fairness === 'strong' ? ' /\\ SF_vars(Next)'
        : fairness === 'weak-actions' ? actions.map(a => ` /\\ WF_vars(${a})`).join('')
          : fairness === 'strong-actions' ? actions.map(a => ` /\\ SF_vars(${a})`).join('')
            : `${helpfulFairClauses.join('')} /\\ WF_vars(Next)`

  // Optional multiset-of-key-profiles symmetry quotient VIEW for 1-arity integer-keyed maps (non-temporal checks only).
  const hasCustomView = (opts.extraConfig ?? []).some(l => /^\s*VIEW\b/.test(l))
  const canSymView = !!opts.symmetryView && !hasTemporal && !hasCustomView && mapKeys.length > 0 && mapKeys.every(mp => (arities[mp] ?? 1) === 1)
  const symViewDefs: string[] = []
  if (canSymView) {
    used.finiteSets = true
    const byK = new Map<number, string[]>()
    for (const mp of mapKeys) {
      const k = mapKeyCounts[mp]!
      const list = byK.get(k) ?? []
      list.push(mapNames[mp]!)
      byK.set(k, list)
    }
    const parts: string[] = scalarKeys.map(s => scalarNames[s]!)
    for (const [k, mps] of byK) {
      const profName = namer.fresh(`GdpProf_${k}`, 'GdpProf')
      const bagName = namer.fresh(`GdpBag_${k}`, 'GdpBag')
      const profExpr = mps.length === 1 ? `${mps[0]!}[_k]` : `<<${mps.map(mp => `${mp}[_k]`).join(', ')}>>`
      symViewDefs.push(
        `${profName}(_k) == ${profExpr}`,
        `${bagName} == [_p \\in {${profName}(_k) : _k \\in 0..${k - 1}} |-> Cardinality({_k \\in 0..${k - 1} : ${profName}(_k) = _p})]`,
      )
      parts.push(bagName)
    }
    symViewDefs.push(`GdpSymView == <<${parts.join(', ')}>>`)
  }
  const useView = !canSymView && !!opts.recordInputs && recVars.length > 0 && !hasTemporal && !hasCustomView

  // Assemble helper definitions (only the ones actually used).
  const helperDefs: string[] = []
  if (used.sub) helperDefs.push('GdpSub(a, b) == IF a >= b THEN a - b ELSE 0')
  if (used.min) helperDefs.push('GdpMin(a, b) == IF a <= b THEN a ELSE b')
  if (used.max) helperDefs.push('GdpMax(a, b) == IF a >= b THEN a ELSE b')
  if (used.get) helperDefs.push('GdpGet(f, k, d) == IF k \\in DOMAIN f THEN f[k] ELSE d')
  if (used.pair) helperDefs.push('GdpPair(a, b) == (((a + b) * (a + b + 1)) \\div 2) + b')
  if (used.unpair) {
    helperDefs.push(
      'GdpUnpair0(z) == LET s == CHOOSE t \\in 0..z : (((t * (t + 1)) \\div 2) <= z) /\\ (z < (((t + 1) * (t + 2)) \\div 2)) IN s - (z - ((s * (s + 1)) \\div 2))',
      'GdpUnpair1(z) == LET s == CHOOSE t \\in 0..z : (((t * (t + 1)) \\div 2) <= z) /\\ (z < (((t + 1) * (t + 2)) \\div 2)) IN z - ((s * (s + 1)) \\div 2)',
    )
  }
  if (used.sum) {
    helperDefs.push(
      'RECURSIVE GdpSum(_, _)',
      'GdpSum(f, S) == IF S = {} THEN 0 ELSE LET k == CHOOSE x \\in S : TRUE IN f[k] + GdpSum(f, S \\ {k})',
    )
  }

  const extendsMods = ['Naturals', ...(used.finiteSets ? ['FiniteSets'] : []), ...(opts.printState ? ['TLC'] : [])]
  const lines: string[] = [
    `---- MODULE ${modName} ----`,
    `\\* Emitted by gdp-wired/tla from "${m.name}" (finite model bounds: keys=${defaultKeys}, bound=${defaultBound})`,
    `EXTENDS ${extendsMods.join(', ')}`,
    ...(m.params.length ? [`CONSTANTS ${m.params.map(p => paramNames[p]!).join(', ')}`] : []),
    `VARIABLES ${vars.join(', ')}`,
    '',
    `vars == <<${vars.join(', ')}>>`,
    ...(useView ? [`GdpView == <<${stateVars.join(', ')}>>`] : []),
  ]
  if (symViewDefs.length) lines.push('', ...symViewDefs)
  if (helperDefs.length) lines.push('', ...helperDefs)
  if (fnDefs.length) lines.push('', ...fnDefs)
  if (stateCountDefs.length) lines.push('', ...stateCountDefs)
  if (m.pre) lines.push('', `Pre == ${emitC(m.pre, {})}`, 'ASSUME Pre')
  lines.push('', `Init ==\n${initParts.map(p => `  /\\ ${p}`).join('\n')}`)
  lines.push('', ...actionDefs)
  if (helpfulActionDefs.length) lines.push('', ...helpfulActionDefs)
  lines.push('', `Next == ${actions.join(' \\/ ')}`)
  if (hasTemporal) lines.push('', `Spec == Init /\\ [][Next]_vars${fairClause}`)
  if (opts.printState) lines.push('', `GdpSample == PrintT(<<${stateVars.join(', ')}>>)`)
  if (invDefs.length) lines.push('', ...invDefs)
  if (extraInv.defs.length) lines.push('', ...extraInv.defs)
  if (propDefs.length) lines.push('', ...propDefs)
  if (extraProp.defs.length) lines.push('', ...extraProp.defs)
  if (opts.stateConstraint && !/^[A-Za-z_][A-Za-z0-9_]*$/.test(opts.stateConstraint)) lines.push('', `StateConstraint == ${opts.stateConstraint}`)
  if (opts.extraDefs?.length) lines.push('', ...opts.extraDefs)
  lines.push('====', '')

  const cfgLines: string[] = hasTemporal ? ['SPECIFICATION Spec'] : ['INIT Init', 'NEXT Next']
  if (m.params.length) {
    cfgLines.push('CONSTANTS')
    for (const p of m.params) cfgLines.push(`  ${paramNames[p]!} = ${params[p]!}`)
  }
  if (opts.printState) cfgLines.push('INVARIANT GdpSample')
  for (const id of Object.values(invNames)) cfgLines.push(`INVARIANT ${id}`)
  for (const id of extraInv.names) cfgLines.push(`INVARIANT ${id}`)
  for (const id of Object.values(propNames)) cfgLines.push(`PROPERTY ${id}`)
  for (const id of extraProp.names) cfgLines.push(`PROPERTY ${id}`)
  if (opts.deadlock === false) cfgLines.push('CHECK_DEADLOCK FALSE')
  if (canSymView) cfgLines.push('VIEW GdpSymView')
  else if (useView) cfgLines.push('VIEW GdpView')
  if (opts.stateConstraint) cfgLines.push(`CONSTRAINT ${/^[A-Za-z_][A-Za-z0-9_]*$/.test(opts.stateConstraint) ? opts.stateConstraint : 'StateConstraint'}`)
  if (opts.symmetry) cfgLines.push(`SYMMETRY ${opts.symmetry}`)
  for (const extra of opts.extraConfig ?? []) cfgLines.push(extra)

  // Precompute concrete map domains for JSON projection (`everystate conform`).
  const mapDomains: Record<string, number[]> = {}
  for (const mp of mapKeys) mapDomains[mp] = tupleDomainKeys(arities[mp] ?? 1, mapKeyCounts[mp]!)

  const project = (st: State): Record<string, unknown> => {
    const out: Record<string, unknown> = {}
    for (const s of scalarKeys) out[scalarNames[s]!] = st.scalars[s]!
    for (const mp of mapKeys) {
      const cells = st.maps[mp]
      const dflt = (st.defaults && Object.hasOwn(st.defaults, mp) ? st.defaults[mp]! : undefined) ?? m.maps![mp]!
      const obj: Record<string, number> = {}
      for (const k of mapDomains[mp]!) obj[String(k)] = cells?.get(k) ?? dflt
      out[mapNames[mp]!] = obj
    }
    return out
  }

  const actionOf = (req: Request): string => {
    if (!actionSplit) return actions[0]!
    const idx = req[actionSplit.input]
    if (typeof idx === 'number' && idx >= 0 && idx < actionSplit.names.length) return actionSplit.names[idx]!
    return actions[0]!
  }

  const observation = (st: State, req?: Request): EverystateObservation =>
    req === undefined ? {state: project(st)} : {action: actionOf(req), state: project(st)}

  return {
    module: modName,
    tla: lines.join('\n'),
    cfg: `${cfgLines.join('\n')}\n`,
    params,
    keys: mapKeyCounts,
    arities,
    names: {
      params: paramNames, scalars: scalarNames, maps: mapNames, inputs: inputNames, inputMaps: inputMapNames, invariants: invNames, properties: propNames,
      ...(recordedInputs ? {recordedInputs} : {}),
      ...(recordedInputMaps ? {recordedInputMaps} : {}),
    },
    vars,
    stateVars,
    actions,
    ...(actionSplit ? {actionSplit} : {}),
    project,
    actionOf,
    observation,
  }
}

// --- JSONL trace serialization for `everystate conform` --------------------------------------------------------------

function decodeStateOf(rule: AnyRule | undefined, st: State): Record<string, unknown> {
  if (rule) return rule.decode(st) as Record<string, unknown>
  return {...st.scalars, ...Object.fromEntries(Object.entries(st.maps).map(([k, mp]) => [k, Object.fromEntries(mp)]))}
}

export function traceToObservations(target: TlaTarget, params: Record<string, unknown>, requests: readonly unknown[], opts: TraceOptions = {}): EverystateObservation[] {
  const {machine: rawMachine, rule} = unwrap(target)
  const m = rawMachine.sums && Object.keys(rawMachine.sums).length ? sumRuntime(rawMachine) : rawMachine
  const rawParams = resolveParams(m, rule, params, opts.raw ?? false)
  const run = opts.compiled && rule ? rule.compiled() : interpret(m)
  const checkRun = interpret(m)
  if (m.pre && !evalC(m.pre, rawParams, {scalars: {}, maps: {}}, m)) throw new Error(`traceToObservations(${m.name}): params violate precondition`)

  const projectState = (st: State): Record<string, unknown> => {
    if (opts.project) return opts.project(decodeStateOf(rule, st), st)
    if (opts.emitted) return opts.emitted.project(st)
    return decodeStateOf(rule, st)
  }

  let st = run.init(rawParams)
  const out: EverystateObservation[] = [{state: projectState(st)}]
  const onDisallowed = opts.onDisallowed ?? 'throw'

  for (let i = 0; i < requests.length; i++) {
    const req = requests[i]
    const rawReq: Request = rule && !opts.raw ? rule.encodeInput(req as never, rawParams as never) : (req as Request)
    if (!allowed(m, checkRun, rawParams, st, rawReq)) {
      if (onDisallowed === 'skip') continue
      throw new Error(`traceToObservations(${m.name}): request #${i + 1} is disallowed by the rule's assumption`)
    }
    const next = run.step(rawParams, st, rawReq)
    const obs: EverystateObservation = {state: projectState(next)}
    const act = opts.action ? opts.action(req, rawReq, st, next) : opts.emitted?.actionOf(rawReq)
    if (act !== undefined && act !== null) obs.action = act
    const actParams = opts.actionParams?.(req, rawReq)
    if (actParams !== undefined) obs.params = actParams
    out.push(obs)
    st = next
  }
  return out
}

export function traceToJsonl(target: TlaTarget, params: Record<string, unknown>, requests: readonly unknown[], opts: TraceOptions = {}): string {
  return traceToObservations(target, params, requests, opts).map(o => JSON.stringify(o)).join('\n')
}

// --- Everystate runners (caller supplies `check` / `conform` from 'everystate') --------------------------------------

export function checkWithEverystate(target: TlaTarget, everystateCheck: EverystateCheckFn, opts: CheckWithEverystateOptions = {}): CheckWithEverystateResult {
  const emitted = toTla(target, opts)
  const {result, model} = everystateCheck({
    root: emitted.module,
    modules: {...opts.modules, [emitted.module]: emitted.tla},
    config: emitted.cfg,
    ...(opts.deadlock !== undefined ? {deadlock: opts.deadlock} : {}),
    ...(opts.simulate !== undefined ? {simulate: opts.simulate} : {}),
    ...(opts.print ? {print: opts.print} : {}),
  })
  return {ok: result.status === 'ok', result, model, emitted}
}

function formatConformFailure(result: EverystateConformResult, prefix = ''): string {
  const head = `${prefix}${result.status}${result.line !== undefined ? ` at line ${result.line}` : ''}${result.message ? `: ${result.message}` : ''}`
  const details: string[] = []
  if (result.nearest?.length) {
    const n0 = result.nearest[0]!
    const diffs = n0.differs.slice(0, 4).map(d => `${d.var}: got ${JSON.stringify(d.observed)}, expected ${JSON.stringify(d.expected)}`).join('; ')
    if (diffs) details.push(`nearest${n0.action ? ` (${n0.action})` : ''}: ${diffs}`)
  }
  if (result.enabled?.length) {
    const acts = [...new Set(result.enabled.map(e => e.action))].slice(0, 4).join(', ')
    details.push(`enabled: ${acts}${result.enabledMore ? ` (+${result.enabledMore} more)` : ''}`)
  }
  if (result.hints?.length) details.push(`hint: ${result.hints[0]!}`)
  return details.length ? `${head} (${details.join(' | ')})` : head
}

/**
 * Encodes a partial or full observation carrying decoded `Rule`/`Chart` state values (e.g. `oneOf` strings, `bool`,
 * signed `int`, or sparse `Map`s) into emitted TLA+ variable names while preserving omitted variables as unconstrained
 * partial observations for `everystate conform`.
 */
export function encodePartialObservation(target: TlaTarget, emitted: TlaEmission, obs: EverystateObservation): EverystateObservation {
  const {rule} = unwrap(target)
  const kinded = new Map<string, Kind<unknown>>(rule ? rule.kindsOfState() : [])
  const out: EverystateObservation = {...obs}
  if (obs.state !== undefined) {
    const encodedState: Record<string, unknown> = {}
    for (const [k, v] of Object.entries(obs.state)) {
      if (v === undefined) continue
      const kd = kinded.get(k)
      if (kd) {
        if (typeof v === 'number' && kd.vars(k).length === 1 && Object.hasOwn(emitted.names.scalars, k)) {
          encodedState[emitted.names.scalars[k]!] = v
        } else {
          const enc = kd.encode(k, v as never)
          for (const [part, num] of Object.entries(enc)) {
            encodedState[emitted.names.scalars[part] ?? part] = num
          }
        }
      } else if (Object.hasOwn(emitted.names.scalars, k)) {
        encodedState[emitted.names.scalars[k]!] = v
      } else if (Object.hasOwn(emitted.names.maps, k)) {
        const tlaMap = emitted.names.maps[k]!
        if (v instanceof Map) {
          const obj: Record<string, unknown> = {}
          for (const [mk, mv] of v) obj[String(mk)] = mv
          const expectedSize = tupleDomainKeys(emitted.arities[k] ?? 1, emitted.keys[k] ?? 3).length
          if (v.size < expectedSize) obj['...'] = true
          encodedState[tlaMap] = obj
        } else {
          encodedState[tlaMap] = v
        }
      } else {
        encodedState[k] = v
      }
    }
    out.state = encodedState
  }
  return out
}

export function conformWithEverystate(target: TlaTarget, everystateConform: EverystateConformFn, opts: ConformWithEverystateOptions = {}): ConformWithEverystateResult {
  const {machine: rawMachine, rule} = unwrap(target)
  const m = rawMachine.sums && Object.keys(rawMachine.sums).length ? sumRuntime(rawMachine) : rawMachine
  const emitted = opts.emitted ?? (opts.spec ? undefined : toTla(target, {...opts.tla, ...(opts.params ? {params: opts.params, rawParams: opts.raw} : {}), ...(opts.bound !== undefined ? {bound: opts.bound} : {})}))
  const spec: ConformSpec = opts.spec ?? {root: emitted!.module, modules: {[emitted!.module]: emitted!.tla}, config: emitted!.cfg}

  const runConform = (trace: string): EverystateConformResult => everystateConform({
    root: spec.root,
    modules: spec.modules,
    config: spec.config,
    trace,
    ...(opts.hidden !== undefined ? {hidden: opts.hidden} : {}),
    ...(opts.stutter !== undefined ? {stutter: opts.stutter} : {}),
    ...(opts.behavior !== undefined ? {behavior: opts.behavior} : {}),
    ...(opts.constraints !== undefined ? {constraints: opts.constraints} : {}),
    ...(opts.limit !== undefined ? {limit: opts.limit} : {}),
    ...(opts.print ? {print: opts.print} : {}),
  })

  if (opts.trace !== undefined) {
    const trace = typeof opts.trace === 'string'
      ? opts.trace
      : opts.trace.map(obs => JSON.stringify(opts.encodeObservations && emitted ? encodePartialObservation(target, emitted, obs) : obs)).join('\n')
    const result = runConform(trace)
    return {
      ok: result.status === 'conforms',
      checked: result.matched,
      runs: 1,
      result,
      trace,
      ...(emitted ? {emitted} : {}),
      ...(result.status !== 'conforms' ? {failure: formatConformFailure(result)} : {}),
    }
  }

  if (opts.requests !== undefined) {
    const rawParams = opts.params ?? emitted?.params ?? {}
    const trace = traceToJsonl(target, rawParams, opts.requests, {...opts, emitted, raw: opts.raw ?? (opts.params === undefined && emitted !== undefined)})
    const result = runConform(trace)
    return {
      ok: result.status === 'conforms',
      checked: result.matched,
      runs: 1,
      result,
      trace,
      ...(emitted ? {emitted} : {}),
      ...(result.status !== 'conforms' ? {failure: formatConformFailure(result)} : {}),
    }
  }

  // Seeded random differential runs from the start: every step of the gdp-wired rule must be accepted by everystate.
  const rawParams = opts.params !== undefined ? resolveParams(m, rule, opts.params, opts.raw ?? false) : (emitted?.params ?? resolveParams(m, rule, {}, true))
  const defaultBound = naturalNumber(opts.bound ?? opts.tla?.bound ?? 3, 'bound')
  const inferred = assumedBounds(m.assume, rawParams)
  const inputDomains: Record<string, number[]> = Object.fromEntries(m.inputs.map(i => {
    const b: DomainBound = opts.tla?.inputs && Object.hasOwn(opts.tla.inputs, i) ? opts.tla.inputs[i]! : inferred.has(i) ? inferred.get(i)! : defaultBound
    return [i, domainValues(b, `inputs.${i}`)]
  }))
  const keysOf = (mp: string) => emitted?.keys[mp] ?? (typeof opts.tla?.keys === 'number' ? opts.tla.keys : typeof opts.tla?.keys === 'object' && opts.tla.keys && Object.hasOwn(opts.tla.keys, mp) ? opts.tla.keys[mp]! : 3)
  const maxOf = (mp: string) => (typeof opts.tla?.inputMapMax === 'number' ? opts.tla.inputMapMax : typeof opts.tla?.inputMapMax === 'object' && opts.tla.inputMapMax && Object.hasOwn(opts.tla.inputMapMax, mp) ? opts.tla.inputMapMax[mp]! : 1)

  const rand = seeded(opts.seed ?? 1)
  const runsCount = opts.runs ?? 25, depth = opts.depth ?? 10
  const interp = interpret(m)
  const compiled = opts.compiled && rule ? rule.compiled() : undefined
  let totalChecked = 0
  let lastResult: EverystateConformResult = {status: 'conforms', observations: 0, ignored: 0, matched: 0, candidates: 0}
  let lastTrace = ''

  const drawReq = (): Request => {
    const req: Request = {}
    for (const i of m.inputs) {
      const dom = inputDomains[i]!
      req[i] = dom[rand(dom.length)]!
    }
    for (const im of m.inputMaps ?? []) {
      const k = keysOf(im), hi = maxOf(im), cells = new Map<number, number>()
      for (let idx = 0; idx < k; idx++) { const v = rand(hi + 1); if (v !== 0) cells.set(idx, v) }
      req[im] = cells
    }
    return req
  }

  for (let r = 0; r < runsCount; r++) {
    let st = interp.init(rawParams)
    let cst = compiled?.init(rawParams)
    const reqs: Request[] = []
    for (let step = 0, tries = 0; step < depth && tries < depth * 20; tries++) {
      const req = drawReq()
      if (!allowed(m, interp, rawParams, st, req)) continue
      const next = interp.step(rawParams, st, req)
      if (compiled && cst) {
        const cnext = compiled.step(rawParams, cst, req)
        if (JSON.stringify(cnext.scalars) !== JSON.stringify(next.scalars)) throw new Error(`conformWithEverystate(${m.name}): compiled() and interpreter() diverged on run ${r + 1}, step ${step + 1}`)
        cst = cnext
      }
      reqs.push(req)
      st = next
      step++
    }
    const trace = traceToJsonl(target, rawParams, reqs, {...opts, emitted, raw: true})
    const result = runConform(trace)
    totalChecked += result.matched
    lastResult = result
    lastTrace = trace
    if (result.status !== 'conforms') {
      return {
        ok: false,
        checked: totalChecked,
        runs: r + 1,
        result,
        trace,
        ...(emitted ? {emitted} : {}),
        failure: formatConformFailure(result, `run ${r + 1}: `),
      }
    }
  }

  return {ok: true, checked: totalChecked, runs: runsCount, result: lastResult, trace: lastTrace, ...(emitted ? {emitted} : {})}
}

/**
 * Validates a raw external or production JSONL string or `Observation[]` log directly against a `gdp-wired`
 * `rule()`, `chart()`, `system()`, or external TLA+ spec via `everystate conform` (supports partial state,
 * `"...": true` map rest markers, `hidden` unlogged transitions, `stutter`, `behavior`, and `nearest`/`enabled` diagnostics).
 */
export function conformLogWithEverystate(
  target: TlaTarget,
  everystateConform: EverystateConformFn,
  trace: string | readonly EverystateObservation[],
  opts: Omit<ConformWithEverystateOptions, 'trace' | 'requests'> = {},
): ConformWithEverystateResult {
  return conformWithEverystate(target, everystateConform, {...opts, trace})
}

/**
 * Stateful observation recorder for instrumenting async services (e.g. Effect `Ref`/`SubscriptionRef`, HTTP handlers,
 * XState stores, or production log streams) and validating recorded partial or full snapshots via `everystate conform`.
 */
export function createTraceRecorder(target: TlaTarget, opts: TraceRecorderOptions = {}): TraceRecorder {
  const emitted = opts.emitted ?? (opts.spec ? undefined : toTla(target, opts.tla))
  const log: EverystateObservation[] = []
  return {
    ...(emitted ? {emitted} : {}),
    observe(state, action, params) {
      const projected = opts.project ? opts.project(state) : state
      const rawObs: EverystateObservation = {
        ...(action !== undefined && action !== null ? {action} : {}),
        ...(params !== undefined ? {params} : {}),
        state: projected,
      }
      const obs = emitted && !opts.project ? encodePartialObservation(target, emitted, rawObs) : rawObs
      log.push(obs)
      return obs
    },
    toObservations: () => log.slice(),
    toJsonl: () => log.map(o => JSON.stringify(o)).join('\n'),
    conform: (everystateConform, conformOpts = {}) => conformWithEverystate(target, everystateConform, {
      ...(opts.spec ? {spec: opts.spec} : {}),
      ...(emitted ? {emitted} : {}),
      ...conformOpts,
      trace: log,
    }),
    reset() { log.length = 0 },
  }
}

// --- independent replay & sound falsification of everystate counterexample traces ------------------------------------

function parseTlaNat(text: string, what: string): number {
  const s = text.trim()
  if (!/^-?\d+$/.test(s)) throw new Error(`replayEverystateTrace: expected integer for ${what}, got ${JSON.stringify(text)}`)
  const n = Number(s)
  if (!Number.isSafeInteger(n) || n < 0) throw new RangeError(`replayEverystateTrace: ${what} must be a natural, got ${s}`)
  return n
}

function parseTlaIntMap(text: string, what: string): Map<number, number> {
  let s = text.trim()
  const out = new Map<number, number>()
  if (s === '<<>>' || s === '[]' || s === '()') return out
  if (s.startsWith('(') && s.endsWith(')')) s = s.slice(1, -1).trim()
  if (!s) return out
  for (const part of s.split('@@')) {
    const m = /^\s*(-?\d+)\s*:>\s*(-?\d+)\s*$/.exec(part)
    if (!m) throw new Error(`replayEverystateTrace: unsupported function entry for ${what}: ${JSON.stringify(part)}`)
    const k = parseTlaNat(m[1]!, `${what} key`), v = parseTlaNat(m[2]!, `${what}[${k}]`)
    out.set(k, v)
  }
  return out
}

function splitTlaTuple(line: string): string[] | undefined {
  const s = line.trim()
  if (!s.startsWith('<<') || !s.endsWith('>>')) return undefined
  const inner = s.slice(2, -2).trim()
  if (!inner) return []
  const parts: string[] = []
  let depth = 0, start = 0
  for (let i = 0; i < inner.length; i++) {
    const ch = inner[i]!
    if (ch === '(' || ch === '[' || ch === '{') depth++
    else if (ch === ')' || ch === ']' || ch === '}') depth--
    else if (ch === '<' && inner[i + 1] === '<') { depth++; i++ }
    else if (ch === '>' && inner[i + 1] === '>') { depth--; i++ }
    else if (ch === ',' && depth === 0) {
      parts.push(inner.slice(start, i).trim())
      start = i + 1
    }
  }
  parts.push(inner.slice(start).trim())
  return parts
}

/**
 * Independently replays a counterexample trace returned by `everystate` (`check` with `recordInputs: true`) on
 * `gdp-wired`'s own `interpret(m)`. Never trusts `everystate`: returns `verified: true` only when every step is
 * allowed by `m` and every scalar and in-domain map cell matches `everystate`'s trace state.
 */
export function replayEverystateTrace(target: TlaTarget, emitted: TlaEmission, output: EverystateCheckOutput): EverystateReplayResult {
  const {machine: rawMachine} = unwrap(target)
  const m = rawMachine.sums && Object.keys(rawMachine.sums).length ? sumRuntime(rawMachine) : rawMachine
  const trace = output.result.trace
  if (!trace || !trace.length) return {verified: false, params: emitted.params, requests: [], states: [], mismatch: 'everystate returned no trace'}

  const recIn = emitted.names.recordedInputs, recIm = emitted.names.recordedInputMaps
  if ((m.inputs.length && !recIn) || ((m.inputMaps?.length ?? 0) && !recIm)) {
    throw new Error(`replayEverystateTrace(${m.name}): emission was created without recordInputs: true`)
  }
  const col = new Map<string, number>()
  output.model.vars.forEach((v, idx) => col.set(v.name, idx))
  const cellOf = (step: EverystateTraceStep, varName: string): string => {
    const idx = col.get(varName)
    if (idx === undefined || idx >= step.state.length) throw new Error(`replayEverystateTrace(${m.name}): trace is missing variable ${varName}`)
    return step.state[idx]!
  }

  const run = interpret(m)
  if (m.pre && !evalC(m.pre, emitted.params, {scalars: {}, maps: {}}, m)) {
    return {verified: false, params: emitted.params, requests: [], states: [], mismatch: 'params violate precondition'}
  }

  const checkStateMatches = (st: State, step: EverystateTraceStep, stepIdx: number): string | undefined => {
    for (const [s, tlaVar] of Object.entries(emitted.names.scalars)) {
      const want = parseTlaNat(cellOf(step, tlaVar), tlaVar)
      const got = st.scalars[s]!
      if (got !== want) return `state ${stepIdx}: scalar ${s} is ${got} in interpret(m), ${want} in everystate`
    }
    for (const [mp, tlaVar] of Object.entries(emitted.names.maps)) {
      const wantMap = parseTlaIntMap(cellOf(step, tlaVar), tlaVar)
      const dflt = (st.defaults && Object.hasOwn(st.defaults, mp) ? st.defaults[mp]! : undefined) ?? m.maps![mp]!
      for (const [k, want] of wantMap) {
        const got = st.maps[mp]?.get(k) ?? dflt
        if (got !== want) return `state ${stepIdx}: ${mp}[${k}] is ${got} in interpret(m), ${want} in everystate`
      }
    }
    return undefined
  }

  let st = run.init(emitted.params)
  const states: State[] = [st]
  const requests: Request[] = []
  const initDiff = checkStateMatches(st, trace[0]!, 0)
  if (initDiff) return {verified: false, params: emitted.params, requests, states, mismatch: initDiff}

  for (let i = 1; i < trace.length; i++) {
    const step = trace[i]!
    const req: Request = {}
    for (const inp of m.inputs) req[inp] = parseTlaNat(cellOf(step, recIn![inp]!), recIn![inp]!)
    for (const im of m.inputMaps ?? []) {
      const parsed = parseTlaIntMap(cellOf(step, recIm![im]!), recIm![im]!)
      const sparse = new Map<number, number>()
      for (const [k, v] of parsed) if (v !== 0) sparse.set(k, v)
      req[im] = sparse
    }
    if (!allowed(m, run, emitted.params, st, req)) {
      return {verified: false, params: emitted.params, requests, states, mismatch: `step ${i}: request is disallowed by interpret(m)`}
    }
    st = run.step(emitted.params, st, req)
    const diff = checkStateMatches(st, step, i)
    if (diff) return {verified: false, params: emitted.params, requests, states, mismatch: diff}
    requests.push(req)
    states.push(st)
  }

  const loopTo = output.result.loopTo
  const lasso: EverystateLasso | undefined = loopTo === -1
    ? {loopTo: -1, stuttering: true, stem: requests, cycle: []}
    : loopTo !== undefined && loopTo >= 0 && loopTo < states.length
      ? {loopTo, stuttering: false, stem: requests.slice(0, loopTo), cycle: requests.slice(loopTo)}
      : undefined
  return {verified: true, params: emitted.params, requests, states, ...(lasso ? {lasso} : {})}
}

/**
 * Untrusted falsification via `everystate`: emits the rule with `recordInputs: true`, runs `everystate`'s `check`
 * (BFS with `VIEW GdpView` or seeded `simulate`), and independently replays any counterexample trace on
 * `gdp-wired`'s `interpret(m)` and `watch`. Returns `refuted: true` only when `gdp-wired` itself confirms the
 * violation; `status: 'ok'` never counts as a proof (`refuted: false`).
 */
export function falsifyWithEverystate(target: TlaTarget, everystateCheck: EverystateCheckFn, opts: CheckWithEverystateOptions = {}): FalsifyWithEverystateResult {
  const {machine: rawMachine} = unwrap(target)
  const m = rawMachine.sums && Object.keys(rawMachine.sums).length ? sumRuntime(rawMachine) : rawMachine
  const checked = checkWithEverystate(target, everystateCheck, {...opts, recordInputs: true})
  const {result, model, emitted} = checked
  if (result.status === 'ok' || !result.trace?.length) {
    return {refuted: false, verified: false, params: emitted.params, result, model, emitted}
  }

  const replay = replayEverystateTrace(target, emitted, {result, model})
  if (!replay.verified) {
    return {refuted: false, verified: false, params: emitted.params, requests: replay.requests, states: replay.states, result, model, emitted, mismatch: replay.mismatch}
  }

  const run = interpret(m)
  const watchBound = Math.max(opts.bound ?? 3, ...Object.values(emitted.keys), 3)

  if (result.status === 'invariant' || result.status === 'invariant-init') {
    const laws = opts.laws ?? []
    const violated = laws.find(l => emitted.names.invariants[l.name] === result.name)
    if (!violated) {
      return {refuted: false, verified: true, params: emitted.params, requests: replay.requests, states: replay.states, result, model, emitted,
        mismatch: `violated invariant ${String(result.name)} is not among opts.laws`}
    }
    const w = watch(m, run, violated, emitted.params, watchBound)
    const broken = !w.start(replay.states.at(-1)!)
    return {
      refuted: broken,
      verified: true,
      ...(broken ? {law: violated.name} : {mismatch: `law "${violated.name}" still holds under watch() at the replayed final state`}),
      params: emitted.params,
      requests: replay.requests,
      states: replay.states,
      result,
      model,
      emitted,
    }
  }

  if (result.status === 'action-property') {
    const stepLaws = opts.stepLaws ?? []
    const violated = stepLaws.find(sl => emitted.names.properties[sl.name] === result.name)
    if (!violated) {
      return {refuted: false, verified: true, params: emitted.params, requests: replay.requests, states: replay.states, result, model, emitted,
        mismatch: `violated action property ${String(result.name)} is not among opts.stepLaws`}
    }
    const w = watch(m, run, violated, emitted.params, watchBound)
    let broken = false
    for (let i = 0; i < replay.requests.length; i++) {
      if (!w.step(replay.states[i]!, replay.requests[i]!, replay.states[i + 1]!)) { broken = true; break }
    }
    return {
      refuted: broken,
      verified: true,
      ...(broken ? {law: violated.name} : {mismatch: `step law "${violated.name}" still holds under watch() on the replayed trace`}),
      params: emitted.params,
      requests: replay.requests,
      states: replay.states,
      result,
      model,
      emitted,
    }
  }

  return {
    refuted: false,
    verified: true,
    params: emitted.params,
    requests: replay.requests,
    states: replay.states,
    ...(replay.lasso ? {lasso: replay.lasso} : {}),
    result,
    model,
    emitted,
  }
}

// --- prover-facing hooks: automatic small-instance falsification, lasso seeding, deep/symmetry sampling --------------

export function normalizeEverystateHook(hook: EverystateHook): EverystateHookOptions {
  return typeof hook === 'function' ? {check: hook} : hook
}

function pickSmallParamInstances(
  m: Machine,
  rule: AnyRule | undefined,
  hook: EverystateHookOptions,
  overrideParams?: readonly Record<string, unknown>[],
  overrideRaw?: boolean,
): {params: Record<string, number>, raw: true}[] {
  if (!m.params.length) return [{params: {}, raw: true}]
  const maxInst = Math.max(1, hook.maxInstances ?? 3)
  const explicit = overrideParams ?? hook.params
  const rawFlag = overrideParams ? (overrideRaw ?? false) : (hook.rawParams ?? false)
  const out: {params: Record<string, number>, raw: true}[] = []
  const seen = new Set<string>()
  const okPre = (p: Record<string, number>): boolean => {
    try { return !m.pre || evalC(m.pre, p, {scalars: {}, maps: {}}, m) } catch { return false }
  }
  const add = (p: Record<string, number>) => {
    const k = JSON.stringify(m.params.map(n => p[n]))
    if (seen.has(k) || !okPre(p)) return
    seen.add(k)
    out.push({params: p, raw: true})
  }
  if (explicit?.length) {
    for (const raw of explicit) {
      try { add(resolveParams(m, rule, raw, rawFlag)) } catch { /* skip malformed */ }
    }
    return out
  }
  // Uniform small instances (matching smallOf's 2, 3 plus 1 and 0).
  for (const v of [2, 3, 1, 0]) {
    if (out.length >= maxInst) break
    add(Object.fromEntries(m.params.map(p => [p, v])))
  }
  // Seeded diverse draws so relational preconditions (e.g. a < b) still find valid instances.
  const rand = seeded(19)
  const bound = Math.max(2, hook.bound ?? 3)
  for (let tries = 0; tries < 80 && out.length < maxInst; tries++) {
    const b = 1 + (tries % Math.max(2, bound))
    const p = rule ? rule.randomParams(rand, b) : Object.fromEntries(m.params.map(q => [q, rand(b + 1)]))
    add(p)
  }
  return out
}

function hookToTlaOpts(hook: EverystateHookOptions): Omit<CheckWithEverystateOptions, 'params' | 'rawParams' | 'laws' | 'stepLaws' | 'liveness'> {
  return {
    ...(hook.bound !== undefined ? {bound: hook.bound} : {}),
    ...(hook.inputs !== undefined ? {inputs: hook.inputs} : {}),
    ...(hook.keys !== undefined ? {keys: hook.keys} : {}),
    ...(hook.inputMapMax !== undefined ? {inputMapMax: hook.inputMapMax} : {}),
    ...(hook.existsBound !== undefined ? {existsBound: hook.existsBound} : {}),
    ...(hook.fnBounds !== undefined ? {fnBounds: hook.fnBounds} : {}),
    ...(hook.simulate !== undefined ? {simulate: hook.simulate} : {}),
    ...(hook.stateConstraint !== undefined ? {stateConstraint: hook.stateConstraint} : {}),
    ...(hook.symmetry !== undefined ? {symmetry: hook.symmetry} : {}),
    ...(hook.symmetryView !== undefined ? {symmetryView: hook.symmetryView} : {}),
    ...(hook.extraDefs !== undefined ? {extraDefs: hook.extraDefs} : {}),
    ...(hook.extraConfig !== undefined ? {extraConfig: hook.extraConfig} : {}),
  }
}

function stateKeyOf(st: State): string {
  return JSON.stringify([st.scalars, st.defaults ?? 0, Object.entries(st.maps).map(([k, mp]) => [k, [...mp].sort((a, b) => a[0] - b[0])])])
}

/**
 * Replay-verified finite falsification across small concrete instances (intended for `proveRule`, `proveSteps`,
 * `inferLaws`, `searchCounted`, and `chart.check()`). Strictly untrusted: returns a counterexample ONLY when
 * `everystate` finds a violation AND independent `interpret(m)` + `watch` replay confirms it. Unsupported machines
 * (e.g. `.log` histories or untabulated opaque JS functions) return `undefined` without throwing.
 */
export function falsifyMachineWithEverystate(
  target: TlaTarget,
  laws: readonly Law[],
  hook: EverystateHook,
  opts: {stepLaws?: readonly StepLaw[], params?: readonly Record<string, unknown>[], rawParams?: boolean, bound?: number} = {},
): FalsifiedRun | undefined {
  const {machine: rawMachine, rule} = unwrap(target)
  if (rawMachine.history) return undefined
  const h = normalizeEverystateHook(hook)
  const instances = pickSmallParamInstances(rawMachine, rule, h, opts.params, opts.rawParams)
  if (!instances.length) return undefined
  const baseOpts = {...hookToTlaOpts(h), ...(opts.bound !== undefined ? {bound: opts.bound} : {}), deadlock: false}

  const toRun = (res: FalsifyWithEverystateResult): FalsifiedRun | undefined => {
    if (!res.refuted || !res.verified || !res.law || !res.requests || !res.states?.length) return undefined
    const before = res.states.length >= 2 ? res.states.at(-2)! : res.states[0]!
    const lastReq = res.requests.at(-1)
    const witness: Record<string, number> = {...res.params, ...before.scalars, ...(lastReq ? numbersOf(lastReq) : {})}
    return {law: res.law, depth: res.requests.length, witness, params: res.params, trace: res.requests, states: res.states, result: res.result}
  }

  if (laws.length) {
    for (const {params} of instances) {
      try {
        const res = falsifyWithEverystate(target, h.check, {...baseOpts, params, rawParams: true, laws})
        const found = toRun(res)
        if (found) return found
      } catch { /* unsupported feature or bad instance: degrade cleanly */ }
    }
  }

  const inputSet = new Set<string>([...rawMachine.inputs, ...(rawMachine.inputMaps ?? [])])
  const compatStepLaws = (opts.stepLaws ?? []).filter(sl => {
    if ((sl.steps ?? 1) !== 1) return false
    const whens = sl.when === undefined ? [] : Array.isArray(sl.when) ? sl.when : [sl.when]
    const vr = new Set<string>(), mr = new Set<string>(), fr = new Set<string>()
    for (const c of [...whens, sl.then]) { collectVarReads(c, vr); collectMapReads(c, mr); collectFlagReads(c, fr) }
    return fr.size === 0 && ![...vr, ...mr].some(n => inputSet.has(n))
  })
  if (compatStepLaws.length) {
    for (const {params} of instances) {
      try {
        const res = falsifyWithEverystate(target, h.check, {...baseOpts, params, rawParams: true, stepLaws: compatStepLaws, fairness: 'none'})
        const found = toRun(res)
        if (found) return found
      } catch { /* degrade cleanly */ }
    }
  }
  return undefined
}

export interface SeededLasso {
  params: Record<string, number>
  stem: Request[]
  cycle: Request[]
  states: State[]
  cycleStart: number
  lasso: EverystateLasso
}

/**
 * Uses `everystate`'s complete-graph liveness checker (with `fairness: 'helpful'` and `stepToggle: true`) to find
 * replay-verified cyclic lassos violating a `Liveness` property, ready to seed `core/live.ts`'s `findRing` / `refutedBy`.
 */
export function findLassoWithEverystate(
  target: TlaTarget,
  liveness: Liveness & {forall?: string},
  hook: EverystateHook,
  opts: {params?: readonly Record<string, unknown>[], rawParams?: boolean} = {},
): SeededLasso[] {
  const {machine: rawMachine, rule} = unwrap(target)
  if (rawMachine.history) return []
  const h = normalizeEverystateHook(hook)
  const instances = pickSmallParamInstances(rawMachine, rule, h, opts.params, opts.rawParams)
  const baseOpts = hookToTlaOpts(h)
  const out: SeededLasso[] = []

  for (const {params} of instances) {
    try {
      const res = falsifyWithEverystate(target, h.check, {
        ...baseOpts,
        params,
        rawParams: true,
        liveness: [liveness],
        fairness: 'helpful',
        stepToggle: true,
        deadlock: false,
      })
      if (!res.verified || !res.lasso || res.lasso.stuttering || !res.lasso.cycle.length || !res.states || !res.requests) continue
      // Collapse any stepToggle doubling back to the shortest simple cycle on the real machine state.
      const seen = new Map<string, number>()
      let startIdx = res.lasso.loopTo
      let endIdx = res.states.length - 1
      for (let i = res.lasso.loopTo; i < res.states.length; i++) {
        const k = stateKeyOf(res.states[i]!)
        const prev = seen.get(k)
        if (prev !== undefined) { startIdx = prev; endIdx = i; break }
        seen.set(k, i)
      }
      if (endIdx <= startIdx) continue
      const stem = res.requests.slice(0, startIdx)
      const cycle = res.requests.slice(startIdx, endIdx)
      out.push({
        params: res.params,
        stem,
        cycle,
        states: res.states.slice(0, endIdx + 1),
        cycleStart: startIdx,
        lasso: {loopTo: startIdx, stuttering: false, stem, cycle},
      })
    } catch { /* degrade cleanly */ }
  }
  return out
}

export interface SeededLoopLasso {
  params: Record<string, number>
  stem: Record<string, number>[]
  cycle: {st: Record<string, number>, input: Record<string, number>}[]
}

/**
 * Uses `everystate` to find bounded nonterminating loop lassos (replayed on the active-turn loop machine) for
 * seeding `core/nonterm.ts`'s `lassoRecur` -> kernel `checkRecur`.
 */
export function findLoopLassoWithEverystate(loop: Loop, hook: EverystateHook): SeededLoopLasso[] {
  const h = normalizeEverystateHook(hook)
  const active: Machine = {
    name: loop.name,
    params: loop.params,
    inputs: loop.inputs,
    state: loop.state,
    step: {state: loop.body},
    ...(loop.pre ? {pre: loop.pre} : {}),
    assume: loop.assume ? {op: 'and', xs: [loop.while, loop.assume]} : loop.while,
  }
  // Extract small constants from loop conditions so parameter & state bounds reach branch thresholds.
  const consts = new Set<number>()
  JSON.stringify([loop.while, loop.assume ?? null, loop.pre ?? null], (k, val) => {
    if (k === 'value' && typeof val === 'number' && Number.isSafeInteger(val) && val >= 0 && val <= 64) consts.add(val)
    return val
  })
  const maxConst = consts.size ? Math.max(...consts) : 0
  const bound = Math.max(h.bound ?? 3, Math.min(maxConst + 1, 8))
  const stateCap = Math.max(bound * 3, maxConst + 4, 16)
  const instances = pickSmallParamInstances(active, undefined, {...h, bound})
  const lv = loopLiveness(loop, [])
  const out: SeededLoopLasso[] = []

  for (const {params} of instances) {
    try {
      // Bound scalar state variables unless the caller supplied a custom stateConstraint so diverging loops terminate BFS.
      const baseEmission = toTla(active, {...hookToTlaOpts(h), bound, params, rawParams: true, deadlock: false})
      const autoConstraint = h.stateConstraint ?? Object.values(baseEmission.names.scalars).map(sv => `${sv} <= ${stateCap}`).join(' /\\ ')
      const res = falsifyWithEverystate(active, h.check, {
        ...hookToTlaOpts(h),
        bound,
        params,
        rawParams: true,
        liveness: [lv],
        fairness: 'weak',
        stepToggle: true,
        deadlock: false,
        stateConstraint: autoConstraint,
      })
      if (!res.verified || !res.lasso || res.lasso.stuttering || !res.lasso.cycle.length || !res.states || !res.requests) continue
      const stateNames = Object.keys(loop.state)
      const keyOf = (st: State) => stateNames.map(n => st.scalars[n] ?? 0).join(',')
      const seen = new Map<string, number>()
      let startIdx = -1, endIdx = -1
      for (let i = 0; i < res.states.length; i++) {
        const k = keyOf(res.states[i]!)
        const prev = seen.get(k)
        if (prev !== undefined) { startIdx = prev; endIdx = i; break }
        seen.set(k, i)
      }
      if (startIdx < 0 || endIdx <= startIdx) continue
      const asInput = (r: Request): Record<string, number> => Object.fromEntries(loop.inputs.map(n => [n, (r[n] as number | undefined) ?? 0]))
      const asEnv = (st: State): Record<string, number> => ({...res.params, ...st.scalars})
      const stem = res.requests.slice(0, startIdx).map(asInput)
      const cycle = Array.from({length: endIdx - startIdx}, (_, j) => ({
        st: asEnv(res.states![startIdx + j]!),
        input: asInput(res.requests![startIdx + j]!),
      }))
      out.push({params: res.params, stem, cycle})
    } catch { /* degrade cleanly */ }
  }
  return out
}

/**
 * Harvests deep or symmetry-reduced reachable states from `everystate` (`PrintT` via `print` callback) for seeding
 * `core/infer.ts` and `core/counts.ts` candidate filtering beyond `smallOf`'s 3k-state JS BFS cap.
 * Strictly untrusted: harvested states only reject false candidate invariants; every proof still goes through the kernel.
 */
export function sampleStatesWithEverystate(
  target: TlaTarget,
  hook: EverystateHook,
  opts: SampleStatesOptions = {},
): {params: Record<string, number>, st: State}[] {
  const {machine: rawMachine, rule} = unwrap(target)
  if (rawMachine.history) return []
  const m = rawMachine.sums && Object.keys(rawMachine.sums).length ? sumRuntime(rawMachine) : rawMachine
  const h = normalizeEverystateHook(hook)
  const instances = pickSmallParamInstances(rawMachine, rule, h, opts.params, opts.rawParams)
  if (!instances.length) return []

  const maxStates = Math.max(1, opts.maxStates ?? 1500)
  const scalarKeys = Object.keys(m.state)
  const mapKeys = Object.keys(m.maps ?? {})
  const arities = mapArities(m, [])
  const canSym = mapKeys.length > 0 && mapKeys.every(mp => (arities[mp] ?? 1) === 1)
  const symMode = opts.symmetryView ?? (h.symmetryView ? true : 'auto')
  const explicitSim = opts.simulate ?? h.simulate

  // Only run unconstrained BFS when symmetryView is explicitly requested or when all scalars are 0/1 flags or absent.
  const boolishExpr = (e: E, name: string): boolean => e.op === 'const' ? (e.value === 0 || e.value === 1)
    : e.op === 'var' ? e.name === name : e.op === 'if' && boolishExpr(e.then, name) && boolishExpr(e.else, name)
  const boundedScalars = scalarKeys.every(s => {
    const init = m.state[s]!
    return init.op === 'const' && (init.value === 0 || init.value === 1) && boolishExpr(m.step.state?.[s] ?? {op: 'var', name: s}, s)
  })
  const useSymBfs = !explicitSim && canSym && (symMode === true || (symMode === 'auto' && boundedScalars))

  const out: {params: Record<string, number>, st: State}[] = []
  const seen = new Set<string>()
  const baseOpts = hookToTlaOpts(h)

  const parsePrintedState = (line: string): State | undefined => {
    const cells = splitTlaTuple(line)
    if (!cells || cells.length !== scalarKeys.length + mapKeys.length) return undefined
    const scalars: Record<string, number> = {}
    const maps: Record<string, Map<number, number>> = {}
    let idx = 0
    try {
      for (const s of scalarKeys) scalars[s] = parseTlaNat(cells[idx++]!, s)
      for (const mp of mapKeys) {
        const parsed = parseTlaIntMap(cells[idx++]!, mp)
        const dflt = m.maps![mp]!
        const sparse = new Map<number, number>()
        for (const [k, v] of parsed) if (v !== dflt) sparse.set(k, v)
        maps[mp] = sparse
      }
      return {scalars, maps}
    } catch {
      return undefined
    }
  }

  for (const {params} of instances) {
    if (out.length >= maxStates) break
    const collect = (line: string) => {
      if (out.length >= maxStates) return
      const st = parsePrintedState(line)
      if (!st) return
      const key = `${JSON.stringify(params)}|${stateKeyOf(st)}`
      if (seen.has(key)) return
      seen.add(key)
      out.push({params, st})
    }
    try {
      if (useSymBfs) {
        const cap = Math.max(h.bound ?? 3, 6)
        const preEmit = toTla(target, {...baseOpts, params, rawParams: true, deadlock: false})
        const constraint = opts.stateConstraint ?? h.stateConstraint ?? (
          scalarKeys.length ? Object.values(preEmit.names.scalars).map(sv => `${sv} <= ${cap}`).join(' /\\ ') : undefined
        )
        checkWithEverystate(target, h.check, {
          ...baseOpts,
          params,
          rawParams: true,
          deadlock: false,
          symmetryView: true,
          printState: true,
          ...(constraint ? {stateConstraint: constraint} : {}),
          print: collect,
        })
      }
      if (out.length < maxStates && (explicitSim || !useSymBfs)) {
        const sim: EverystateSimulateOptions = typeof explicitSim === 'object' ? explicitSim : {traces: 50, depth: 50, seed: 1}
        checkWithEverystate(target, h.check, {
          ...baseOpts,
          params,
          rawParams: true,
          deadlock: false,
          printState: true,
          simulate: sim,
          ...(opts.stateConstraint ? {stateConstraint: opts.stateConstraint} : {}),
          print: collect,
        })
      }
    } catch { /* unsupported feature: degrade cleanly */ }
  }
  return out
}

/**
 * Sanity-checks a small surviving candidate set (e.g. after `finiteHoudini` bulk filtering) against `everystate`,
 * iteratively dropping any candidate whose counterexample independently replays on `interpret(m)` + `watch`.
 */
export function vetCandidatesWithEverystate(
  target: TlaTarget,
  candidates: readonly Law[],
  hook: EverystateHook,
  opts: {maxRounds?: number, params?: readonly Record<string, unknown>[], rawParams?: boolean} = {},
): VetCandidatesResult {
  let kept = [...candidates]
  const dropped: {law: Law, run: FalsifiedRun}[] = []
  const maxRounds = opts.maxRounds ?? 8
  for (let round = 0; round < maxRounds && kept.length > 0; round++) {
    const hit = falsifyMachineWithEverystate(target, kept, hook, {params: opts.params, rawParams: opts.rawParams})
    if (!hit) break
    const idx = kept.findIndex(l => l.name === hit.law)
    if (idx < 0) break
    dropped.push({law: kept[idx]!, run: hit})
    kept = kept.filter((_, i) => i !== idx)
  }
  return {kept, dropped}
}
