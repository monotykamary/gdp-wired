// TLA+ and Everystate integration (`gdp-wired/tla`): emit any native gdp-wired Rule, Chart or Machine as a finite
// TLA+ specification and TLC configuration for `everystate` (github.com/mattzcarey/everystate), serialize concrete
// runs as JSONL observations for `everystate conform`, and run bounded model checking, simulation, temporal liveness
// and trace conformance with zero runtime dependency on `everystate`.
//
// Everything here is untrusted (docs/ARCHITECTURE.md): proofs remain the kernel's and Lean's. `toTla` never silently
// approximates features outside its finite translation (histories, opaque JS functions without a domain table,
// multi-step step laws): each is refused with the reason.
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
  status: 'conforms' | 'mismatch' | 'invariant' | 'property' | 'limit' | 'trace-error' | 'assumption' | 'error'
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
export type TlaEnumStyle = 'strings' | 'constants' | 'integers'
export type TlaStepLawMode = 'auto' | 'monitor' | 'action-property'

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
  /** Explicit enum label lists for discrete natural state/input/param variables (in addition to auto-detected `oneOf` kinds). */
  enums?: Record<string, readonly string[]>
  /** How `oneOf` and `enums` values are emitted: `'strings'` (default; falls back to constants if used arithmetically), `'constants'`, or `'integers'`. */
  enumStyle?: TlaEnumStyle
  /** Lift a shared action guard out of total no-op `IF g THEN ... ELSE x` updates (dropping disabled no-op self-loops for idiomatic TLA+ actions). */
  guardActions?: boolean
  /** Invariants to emit and register as `INVARIANT` in the `.cfg`. */
  laws?: readonly Law[]
  /** One-step laws (state-only, input-reading, or flag-reading) to check as `[][P]_vars` or zero-overhead monitor invariants. */
  stepLaws?: readonly StepLaw[]
  /** How 1-step `stepLaws` are emitted: `'auto'` (default: `[][P]_vars` for state-only, monitor `INVARIANT` for input/flag-reading), `'monitor'` (always monitor `INVARIANT`), or `'action-property'` (always `[][P]_vars`, enabling `recordInputs` + `stepToggle` when inputs/flags are read). */
  stepLawMode?: TlaStepLawMode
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
  /** Explicit enum label lists for discrete natural variables. */
  enums?: Record<string, readonly string[]>
  /** Enum emission style (`'strings'` default, `'constants'`, or `'integers'`). */
  enumStyle?: TlaEnumStyle
  /** Lift shared action guards out of no-op `IF g THEN ... ELSE x` updates. */
  guardActions?: boolean
  /** How 1-step `stepLaws` are emitted (`'auto'`, `'monitor'`, `'action-property'`). */
  stepLawMode?: TlaStepLawMode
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
    monitoredStepLaws?: Record<string, string>
  }
  /** Enum label tables for variables emitted as TLA+ string values (machine var name -> ordered labels). */
  stringEnums?: Record<string, readonly string[]>
  /** Emitted TLA+ variable names in declaration order (state variables first, followed by any auxiliary variables). */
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

// --- AST partial evaluation, constant folding & enum analysis --------------------------------------------------------

const TRUE_C: C = {op: 'and', xs: []}
const FALSE_C: C = {op: 'or', xs: []}
const isTrueC = (c: C): boolean => c.op === 'and' && c.xs.length === 0
const isFalseC = (c: C): boolean => c.op === 'or' && c.xs.length === 0

function sameE(a: E, b: E): boolean {
  if (a === b) return true
  if (a.op !== b.op) return false
  switch (a.op) {
    case 'var': return a.name === (b as typeof a).name
    case 'const': return a.value === (b as typeof a).value
    case 'mul': return a.k === (b as typeof a).k && sameE(a.a, (b as typeof a).a)
    case 'proj': return a.k === (b as typeof a).k && sameE(a.a, (b as typeof a).a)
    case 'add': case 'sub': case 'min': case 'max': case 'prod': case 'tup':
      return sameE(a.a, (b as typeof a).a) && sameE(a.b, (b as typeof a).b)
    case 'if':
      return sameC(a.c, (b as typeof a).c) && sameE(a.then, (b as typeof a).then) && sameE(a.else, (b as typeof a).else)
    case 'get':
      return a.map === (b as typeof a).map && sameE(a.key, (b as typeof a).key)
  }
}

function sameC(a: C, b: C): boolean {
  if (a === b) return true
  if (a.op !== b.op) return false
  switch (a.op) {
    case '<': case '<=': case '=':
      return sameE(a.a, (b as typeof a).a) && sameE(a.b, (b as typeof a).b)
    case 'and': case 'or': {
      const bs = (b as typeof a).xs
      return a.xs.length === bs.length && a.xs.every((x, i) => sameC(x, bs[i]!))
    }
    case 'not': return sameC(a.x, (b as typeof a).x)
    case 'flag': return a.name === (b as typeof a).name
    case 'all': {
      const bb = b as typeof a
      const ka = boundOf(a), kb = boundOf(bb)
      return ka.length === kb.length && ka.every((k, i) => k === kb[i]) && sameC(a.c, bb.c)
    }
  }
}

function flatAnd(c: C): C[] {
  if (c.op === 'and') return c.xs.flatMap(flatAnd)
  return [c]
}

function flatOr(c: C): C[] {
  if (c.op === 'or') return c.xs.flatMap(flatOr)
  return [c]
}

interface PeEnv {
  vars: Record<string, E>
  flags: Record<string, C>
  assumeTrue?: readonly C[]
  assumeFalse?: readonly C[]
  /** Replace primed state scalar/map names with their unprimed counterparts (used on no-op branches). */
  unprime?: boolean
}

function peE(e: E, env: PeEnv): E {
  switch (e.op) {
    case 'var': {
      if (Object.hasOwn(env.vars, e.name)) return peE(env.vars[e.name]!, {...env, vars: {}})
      if (env.unprime && e.name.endsWith("'")) return {op: 'var', name: e.name.slice(0, -1)}
      return e
    }
    case 'const': return e
    case 'add': {
      const a = peE(e.a, env), b = peE(e.b, env)
      if (a.op === 'const' && b.op === 'const') return {op: 'const', value: a.value + b.value}
      if (a.op === 'const' && a.value === 0) return b
      if (b.op === 'const' && b.value === 0) return a
      return {op: 'add', a, b}
    }
    case 'sub': {
      const a = peE(e.a, env), b = peE(e.b, env)
      if (a.op === 'const' && b.op === 'const') return {op: 'const', value: Math.max(0, a.value - b.value)}
      if (b.op === 'const' && b.value === 0) return a
      if (a.op === 'const' && a.value === 0) return {op: 'const', value: 0}
      if (sameE(a, b)) return {op: 'const', value: 0}
      return {op: 'sub', a, b}
    }
    case 'mul': {
      if (e.k === 0) return {op: 'const', value: 0}
      const a = peE(e.a, env)
      if (e.k === 1) return a
      if (a.op === 'const') return {op: 'const', value: e.k * a.value}
      return {op: 'mul', k: e.k, a}
    }
    case 'prod': {
      const a = peE(e.a, env), b = peE(e.b, env)
      if (a.op === 'const' && b.op === 'const') return {op: 'const', value: a.value * b.value}
      if ((a.op === 'const' && a.value === 0) || (b.op === 'const' && b.value === 0)) return {op: 'const', value: 0}
      if (a.op === 'const' && a.value === 1) return b
      if (b.op === 'const' && b.value === 1) return a
      return {op: 'prod', a, b}
    }
    case 'min': {
      const a = peE(e.a, env), b = peE(e.b, env)
      if (a.op === 'const' && b.op === 'const') return {op: 'const', value: Math.min(a.value, b.value)}
      if ((a.op === 'const' && a.value === 0) || (b.op === 'const' && b.value === 0)) return {op: 'const', value: 0}
      if (sameE(a, b)) return a
      return {op: 'min', a, b}
    }
    case 'max': {
      const a = peE(e.a, env), b = peE(e.b, env)
      if (a.op === 'const' && b.op === 'const') return {op: 'const', value: Math.max(a.value, b.value)}
      if (a.op === 'const' && a.value === 0) return b
      if (b.op === 'const' && b.value === 0) return a
      if (sameE(a, b)) return a
      return {op: 'max', a, b}
    }
    case 'if': {
      const c = peC(e.c, env)
      if (isTrueC(c)) return peE(e.then, env)
      if (isFalseC(c)) return peE(e.else, env)
      const t = peE(e.then, env), el = peE(e.else, env)
      if (sameE(t, el)) return t
      if (c.op === 'not') return {op: 'if', c: c.x, then: el, else: t}
      return {op: 'if', c, then: t, else: el}
    }
    case 'get': {
      const map = env.unprime && e.map.endsWith("'") ? e.map.slice(0, -1) : e.map
      return {op: 'get', map, key: peE(e.key, env)}
    }
    case 'tup': return {op: 'tup', a: peE(e.a, env), b: peE(e.b, env)}
    case 'proj': {
      const a = peE(e.a, env)
      if (a.op === 'tup') return e.k === 0 ? a.a : a.b
      return {op: 'proj', k: e.k, a}
    }
  }
}

function peC(c: C, env: PeEnv): C {
  const checkAssumed = (x: C): C => {
    if (env.assumeTrue?.some(t => sameC(t, x))) return TRUE_C
    if (env.assumeFalse?.some(f => sameC(f, x))) return FALSE_C
    return x
  }
  const hit = checkAssumed(c)
  if (hit !== c) return hit
  switch (c.op) {
    case '<': {
      const a = peE(c.a, env), b = peE(c.b, env)
      if (a.op === 'const' && b.op === 'const') return a.value < b.value ? TRUE_C : FALSE_C
      if (b.op === 'const' && b.value === 0) return FALSE_C
      if (sameE(a, b)) return FALSE_C
      return checkAssumed({op: '<', a, b})
    }
    case '<=': {
      const a = peE(c.a, env), b = peE(c.b, env)
      if (a.op === 'const' && b.op === 'const') return a.value <= b.value ? TRUE_C : FALSE_C
      if (a.op === 'const' && a.value === 0) return TRUE_C
      if (sameE(a, b)) return TRUE_C
      return checkAssumed({op: '<=', a, b})
    }
    case '=': {
      const a = peE(c.a, env), b = peE(c.b, env)
      if (a.op === 'const' && b.op === 'const') return a.value === b.value ? TRUE_C : FALSE_C
      if (sameE(a, b)) return TRUE_C
      return checkAssumed({op: '=', a, b})
    }
    case 'not': {
      const x = peC(c.x, env)
      if (isTrueC(x)) return FALSE_C
      if (isFalseC(x)) return TRUE_C
      if (x.op === 'not') return x.x
      return checkAssumed({op: 'not', x})
    }
    case 'and': {
      const out: C[] = []
      for (const raw of c.xs) {
        const y = peC(raw, env)
        if (isFalseC(y)) return FALSE_C
        for (const p of flatAnd(y)) {
          if (isFalseC(p)) return FALSE_C
          if (isTrueC(p)) continue
          if (out.some(q => sameC(q, p))) continue
          if (out.some(q => (q.op === 'not' && sameC(q.x, p)) || (p.op === 'not' && sameC(p.x, q)))) return FALSE_C
          out.push(p)
        }
      }
      if (out.length === 0) return TRUE_C
      const res: C = out.length === 1 ? out[0]! : {op: 'and', xs: out}
      return checkAssumed(res)
    }
    case 'or': {
      const out: C[] = []
      for (const raw of c.xs) {
        const y = peC(raw, env)
        if (isTrueC(y)) return TRUE_C
        for (const p of flatOr(y)) {
          if (isTrueC(p)) return TRUE_C
          if (isFalseC(p)) continue
          if (out.some(q => sameC(q, p))) continue
          if (out.some(q => (q.op === 'not' && sameC(q.x, p)) || (p.op === 'not' && sameC(p.x, q)))) return TRUE_C
          out.push(p)
        }
      }
      if (out.length === 0) return FALSE_C
      const res: C = out.length === 1 ? out[0]! : {op: 'or', xs: out}
      return checkAssumed(res)
    }
    case 'flag': {
      if (Object.hasOwn(env.flags, c.name)) return checkAssumed(peC(env.flags[c.name]!, env))
      return checkAssumed(c)
    }
    case 'all': {
      const ks = boundOf(c)
      const innerVars = {...env.vars}
      for (const k of ks) delete innerVars[k]
      const inner = peC(c.c, {...env, vars: innerVars, assumeTrue: undefined, assumeFalse: undefined})
      if (isTrueC(inner)) return TRUE_C
      if (isFalseC(inner)) return FALSE_C
      return checkAssumed({...c, c: inner})
    }
  }
}

function cNodeCount(c: C): number {
  switch (c.op) {
    case '<': case '<=': case '=': return 1 + eNodeCount(c.a) + eNodeCount(c.b)
    case 'and': case 'or': return 1 + c.xs.reduce((n, x) => n + cNodeCount(x), 0)
    case 'not': return 1 + cNodeCount(c.x)
    case 'flag': return 1
    case 'all': return 100
  }
}

function eNodeCount(e: E): number {
  switch (e.op) {
    case 'var': case 'const': return 1
    case 'mul': case 'proj': return 1 + eNodeCount(e.a)
    case 'add': case 'sub': case 'min': case 'max': case 'prod': case 'tup': return 1 + eNodeCount(e.a) + eNodeCount(e.b)
    case 'if': return 1 + cNodeCount(e.c) + eNodeCount(e.then) + eNodeCount(e.else)
    case 'get': return 1 + eNodeCount(e.key)
  }
}

function evalPureUnaryC(c: C, varName: string, val: number): boolean | undefined {
  const res = peC(c, {vars: {[varName]: {op: 'const', value: val}}, flags: {}})
  if (isTrueC(res)) return true
  if (isFalseC(res)) return false
  return undefined
}

function tlaString(s: string): string {
  return `"${s.replace(/\\/g, '\\\\').replace(/"/g, '\\"').replace(/\n/g, '\\n').replace(/\t/g, '\\t').replace(/\r/g, '\\r')}"`
}

function stripOuterParens(s: string): string {
  let out = s.trim()
  while (out.startsWith('(') && out.endsWith(')')) {
    let depth = 0, inStr = false, wrapsWhole = true
    for (let i = 0; i < out.length; i++) {
      const ch = out[i]!
      if (inStr) {
        if (ch === '\\') i++
        else if (ch === '"') inStr = false
        continue
      }
      if (ch === '"') { inStr = true; continue }
      if (ch === '(') depth++
      else if (ch === ')') {
        depth--
        if (depth === 0 && i < out.length - 1) { wrapsWhole = false; break }
      }
    }
    if (!wrapsWhole) break
    out = out.slice(1, -1).trim()
  }
  return out
}

function unchangedExpr(tlaVars: readonly string[]): string {
  return tlaVars.length === 1 ? `UNCHANGED ${tlaVars[0]!}` : `UNCHANGED <<${tlaVars.join(', ')}>>`
}

function collectRuleEnums(rule: AnyRule | undefined, extra?: Record<string, readonly string[]>): Map<string, readonly string[]> {
  const out = new Map<string, readonly string[]>()
  const noteKind = (name: string, kind: Kind<unknown>) => {
    const k = kind as Kind<unknown> & {values?: readonly string[]}
    if (Array.isArray(k.values) && k.values.length > 0 && k.values.every(v => typeof v === 'string') && k.vars(name).length === 1) {
      out.set(name, [...k.values])
    }
  }
  if (rule) {
    for (const [n, k] of rule.parts.params) noteKind(n, k)
    for (const [n, k] of rule.parts.inputs) noteKind(n, k)
    for (const [n, k] of rule.kindsOfState()) noteKind(n, k)
  }
  if (extra) {
    for (const [n, vals] of Object.entries(extra)) {
      if (vals.length > 0) out.set(n, [...vals])
    }
  }
  return out
}

function labelsPrefixCompatible(sub: readonly string[], sup: readonly string[]): boolean {
  return sub.length <= sup.length && sub.every((s, i) => sup[i] === s)
}

function labelsCompatible(a: readonly string[], b: readonly string[]): boolean {
  const n = Math.min(a.length, b.length)
  for (let i = 0; i < n; i++) if (a[i] !== b[i]) return false
  return true
}

function isMapUnchanged(mp: string, w: MapUpdate | undefined, arity: number): boolean {
  if (!w) return true
  if ('each' in w) {
    if (arity > 1) return false
    return w.value.op === 'get' && w.value.map === mp && w.value.key.op === 'var' && w.value.key.name === w.each
  }
  return w.value.op === 'get' && w.value.map === mp && sameE(w.value.key, w.key)
}

function mapWritePe(w: MapUpdate, env: PeEnv, arity: number): MapUpdate {
  if ('each' in w) {
    const innerVars = {...env.vars}
    if (arity > 1) {
      const t = eachParts(w, arity)
      for (const n of t.names) delete innerVars[n]
    }
    delete innerVars[w.each]
    return {each: w.each, value: peE(w.value, {...env, vars: innerVars})}
  }
  return {key: peE(w.key, env), value: peE(w.value, env)}
}

// --- TLA+ emitter ----------------------------------------------------------------------------------------------------

export function toTla(target: TlaTarget, opts: ToTlaOptions = {}): TlaEmission {
  const {machine: rawMachine, rule} = unwrap(target)
  if (rawMachine.bigint) throw new Error(`toTla(${rawMachine.name}): bigint machines (e.g. decimal(9..38)) exceed TLC's 32-bit integer model`)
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

  // Classify 1-step laws before variable allocation so monitor invariants / action properties are wired cleanly.
  const stepLawMode: TlaStepLawMode = opts.stepLawMode ?? 'auto'
  const inputSet = new Set<string>([...m.inputs, ...(m.inputMaps ?? [])])
  const monitoredStepLaws: StepLaw[] = []
  const propStepLaws: {sl: StepLaw, readsAction: boolean}[] = []
  for (const sl of stepLaws) {
    if ((sl.steps ?? 1) !== 1) throw new Error(`toTla(${m.name}): step law "${sl.name}" spans ${sl.steps} steps; TLA+ action properties only support 1-step laws`)
    const whens = sl.when === undefined ? [] : Array.isArray(sl.when) ? sl.when : [sl.when]
    const vReads = new Set<string>(), mReads = new Set<string>(), fReads = new Set<string>()
    for (const c of [...whens, sl.then]) { collectVarReads(c, vReads); collectMapReads(c, mReads); collectFlagReads(c, fReads) }
    const readsAction = [...vReads, ...mReads].some(n => inputSet.has(n)) || fReads.size > 0
    if (stepLawMode === 'monitor' || (stepLawMode === 'auto' && readsAction)) monitoredStepLaws.push(sl)
    else propStepLaws.push({sl, readsAction})
  }
  const needsActionPropRecord = propStepLaws.some(x => x.readsAction)
  const recordInputs = !!opts.recordInputs || needsActionPropRecord
  const stepToggle = !!opts.stepToggle || needsActionPropRecord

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

  // Input domains (explicit opts.inputs override assumed bounds, which override defaultBound).
  const inferredBounds = assumedBounds(m.assume, params)
  const inputBoundOf = (name: string): DomainBound => {
    if (opts.inputs && Object.hasOwn(opts.inputs, name)) return opts.inputs[name]!
    if (inferredBounds.has(name)) return inferredBounds.get(name)!
    return defaultBound
  }

  // Action decomposition (computed early so enum analysis knows which input splits Next).
  const split = detectActionSplit(m, rule, opts)

  // Enum analysis: auto-detect `oneOf` kinds + explicit `opts.enums`; determine which variables can safely use TLA+ strings.
  const enumStyle: TlaEnumStyle = opts.enumStyle ?? 'strings'
  const candEnums = collectRuleEnums(rule, opts.enums)
  const strEnums = new Map<string, readonly string[]>()
  if (enumStyle === 'strings') {
    for (const [k, vals] of candEnums) strEnums.set(k, vals)
    // Drop any enum whose TLA+ name appears in raw user TLA+ snippets (extraDefs/extraInvariants/extraProperties/stateConstraint)
    // unless `enumStyle: 'strings'` was explicitly requested.
    if (opts.enumStyle === undefined) {
      const rawSnippets = [opts.stateConstraint ?? '', ...(opts.extraDefs ?? []), ...(opts.extraInvariants ?? []), ...(opts.extraProperties ?? [])].join('\n')
      if (rawSnippets.trim()) {
        for (const k of [...strEnums.keys()]) {
          const id = scalarNames[k] ?? inputNames[k] ?? paramNames[k]
          if (id && new RegExp(`\\b${id}\\b\\s*(?:[+\\-*<>]|<=|>=|=\\s*\\d)`).test(rawSnippets)) strEnums.delete(k)
        }
      }
    }
    const baseOf = (name: string) => (name.endsWith("'") ? name.slice(0, -1) : name)
    const forbidVarsIn = (t: E | C) => {
      for (const v of collectVarReads(t)) strEnums.delete(baseOf(v))
    }
    const enumExprLabels = (e: E): readonly string[] | undefined => {
      if (e.op === 'var') return strEnums.get(baseOf(e.name))
      if (e.op === 'if') return enumExprLabels(e.then) ?? enumExprLabels(e.else)
      return undefined
    }
    const checkEnumVal = (e: E, target: readonly string[]): boolean => {
      if (e.op === 'const') return e.value >= 0 && e.value < target.length
      if (e.op === 'var') {
        const L = strEnums.get(baseOf(e.name))
        return !!L && labelsPrefixCompatible(L, target)
      }
      if (e.op === 'if') return checkC(e.c) && checkEnumVal(e.then, target) && checkEnumVal(e.else, target)
      forbidVarsIn(e)
      return false
    }
    const checkNonEnumE = (e: E): void => {
      switch (e.op) {
        case 'var': strEnums.delete(baseOf(e.name)); break
        case 'const': break
        case 'mul': case 'proj': checkNonEnumE(e.a); break
        case 'add': case 'sub': case 'min': case 'max': case 'prod': case 'tup': checkNonEnumE(e.a); checkNonEnumE(e.b); break
        case 'if': checkC(e.c); checkNonEnumE(e.then); checkNonEnumE(e.else); break
        case 'get': checkNonEnumE(e.key); break
      }
    }
    const checkC = (c: C): boolean => {
      switch (c.op) {
        case '=': {
          const la = enumExprLabels(c.a), lb = enumExprLabels(c.b)
          if (la && lb) {
            if (!labelsCompatible(la, lb) || !checkEnumVal(c.a, la.length >= lb.length ? la : lb) || !checkEnumVal(c.b, la.length >= lb.length ? la : lb)) {
              forbidVarsIn(c.a); forbidVarsIn(c.b)
            }
            return true
          }
          if (la) {
            if (!checkEnumVal(c.b, la) || !checkEnumVal(c.a, la)) { forbidVarsIn(c.a); forbidVarsIn(c.b) }
            return true
          }
          if (lb) {
            if (!checkEnumVal(c.a, lb) || !checkEnumVal(c.b, lb)) { forbidVarsIn(c.a); forbidVarsIn(c.b) }
            return true
          }
          checkNonEnumE(c.a); checkNonEnumE(c.b)
          return true
        }
        case '<': case '<=': {
          if (c.a.op === 'var' && strEnums.has(baseOf(c.a.name)) && c.b.op === 'const') return true
          if (c.b.op === 'var' && strEnums.has(baseOf(c.b.name)) && c.a.op === 'const') return true
          checkNonEnumE(c.a); checkNonEnumE(c.b)
          return true
        }
        case 'and': case 'or': for (const y of c.xs) checkC(y); return true
        case 'not': checkC(c.x); return true
        case 'flag': return true
        case 'all': checkC(c.c); return true
      }
    }
    // Check explicit input domains and param values fit inside the enum labels.
    for (const p of m.params) {
      const L = strEnums.get(p)
      if (L && (params[p]! < 0 || params[p]! >= L.length)) strEnums.delete(p)
    }
    for (const i of m.inputs) {
      const L = strEnums.get(i)
      if (!L) continue
      const vals = domainValues(inputBoundOf(i), `inputs.${i}`)
      if (vals.some(v => v < 0 || v >= L.length)) strEnums.delete(i)
    }
    // Fixed-point check across all machine expressions and laws.
    for (let prev = -1; prev !== strEnums.size;) {
      prev = strEnums.size
      if (m.pre) checkC(m.pre)
      if (m.assume) checkC(m.assume)
      for (const [, fc] of Object.entries(m.step.flags ?? {})) checkC(fc)
      for (const [s, initE] of Object.entries(m.state)) {
        const L = strEnums.get(s)
        if (L) { if (!checkEnumVal(initE, L)) strEnums.delete(s) }
        else checkNonEnumE(initE)
      }
      for (const [s, stepE] of Object.entries(m.step.state ?? {})) {
        const L = strEnums.get(s)
        if (L) { if (!checkEnumVal(stepE, L)) strEnums.delete(s) }
        else checkNonEnumE(stepE)
      }
      for (const w of Object.values(m.step.maps ?? {})) {
        if ('each' in w) checkNonEnumE(w.value)
        else { checkNonEnumE(w.key); checkNonEnumE(w.value) }
      }
      for (const def of Object.values(m.counts ?? {})) { checkNonEnumE(def.below); checkNonEnumE(def.body) }
      for (const law of laws) checkC(law.holds)
      for (const sl of stepLaws) {
        const ws = sl.when === undefined ? [] : Array.isArray(sl.when) ? sl.when : [sl.when]
        for (const w of ws) checkC(w)
        checkC(sl.then)
      }
      for (const lv of liveness) {
        checkC(lv.from); checkC(lv.to)
        for (const h of livenessHelpful(lv)) {
          if (h.when) checkC(h.when)
          for (const [inp, ex] of Object.entries(h.request ?? {})) {
            const L = strEnums.get(inp)
            if (L) { if (!checkEnumVal(ex, L)) strEnums.delete(inp) }
            else checkNonEnumE(ex)
          }
        }
      }
    }
  }

  // Named integer constants for enum variables kept as integers (`enumStyle === 'constants'` or arithmetic fallback).
  const constEnums = new Map<string, string[]>()
  const enumConstDefs: string[] = []
  if (enumStyle !== 'integers') {
    for (const [varName, labels] of candEnums) {
      if (strEnums.has(varName)) continue
      if (split && varName === split.input && !recordInputs) continue
      const prefix = `${varName[0]!.toUpperCase()}${varName.slice(1)}_`
      const names = labels.map((lbl, idx) => {
        const id = namer.fresh(lbl, `${prefix}${idx}`, prefix)
        enumConstDefs.push(`${id} == ${idx}`)
        return id
      })
      constEnums.set(varName, names)
    }
  }

  const enumLitOf = (varName: string, idx: number): string | undefined => {
    const sL = strEnums.get(varName)
    if (sL && idx >= 0 && idx < sL.length) return tlaString(sL[idx]!)
    const cL = constEnums.get(varName)
    if (cL && idx >= 0 && idx < cL.length) return cL[idx]!
    return undefined
  }

  const varIdent = (name: string, bound: Record<string, string>, primed = false): string => {
    if (Object.hasOwn(bound, name)) return bound[name]!
    if (Object.hasOwn(paramNames, name)) return paramNames[name]!
    if (Object.hasOwn(scalarNames, name)) return primed ? `${scalarNames[name]!}'` : scalarNames[name]!
    if (Object.hasOwn(inputNames, name)) return inputNames[name]!
    if (name.endsWith("'") && Object.hasOwn(scalarNames, name.slice(0, -1))) return `${scalarNames[name.slice(0, -1)]!}'`
    throw new Error(`toTla(${m.name}): unknown variable ${name}`)
  }

  const mapIdent = (name: string, primed = false, mapRemap?: Record<string, string>): string => {
    if (mapRemap && Object.hasOwn(mapRemap, name)) return mapRemap[name]!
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
      const xArg = namer.fresh('x', 'x')
      const extraArgs = d.args.map((_, i) => namer.fresh(`a${i}`, 'a'))
      const args = [xArg, ...extraArgs]
      const envZero: Record<string, string> = Object.fromEntries(d.args.map((a, i) => [a, extraArgs[i]!]))
      const envNext: Record<string, string> = {...envZero, x: `(${xArg} - 1)`, prev: `${fnNames[name]!}(${xArg} - 1${extraArgs.length ? `, ${extraArgs.join(', ')}` : ''})`}
      const uses = Object.fromEntries(Object.entries(d.uses).map(([u, uf]) => {
        const full = Object.hasOwn(fnNames, `${name}.${u}`) ? `${name}.${u}` : u
        return [u, {...uf, _full: full} as Fn]
      }))
      const emitUses: Record<string, Fn> = Object.fromEntries(Object.entries(uses).map(([u, uf]) => [u, uf]))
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
        `${fnNames[name]!}(${args.join(', ')}) == IF ${xArg} = 0 THEN ${zeroTla} ELSE ${nextTla}`,
      )
      continue
    }
    if (opts.fnBounds && Object.hasOwn(opts.fnBounds, name)) {
      const maxK = naturalNumber(opts.fnBounds[name], `fnBounds.${name}`)
      tabulatedFns.add(name)
      const kArg = namer.fresh('k', 'k')
      const entries = Array.from({length: maxK + 1}, (_, k) => `IF ${kArg} = ${k} THEN ${fnValue(fn, k)}`).join(' ELSE ')
      fnDefs.push(`${fnNames[name]!} == [${kArg} \\in 0..${maxK} |-> ${entries} ELSE 0]`)
    } else {
      throw new Error(`toTla(${m.name}): opaque JS function ${name} cannot be emitted to TLA+; pass fnBounds: {${name}: <maxKey>} to tabulate it`)
    }
  }

  const baseVarName = (name: string) => (name.endsWith("'") ? name.slice(0, -1) : name)
  const enumOwnerOf = (e: E): string | undefined => {
    if (e.op === 'var') {
      const base = baseVarName(e.name)
      return strEnums.has(base) || constEnums.has(base) ? base : undefined
    }
    if (e.op === 'if') return enumOwnerOf(e.then) ?? enumOwnerOf(e.else)
    return undefined
  }

  const emitE = (e: E, bound: Record<string, string>, primed = false, enumFor?: string, mapRemap?: Record<string, string>): string => {
    switch (e.op) {
      case 'var': return varIdent(e.name, bound, primed)
      case 'const': {
        if (enumFor) {
          const lit = enumLitOf(enumFor, e.value)
          if (lit !== undefined) return lit
        }
        return String(e.value)
      }
      case 'add': return `(${emitE(e.a, bound, primed, undefined, mapRemap)} + ${emitE(e.b, bound, primed, undefined, mapRemap)})`
      case 'sub': used.sub = true; return `GdpSub(${emitE(e.a, bound, primed, undefined, mapRemap)}, ${emitE(e.b, bound, primed, undefined, mapRemap)})`
      case 'mul': return `(${e.k} * ${emitE(e.a, bound, primed, undefined, mapRemap)})`
      case 'prod': return `(${emitE(e.a, bound, primed, undefined, mapRemap)} * ${emitE(e.b, bound, primed, undefined, mapRemap)})`
      case 'min': used.min = true; return `GdpMin(${emitE(e.a, bound, primed, undefined, mapRemap)}, ${emitE(e.b, bound, primed, undefined, mapRemap)})`
      case 'max': used.max = true; return `GdpMax(${emitE(e.a, bound, primed, undefined, mapRemap)}, ${emitE(e.b, bound, primed, undefined, mapRemap)})`
      case 'if': return `(IF ${stripOuterParens(emitC(e.c, bound, primed, mapRemap))} THEN ${emitE(e.then, bound, primed, enumFor, mapRemap)} ELSE ${emitE(e.else, bound, primed, enumFor, mapRemap)})`
      case 'tup': used.pair = true; return `GdpPair(${emitE(e.a, bound, primed, undefined, mapRemap)}, ${emitE(e.b, bound, primed, undefined, mapRemap)})`
      case 'proj': used.unpair = true; return `GdpUnpair${e.k}(${emitE(e.a, bound, primed, undefined, mapRemap)})`
      case 'get': {
        if (m.fns && Object.hasOwn(m.fns, e.map)) return emitFnCall(e.map, m.fns[e.map]!, e.key, x => emitE(x, bound, primed, undefined, mapRemap))
        if (m.counts && Object.hasOwn(m.counts, e.map)) return `${countNames[e.map]!}(${emitE(e.key, bound, primed, undefined, mapRemap)})`
        const rawMap = e.map.endsWith("'") ? e.map.slice(0, -1) : e.map
        const dflt = m.maps && Object.hasOwn(m.maps, rawMap) ? m.maps[rawMap]! : 0
        used.get = true
        return `GdpGet(${mapIdent(e.map, primed, mapRemap)}, ${emitE(e.key, bound, primed, undefined, mapRemap)}, ${dflt})`
      }
    }
  }

  const emitStringEnumRange = (vTla: string, labels: readonly string[], pred: (idx: number) => boolean): string => {
    const matching = labels.map((lbl, idx) => [idx, lbl] as const).filter(([idx]) => pred(idx))
    if (matching.length === 0) return 'FALSE'
    if (matching.length === labels.length) return 'TRUE'
    if (matching.length === 1) return `(${vTla} = ${tlaString(matching[0]![1])})`
    return `(${vTla} \\in {${matching.map(([, lbl]) => tlaString(lbl)).join(', ')}})`
  }

  const emitC = (c: C, bound: Record<string, string>, primed = false, mapRemap?: Record<string, string>): string => {
    switch (c.op) {
      case '<':
      case '<=': {
        if (c.a.op === 'var' && c.b.op === 'const') {
          const base = baseVarName(c.a.name)
          const sL = strEnums.get(base)
          if (sL) {
            const k = c.b.value
            return emitStringEnumRange(varIdent(c.a.name, bound, primed), sL, idx => (c.op === '<' ? idx < k : idx <= k))
          }
          const cL = constEnums.get(base)
          if (cL && c.b.value < cL.length) return `(${varIdent(c.a.name, bound, primed)} ${c.op} ${cL[c.b.value]!})`
        }
        if (c.b.op === 'var' && c.a.op === 'const') {
          const base = baseVarName(c.b.name)
          const sL = strEnums.get(base)
          if (sL) {
            const k = c.a.value
            return emitStringEnumRange(varIdent(c.b.name, bound, primed), sL, idx => (c.op === '<' ? k < idx : k <= idx))
          }
          const cL = constEnums.get(base)
          if (cL && c.a.value < cL.length) return `(${cL[c.a.value]!} ${c.op} ${varIdent(c.b.name, bound, primed)})`
        }
        return `(${emitE(c.a, bound, primed, undefined, mapRemap)} ${c.op} ${emitE(c.b, bound, primed, undefined, mapRemap)})`
      }
      case '=': {
        const owner = enumOwnerOf(c.a) ?? enumOwnerOf(c.b)
        return `(${emitE(c.a, bound, primed, owner, mapRemap)} = ${emitE(c.b, bound, primed, owner, mapRemap)})`
      }
      case 'and': return c.xs.length ? `(${c.xs.map(x => emitC(x, bound, primed, mapRemap)).join(' /\\ ')})` : 'TRUE'
      case 'or': return c.xs.length ? `(${c.xs.map(x => emitC(x, bound, primed, mapRemap)).join(' \\/ ')})` : 'FALSE'
      case 'not': return `(~${emitC(c.x, bound, primed, mapRemap)})`
      case 'flag': return flagNames[c.name]!
      case 'all': {
        const ks = boundOf(c)
        const nextBound = {...bound}
        const binders = ks.map(k => { const id = namer.fresh(k, 'k'); nextBound[k] = id; return id })
        return `(\\A ${binders.join(', ')} \\in 0..${quantKeys - 1} : ${stripOuterParens(emitC(c.c, nextBound, primed, mapRemap))})`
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

  // Emit state-level counts at module scope, and prepare step-level counts on demand per action.
  const stateCountDefs: string[] = []
  const stepCountDefByName = new Map<string, string>()
  for (const [cn, def] of Object.entries(m.counts ?? {})) {
    const line = emitCountDef(cn, def)
    if (stepCounts.has(cn)) stepCountDefByName.set(cn, line)
    else stateCountDefs.push(line)
  }

  // State variables & auxiliary variables.
  const scalarKeys = Object.keys(m.state), mapKeys = Object.keys(m.maps ?? {})
  const stateVars = [...scalarKeys.map(s => scalarNames[s]!), ...mapKeys.map(mp => mapNames[mp]!)]
  if (!stateVars.length) throw new Error(`toTla(${m.name}): machine has no state variables or maps`)

  // Monitor boolean variables for input/flag-reading (or monitor-mode) 1-step laws.
  const monitorVars: string[] = []
  const monitorInfo: {sl: StepLaw, okVar: string, invId: string}[] = []
  const monitoredStepLawNames: Record<string, string> = {}
  for (const sl of monitoredStepLaws) {
    const okVar = namer.fresh(sl.name, 'gdp_sl', 'gdp_sl_')
    const invId = namer.fresh(sl.name, 'Step', 'Step_')
    monitorVars.push(okVar)
    monitorInfo.push({sl, okVar, invId})
    monitoredStepLawNames[sl.name] = invId
  }

  const recordedInputs: Record<string, string> | undefined = recordInputs ? {} : undefined
  const recordedInputMaps: Record<string, string> | undefined = recordInputs ? {} : undefined
  const recVars: string[] = []
  if (recordInputs) {
    for (const i of m.inputs) { const v = namer.fresh(i, 'in', 'gdp_in_'); recordedInputs![i] = v; recVars.push(v) }
    for (const im of m.inputMaps ?? []) { const v = namer.fresh(im, 'im', 'gdp_im_'); recordedInputMaps![im] = v; recVars.push(v) }
  }
  const tickVar = stepToggle ? namer.fresh('gdp_tick', 'tick') : undefined
  if (tickVar) recVars.push(tickVar)
  const vars = [...stateVars, ...monitorVars, ...recVars]

  const initParts: string[] = [
    ...scalarKeys.map(s => `${scalarNames[s]!} = ${stripOuterParens(emitE(peE(m.state[s]!, {vars: {}, flags: {}}), {}, false, s))}`),
    ...mapKeys.map(mp => {
      const arity = arities[mp] ?? 1, k = mapKeyCounts[mp]!
      if (arity > 1) used.pair = true
      return `${mapNames[mp]!} = [_k \\in ${tupleDomainTla(arity, k)} |-> ${m.maps![mp]!}]`
    }),
    ...monitorInfo.map(mi => `${mi.okVar} = TRUE`),
    ...(recordInputs ? m.inputs.map(i => {
      const dflt = enumLitOf(i, 0) ?? '0'
      return `${recordedInputs![i]!} = ${dflt}`
    }) : []),
    ...(recordInputs ? (m.inputMaps ?? []).map(im => `${recordedInputMaps![im]!} = [_k \\in 0..${mapKeyCounts[im]! - 1} |-> 0]`) : []),
    ...(tickVar ? [`${tickVar} = 0`] : []),
  ]

  const inputDomainTla = (name: string, vals: number[]): string => {
    const sL = strEnums.get(name)
    if (sL) return `{${vals.map(v => tlaString(sL[v]!)).join(', ')}}`
    const cL = constEnums.get(name)
    if (cL && vals.every(v => v >= 0 && v < cL.length)) return `{${vals.map(v => cL[v]!).join(', ')}}`
    // Compact contiguous range `a..b` when 3+ consecutive values.
    if (vals.length >= 2 && vals.every((v, idx) => idx === 0 || v === vals[idx - 1]! + 1)) {
      return `${vals[0]!}..${vals.at(-1)!}`
    }
    return `{${vals.join(', ')}}`
  }

  // Helper to simplify a step law's `when => then` condition under a PeEnv.
  const simplifyStepLawCond = (sl: StepLaw, env: PeEnv): C => {
    const whens = sl.when === undefined ? [] : Array.isArray(sl.when) ? sl.when : [sl.when]
    const keys = [...(sl.forall ? [sl.forall] : []), ...(sl.keys ?? [])]
    const innerVars = {...env.vars}
    for (const k of keys) delete innerVars[k]
    const innerEnv: PeEnv = {...env, vars: innerVars}
    const simWhens = whens.map(w => peC(w, innerEnv))
    if (simWhens.some(isFalseC)) return TRUE_C
    const simThen = peC(sl.then, innerEnv)
    if (isTrueC(simThen)) return TRUE_C
    const activeWhens = simWhens.filter(w => !isTrueC(w))
    if (!activeWhens.length) return simThen
    // Encode `when => then` as `or(not(and(whens)), then)` only for folding checks; caller emits `=>` directly.
    return {op: 'or', xs: [{op: 'not', x: activeWhens.length === 1 ? activeWhens[0]! : {op: 'and', xs: activeWhens}}, simThen]}
  }

  // Join step-law `when` clauses into a single-line `/\` conjunction, keeping parentheses around each
  // conjunct when there are multiple so disjunctions (`\/`) and quantifiers (`\A`) never misgroup or
  // trigger SANY infix precedence conflicts.
  const emitWhenConj = (conds: readonly C[], bound: Record<string, string>, mapRemap?: Record<string, string>): string => {
    const flat = conds.flatMap(flatAnd)
    return flat.length === 1
      ? stripOuterParens(emitC(flat[0]!, bound, false, mapRemap))
      : flat.map(w => emitC(w, bound, false, mapRemap)).join(' /\\ ')
  }

  const emitStepLawMonitorExpr = (sl: StepLaw, env: PeEnv, bound: Record<string, string>): string | undefined => {
    const whens = sl.when === undefined ? [] : Array.isArray(sl.when) ? sl.when : [sl.when]
    const keys = [...(sl.forall ? [sl.forall] : []), ...(sl.keys ?? [])]
    const innerVars = {...env.vars}
    for (const k of keys) delete innerVars[k]
    const innerEnv: PeEnv = {...env, vars: innerVars}
    const simWhens = whens.map(w => peC(w, innerEnv))
    if (simWhens.some(isFalseC)) return undefined
    const simThen = peC(sl.then, innerEnv)
    if (isTrueC(simThen)) return undefined
    const activeWhens = simWhens.filter(w => !isTrueC(w))
    const slBound = {...bound}
    const qAll = keys.map(k => { const kid = namer.fresh(k, 'k'); slBound[k] = kid; return kid })
    const thenTla = emitC(simThen, slBound)
    let body = activeWhens.length ? `((${emitWhenConj(activeWhens, slBound)}) => ${thenTla})` : thenTla
    if (qAll.length) body = `(\\A ${qAll.join(', ')} \\in 0..${quantKeys - 1} : ${stripOuterParens(body)})`
    return body
  }

  // Step body (partially evaluated per action: constant folding, dead-flag & dead-input pruning, UNCHANGED, guard separation).
  const buildActionBody = (fixed?: {input: string, value: number}, pin?: {when?: C, request?: Record<string, E>, extraBound?: Record<string, string>}): string => {
    const pinnedReq = pin?.request ?? {}
    const peVars: Record<string, E> = {}
    if (fixed) peVars[fixed.input] = {op: 'const', value: fixed.value}
    for (const [inp, expr] of Object.entries(pinnedReq)) {
      if (m.inputs.includes(inp)) peVars[inp] = expr
    }
    const freeInputs = m.inputs.filter(i => (!fixed || i !== fixed.input) && !Object.hasOwn(pinnedReq, i))
    const freeInputMaps = m.inputMaps ?? []
    const freeInputSet = new Set<string>(freeInputs)

    // 1. Partially evaluate flags in order, propagating constants and inlining trivial / constant flags.
    const peFlags: Record<string, C> = {}
    const liveFlags = new Map<string, C>()
    for (const [f, fc] of Object.entries(m.step.flags ?? {})) {
      const sim = peC(fc, {vars: peVars, flags: peFlags})
      if (isTrueC(sim) || isFalseC(sim)) {
        peFlags[f] = sim
      } else {
        liveFlags.set(f, sim)
      }
    }
    const baseEnv: PeEnv = {vars: peVars, flags: peFlags}

    // 2. Simplify pin.when, m.assume, scalar updates, map updates, and step-law monitors.
    const rawConjuncts: C[] = []
    if (pin?.when) rawConjuncts.push(...flatAnd(peC(pin.when, {vars: {}, flags: peFlags})))
    if (m.assume) rawConjuncts.push(...flatAnd(peC(m.assume, baseEnv)))
    if (rawConjuncts.some(isFalseC)) return '  FALSE'

    // Simplify scalar & map updates.
    const scalarNext = new Map<string, E>()
    for (const s of scalarKeys) {
      const u = m.step.state?.[s]
      scalarNext.set(s, u ? peE(u, baseEnv) : {op: 'var', name: s})
    }
    const mapNext = new Map<string, MapUpdate | undefined>()
    for (const mp of mapKeys) {
      const w = m.step.maps?.[mp]
      if (!w) { mapNext.set(mp, undefined); continue }
      const simW = mapWritePe(w, baseEnv, arities[mp] ?? 1)
      mapNext.set(mp, isMapUnchanged(mp, simW, arities[mp] ?? 1) ? undefined : simW)
    }

    // Inline small non-quantified flags that are referenced <= 1 time across the action (after folding),
    // keeping multi-use or quantified flags in LET.
    const countFlagUses = (conds: C[], exprs: E[], updates: (MapUpdate | undefined)[]): Map<string, number> => {
      const counts = new Map<string, number>()
      const addFrom = (t: E | C) => {
        const fs = collectFlagReads(t)
        for (const f of fs) counts.set(f, (counts.get(f) ?? 0) + 1)
      }
      for (const c of conds) addFrom(c)
      for (const e of exprs) addFrom(e)
      for (const w of updates) {
        if (!w) continue
        if ('each' in w) addFrom(w.value)
        else { addFrom(w.key); addFrom(w.value) }
      }
      // Transitive flag-to-flag references.
      for (const [f, fc] of liveFlags) {
        if (counts.has(f)) addFrom(fc)
      }
      return counts
    }
    const initialMonitorConds = monitorInfo.map(mi => simplifyStepLawCond(mi.sl, baseEnv))
    const flagUses = countFlagUses([...rawConjuncts, ...initialMonitorConds], [...scalarNext.values()], [...mapNext.values()])
    let inlinedAny = false
    for (const [f, fc] of [...liveFlags]) {
      const uses = flagUses.get(f) ?? 0
      if (uses === 0) { liveFlags.delete(f); continue }
      if (uses === 1 && cNodeCount(fc) <= 12) {
        peFlags[f] = fc
        liveFlags.delete(f)
        inlinedAny = true
      }
    }
    if (inlinedAny) {
      for (const [f, fc] of [...liveFlags]) {
        const sim = peC(fc, {vars: peVars, flags: peFlags})
        if (isTrueC(sim) || isFalseC(sim)) { peFlags[f] = sim; liveFlags.delete(f) }
        else liveFlags.set(f, sim)
      }
      for (let idx = 0; idx < rawConjuncts.length; idx++) rawConjuncts[idx] = peC(rawConjuncts[idx]!, baseEnv)
      if (rawConjuncts.some(isFalseC)) return '  FALSE'
      for (const s of scalarKeys) scalarNext.set(s, peE(scalarNext.get(s)!, baseEnv))
      for (const mp of mapKeys) {
        const w = mapNext.get(mp)
        if (!w) continue
        const simW = mapWritePe(w, baseEnv, arities[mp] ?? 1)
        mapNext.set(mp, isMapUnchanged(mp, simW, arities[mp] ?? 1) ? undefined : simW)
      }
    }

    // 3. Domain-prune unary input conjuncts from `assume` and prune dead inputs / dead flags / dead step counts!
    const inputDomains = new Map<string, number[]>(freeInputs.map(i => [i, domainValues(inputBoundOf(i), `inputs.${i}`)]))
    const assumeConjuncts: C[] = []
    const paramSet = new Set<string>(m.params)
    for (const c0 of rawConjuncts) {
      if (isTrueC(c0)) continue
      const vr = collectVarReads(c0), mr = collectMapReads(c0), fr = collectFlagReads(c0)
      if (mr.size === 0 && fr.size === 0 && vr.size === 1) {
        const [only] = vr
        if (only && freeInputSet.has(only)) {
          const dom = inputDomains.get(only)!
          const filtered = dom.filter(val => evalPureUnaryC(c0, only, val) === true)
          if (filtered.length === 0) return '  FALSE'
          inputDomains.set(only, filtered)
          // Conjunct is now enforced exactly by `only \in <filtered>`.
          continue
        }
      }
      assumeConjuncts.push(c0)
    }

    // Collect reads from body (updates, monitors, non-unary assume) before checking param-bounded dead inputs.
    const collectBodyReads = (extraConds: readonly C[]): {vars: Set<string>, maps: Set<string>, flags: Set<string>} => {
      const vars = new Set<string>(), maps = new Set<string>(), flags = new Set<string>()
      const add = (t: E | C) => { collectVarReads(t, vars); collectMapReads(t, maps); collectFlagReads(t, flags) }
      for (const c of extraConds) add(c)
      for (const s of scalarKeys) {
        const u = scalarNext.get(s)!
        if (!(u.op === 'var' && u.name === s)) add(u)
      }
      for (const mp of mapKeys) {
        const w = mapNext.get(mp)
        if (!w) continue
        if ('each' in w) add(w.value)
        else { add(w.key); add(w.value) }
      }
      for (const mi of monitorInfo) {
        const mc = simplifyStepLawCond(mi.sl, baseEnv)
        if (!isTrueC(mc)) add(mc)
      }
      // Transitive closure through live flags and step counts.
      for (let grew = true; grew;) {
        grew = false
        for (const f of [...flags]) {
          const fc = liveFlags.get(f)
          if (!fc) continue
          const prevV = vars.size, prevM = maps.size, prevF = flags.size
          add(fc)
          if (vars.size > prevV || maps.size > prevM || flags.size > prevF) grew = true
        }
        for (const mp of [...maps]) {
          if (!stepCounts.has(mp)) continue
          const def = m.counts![mp]!
          const prevV = vars.size, prevM = maps.size
          add(def.below); add(def.body)
          if (vars.size > prevV || maps.size > prevM) grew = true
        }
      }
      return {vars, maps, flags}
    }

    // Eliminate dead free inputs whose ONLY appearance in `assumeConjuncts` is a monotone lower-zero bound `i < paramExpr` or `i <= paramExpr`.
    const finalAssume: C[] = []
    const nonUnaryReads = collectBodyReads([])
    const paramBoundedInput = (c: C): {inp: string, replaced: C} | undefined => {
      if (c.op !== '<' && c.op !== '<=') return undefined
      if (c.a.op !== 'var' || !freeInputSet.has(c.a.name)) return undefined
      const inp = c.a.name
      const rhsVars = collectVarReads(c.b), rhsMaps = collectMapReads(c.b), rhsFlags = collectFlagReads(c.b)
      if (rhsMaps.size > 0 || rhsFlags.size > 0) return undefined
      if (![...rhsVars].every(v => paramSet.has(v))) return undefined
      const dom = inputDomains.get(inp)!
      if (dom[0] !== 0) return undefined
      // Over `0..hi`: `(\E i \in 0..hi : i < e)` <=> `0 < e`, and `(\E i \in 0..hi : i <= e)` <=> `TRUE` (since `e >= 0`).
      return {inp, replaced: c.op === '<' ? {op: '<', a: {op: 'const', value: 0}, b: c.b} : TRUE_C}
    }
    const otherAssumeReads = (skipIdx: number): Set<string> => {
      const s = new Set<string>()
      assumeConjuncts.forEach((c, idx) => { if (idx !== skipIdx) collectVarReads(c, s) })
      return s
    }
    assumeConjuncts.forEach((c, idx) => {
      const pb = paramBoundedInput(c)
      if (pb && !nonUnaryReads.vars.has(pb.inp) && !otherAssumeReads(idx).has(pb.inp)) {
        if (!isTrueC(pb.replaced)) finalAssume.push(pb.replaced)
      } else {
        finalAssume.push(c)
      }
    })

    const bodyReads = collectBodyReads(finalAssume)
    const activeInputs = freeInputs.filter(i => bodyReads.vars.has(i))
    const activeInputMaps = freeInputMaps.filter(im => bodyReads.maps.has(im))
    const activeFlags = [...liveFlags.entries()].filter(([f]) => bodyReads.flags.has(f))
    const activeStepCounts = [...stepCountDefByName.entries()].filter(([cn]) => bodyReads.maps.has(cn))

    // 4. Separate state-only assume guards (hoisted outside \E) from input-dependent assume guards.
    const activeInputSet = new Set<string>(activeInputs)
    const activeInputMapSet = new Set<string>(activeInputMaps)
    const flagReadsInput = (f: string, seen = new Set<string>()): boolean => {
      if (seen.has(f)) return false
      seen.add(f)
      const fc = liveFlags.get(f)
      if (!fc) return false
      const vr = collectVarReads(fc), mr = collectMapReads(fc), fr = collectFlagReads(fc)
      return [...vr].some(v => activeInputSet.has(v)) || [...mr].some(mp => activeInputMapSet.has(mp) || stepCounts.has(mp)) || [...fr].some(ff => flagReadsInput(ff, seen))
    }
    const condReadsInput = (c: C): boolean => {
      const vr = collectVarReads(c), mr = collectMapReads(c), fr = collectFlagReads(c)
      return [...vr].some(v => activeInputSet.has(v)) || [...mr].some(mp => activeInputMapSet.has(mp) || stepCounts.has(mp)) || [...fr].some(ff => flagReadsInput(ff))
    }

    const stateAssume: C[] = [], inputAssume: C[] = []
    for (const c of finalAssume) {
      if (condReadsInput(c)) inputAssume.push(c)
      else stateAssume.push(c)
    }

    // 5. Try to extract a common action guard `G` where every changed scalar & map becomes UNCHANGED when `G` is FALSE.
    const changedScalars = scalarKeys.filter(s => {
      const u = scalarNext.get(s)!
      return !(u.op === 'var' && u.name === s)
    })
    const changedMaps = mapKeys.filter(mp => mapNext.get(mp) !== undefined)

    const extractCommonGuard = (): C | undefined => {
      if (changedScalars.length + changedMaps.length === 0) return undefined
      const cands: C[] = []
      const pushCand = (c: C) => {
        if (isTrueC(c) || isFalseC(c)) return
        if (!cands.some(x => sameC(x, c))) cands.push(c)
      }
      for (const s of changedScalars) {
        const u = scalarNext.get(s)!
        if (u.op === 'if') { pushCand(u.c); for (const p of flatAnd(u.c)) pushCand(p) }
      }
      for (const mp of changedMaps) {
        const w = mapNext.get(mp)!
        const boundKeys = new Set<string>()
        if ('each' in w) {
          boundKeys.add(w.each)
          const arity = arities[mp] ?? 1
          if (arity > 1) for (const n of eachParts(w, arity).names) boundKeys.add(n)
        }
        const safeCand = (c: C) => boundKeys.size === 0 || ![...collectVarReads(c)].some(v => boundKeys.has(v))
        if (w.value.op === 'if') {
          if (safeCand(w.value.c)) pushCand(w.value.c)
          for (const p of flatAnd(w.value.c)) if (safeCand(p)) pushCand(p)
        }
      }
      const makesAllUnchanged = (g: C): boolean => {
        const falseEnv: PeEnv = {vars: peVars, flags: peFlags, assumeFalse: [g]}
        for (const s of changedScalars) {
          const u = peE(scalarNext.get(s)!, falseEnv)
          if (!(u.op === 'var' && u.name === s)) return false
        }
        for (const mp of changedMaps) {
          const w = mapWritePe(mapNext.get(mp)!, falseEnv, arities[mp] ?? 1)
          if (!isMapUnchanged(mp, w, arities[mp] ?? 1)) return false
        }
        return true
      }
      // Prefer the tightest candidate guard (longest conjunction first so `IF G` fully peels).
      const valid = cands.filter(makesAllUnchanged)
      if (!valid.length) return undefined
      valid.sort((a, b) => cNodeCount(b) - cNodeCount(a))
      return valid[0]
    }

    const commonGuard = extractCommonGuard()
    const bound: Record<string, string> = {...(pin?.extraBound ?? {})}
    const collapseIdentityEnumMatch = (targetScalar: string, e: E): E => {
      if (e.op !== 'if') return e
      let cur: E = e, varName: string | undefined
      const seen = new Set<number>()
      while (cur.op === 'if') {
        if (cur.c.op !== '=') return e
        const [vNode, kNode] = cur.c.a.op === 'var' && cur.c.b.op === 'const' ? [cur.c.a, cur.c.b]
          : cur.c.b.op === 'var' && cur.c.a.op === 'const' ? [cur.c.b, cur.c.a] : [undefined, undefined]
        if (!vNode || !kNode || cur.then.op !== 'const' || cur.then.value !== kNode.value) return e
        if (varName === undefined) varName = vNode.name
        else if (varName !== vNode.name) return e
        seen.add(kNode.value)
        cur = cur.else
      }
      if (!varName || cur.op !== 'const') return e
      const srcBase = baseVarName(varName)
      const labels = candEnums.get(srcBase)
      if (!labels || seen.size !== labels.length - 1) return e
      seen.add(cur.value)
      if (seen.size !== labels.length) return e
      for (let i = 0; i < labels.length; i++) if (!seen.has(i)) return e
      // Ensure value representation matches between source var and target scalar (both ints or prefix-compatible string enums).
      const srcStr = strEnums.get(srcBase), dstStr = strEnums.get(targetScalar)
      if (!!srcStr !== !!dstStr) return e
      if (srcStr && dstStr && !labelsPrefixCompatible(srcStr, dstStr)) return e
      return {op: 'var', name: varName}
    }
    const formatScalarUpdate = (s: string, u: E, b: Record<string, string>): string =>
      `${scalarNames[s]!}' = ${stripOuterParens(emitE(collapseIdentityEnumMatch(s, u), b, false, s))}`
    const formatMapUpdate = (mp: string, w: MapUpdate, b: Record<string, string>): string[] => {
      const M = mapNames[mp]!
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
          const eb = {...b, ...Object.fromEntries(t.names.map((n, i) => [n, partIds[i]!]))}
          return [`${M}' = [${kId} \\in DOMAIN ${M} |-> LET ${partBinds.join(' ')} IN ${stripOuterParens(emitE(t.value, eb))}]`]
        }
        const kId = namer.fresh(w.each, 'k')
        return [`${M}' = [${kId} \\in DOMAIN ${M} |-> ${stripOuterParens(emitE(w.value, {...b, [w.each]: kId}))}]`]
      }
      const kExpr = emitE(w.key, b), vExpr = emitE(w.value, b), dflt = m.maps![mp]!
      used.get = true
      return [
        `(${kExpr} \\in DOMAIN ${M}) \\/ (${vExpr} = GdpGet(${M}, ${kExpr}, ${dflt}))`,
        `${M}' = IF ${kExpr} \\in DOMAIN ${M} THEN [${M} EXCEPT ![${kExpr}] = ${vExpr}] ELSE ${M}`,
      ]
    }
    const formatAuxConjuncts = (): string[] => {
      const lines: string[] = []
      if (recordInputs) {
        for (const i of m.inputs) {
          let rhs: string
          if (fixed && i === fixed.input) rhs = enumLitOf(i, fixed.value) ?? String(fixed.value)
          else if (Object.hasOwn(pinnedReq, i)) rhs = stripOuterParens(emitE(pinnedReq[i]!, pin?.extraBound ?? {}, false, i))
          else if (activeInputSet.has(i)) rhs = inputNames[i]!
          else {
            const firstVal = inputDomains.get(i)?.[0] ?? 0
            rhs = enumLitOf(i, firstVal) ?? String(firstVal)
          }
          lines.push(`${recordedInputs![i]!}' = ${rhs}`)
        }
        for (const im of m.inputMaps ?? []) {
          const rhs = activeInputMapSet.has(im) ? inputMapNames[im]! : `[_k \\in 0..${mapKeyCounts[im]! - 1} |-> 0]`
          lines.push(`${recordedInputMaps![im]!}' = ${rhs}`)
        }
      }
      if (tickVar) lines.push(`${tickVar}' = 1 - ${tickVar}`)
      return lines
    }

    const quantifiers: string[] = [
      ...activeInputs.map(i => `${inputNames[i]!} \\in ${inputDomainTla(i, inputDomains.get(i)!)}`),
      ...activeInputMaps.map(im => `${inputMapNames[im]!} \\in [0..${mapKeyCounts[im]! - 1} -> 0..${inputMapMaxOf(im)}]`),
    ]

    const emitUpdatesAndMonitors = (env: PeEnv, b: Record<string, string>, forceUnchangedState: boolean): {lines: string[], usedFlags: Set<string>} => {
      const lines: string[] = []
      const untouched: string[] = []
      const usedF = new Set<string>()
      const noteF = (t: E | C) => { for (const f of collectFlagReads(t)) usedF.add(f) }
      if (forceUnchangedState) {
        untouched.push(...stateVars)
      } else {
        for (const s of scalarKeys) {
          const u = peE(scalarNext.get(s)!, env)
          if (u.op === 'var' && u.name === s) untouched.push(scalarNames[s]!)
          else { noteF(u); lines.push(formatScalarUpdate(s, u, b)) }
        }
        for (const mp of mapKeys) {
          const w0 = mapNext.get(mp)
          const w = w0 ? mapWritePe(w0, env, arities[mp] ?? 1) : undefined
          if (!w || isMapUnchanged(mp, w, arities[mp] ?? 1)) untouched.push(mapNames[mp]!)
          else {
            if ('each' in w) noteF(w.value)
            else { noteF(w.key); noteF(w.value) }
            lines.push(...formatMapUpdate(mp, w, b))
          }
        }
      }
      const unchangedMonitors: string[] = []
      const monitorUpdates: string[] = []
      for (const mi of monitorInfo) {
        const monEnv: PeEnv = forceUnchangedState ? {...env, unprime: true} : env
        const expr = emitStepLawMonitorExpr(mi.sl, monEnv, b)
        if (!expr) {
          unchangedMonitors.push(mi.okVar)
        } else {
          const mc = simplifyStepLawCond(mi.sl, monEnv)
          noteF(mc)
          monitorUpdates.push(`${mi.okVar}' = (${mi.okVar} /\\ ${expr})`)
        }
      }
      const allUntouched = [...untouched, ...unchangedMonitors]
      if (allUntouched.length) lines.push(unchangedExpr(allUntouched))
      lines.push(...monitorUpdates)
      lines.push(...formatAuxConjuncts())
      return {lines, usedFlags: usedF}
    }

    const indent = (s: string, spaces: number) => s.split('\n').map(l => `${' '.repeat(spaces)}${l}`).join('\n')
    // Format a vertical TLA+ bullet list aligned at `col` spaces: each item's continuation lines indent to `col + 3`.
    const bulletList = (op: '/\\' | '\\/', items: string[], col: number): string =>
      items.map(item => {
        const parts = item.split('\n')
        return [`${' '.repeat(col)}${op} ${parts[0]!}`, ...parts.slice(1).map(l => `${' '.repeat(col + 3)}${l}`)].join('\n')
      }).join('\n')

    // Build the action body cleanly, separating guard from update when a common guard was found.
    if (commonGuard) {
      // Inline single-flag commonGuard into its expanded condition if it won't be needed elsewhere, for readability.
      let guardC = commonGuard
      const guardIsFlag = commonGuard.op === 'flag' ? commonGuard.name : undefined
      const trueEnv: PeEnv = {vars: peVars, flags: peFlags, assumeTrue: [commonGuard, ...flatAnd(commonGuard)]}
      const falseEnv: PeEnv = {vars: peVars, flags: peFlags, assumeFalse: [commonGuard]}
      const taken = emitUpdatesAndMonitors(trueEnv, bound, false)
      const guardNeededElsewhere = guardIsFlag !== undefined && (
        taken.usedFlags.has(guardIsFlag) ||
        inputAssume.some(c => collectFlagReads(c).has(guardIsFlag)) ||
        stateAssume.some(c => collectFlagReads(c).has(guardIsFlag))
      )
      if (guardIsFlag && !guardNeededElsewhere && liveFlags.has(guardIsFlag)) {
        const expanded = liveFlags.get(guardIsFlag)!
        if (cNodeCount(expanded) <= 24) guardC = expanded
      }

      const guardLines = flatAnd(guardC).map(c => stripOuterParens(emitC(c, bound)))
      const guardReadsIn = condReadsInput(guardC)
      const guardFlags = collectFlagReads(guardC)

      // Determine surviving LET definitions actually referenced.
      const noop = opts.guardActions ? undefined : emitUpdatesAndMonitors(falseEnv, bound, true)
      const neededFlags = new Set<string>([...guardFlags, ...taken.usedFlags, ...(noop?.usedFlags ?? [])])
      for (const c of [...stateAssume, ...inputAssume]) for (const f of collectFlagReads(c)) neededFlags.add(f)
      for (let grew = true; grew;) {
        grew = false
        for (const f of [...neededFlags]) {
          const fc = liveFlags.get(f)
          if (!fc) continue
          const before = neededFlags.size
          for (const ff of collectFlagReads(fc)) neededFlags.add(ff)
          if (neededFlags.size > before) grew = true
        }
      }
      const outerLetDefs: string[] = []
      const innerLetDefs: string[] = []
      for (const [, def] of activeStepCounts) innerLetDefs.push(def)
      for (const [f, fc] of activeFlags) {
        if (!neededFlags.has(f)) continue
        const def = `${flagNames[f]!} == ${stripOuterParens(emitC(fc, bound))}`
        if (flagReadsInput(f)) innerLetDefs.push(def)
        else outerLetDefs.push(def)
      }
      const wrapLet = (defs: string[], body: string) =>
        defs.length ? `LET\n${defs.map(d => `  ${d}`).join('\n')}\nIN\n${indent(body, 2)}` : body

      // Case A: `guardActions: true` — idiomatic guarded TLA+ action (no disabled no-op disjunct).
      if (opts.guardActions) {
        if (!guardReadsIn && innerLetDefs.length === 0 && quantifiers.length > 0) {
          const outer = [...stateAssume.map(c => stripOuterParens(emitC(c, bound))), ...guardLines]
          const inner = [...inputAssume.map(c => stripOuterParens(emitC(c, bound))), ...taken.lines]
          const quantBlock = `\\E ${quantifiers.join(', ')} :\n${bulletList('/\\', inner, 2)}`
          return indent(wrapLet(outerLetDefs, bulletList('/\\', [...outer, quantBlock], 0)), 2)
        }
        const outer = stateAssume.map(c => stripOuterParens(emitC(c, bound)))
        const inner = [...inputAssume.map(c => stripOuterParens(emitC(c, bound))), ...guardLines, ...taken.lines]
        let core = wrapLet(innerLetDefs, bulletList('/\\', inner, 0))
        if (quantifiers.length) core = `\\E ${quantifiers.join(', ')} :\n${indent(core, 2)}`
        const full = outer.length ? bulletList('/\\', [...outer, core], 0) : core
        return indent(wrapLet(outerLetDefs, full), 2)
      }

      // Case B: default total-step semantics — separated guard/update disjuncts.
      // When the guard is state-only, no inputs need to be enumerated on the disabled `~G` branch unless recording inputs or input-dependent assume!
      const canLiftQuantIntoTaken = !guardReadsIn && innerLetDefs.length === 0 && !recordInputs && inputAssume.length === 0 && quantifiers.length > 0 && monitorInfo.length === 0
      const negGuard = `~(${stripOuterParens(emitC(guardC, bound))})`
      if (canLiftQuantIntoTaken) {
        const outer = stateAssume.map(c => stripOuterParens(emitC(c, bound)))
        const quantTaken = `\\E ${quantifiers.join(', ')} :\n${bulletList('/\\', taken.lines, 2)}`
        const takenBranch = bulletList('/\\', [...guardLines, quantTaken], 0)
        const noopBranch = bulletList('/\\', [negGuard, ...noop!.lines], 0)
        const disj = bulletList('\\/', [takenBranch, noopBranch], 0)
        const full = outer.length ? bulletList('/\\', [...outer, disj], 0) : disj
        return indent(wrapLet(outerLetDefs, full), 2)
      }
      const takenBranch = bulletList('/\\', [...guardLines, ...taken.lines], 0)
      const noopBranch = bulletList('/\\', [negGuard, ...noop!.lines], 0)
      const disj = bulletList('\\/', [takenBranch, noopBranch], 0)
      let core = inputAssume.length ? bulletList('/\\', [...inputAssume.map(c => stripOuterParens(emitC(c, bound))), disj], 0) : disj
      core = wrapLet(innerLetDefs, core)
      if (quantifiers.length) core = `\\E ${quantifiers.join(', ')} :\n${indent(core, 2)}`
      const outer = stateAssume.map(c => stripOuterParens(emitC(c, bound)))
      const full = outer.length ? bulletList('/\\', [...outer, core], 0) : core
      return indent(wrapLet(outerLetDefs, full), 2)
    }

    // No single common guard: emit simplified updates + UNCHANGED + hoisted stateAssume + pruned LET & \E.
    const emitted = emitUpdatesAndMonitors(baseEnv, bound, false)
    const outerLetDefs: string[] = []
    const innerLetDefs: string[] = []
    for (const [, def] of activeStepCounts) innerLetDefs.push(def)
    for (const [f, fc] of activeFlags) {
      const def = `${flagNames[f]!} == ${stripOuterParens(emitC(fc, bound))}`
      if (flagReadsInput(f)) innerLetDefs.push(def)
      else outerLetDefs.push(def)
    }
    const wrapLet = (defs: string[], body: string) =>
      defs.length ? `LET\n${defs.map(d => `  ${d}`).join('\n')}\nIN\n${indent(body, 2)}` : body
    const outer = stateAssume.map(c => stripOuterParens(emitC(c, bound)))
    const inner = [...inputAssume.map(c => stripOuterParens(emitC(c, bound))), ...emitted.lines]
    let block = wrapLet(innerLetDefs, bulletList('/\\', inner, 0))
    if (quantifiers.length) block = `\\E ${quantifiers.join(', ')} :\n${indent(block, 2)}`
    const full = outer.length ? bulletList('/\\', [...outer, block], 0) : block
    return indent(wrapLet(outerLetDefs, full), 2)
  }

  // Action emission.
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

  // Laws (invariants) + monitor invariants for input/flag-reading step laws.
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
    const simHolds = peC(law.holds, {vars: {}, flags: {}})
    let body = stripOuterParens(emitC(simHolds, bound))
    if (qEx.length) body = `\\E ${qEx.join(', ')} \\in 0..${existsBound} : ${body}`
    if (qAll.length) body = `\\A ${qAll.join(', ')} \\in 0..${quantKeys - 1} : ${body}`
    invDefs.push(`\\* ${law.name}\n${id} == ${body}`)
  }
  for (const mi of monitorInfo) {
    invNames[mi.sl.name] = mi.invId
    invDefs.push(`\\* ${mi.sl.name} (step law monitor)\n${mi.invId} == ${mi.okVar}`)
  }

  // Action properties (`[][when => then]_vars`) and Liveness (`from ~> to`).
  const propNames: Record<string, string> = {}
  const propDefs: string[] = []
  // Inline step flags into an action property when `stepLawMode === 'action-property'` and flags are read.
  const inlinedFlagsEnv: Record<string, C> = {}
  for (const [f, fc] of Object.entries(m.step.flags ?? {})) {
    inlinedFlagsEnv[f] = peC(fc, {vars: {}, flags: inlinedFlagsEnv})
  }
  for (const {sl, readsAction} of propStepLaws) {
    const id = namer.fresh(sl.name, 'Step', 'Step_')
    propNames[sl.name] = id
    const whens = sl.when === undefined ? [] : Array.isArray(sl.when) ? sl.when : [sl.when]
    const keys = [...(sl.forall ? [sl.forall] : []), ...(sl.keys ?? [])]
    const bound: Record<string, string> = {}
    const mapRemap: Record<string, string> | undefined = readsAction ? {} : undefined
    if (readsAction) {
      for (const i of m.inputs) bound[i] = `${recordedInputs![i]!}'`
      for (const im of m.inputMaps ?? []) mapRemap![im] = `${recordedInputMaps![im]!}'`
    }
    const qAll = keys.map(k => { const kid = namer.fresh(k, 'k'); bound[k] = kid; return kid })
    const peEnv: PeEnv = {vars: {}, flags: readsAction ? inlinedFlagsEnv : {}}
    const simWhens = whens.map(w => peC(w, peEnv))
    const activeWhens = simWhens.filter(w => !isTrueC(w))
    const simThen = peC(sl.then, peEnv)
    const thenTla = emitC(simThen, bound, false, mapRemap)
    let body = activeWhens.length ? `((${emitWhenConj(activeWhens, bound, mapRemap)}) => ${thenTla})` : stripOuterParens(thenTla)
    if (qAll.length) body = `\\A ${qAll.join(', ')} \\in 0..${quantKeys - 1} : ${stripOuterParens(body)}`
    propDefs.push(`\\* ${sl.name}\n${id} == [][${body}]_vars`)
  }

  for (const lv of liveness) {
    const id = namer.fresh(lv.name, 'Live', 'Live_')
    propNames[lv.name] = id
    const simFrom = peC(lv.from, {vars: {}, flags: {}})
    const simTo = peC(lv.to, {vars: {}, flags: {}})
    if (lv.forall && !Object.hasOwn(paramNames, lv.forall)) {
      const kid = namer.fresh(lv.forall, 'k')
      const b = {[lv.forall]: kid}
      propDefs.push(`\\* ${lv.name}\n${id} == \\A ${kid} \\in 0..${quantKeys - 1} : ((${stripOuterParens(emitC(simFrom, b))}) ~> (${stripOuterParens(emitC(simTo, b))}))`)
    } else {
      propDefs.push(`\\* ${lv.name}\n${id} == (${stripOuterParens(emitC(simFrom, {}))}) ~> (${stripOuterParens(emitC(simTo, {}))})`)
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
    const parts: string[] = [...scalarKeys.map(s => scalarNames[s]!), ...monitorVars]
    for (const [k, mps] of byK) {
      const profName = namer.fresh(`GdpProf_${k}`, 'GdpProf')
      const bagName = namer.fresh(`GdpBag_${k}`, 'GdpBag')
      const pk = namer.fresh('k', 'k')
      const bk1 = namer.fresh('k', 'k')
      const bk2 = namer.fresh('k', 'k')
      const bp = namer.fresh('p', 'p')
      const profExpr = mps.length === 1 ? `${mps[0]!}[${pk}]` : `<<${mps.map(mp => `${mp}[${pk}]`).join(', ')}>>`
      symViewDefs.push(
        `${profName}(${pk}) == ${profExpr}`,
        `${bagName} == [${bp} \\in {${profName}(${bk1}) : ${bk1} \\in 0..${k - 1}} |-> Cardinality({${bk2} \\in 0..${k - 1} : ${profName}(${bk2}) = ${bp}})]`,
      )
      parts.push(bagName)
    }
    symViewDefs.push(`GdpSymView == <<${parts.join(', ')}>>`)
  }
  const useView = !canSymView && recordInputs && recVars.length > 0 && !hasTemporal && !hasCustomView

  // Assemble helper definitions (only the ones actually used). Allocate fresh
  // binder names up front because TLA+ forbids shadowing module constants/vars.
  const helperDefs: string[] = []
  if (used.sub) {
    const a = namer.fresh('a'), b = namer.fresh('b')
    helperDefs.push(`GdpSub(${a}, ${b}) == IF ${a} >= ${b} THEN ${a} - ${b} ELSE 0`)
  }
  if (used.min) {
    const a = namer.fresh('a'), b = namer.fresh('b')
    helperDefs.push(`GdpMin(${a}, ${b}) == IF ${a} <= ${b} THEN ${a} ELSE ${b}`)
  }
  if (used.max) {
    const a = namer.fresh('a'), b = namer.fresh('b')
    helperDefs.push(`GdpMax(${a}, ${b}) == IF ${a} >= ${b} THEN ${a} ELSE ${b}`)
  }
  if (used.get) {
    const f = namer.fresh('f'), k = namer.fresh('k'), d = namer.fresh('d')
    helperDefs.push(`GdpGet(${f}, ${k}, ${d}) == IF ${k} \\in DOMAIN ${f} THEN ${f}[${k}] ELSE ${d}`)
  }
  if (used.pair) {
    const a = namer.fresh('a'), b = namer.fresh('b')
    helperDefs.push(`GdpPair(${a}, ${b}) == (((${a} + ${b}) * (${a} + ${b} + 1)) \\div 2) + ${b}`)
  }
  if (used.unpair) {
    const z0 = namer.fresh('z'), s0 = namer.fresh('s'), t0 = namer.fresh('t')
    const z1 = namer.fresh('z'), s1 = namer.fresh('s'), t1 = namer.fresh('t')
    helperDefs.push(
      `GdpUnpair0(${z0}) == LET ${s0} == CHOOSE ${t0} \\in 0..${z0} : (((${t0} * (${t0} + 1)) \\div 2) <= ${z0}) /\\ (${z0} < (((${t0} + 1) * (${t0} + 2)) \\div 2)) IN ${s0} - (${z0} - ((${s0} * (${s0} + 1)) \\div 2))`,
      `GdpUnpair1(${z1}) == LET ${s1} == CHOOSE ${t1} \\in 0..${z1} : (((${t1} * (${t1} + 1)) \\div 2) <= ${z1}) /\\ (${z1} < (((${t1} + 1) * (${t1} + 2)) \\div 2)) IN ${z1} - ((${s1} * (${s1} + 1)) \\div 2)`,
    )
  }
  if (used.sum) {
    const f = namer.fresh('f'), S = namer.fresh('S'), k = namer.fresh('k'), x = namer.fresh('x')
    helperDefs.push(
      'RECURSIVE GdpSum(_, _)',
      `GdpSum(${f}, ${S}) == IF ${S} = {} THEN 0 ELSE LET ${k} == CHOOSE ${x} \\in ${S} : TRUE IN ${f}[${k}] + GdpSum(${f}, ${S} \\ {${k}})`,
    )
  }
  const extendsMods = ['Naturals', ...(used.finiteSets ? ['FiniteSets'] : []), ...(opts.printState ? ['TLC'] : [])]
  const viewVars = [...stateVars, ...monitorVars]
  const lines: string[] = [
    `---- MODULE ${modName} ----`,
    `\\* Emitted by gdp-wired/tla from "${m.name}" (finite model bounds: keys=${defaultKeys}, bound=${defaultBound})`,
    `EXTENDS ${extendsMods.join(', ')}`,
    ...(m.params.length ? [`CONSTANTS ${m.params.map(p => paramNames[p]!).join(', ')}`] : []),
    `VARIABLES ${vars.join(', ')}`,
    '',
    `vars == <<${vars.join(', ')}>>`,
    ...(useView ? [`GdpView == <<${viewVars.join(', ')}>>`] : []),
  ]
  if (enumConstDefs.length) lines.push('', ...enumConstDefs)
  if (symViewDefs.length) lines.push('', ...symViewDefs)
  if (helperDefs.length) lines.push('', ...helperDefs)
  if (fnDefs.length) lines.push('', ...fnDefs)
  if (stateCountDefs.length) lines.push('', ...stateCountDefs)
  if (m.pre) lines.push('', `Pre == ${stripOuterParens(emitC(peC(m.pre, {vars: {}, flags: {}}), {}))}`, 'ASSUME Pre')
  lines.push('', `Init ==\n${initParts.map(p => `  /\\ ${p}`).join('\n')}`)
  lines.push('', actionDefs.join('\n\n'))
  if (helpfulActionDefs.length) lines.push('', helpfulActionDefs.join('\n\n'))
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
    for (const p of m.params) {
      const sL = strEnums.get(p)
      const val = sL ? tlaString(sL[params[p]!]!) : String(params[p]!)
      cfgLines.push(`  ${paramNames[p]!} = ${val}`)
    }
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

  const stringEnumsObj: Record<string, readonly string[]> | undefined = strEnums.size
    ? Object.fromEntries(strEnums)
    : undefined

  const project = (st: State): Record<string, unknown> => {
    const out: Record<string, unknown> = {}
    for (const s of scalarKeys) {
      const raw = st.scalars[s]!
      const sL = strEnums.get(s)
      out[scalarNames[s]!] = sL && raw >= 0 && raw < sL.length ? sL[raw]! : raw
    }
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
      ...(Object.keys(monitoredStepLawNames).length ? {monitoredStepLaws: monitoredStepLawNames} : {}),
    },
    ...(stringEnumsObj ? {stringEnums: stringEnumsObj} : {}),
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
  const strEnums = emitted.stringEnums ?? {}
  const encodeScalarVal = (part: string, num: number): unknown => {
    const labels = strEnums[part]
    return labels && num >= 0 && num < labels.length ? labels[num]! : num
  }
  const out: EverystateObservation = {...obs}
  if (obs.state !== undefined) {
    const encodedState: Record<string, unknown> = {}
    for (const [k, v] of Object.entries(obs.state)) {
      if (v === undefined) continue
      const kd = kinded.get(k)
      const labels = strEnums[k]
      if (kd) {
        if (typeof v === 'number' && kd.vars(k).length === 1 && Object.hasOwn(emitted.names.scalars, k)) {
          encodedState[emitted.names.scalars[k]!] = encodeScalarVal(k, v)
        } else {
          const enc = kd.encode(k, v as never)
          for (const [part, num] of Object.entries(enc)) {
            encodedState[emitted.names.scalars[part] ?? part] = encodeScalarVal(part, num)
          }
        }
      } else if (Object.hasOwn(emitted.names.scalars, k)) {
        if (labels && typeof v === 'number' && v >= 0 && v < labels.length) {
          encodedState[emitted.names.scalars[k]!] = labels[v]!
        } else {
          encodedState[emitted.names.scalars[k]!] = v
        }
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

function parseTlaString(text: string, what: string): string {
  const s = text.trim()
  if (!s.startsWith('"') || !s.endsWith('"')) throw new Error(`replayEverystateTrace: expected TLA+ string for ${what}, got ${JSON.stringify(text)}`)
  let out = ''
  for (let i = 1; i < s.length - 1; i++) {
    const ch = s[i]!
    if (ch === '\\' && i + 1 < s.length - 1) {
      const next = s[++i]!
      out += next === 'n' ? '\n' : next === 't' ? '\t' : next === 'r' ? '\r' : next
    } else {
      out += ch
    }
  }
  return out
}

function parseTlaValue(text: string, what: string, enumLabels?: readonly string[]): number {
  if (enumLabels) {
    const s = text.trim()
    if (s.startsWith('"') && s.endsWith('"')) {
      const label = parseTlaString(s, what)
      const idx = enumLabels.indexOf(label)
      if (idx < 0) throw new Error(`replayEverystateTrace: unknown enum value ${JSON.stringify(label)} for ${what}`)
      return idx
    }
  }
  return parseTlaNat(text, what)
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
  let depth = 0, start = 0, inStr = false
  for (let i = 0; i < inner.length; i++) {
    const ch = inner[i]!
    if (inStr) {
      if (ch === '\\') i++
      else if (ch === '"') inStr = false
      continue
    }
    if (ch === '"') { inStr = true; continue }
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

type RawTraceStep = {
  readCell: (varName: string) => unknown
}

function replayTlaTrace(
  target: TlaTarget,
  emitted: TlaEmission,
  steps: readonly RawTraceStep[],
  readScalar: (raw: unknown, what: string, enumLabels?: readonly string[]) => number,
  readMap: (raw: unknown, what: string) => Map<number, number>,
  loopTo: number | undefined,
  backend: string,
  fnName: string,
): EverystateReplayResult {
  const {machine: rawMachine} = unwrap(target)
  const m = rawMachine.sums && Object.keys(rawMachine.sums).length ? sumRuntime(rawMachine) : rawMachine
  if (!steps.length) return {verified: false, params: emitted.params, requests: [], states: [], mismatch: `${backend} returned no trace`}

  const recIn = emitted.names.recordedInputs, recIm = emitted.names.recordedInputMaps
  if ((m.inputs.length && !recIn) || ((m.inputMaps?.length ?? 0) && !recIm)) {
    throw new Error(`${fnName}(${m.name}): emission was created without recordInputs: true`)
  }

  const run = interpret(m)
  if (m.pre && !evalC(m.pre, emitted.params, {scalars: {}, maps: {}}, m)) {
    return {verified: false, params: emitted.params, requests: [], states: [], mismatch: 'params violate precondition'}
  }

  const strEnums = emitted.stringEnums ?? {}
  const checkStateMatches = (st: State, step: RawTraceStep, stepIdx: number): string | undefined => {
    for (const [s, tlaVar] of Object.entries(emitted.names.scalars)) {
      const want = readScalar(step.readCell(tlaVar), tlaVar, strEnums[s])
      const got = st.scalars[s]!
      if (got !== want) return `state ${stepIdx}: scalar ${s} is ${got} in interpret(m), ${want} in ${backend}`
    }
    for (const [mp, tlaVar] of Object.entries(emitted.names.maps)) {
      const wantMap = readMap(step.readCell(tlaVar), tlaVar)
      const dflt = (st.defaults && Object.hasOwn(st.defaults, mp) ? st.defaults[mp]! : undefined) ?? m.maps![mp]!
      for (const [k, want] of wantMap) {
        const got = st.maps[mp]?.get(k) ?? dflt
        if (got !== want) return `state ${stepIdx}: ${mp}[${k}] is ${got} in interpret(m), ${want} in ${backend}`
      }
    }
    return undefined
  }

  let st = run.init(emitted.params)
  const states: State[] = [st]
  const requests: Request[] = []
  const initDiff = checkStateMatches(st, steps[0]!, 0)
  if (initDiff) return {verified: false, params: emitted.params, requests, states, mismatch: initDiff}

  for (let i = 1; i < steps.length; i++) {
    const step = steps[i]!
    const req: Request = {}
    for (const inp of m.inputs) req[inp] = readScalar(step.readCell(recIn![inp]!), recIn![inp]!, strEnums[inp])
    for (const im of m.inputMaps ?? []) {
      const parsed = readMap(step.readCell(recIm![im]!), recIm![im]!)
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

  const lasso: EverystateLasso | undefined = loopTo === -1
    ? {loopTo: -1, stuttering: true, stem: requests, cycle: []}
    : loopTo !== undefined && loopTo >= 0 && loopTo < states.length
      ? {loopTo, stuttering: false, stem: requests.slice(0, loopTo), cycle: requests.slice(loopTo)}
      : undefined
  return {verified: true, params: emitted.params, requests, states, ...(lasso ? {lasso} : {})}
}

/**
 * Independently replays a counterexample trace returned by `everystate` (`check` with `recordInputs: true`) on
 * `gdp-wired`'s own `interpret(m)`. Never trusts `everystate`: returns `verified: true` only when every step is
 * allowed by `m` and every scalar and in-domain map cell matches `everystate`'s trace state.
 */
export function replayEverystateTrace(target: TlaTarget, emitted: TlaEmission, output: EverystateCheckOutput): EverystateReplayResult {
  const {machine: rawMachine} = unwrap(target)
  const trace = output.result.trace ?? []
  const col = new Map<string, number>()
  output.model.vars.forEach((v, idx) => col.set(v.name, idx))
  const steps: RawTraceStep[] = trace.map(step => ({
    readCell: (varName: string) => {
      const idx = col.get(varName)
      if (idx === undefined || idx >= step.state.length) throw new Error(`replayEverystateTrace(${rawMachine.name}): trace is missing variable ${varName}`)
      return step.state[idx]!
    },
  }))
  return replayTlaTrace(
    target,
    emitted,
    steps,
    (raw, what, enumLabels) => parseTlaValue(raw as string, what, enumLabels),
    (raw, what) => parseTlaIntMap(raw as string, what),
    output.result.loopTo,
    'everystate',
    'replayEverystateTrace',
  )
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

  const checkStepLawViolation = (violated: StepLaw): FalsifyWithEverystateResult => {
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

  if (result.status === 'invariant' || result.status === 'invariant-init') {
    const monitored = emitted.names.monitoredStepLaws
    if (monitored) {
      const violatedStep = (opts.stepLaws ?? []).find(sl => monitored[sl.name] === result.name)
      if (violatedStep) return checkStepLawViolation(violatedStep)
    }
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
    return checkStepLawViolation(violated)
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
    ...(hook.enums !== undefined ? {enums: hook.enums} : {}),
    ...(hook.enumStyle !== undefined ? {enumStyle: hook.enumStyle} : {}),
    ...(hook.guardActions !== undefined ? {guardActions: hook.guardActions} : {}),
    ...(hook.stepLawMode !== undefined ? {stepLawMode: hook.stepLawMode} : {}),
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

  const compatStepLaws = (opts.stepLaws ?? []).filter(sl => (sl.steps ?? 1) === 1)
  if (compatStepLaws.length) {
    for (const {params} of instances) {
      try {
        const res = falsifyWithEverystate(target, h.check, {...baseOpts, params, rawParams: true, stepLaws: compatStepLaws, stepLawMode: baseOpts.stepLawMode ?? 'monitor'})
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
      // Bound numeric scalar state variables unless the caller supplied a custom stateConstraint so diverging loops terminate BFS.
      const baseEmission = toTla(active, {...hookToTlaOpts(h), bound, params, rawParams: true, deadlock: false})
      const numScalars = Object.entries(baseEmission.names.scalars).filter(([k]) => !baseEmission.stringEnums?.[k]).map(([, sv]) => sv)
      const autoConstraint = h.stateConstraint ?? (numScalars.length ? numScalars.map(sv => `${sv} <= ${stateCap}`).join(' /\\ ') : undefined)
      const res = falsifyWithEverystate(active, h.check, {
        ...hookToTlaOpts(h),
        bound,
        params,
        rawParams: true,
        liveness: [lv],
        fairness: 'weak',
        stepToggle: true,
        deadlock: false,
        ...(autoConstraint ? {stateConstraint: autoConstraint} : {}),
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

  const parsePrintedState = (line: string, strEnums?: Record<string, readonly string[]>): State | undefined => {
    const cells = splitTlaTuple(line)
    if (!cells || cells.length !== scalarKeys.length + mapKeys.length) return undefined
    const scalars: Record<string, number> = {}
    const maps: Record<string, Map<number, number>> = {}
    let idx = 0
    try {
      for (const s of scalarKeys) scalars[s] = parseTlaValue(cells[idx++]!, s, strEnums?.[s])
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
    let currentStrEnums: Record<string, readonly string[]> | undefined
    const collect = (line: string) => {
      if (out.length >= maxStates) return
      const st = parsePrintedState(line, currentStrEnums)
      if (!st) return
      const key = `${JSON.stringify(params)}|${stateKeyOf(st)}`
      if (seen.has(key)) return
      seen.add(key)
      out.push({params, st})
    }
    try {
      const preEmit = toTla(target, {...baseOpts, params, rawParams: true, deadlock: false})
      currentStrEnums = preEmit.stringEnums
      if (useSymBfs) {
        const cap = Math.max(h.bound ?? 3, 6)
        const numScalars = Object.entries(preEmit.names.scalars).filter(([k]) => !preEmit.stringEnums?.[k]).map(([, sv]) => sv)
        const constraint = opts.stateConstraint ?? h.stateConstraint ?? (
          numScalars.length ? numScalars.map(sv => `${sv} <= ${cap}`).join(' /\\ ') : undefined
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

export type TlaTsTraceStep = {
  action?: string
  label?: string
  state: Record<string, unknown>
}

export type TlaTsViolation = {
  name?: string
  trace?: readonly TlaTsTraceStep[]
  loopStart?: number
}

export type TlaTsCheckResultLike = {
  status: string
  violation?: TlaTsViolation
}

export type ReplayTlaTsOptions = {
  /** Optional `formatValue` from `tla` for decoding non-primitive TLA-ts `Value` objects. */
  formatValue?: (value: unknown) => string
}

function decodeTlaTsScalar(
  value: unknown,
  what: string,
  enumLabels?: readonly string[],
  formatValue?: (v: unknown) => string,
): number {
  if (typeof value === 'number') {
    if (!Number.isSafeInteger(value) || value < 0) throw new Error(`replayTlaTsTrace: non-natural number ${value} for ${what}`)
    return value
  }
  if (typeof value === 'boolean') return value ? 1 : 0
  if (typeof value === 'string') {
    if (enumLabels) {
      const idx = enumLabels.indexOf(value)
      if (idx >= 0) return idx
    }
    return parseTlaValue(value, what, enumLabels)
  }
  if (formatValue) return parseTlaValue(formatValue(value), what, enumLabels)
  throw new Error(`replayTlaTsTrace: unsupported value for ${what}; pass formatValue from 'tla' if using custom Value objects`)
}

function decodeTlaTsMap(
  value: unknown,
  what: string,
  formatValue?: (v: unknown) => string,
): Map<number, number> {
  if (typeof value === 'string') return parseTlaIntMap(value, what)
  if (value instanceof Map) {
    const out = new Map<number, number>()
    for (const [k, v] of value.entries()) {
      out.set(decodeTlaTsScalar(k, `${what} key`, undefined, formatValue), decodeTlaTsScalar(v, `${what}[${String(k)}]`, undefined, formatValue))
    }
    return out
  }
  if (value && typeof value === 'object') {
    const fn = value as {kind?: unknown, domain?: unknown, range?: unknown}
    if (fn.kind === 'Function' && Array.isArray(fn.domain) && Array.isArray(fn.range) && fn.domain.length === fn.range.length) {
      const out = new Map<number, number>()
      for (let i = 0; i < fn.domain.length; i++) {
        const k = decodeTlaTsScalar(fn.domain[i], `${what} key`, undefined, formatValue)
        const v = decodeTlaTsScalar(fn.range[i], `${what}[${k}]`, undefined, formatValue)
        out.set(k, v)
      }
      return out
    }
    if (formatValue) return parseTlaIntMap(formatValue(value), what)
    const out = new Map<number, number>()
    for (const [k, v] of Object.entries(value)) {
      const nk = parseTlaNat(k, `${what} key`)
      out.set(nk, decodeTlaTsScalar(v, `${what}[${nk}]`, undefined, formatValue))
    }
    return out
  }
  if (formatValue) return parseTlaIntMap(formatValue(value), what)
  throw new Error(`replayTlaTsTrace: unsupported function value for ${what}`)
}

/**
 * Independently replays a counterexample trace returned by `tla-ts` (`checkWithTlaTs` with
 * `recordInputs: true`) on `gdp-wired`'s own `interpret(m)`. Never trusts `tla-ts`: returns
 * `verified: true` only when every step is allowed by `m` and every scalar and in-domain map
 * cell matches the trace state.
 */
export function replayTlaTsTrace(
  target: TlaTarget,
  emitted: TlaEmission,
  result: TlaTsCheckResultLike,
  opts: ReplayTlaTsOptions = {},
): EverystateReplayResult {
  const {machine: rawMachine} = unwrap(target)
  const trace = result.violation?.trace ?? []
  const steps: RawTraceStep[] = trace.map(step => ({
    readCell: (varName: string) => {
      if (!Object.hasOwn(step.state, varName)) throw new Error(`replayTlaTsTrace(${rawMachine.name}): trace is missing variable ${varName}`)
      return step.state[varName]
    },
  }))
  return replayTlaTrace(
    target,
    emitted,
    steps,
    (raw, what, enumLabels) => decodeTlaTsScalar(raw, what, enumLabels, opts.formatValue),
    (raw, what) => decodeTlaTsMap(raw, what, opts.formatValue),
    result.violation?.loopStart,
    'tla-ts',
    'replayTlaTsTrace',
  )
}

export type TlaTsCheckOptions = {
  source: string
  config: string
  onPrint?: (line: string) => void
}

export type CheckWithTlaTsOptions<O extends TlaTsCheckOptions = TlaTsCheckOptions> = ToTlaOptions & {
  /** Optional callback for TLA-ts printed lines (defaults to silent). */
  onPrint?: (line: string) => void
  /** Additional options forwarded to `tla`'s `check(...)` (e.g. `workers`, `maxSetSize`, `livenessCheck`). */
  tlaOptions?: Partial<Omit<O, 'source' | 'config' | 'onPrint'>>
}

let tlaTsSerial: Promise<void> = Promise.resolve()

/**
 * Emit a `gdp-wired` target to TLA+ and check it with an injected `tla` (`tla-ts`)
 * `check` function. Calls are serialized per process because `tla`'s checker shares
 * module-level state. The backend result stays separate from kernel proof verdicts;
 * `exhaustive` means the bounded/constrained emitted model completed with
 * `status === 'success'` and `queuedStates === 0`.
 */
export async function checkWithTlaTs<
  R extends {status: string, queuedStates: number},
  O extends TlaTsCheckOptions = {source: string, config: string, onPrint: (line: string) => void},
>(
  target: TlaTarget,
  check: (options: O) => Promise<R>,
  opts: CheckWithTlaTsOptions<O> = {},
) {
  const {onPrint = () => {}, tlaOptions, ...tlaOpts} = opts
  const emitted = toTla(target, tlaOpts)
  const prev = tlaTsSerial
  let release!: () => void
  tlaTsSerial = new Promise<void>(resolve => { release = resolve })
  await prev
  try {
    const result = await check({
      ...(tlaOptions ?? {}),
      source: emitted.tla,
      config: emitted.cfg,
      onPrint,
    } as O)
    return {emitted, result, exhaustive: result.status === 'success' && result.queuedStates === 0}
  } finally {
    release()
  }
}
