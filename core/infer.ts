import {retainFrom} from './proof-output.ts'
import {searchNow as countedSearchNow, WallExpired, checkWorkEndpoint} from './wall.ts'
import {inWorkScope} from '../kernel/prove.ts'
import {type SearchContext, type SearchTermination, completedSearch, completedSourceRefusal, searchContext, stoppedSearch} from './search-termination.ts'
import {WatchdogExpired, checkWatchdog, withSearchWatchdog} from './search-watchdog.ts'
// Invariants nobody wrote: a law that holds but isn't inductive, proven with laws the search finds. Nothing here is
// trusted; what it finds is proven by the kernel with the rule's own laws, as laws of the same rule.
//   - runs: random runs from the start (params and requests by their kinds, the assumption met) give reachable states,
//     3,000 kept as samples
//   - candidates: linear forms Σ c·v ≤ d over the state and the params (an integer as its value, its two naturals
//     together), up to three terms with small coefficients and the rule's own constants, each d the largest value the
//     runs reached (and the rule's constants just above it); the same forms where a yes/no, a choice or a small natural
//     holds one value (locked is 0 → …), and a choice's value no run reached as unreachable; and laws about every key
//     of the maps: forms over the cells at one key (and a scalar, or a scalar and a param: until[k] + E <= now), at every
//     key or every key but a scalar's (k = owner or …), where a cell holds one value, and where it was written (off 0)
//   - Houdini on the runs' neighbors: a reached state moved a little that every candidate alive and every law allows,
//     stepped; a candidate its step breaks is in no inductive set of them, so it is dropped
//   - the join, over the rule's own vocabulary: per control state the samples' affine hull (its equalities, exact) and
//     each direction's largest value. Two spaces: the states (a row each), and for a rule with maps the cells at a key
//     (a row per key a state holds and a fresh one, its forms laws at every key). The control state: the choice (loc)
//     and a few yes/nos, then, refined on demand (as CEGAR refines its predicates), the levels the rule's comparisons
//     with a constant cut a value or a cell into (Ts[k] ≤ 1 or past it, inflight 0 or more, a yes/no param). The values:
//     the state, the params, the cells at the key, and the terms the laws read that aren't linear (max(attempts, 1)).
//     The directions: each value up and down, pairs where there are few, the rule's own comparisons (its flags', a clock
//     moved by a request read as the clock after), and the laws' preimages: a law's comparison read after the step
//     through each branch of its terms, the request's values eliminated against the step's own comparisons, and a form's
//     own when its goal has a counterexample. Houdini on the cone of the caller's laws and step laws: each goal proven
//     with as little of that set assumed as will do (none, then the forms a counterexample breaks, as IC3's relative
//     induction, then all), each asked first of the CDCL search for a model alone (a refutation's core: the forms it
//     read), a counterexample the whole set allows joined in (the hull grows to hold it, a bound rises to the next of
//     the rule's constants, then goes), one to a caller's law ruled out by a level of the control that leaves it out, a
//     candidate, or a cube blocked as IC3 blocks one (its control state, the rule's own comparisons true there and the
//     bounds that keep the samples out, the literals its refutation's core read, its predecessors blocked first), the
//     cube first where no sample is at its control state; every goal of the cone proven, the cone is the answer
//   - the kernel (where the join proves nothing, as it was): the laws with the candidates chosen so far, proven one law
//     at a time; when a goal is stuck at a step, its witness is a counterexample to induction, so the candidate that
//     rules it out (and the most of those seen) is added; a chosen candidate that nothing supports, or that makes a proof slow, is dropped; the set proven as a whole
//     is the answer, after each chosen candidate the proof doesn't need is taken out again
import {quietly} from './cyclic.ts'
import {observeCubeTest} from './meter.ts'
import {withEvaluationAdmission} from './evaluation-admission.ts'
import {bitIntersection, bitIntersects} from './bitsets.ts'
import {samplePredicates, sampleStateText} from './sample-cache.ts'
import {sampleStep} from './sample-step.ts'
import {type C, type E, type Fn, type Law, type Machine, type Rand, type Request, type State, all, any, atMost, carriedView, compileC, compileE, cpair, fastStep, divisorsIn, evalC, evalE, get, hasFinite, interpret, machineTerms, fnValue, modName, n, not, partsOf as tupleOf, plus, same, seeded, times, walk, withArithmetic, x} from './machine.ts'
import {type StepLaw, type Verdict, type proveRule, bool, refuteModelByRuns, refusedSumCover, replayVerifiedRefutation, verdictOf} from './dsl.ts'
import {allowed, keysOf, linKey, watch} from './watch.ts'
import {type WorkAmount} from './work-amount.ts'
import {BudgetExpired, checkBudget, clock, counted, fullWork, searchWork, decideLaw, decideNote, machineKey, memoHits, withBudget, withStrict, fullRate, grow, keyValue, lawInstances, proveLaw, proveLaws, proveSetFast, proveStepLaws, stepLawInstances, usedHyps, withDeadline, withModels, withTrees, withWall, withSearchWork} from '../kernel/prove.ts'
import {type Goal, type Instances, assumed, eachParts, obligations, plainOf, stepLawObligations, substC, tuple, tupleParts} from '../kernel/kernel.ts'
import {env, gcd, work} from './solver.ts'
import {bgcd} from './q.ts'
import {holdsAt as holdsAtSmall, selectorReads, showC, showE} from './exists.ts'
import {REFUTED, type Refuted, growCdcl} from '../kernel/cdcl.ts'
import {eprMeter, withEprCap} from '../kernel/epr.ts'
import {type EverystateHook, falsifyMachineWithEverystate, sampleStatesWithEverystate} from './tla.ts'
import {type CubeLiteralSpec, analyzeMachineSymmetry, canonicalStateKey, canonicalizeCube} from './symmetry-canon.ts'
import {enumerateFactoredCubes, planFactoredSubViews} from './treewidth-views.ts'
import {classifyInferCandidate, getActiveProofReflexTable, getProtocolTuning, scoreCandidateFeatures, scoreCubeCandidate} from './proof-reflex.ts'

type AnyRule = Parameters<typeof proveRule>[0]
type Env = Record<string, number>

// The search's budgets are counted in what it did, not timed, so that what it finds is the same on any machine (kernel/
// prove.ts's `counted` does the same for the datatype search): the runs by the requests they try (`runs`), the rest by
// the rows it reads, the forms it evaluates, the laws it watches and the kernel's work (the solver's rows), each at its
// rate a millisecond (`inferRates`). `ms` is that budget in counted milliseconds, and the search's wall time too, a stop:
// reached, it ends the search where it is (`stats.stopped`; what was found then depends on the machine). Precedence:
// `timed` times every budget, as before (`ms` the search's, `runsMs` the runs', 500 ms), for a benchmark under a
// wall-clock limit (compare/chc/solve.ts); else `runsMs`, given, times the runs alone; else everything is counted.
export type InferOptions = {
  watchdogMs?: number // separate opt-in real safety bound
  /** Legacy counted-millisecond compatibility budget. Mutually exclusive with work. */
  ms?: number
  /** Exact full-work units, never a millisecond conversion. */
  work?: number | WorkAmount
  runs?: number // the random runs: at least this many requests tried, and on until the samples are full (16,000; trials at most that many, or 3,000)
  runsMs?: number // the random runs by wall time instead (500 ms where `timed`)
  timed?: boolean // every budget by wall time: `ms` the search's, `runsMs` the runs'
  seen?: State[] // reachable states the caller already has (of a rule with no params), beside the runs
  constants?: number[] // more constants for the coefficients and bounds
  maxCandidates?: number // past this many, the search keeps the simplest (60,000)
  first?: Verdict // the laws' verdict alone, when the caller has it already
  progress?: (phase: string, info: Record<string, number | string>) => void // told as each phase ends
  existentials?: boolean // congruences as "there exists" (∃k. v = c·k + r), where the runs keep v's remainder (true)
  minimize?: boolean // once proven, each chosen law the proof doesn't need taken out again (true); false answers at once
  remainders?: boolean // remainders (v mod k = r, a guard where only some runs keep one) where the runs keep one (true); with false, congruences instead (`existentials`)
  join?: number // the join's share of what is left of the search after the candidates (0.6)
  cubes?: number // the engine's minimal ∀ cubes of at most this many literals alone, as found laws, nothing proven (core/counts.ts's)
  rows?: {params: Record<string, number>, st: State}[] // more reachable states the engine's cubes are read off, beside its small instance's (core/counts.ts's)
  wall?: number // the wall stop at this countedSearchNow() in place of `ms` past the start: a caller's own end, so a slow machine reads the same counted budget, later (core/counts.ts's)
  everystate?: EverystateHook // optional untrusted everystate checker for replay-verified falsification and deep/symmetry-reduced state sampling
  refuteLaws?: Law[] // caller laws checked during small-instance BFS for replay-verified early refutation
  refute?: (cand: {law: Law, params: Record<string, number>, state: State, before?: State, trace: Request[]}) => Verdict | undefined
  /** Optional untrusted observer receiving surviving helper laws vs. wasted candidate laws after a proven inference. */
  reflexObserver?: (ev: {surviving: Law[], wasted: Law[]}) => void
}
// What was found: each law as a Law (pass it with the rule's laws), how it reads, and for a rule, the builder call
// that states it (`r.law(...)`), to paste.
export type Found = {law: Law, text: string, source?: string}
export type Inferred = Verdict & {found: Found[], stats: {samples: number, candidates: number, alive: number, proofs: number, ms: number, work: number, stopped: boolean, termination?: SearchTermination}}
type InferenceObservation = {snapshot?: () => Inferred['stats'], last?: Inferred['stats'], context?: () => SearchContext, lastContext?: SearchContext, completed?: Inferred}

// An atom: a value the forms read, the naturals it is made of with their signs (an integer is pos − neg); a cell atom
// is a map's cell at the law's key (its parts are maps).
// A term atom (`term`) is a term the laws read that isn't linear, over the state and params: a value of its own.
// A view's atom (`view`, `place`) is a map's cell at one of a view's places (Known[x], Known[y], Link[N·x + y]).
type Atom = {name: string, parts: [string, 1 | -1][], param: boolean, int: boolean, cell: boolean, term?: E, place?: number, view?: number}
// (`hi`: the value up to `hi` from `value`, Infinity for no end: a level of a value the rule compares with constants)
type Guard = {atom: number, value: number, hi?: number} | {keyNot: number}
// `when`: a linear condition the form holds under (Σ c·v ≤ d over scalars), beside its guard; the search makes such forms
// from a counterexample to induction no candidate rules out.
// `mod`: the form is a remainder, (Σ c·v) mod k = r (d unused). `cong`: a congruence, ∃k. Σ c·v = mod·k + rest
// (core/exists.ts: proven through a witness, a ghost the kernel's counterexamples choose), k a natural or, over an
// integer, an integer; the same claim, made only where remainders are off (InferOptions.remainders).
// `also`: more values the form holds under, beside its guard (a control state: loc and the yes/nos at once); `never`:
// values never all held at once (a control state no run reaches). The join makes both.
// `nevers`: control states none of which is ever held (the join's control states no run reached, one law for all).
// `cube`: literals never all true at once (a value at one value, or Σ c·v ≤ d): a cube the join blocked.
type At = {atom: number, value: number, hi?: number}
// a value outside a guard's (or a control value's) values
const off = (g: At, v: number) => v < g.value || v > (g.hi ?? g.value)
// A shape's value at each of the first N rows, Σ c·v summed in the shape's order from 0, into `col`; the largest of them
// (-Infinity of none). A function of its own: inferLawsSearchIn's body is too long for the optimizing compilers, and
// this loop over every shape and row is the candidates' cost.
function shapeColumn(coef: [number, number][], vals: Float64Array[], N: number, col: Float64Array): number {
  const n = coef.length, c0 = n ? coef[0]![1] : 0, v0 = n ? vals[coef[0]![0]] : undefined, c1 = n > 1 ? coef[1]![1] : 0, v1 = n > 1 ? vals[coef[1]![0]] : undefined
  let d = -Infinity
  for (let j = 0; j < N; j++) {
    observeCubeTest()
    let s = 0
    if (n) s += c0 * v0![j]!
    if (n > 1) s += c1 * v1![j]!
    for (let q = 2; q < n; q++) { const t = coef[q]!; s += t[1] * vals[t[0]]![j]! }
    col[j] = s
    d = Math.max(d, s)
  }
  return d
}
type Lit = {at: At} | {lin: {coef: [number, number][], d: number}}
type Form = {coef: [number, number][], d: number, cells: boolean, view?: number, guard?: Guard, also?: At[], when?: {coef: [number, number][], d: number}, unreachable?: At, never?: At[], nevers?: At[][], cube?: Lit[], mod?: {k: number, r: number}, cong?: {mod: number, rest: number}, size: number}

const KEY = 'key$found', KEY2 = 'key2$found', AT = '@', K = '#', SOME = 'k$found'
// The counted clock's rates, units a millisecond: about the slowest tenth of what Modal's 1-vCPU containers do in each
// phase (`runs/modal/infer/after2`, GDP_INFER_TRACE=1: requests tried 85 a ms, rows 13,093, forms evaluated 11,240, the
// kernel's work 37; laws watched 198 by a fit), so a counted budget runs out no later than a timed one would there.
// The runs' requests: 16,000, 400 trials of a rule whose every request is allowed. Every search of the suite's and the
// frontier corpus's then keeps 3,000 samples, at least as many as 500 ms of wall time gave on 2 vCPU (`runs/modal/infer/
// before`'s cal2 jobs: 29 to 11,625 trials, 745 to 3,000 samples). Of 100 to 3,000 trials (`runs/modal/infer/grid`),
// 100 lost a corpus item (metered blocks) and 200 to 3,000 none: 400 is a step above the least that lost none.
export const inferRates = {tries: 100, rows: 10_000, evals: 10_000, watched: 100, work: 40, etries: 80, epr: 500, erows: 100, efull: 220}
export const inferRuns = 16_000
// (the share of what is left of the search's budget that the engine's clock may spend: GDP_ENGINE_SHARE, 0.95: ring needs 52.2 of its 55)
const engineShare = Number(env.GDP_ENGINE_SHARE ?? 0.95)
// GDP_INFER_TRACE=1: each phase's wall time beside what it counted, to stderr (the calibration's numbers).
const inferTrace = !!env.GDP_INFER_TRACE
// The join (below, after the candidates): GDP_JOIN=0 turns it off, for comparing. Its share of what is left of the
// search's budget; each kernel search's budget (counted, or wall time where timed), a request's 150 ms; the steps a walk
// from a joined state takes; pairs of values as directions up to 10 values; a bound raised twice at most, then dropped;
// equalities of at most 4 values, coefficients up to 1,000; at most 24 candidates beside the hull, 40 tried; yes/nos in
// the control state up to 7, and 128 of its values; a goal tried with 6 parts of the set before all of it, 2 forms added
// at a time.
const joinOn = env.GDP_JOIN !== '0'
const joinShare = 0.6, joinQueryMs = 8000, joinGrowEpr = 300_000, joinGrowWork = 400_000, joinRequestMs = 150, joinWalk = 8, joinPairs = 10, joinRaises = 2, joinSparse = 4, joinCoef = 1000
const joinExtras = 24, joinTries = 40, joinBits = 7, joinKeys = 128, joinAttempts = 6, joinAdd = 2
// GDP_JOIN_CORE=0: the join's goals by the prover's trees alone, as before (else a model, or a refutation's core, of the
// CDCL search first, at a quarter of the goal's budget).
// GDP_JOIN_NEVERS=0: each control state no run reached a form of its own, as before (else one form for all of them,
// until it is first broken).
const joinNevers = env.GDP_JOIN_NEVERS !== '0'
const joinNeversBreaks = 1
const joinCore = env.GDP_JOIN_CORE !== '0'
// Cubes blocked for a counterexample to a caller's law (GDP_JOIN_CUBES=0: none), before any candidate is tried where
// no sample holds its control state, else where none rules it out: at most 48 in all, each tried 8 times, its
// predecessors blocked first 8 deep, each query's budget 2 s (counted, or wall time where timed).
const joinCubes = env.GDP_JOIN_CUBES !== '0'
const joinCubeMax = 48, joinCubeTries = 8, joinCubeDepth = 8, joinCubeMs = 2000
// GDP_JOIN_ATOMS=0: a cube's literals at a point its control values and the samples' bounds alone (else the rule's own
// comparisons true there too).
const joinAtoms = env.GDP_JOIN_ATOMS !== '0'
// GDP_JOIN_PRIME=0: each control state no state reached a form of its own, every value read.
const joinPrime = env.GDP_JOIN_PRIME !== '0'
// GDP_JOIN_DOWN=0: a blocked cube kept as its refutation's core cuts it (no literal dropped); joinDownQueries, the
// queries a cube's generalization may ask.
const joinDown = env.GDP_JOIN_DOWN !== '0', joinDownQueries = 24
// GDP_INFER_HALVES=0: a cell form chosen without its equality's other half (below).
// GDP_JOIN_LEVELS=0: the join's control never refined by the levels of the rule's comparisons (the join, `refine`);
// GDP_JOIN_CLOCKS=0: a request's value a step adds to a state variable kept apart from it in the rule's comparisons.
const inferHalves = env.GDP_INFER_HALVES !== '0'
const symCanonOn = env.GDP_SYM_CANON !== '0'
const treewidthViewsOn = env.GDP_TW_VIEWS !== '0'
const isRule = (t: AnyRule | Machine): t is AnyRule => typeof (t as AnyRule).kindsOfState === 'function'

// The constants a machine's expressions hold, and the factors it multiplies by.
export function constantsOf(m: Machine, laws: Law[]): number[] {
  const out = new Set<number>()
  const e = (t: E): void => {
    switch (t.op) {
      case 'const': out.add(t.value); break
      case 'var': break
      case 'mul': out.add(t.k); e(t.a); break
      case 'add': case 'sub': case 'min': case 'max': case 'prod': case 'tup': e(t.a); e(t.b); break
      case 'proj': e(t.a); break // the selector is not an arithmetic constant
      case 'if': c(t.c); e(t.then); e(t.else); break
      case 'get': e(t.key); break
    }
  }
  const c = (t: C): void => {
    switch (t.op) {
      case '<': case '<=': case '=': e(t.a); e(t.b); break
      case 'and': case 'or': t.xs.forEach(c); break
      case 'not': c(t.x); break
      case 'flag': break
      case 'all': c(t.c); break
    }
  }
  Object.values(m.state).forEach(e)
  Object.values(m.step.state ?? {}).forEach(e)
  Object.values(m.step.flags ?? {}).forEach(c)
  for (const w of Object.values(m.step.maps ?? {})) { if ('key' in w) e(w.key); e(w.value) }
  if (m.assume) c(m.assume)
  if (m.pre) c(m.pre)
  laws.forEach(l => c(l.holds))
  return [...out].filter(k => Number.isSafeInteger(k) && Math.abs(k) <= 1e6)
}

// Two keys a rule composes into one, N·a + b (+ c) of two of its inputs, a map read or written there (Casbin's link
// table, Link[a·64 + b]): the frame (what its assumption says of a and b alone, over x and y), N, c. The first.
type Pairing = {n: number, c: number, frame: C}
// A view: the cells at a few keys (`vars`, shown as `names`) at the places the rule or a caller's law reads them
// (`places`, key terms over the vars, each with the vars it `covers`), a row per assignment of keys a state holds that
// the frame allows (`rowsOf`); its forms, laws at every tuple of the keys, read places covering at least `need` of them.
// The pair space is one: two keys, and the key the rule composes of them where it composes one.
// A place may leave parts of a relation's tuple free (`proj`, its parts' view keys, -1 where free): its cell is 1 where
// some tuple of the relation agrees at the parts the keys hold (the relation projected), and its law reads the free
// parts as keys of its own (`free`, beside the view's), so only "it holds" is a literal of it (a cube's at 1: ∀ again).
type Proj = {mp: string, n: number, at: number[], free: string[], bounds?: C[]}
type View = {vars: string[], names: string[], places: E[], covers: number[][], frame: C, need: number, rowsOf: (params: Env, st: State, full?: boolean) => Env[], atoms: number[], rows: Env[], printable: boolean, proj?: (Proj | undefined)[], defs?: (E | undefined)[]}
// (a view's keys that are terms of the others (`defs`): its laws read the terms in their place, and quantify the rest)
const defsOf = (v: View) => ({vars: Object.fromEntries(v.vars.flatMap((k, i) => (v.defs?.[i] ? [[k, v.defs[i]!]] : []))), maps: {}, flags: {}})
// A key's linear form over the names `ok` admits, into `out` (`1` the constant); false where it is none.
const conj = (c: C): C[] => (c.op === 'and' ? c.xs.flatMap(conj) : [c])
// A few values: at most four, none past 8: a mode's, and a view's cell reads each of them as a literal (as it does any
// three: a program counter's four phases are a mode, and were no literal of a view)
const few = (vals: number[]) => vals.length <= 4 && vals.every(x => x <= 8)
// A step of a rule of relations for the samples (untrusted: they only suggest candidates): each write at every tuple
// of a relation evaluated, compiled, at every tuple of parts below a bound past every value the state, params and
// request hold (the interpreter's breakpoints at every part make a step of a four-place relation thousands of
// interpreted evaluations); the rest of the step the interpreter's. Its first steps are checked against the
// interpreter's, and one that differs, or a domain past `most` tuples, leaves the interpreter's.
export function domainStep(m: Machine, most = 20_000): ((params: Env, st: State, input: Request) => State | undefined) | undefined {
  if (hasFinite(m)) return undefined // use the exact interpreter, never the speculative domain bound
  // (every write at every key, a relation's at its tuples and a plain map's at its keys, n 1; a write at one key as itself)
  const tupled = (mp: string) => (m.relations?.[mp]?.length ?? 0) > 1
  if (!Object.entries(m.step.maps ?? {}).some(([mp, w]) => 'each' in w && tupled(mp)) || m.history || m.leasts || m.inputMaps?.length || m.counts || m.fns) return undefined
  // (a write at every key of a map keyed by tuples that names no relation: the interpreter's)
  if (Object.entries(m.step.maps ?? {}).some(([mp, w]) => 'each' in w && !tupled(mp) && JSON.stringify(w).includes('"op":"proj"'))) return undefined
  const rels = Object.entries(m.step.maps ?? {}).flatMap(([mp, w]) => ('each' in w ? [{mp, n: tupled(mp) ? m.relations![mp]!.length : 1, w}] : []))
  const keyed = Object.entries(m.step.maps ?? {}).flatMap(([mp, w]) => ('each' in w ? [] : [{mp, key: compileE(w.key, m), value: compileE(w.value, m)}]))
  const scalarsNext = Object.entries(m.step.state ?? {}).map(([v, e]) => [v, compileE(e, m)] as const)
  const run = interpret(m)
  const each = rels.map(r => { const t = eachParts(r.w as {each: string, value: E}, r.n); return {...r, names: t.names, value: t.value, f: compileE(t.value, m)} })
  // Where a relation's new value may be other than 0 at a tuple it doesn't hold: partial assignments of its parts (a part
  // a step's equality pins, `part = value`), an over-approximation read off the value with the step's own values in
  // place; its own cell at the tuple read as 0 there. 'no' where nowhere. Only those tuples, and those it holds, are read.
  type Pins = Map<number, number>[] | 'no'
  const mentions = (t: unknown, names: Set<string>): boolean => { let hit = false; walk(t as E, o => { if (o.op === 'var' && names.has(String(o.name))) hit = true }); return hit }
  const merge = (a: Map<number, number>, b: Map<number, number>) => { const o = new Map(a); for (const [k, v] of b) { if (o.has(k) && o.get(k) !== v) return undefined; o.set(k, v) } return o }
  const pinInfo = new Map(each.map(r => [r, {names: new Set(r.names), own: JSON.stringify(tuple(r.names.map((nm): E => ({op: 'var', name: nm})))), ground: new WeakMap<object, boolean>(), owns: new WeakMap<object, boolean>()}]))
  const pinEs = new WeakMap<E, ReturnType<typeof compileE>>(), pinCs = new WeakMap<C, ReturnType<typeof compileC>>()
  const pinsOf = (r: typeof each[number], env: Env, st: State) => {
    const info = pinInfo.get(r)!, {names, own} = info
    const ground = (t: E | C) => { let b = info.ground.get(t); if (b === undefined) { b = !mentions(t, names); info.ground.set(t, b) } return b }
    const evE = (e: E) => { let f = pinEs.get(e); if (!f) { f = compileE(e, m); pinEs.set(e, f) } return f(env, st) }
    const evC = (c: C) => { let f = pinCs.get(c); if (!f) { f = compileC(c, m); pinCs.set(c, f) } return f(env, st) }
    const any: Pins = [new Map()]
    const isOwn = (e: E) => { let b = info.owns.get(e); if (b === undefined) { b = e.op === 'get' && e.map === r.mp && JSON.stringify(e.key) === own; info.owns.set(e, b) } return b }
    const c2 = (c: C): Pins => {
      if (c.op === 'flag') return env[`?${c.name}`] === 1 ? any : 'no'
      if (c.op === 'and') { let acc: Map<number, number>[] = [new Map()]; for (const y of c.xs) { const p2 = c2(y); if (p2 === 'no') return 'no'; acc = acc.flatMap(a => p2.flatMap(b => { const o = merge(a, b); return o ? [o] : [] })); if (!acc.length) return 'no'; if (acc.length > 256) return any } return acc }
      if (c.op === 'or') { const out: Map<number, number>[] = []; for (const y of c.xs) { const p2 = c2(y); if (p2 !== 'no') out.push(...p2) } return out.length ? (out.some(q => !q.size) ? any : out) : 'no' }
      if (c.op === 'not') return ground(c.x) ? (evC(c.x) ? 'no' : any) : any
      if (c.op === 'all') return ground(c) ? (evC(c) ? any : 'no') : any
      if (c.op === '<' || c.op === '<=' || c.op === '=') {
        if (ground(c)) return evC(c) ? any : 'no'
        // (the own cell at the tuple: 0 here, so own ≥ 1 is false and own = 0, own ≤ 0 true)
        if (isOwn(c.b) && ground(c.a)) return compare(c.op, evE(c.a), 0) ? any : 'no'
        if (isOwn(c.a) && ground(c.b)) return compare(c.op, 0, evE(c.b)) ? any : 'no'
        if (c.op === '=') for (const [a, b] of [[c.a, c.b], [c.b, c.a]] as [E, E][]) if (a.op === 'var' && names.has(a.name) && ground(b)) return [new Map([[r.names.indexOf(a.name), evE(b)]])]
      }
      return any
    }
    const and2 = (a: Pins, b: Pins): Pins => { if (a === 'no' || b === 'no') return 'no'; const o = a.flatMap(x2 => b.flatMap(y => { const q = merge(x2, y); return q ? [q] : [] })); return !o.length ? 'no' : o.length > 256 ? any : o }
    const or2 = (a: Pins, b: Pins): Pins => (a === 'no' ? b : b === 'no' ? a : [...a, ...b].some(q => !q.size) ? any : [...a, ...b])
    const e2 = (e: E): Pins => {
      if (e.op === 'const') return e.value ? any : 'no'
      if (isOwn(e)) return 'no'
      if (e.op === 'if') return ground(e.c) ? e2(evC(e.c) ? e.then : e.else) : or2(and2(c2(e.c), e2(e.then)), and2(c2({op: 'not', x: e.c}), e2(e.else)))
      return ground(e) ? (evE(e) ? any : 'no') : any
    }
    return e2(r.value)
  }
  const compare = (op: string, a: number, b: number) => (op === '<' ? a < b : op === '<=' ? a <= b : a === b)
  // (a condition at every key read at the keys below the bound and one past it: past every value the state, request and
  // the rule's own constants hold, no read moves and no comparison turns; the interpreter's breakpoints otherwise)
  const constTop = Math.max(0, ...[...JSON.stringify([m.step, m.assume ?? null]).matchAll(/"value":(\d+)/g)].map(q => Number(q[1])))
  const domC = (c: C): ((env: Env, st: State, D: number) => boolean) => {
    if (c.op === 'all' && !c.keys?.length) { const body = domC(c.c), k = c.key; return (env, st, D) => { const was = env[k]; try { for (let i = 0; i <= Math.max(D, constTop + 2); i++) { env[k] = i; if (!body(env, st, D)) return false } return true } finally { if (was === undefined) delete env[k]; else env[k] = was } } }
    if (c.op === 'and') { const xs = c.xs.map(domC); return (env, st, D) => xs.every(x2 => x2(env, st, D)) }
    if (c.op === 'or') { const xs = c.xs.map(domC); return (env, st, D) => xs.some(x2 => x2(env, st, D)) }
    if (c.op === 'not') { const y = domC(c.x); return (env, st, D) => !y(env, st, D) }
    const f = JSON.stringify(c).includes('"op":"all"') ? (env: Env, st: State) => evalC(c, env, st, m) : compileC(c, m)
    return (env, st) => f(env, st)
  }
  const flags = Object.entries(m.step.flags ?? {}).map(([name, c]) => [name, domC(c)] as const), assume = m.assume ? domC(m.assume) : undefined
  let checks = 6, off = false
  const sameCells = (a: Map<number, number>, b: Map<number, number> | undefined) => b !== undefined && a.size === b.size && [...a].every(([k, v]) => b.has(k) && b.get(k) === v)
  const sameFields = (a: Env, b: Env) => Object.keys(a).length === Object.keys(b).length && Object.entries(a).every(([k, v]) => Object.hasOwn(b, k) && b[k] === v)
  const same2 = (a: State, b: State) => JSON.stringify([a.scalars, Object.entries(a.maps).map(([k, c]) => [k, [...c].sort((p, q) => p[0] - q[0])])]) === JSON.stringify([b.scalars, Object.entries(b.maps).map(([k, c]) => [k, [...c].sort((p, q) => p[0] - q[0])])])
  const slow = (params: Env, st: State, input: Request) => (allowed(m, run, params, st, input) ? run.step(params, st, input) : undefined)
  return (params, st, input) => {
    if (off) return slow(params, st, input)
    let top = 0
    for (const v of [...Object.values(params), ...Object.values(st.scalars), ...Object.values(input)]) if (typeof v === 'number' && v > top) top = v
    for (const [mp, cells] of Object.entries(st.maps)) for (const k of cells.keys()) { if (tupled(mp)) { for (const d of tupleOf(k, m.relations![mp]!.length)) if (d > top) top = d } else if (k > top) top = k }
    const D = top + 2
    if (each.some(r => D ** r.n > most)) return slow(params, st, input)
    // (as the interpreter's step: the flags in turn, the assumption, then every value read off the state before it)
    const env: Env = {...params}
    for (const i of m.inputs) if (typeof input[i] === 'number') env[i] = input[i] as number
    for (const [name, c] of flags) env[`?${name}`] = c(env, st, D) ? 1 : 0
    if (assume && !assume(env, st, D)) return undefined
    // Samples are immutable: bulk writes replace their map, and point writes
    // copy only a changed map. Never clone a map just before replacing it.
    const next: State = {scalars: {...st.scalars}, maps: {...st.maps}}
    for (const [v, f] of scalarsNext) next.scalars[v] = f(env, st)
    const sets = keyed.map(w => [w.mp, w.key(env, st), w.value(env, st)] as const)
    const defaults = {...st.defaults}
    for (const r of each) {
      const far = r.names.map(() => D + 1)
      r.names.forEach((nm, i) => (env[nm] = far[i]!))
      const fallback = r.f(env, st), cells = new Map<number, number>(), at = (xs: number[]) => { checkWorkEndpoint('inference relation tuple'); r.names.forEach((nm, i) => (env[nm] = xs[i]!)); const v = r.f(env, st); if (v !== fallback) cells.set(xs.slice(0, -1).reduceRight((b, a) => cpair(a, b), xs.at(-1)!), v) }
      // (the tuples it holds and those its pins allow, where its cells are 0 by default; else every tuple below D)
      const pins = fallback === 0 && !st.defaults?.[r.mp] && !m.maps?.[r.mp] ? pinsOf(r, env, st) : undefined
      if (r.n === 1) for (const k of st.maps[r.mp]?.keys() ?? []) if (k >= D) at([k])
      const each2 = (fixed: Map<number, number>) => { const xs = r.names.map((_, i) => fixed.get(i) ?? 0), free = r.names.map((_, i) => i).filter(i => !fixed.has(i)); for (;;) { at(xs); let j = free.length - 1; while (j >= 0 && ++xs[free[j]!]! === D) xs[free[j--]!] = 0; if (j < 0) break } }
      if (pins) { for (const k of st.maps[r.mp]?.keys() ?? []) at(tupleOf(k, r.n)); if (pins !== 'no') for (const p2 of pins) each2(p2) } else each2(new Map())
      next.maps[r.mp] = sameCells(cells, st.maps[r.mp]) ? st.maps[r.mp]! : cells; defaults[r.mp] = fallback
    }
    for (const [mp, k, v] of sets) {
      const old = st.maps[mp]!
      if (!old.has(k) || old.get(k) !== v) { const cells = new Map(old); cells.set(k, v); next.maps[mp] = cells }
    }
    const out = {...next, defaults}
    if (checks > 0) { checks--; let want: State | undefined; try { want = run.step(params, st, input) } catch { want = undefined } if (!want || !same2(want, out)) { off = true; return slow(params, st, input) } }
    // Keep the reference cross-check above even for a no-op. Reusing the state
    // also reuses its canonical key, without changing any sampled transition.
    return st.defaults !== undefined && sameFields(defaults, st.defaults) && sameFields(next.scalars, st.scalars) && Object.entries(next.maps).every(([mp, cells]) => cells === st.maps[mp]) ? st : out
  }
}
function pairingOf(m: Machine): Pairing | undefined {
  const inputs = new Set(m.inputs), input = (v: string) => inputs.has(v)
  let found: Pairing | undefined
  const each = new Set(Object.values(m.step.maps ?? {}).flatMap(w => ('each' in w ? [w.each] : [])))
  const consider = (key: E) => {
    if (found) return
    const l = new Map<string, number>()
    if (!linKey(key, input, 1, l)) return
    const vs = [...l].filter(([v, c]) => v !== '1' && c)
    if (vs.length !== 2) return
    const [[a, ca], [b, cb]] = vs[0]![1] >= vs[1]![1] ? [vs[0]!, vs[1]!] : [vs[1]!, vs[0]!]
    if (cb !== 1 || ca < 2) return
    const names = (c: C) => [...JSON.stringify(c).matchAll(/"name":"([^"]+)"/g)].map(q => q[1]!)
    const own = m.assume ? conj(m.assume).filter(c => names(c).length && names(c).every(v => v === a || v === b)) : []
    found = {n: ca, c: l.get('1') ?? 0, frame: substC({op: 'and', xs: own}, {vars: {[a]: x(KEY), [b]: x(KEY2)}, maps: {}, flags: {}})}
  }
  const visit = (t: unknown): void => {
    if (!t || typeof t !== 'object') return
    if (Array.isArray(t)) { t.forEach(visit); return }
    const o = t as {op?: string, key?: E, a?: E, b?: E}
    if (o.op === 'get' && o.key && m.maps && (o as {map?: string}).map! in m.maps) consider(o.key)
    if (o.op === '=' && o.a?.op === 'var' && each.has(o.a.name) && o.b) consider(o.b)
    for (const v of Object.values(o)) if (typeof v === 'object') visit(v)
  }
  visit([m.step, m.assume])
  return found
}

// The key's sort, read off the rule and the caller's laws: a key read at a map's plain key is of that map's key sort;
// at a key the rule composes (N·a + b + c, pairingOf's), a is of the rows' sort and b of the columns'; a write at every
// key's key is of its map's, and two keys compared (k = src) are of one sort. Union-find over those places; a law's own
// keys are named apart (`L:law:key`). What a view of a law needs of it: its keys' sorts, the composed keys its reads
// name, its guards on its keys alone, the maps read at a plain key of a sort, and the keys a state holds of a sort.
function keySorts(m: Machine, laws: Law[], pairing?: Pairing, fine = false) {
  const parent = new Map<string, string>()
  const find = (a: string): string => { const p2 = parent.get(a); if (p2 === undefined || p2 === a) return a; const r = find(p2); parent.set(a, r); return r }
  const union = (a: string, b: string) => { const ra = find(a), rb = find(b); if (ra !== rb) parent.set(ra, rb) }
  const composed = new Set<string>(), plainRead = new Set<string>(), tupled = new Set<string>()
  const split = (key: E, name: (v: string) => string | undefined): [string, string] | undefined => {
    if (!pairing?.n || fine) return undefined
    const lin = new Map<string, number>()
    if (!linKey(key, () => true, 1, lin)) return undefined
    const vs = [...lin].filter(([v, c]) => v !== '1' && c)
    if (vs.length !== 2 || (lin.get('1') ?? 0) !== pairing.c) return undefined
    const hi = vs.find(([, c]) => c === pairing.n), lo = vs.find(([, c]) => c === 1)
    const a = hi && name(hi[0]), b = lo && name(lo[0])
    return a && b ? [a, b] : undefined
  }
  // (a key of three or more parts, N²·a + N·b + c: its parts, each a place of its own, `${k}:${i}`; `fine`, the engine's:
  // of two parts too, so a map's row and column are sorts of their own unless a key read in both unites them)
  const arity = new Map<string, number>()
  const parts = (key: E, name: (v: string) => string | undefined): string[] | undefined => {
    if (!pairing?.n) return undefined
    const lin = new Map<string, number>()
    if (!linKey(key, () => true, 1, lin) || (lin.get('1') ?? 0) !== pairing.c) return undefined
    const vs = [...lin].filter(([v, c]) => v !== '1' && c).sort((a, b) => b[1] - a[1]), ns = vs.map(([v]) => name(v))
    return vs.length >= (fine ? 2 : 3) && vs.every(([, c], i) => c === pairing.n ** (vs.length - 1 - i)) && ns.every(Boolean) ? ns as string[] : undefined
  }
  const kids = (t: E | C, f: (y: E | C) => void) => { for (const v of Object.values(t)) if (v && typeof v === 'object') (Array.isArray(v) ? v : [v]).forEach(y => { if (y && typeof y === 'object' && 'op' in y) f(y as E | C) }) }
  // (a tuple key's part: a name, or the i-th part of a write at every key's own key, proj 0 ∘ proj 1ⁱ or proj 1ⁱ of it)
  const partName = (e: E, name: (v: string) => string | undefined): string | undefined => {
    if (e.op === 'var') return name(e.name)
    let j = 0, y = e.op === 'proj' && e.k === 0 ? e.a : e
    while (y.op === 'proj' && y.k === 1) { j++; y = y.a }
    const own = y !== e && y.op === 'var' ? name(y.name) : undefined
    return own?.startsWith('M:') && tupled.has(own.slice(2)) ? `${own.slice(2)}:${j}` : undefined
  }
  const walk = (t: E | C, name: (v: string) => string | undefined): void => {
    // (a map keyed by tuples: each part a place of its own, `${map}:${i}`, compared part by part, never by arithmetic)
    if (t.op === 'get' && t.key.op === 'tup' && t.map in (m.maps ?? {})) {
      const ps = tupleParts(t.key)
      arity.set(t.map, ps.length); tupled.add(t.map)
      ps.forEach((q, i) => { const nm = partName(q, name); if (nm) union(nm, `${t.map}:${i}`); else walk(q, name) })
      return
    }
    if (t.op === '=' && t.a.op !== 'tup' && t.b.op !== 'tup') { const a = partName(t.a, name), b = partName(t.b, name); if (a && b && (t.a.op !== 'var' || t.b.op !== 'var')) { union(a, b); return } }
    if (t.op === 'get') {
      // (a carried map's key has its cells' sort, as a map's: the quorum a request brings, read where the stored one is)
      const carried = (m.inputMaps ?? []).includes(t.map)
      // (a function of a key: its argument's sort, `F:f`)
      if (m.fns?.[t.map] && t.key.op === 'var' && name(t.key.name)) { union(name(t.key.name)!, `F:${t.map}`); return }
      if (!carried && !(t.map in (m.maps ?? {}))) { walk(t.key, name); return }
      if (carried) { if (t.key.op === 'var' && name(t.key.name)) union(name(t.key.name)!, `M:${t.map}`); else walk(t.key, name); return }
      const sp = split(t.key, name), ps = parts(t.key, name)
      if (sp) { composed.add(t.map); union(sp[0], 'hi'); union(sp[1], 'lo'); return }
      if (ps) { arity.set(t.map, ps.length); ps.forEach((q, i) => union(q, `${t.map}:${i}`)); return }
      if (t.key.op === 'var' && name(t.key.name)) { plainRead.add(t.map); union(name(t.key.name)!, `M:${t.map}`); return }
      walk(t.key, name); return
    }
    if (t.op === 'all') { const own = new Set([t.key, ...(t.keys ?? [])]); walk(t.c, v => (own.has(v) ? `Q:${JSON.stringify(t).length}:${v}` : name(v))); return }
    if (t.op === '=' && t.a.op === 'var' && t.b.op === 'var') { const a = name(t.a.name), b = name(t.b.name); if (a && b) union(a, b); return }
    // (`fine`: a key compared with a cell, as a value it holds (Table[a·N + k] = v + 1), is of the cells' values' sort)
    if (fine && t.op === '=') for (const [c, e] of [[t.a, t.b], [t.b, t.a]] as [E, E][]) {
      const vr = e.op === 'var' ? e : e.op === 'add' && e.a.op === 'var' && e.b.op === 'const' ? e.a : undefined
      if (c.op === 'get' && c.map in (m.maps ?? {}) && vr && name(vr.name)) union(name(vr.name)!, `V:${c.map}`)
    }
    // (a write at every key of k parts at one: z = N²·n + N·k + v)
    if (t.op === '=' && t.a.op === 'var' && name(t.a.name)?.startsWith('M:')) { const mp = name(t.a.name)!.slice(2), ps = parts(t.b, name); if (ps) { arity.set(mp, ps.length); ps.forEach((q, i) => union(q, `${mp}:${i}`)) } }
    kids(t, y => walk(y, name))
  }
  const inputs = new Set(m.inputs), rule = (v: string) => (inputs.has(v) ? v : undefined)
  // (the relations' place sorts, where the rule names them: Machine.relations, a hint read first)
  for (const [mp, srts] of Object.entries(m.relations ?? {})) {
    if (srts.length > 1) { arity.set(mp, srts.length); tupled.add(mp); srts.forEach((q, i) => union(`${mp}:${i}`, `R:${q}`)) } else if (srts.length === 1) union(`M:${mp}`, `R:${srts[0]}`)
  }
  for (const [mp, w] of Object.entries(m.step.maps ?? {})) {
    if ('each' in w) walk(w.value, v => (v === w.each ? `M:${mp}` : rule(v)))
    else { walk({op: 'get', map: mp, key: w.key}, rule); walk(w.value, rule) }
    // (`fine`: a value written to a cell, an input or one past it, of the cells' values' sort)
    if (fine) { const leaves = (e: E): E[] => (e.op === 'if' ? [...leaves(e.then), ...leaves(e.else)] : [e]); for (const l of leaves(w.value)) { const vr = l.op === 'var' ? l : l.op === 'add' && l.a.op === 'var' && l.b.op === 'const' ? l.a : undefined; if (vr && rule(vr.name)) union(vr.name, `V:${mp}`) } }
  }
  for (const e of Object.values(m.step.state ?? {})) walk(e, rule)
  for (const c of Object.values(m.step.flags ?? {})) walk(c, rule)
  if (m.assume) walk(m.assume, rule)
  const lawName = (l: Law) => { const own = new Set([l.forall, ...(l.keys ?? [])]); return (v: string) => (own.has(v) ? `L:${l.name}:${v}` : undefined) }
  for (const l of laws) walk(l.holds, lawName(l))
  // (a map read at a composed key is no plain read where a write at every key reads it at its own key)
  for (const mp of composed) plainRead.delete(mp)
  // (a map of keys of k parts read at a write at every key's own key is no plain read)
  for (const mp of arity.keys()) plainRead.delete(mp)
  const composeAll = (ts: E[]): E => { const k = ts.reduce((acc: E, t) => plus(times(pairing!.n, acc), t)); return pairing!.c ? plus(k, n(pairing!.c)) : k }
  return {
    find,
    sortOf: (l: Law, v: string) => find(`L:${l.name}:${v}`),
    shape: (l: Law, bound: string[]) => {
      const own = new Set(bound), composites: [string, string][] = [], guards: C[] = []
      const see = (t: E | C): void => {
        if (t.op === 'get') { const sp = split(t.key, v => (own.has(v) ? v : undefined)); if (sp && !composites.some(([a, b]) => a === sp[0] && b === sp[1])) composites.push(sp) }
        kids(t, see)
      }
      see(l.holds)
      // (the antecedent's conditions on the keys, with the state and params beside: k < 64, a ≠ b, k < size, j < next)
      const onKeys = (c: C) => { const s2 = JSON.stringify(c), ns = [...s2.matchAll(/"name":"([^"]+)"/g)].map(q => q[1]!); return !s2.includes('"op":"get"') && ns.some(v => own.has(v)) && ns.every(v => own.has(v) || v in m.state || m.params.includes(v)) }
      if (l.holds.op === 'or') for (const y of l.holds.xs) if (y.op === 'not') guards.push(...conj(y.x).filter(onKeys))
      return {composites, guards}
    },
    // (a guard that reads the state or params beside the keys: a domain that moves)
    moving: (g: C, bound: string[]) => [...JSON.stringify(g).matchAll(/"name":"([^"]+)"/g)].some(q => !bound.includes(q[1]!)),
    composedMaps: [...composed], plainRead: [...plainRead], arity, tupled,
    // (a map's key at these parts: a tuple where the map is keyed by tuples, else the radix's)
    keyOf: (mp: string, ts: E[]): E => (tupled.has(mp) ? tuple(ts) : composeAll(ts)),
    // (a key of k parts at these key terms)
    composeAll,
    compose: (a: E, b: E): E => { const k = plus(times(pairing!.n, a), b); return pairing!.c ? plus(k, n(pairing!.c)) : k },
    plainMaps: (sort: string) => [...plainRead].filter(mp => find(`M:${mp}`) === sort),
    valuesAt: (st: State, sort: string): number[] => {
      const ks = new Set<number>()
      for (const [mp, cells] of Object.entries(st.maps)) for (const k of cells.keys()) {
        if (plainRead.has(mp) && find(`M:${mp}`) === sort) ks.add(k)
        if (composed.has(mp) && pairing?.n && k >= pairing.c) { if (find('hi') === sort) ks.add(Math.floor((k - pairing.c) / pairing.n)); if (find('lo') === sort) ks.add((k - pairing.c) % pairing.n) }
        const ar = arity.get(mp)
        if (ar && tupled.has(mp)) { tupleOf(k, ar).forEach((d, i) => { if (find(`${mp}:${i}`) === sort) ks.add(d) }); continue }
        if (ar && pairing?.n && k >= pairing.c) for (let i = ar - 1, r = k - pairing.c; i >= 0; i--, r = Math.floor(r / pairing.n)) if (find(`${mp}:${i}`) === sort) ks.add(i ? r % pairing.n : r)
      }
      const xs = [...ks].sort((a, b) => a - b)
      return [...xs, xs.length ? xs.at(-1)! + 1 : 0]
    },
  }
}

// The products of two of `names` a machine's terms (its step, flags, assumption) and these conditions multiply, a
// product of sums read as its monomials ((top + 2)·window: top·window), each pair of factors once, in order.
function monomialsOf(m: Machine, cs: C[], names: Set<string>): [string, string][] {
  const out = new Map<string, [string, string]>()
  const vars = (e: E, acc: Set<string>): Set<string> => {
    if (e.op === 'var') acc.add(e.name)
    else if (e.op === 'add' || e.op === 'sub' || e.op === 'min' || e.op === 'max') { vars(e.a, acc); vars(e.b, acc) } else if (e.op === 'mul') vars(e.a, acc)
    return acc
  }
  const visit = (t: unknown): void => {
    if (!t || typeof t !== 'object') return
    if (Array.isArray(t)) { t.forEach(visit); return }
    const o = t as {op?: string, a?: E, b?: E}
    if (o.op === 'prod' && o.a && o.b) for (const u of vars(o.a, new Set())) for (const w of vars(o.b, new Set())) if (names.has(u) && names.has(w)) { const p = [u, w].sort() as [string, string]; out.set(p.join('*'), p) }
    for (const val of Object.values(o)) if (typeof val === 'object') visit(val)
  }
  visit([m.state, m.step, m.assume, cs])
  return [...out.values()].slice(0, 8)
}

// The directions of the states a step breaks a law from (its preimage, made linear): each comparison a law makes, read
// after the step through each branch of the step's terms (an if's two sides, max's and min's each, a ∸ b as a − b, a
// map's written value or its old one), and a step law's as it reads; the request's values in it eliminated against the
// step's own comparisons (its flags, its assumption, its terms' conditions, the step laws' `when`), Fourier–Motzkin, one
// value at a time, twice at most; what reads the state and params alone (a cell at any key as the cell) is a direction.
// So "executes at t0 + now ≥ ReadyAt[id]" with "executes needs Ts[id] ≤ t0 + now" gives ReadyAt[k] − Ts[k], and "the
// timer drops a client with Reset ≤ now" with "a tick comes at now ≥ lastTick + windowMs" gives Reset[k] − lastTick −
// windowMs: what a bound must hold of for the step to keep the law, beside the rule's own comparisons.
function preimages(m: Machine, laws: Law[], stepLaws: StepLaw[], atoms: Atom[], coords: number[]): Rel[] {
  type Lin = Map<string, number>
  const cap = 256, inputs = new Set(m.inputs), maps = new Set(Object.keys(m.maps ?? {}))
  const termOf = new Map(atoms.flatMap(a => (a.term ? [[JSON.stringify(a.term), a.parts[0]![0]] as const] : [])))
  const plus = (a: Lin, b: Lin, k = 1): Lin => { const o = new Map(a); for (const [v, c] of b) o.set(v, (o.get(v) ?? 0) + k * c); return o }
  // (branches deduplicated, at most `cap` a term)
  const uniq = (ls: Lin[]): Lin[] => [...new Map(ls.map(l => [JSON.stringify([...l].filter(([, c]) => c).sort((p, q) => (p[0] < q[0] ? -1 : 1))), l])).values()].slice(0, cap)
  const cross = (xs: Lin[], ys: Lin[], k: number): Lin[] => uniq(xs.flatMap(a => ys.map(b => plus(a, b, k))))
  // (`post`: names read after the step, through its terms; a step law's primed names are so too)
  const linE = (e: E, post: boolean): Lin[] => {
    const t = termOf.size && e.op !== 'var' && e.op !== 'const' ? termOf.get(JSON.stringify(e)) : undefined
    if (t && !post) return [new Map([[t, 1]])]
    switch (e.op) {
      case 'const': return [new Map([['1', e.value]])]
      case 'var': {
        const primed = e.name.endsWith("'") ? e.name.slice(0, -1) : undefined
        if (primed !== undefined && primed in m.state) return linE(m.step.state?.[primed] ?? x(primed), false)
        if (post && e.name in m.state) return linE(m.step.state?.[e.name] ?? e, false)
        return [new Map([[e.name, 1]])]
      }
      case 'add': return cross(linE(e.a, post), linE(e.b, post), 1)
      case 'sub': return uniq([...cross(linE(e.a, post), linE(e.b, post), -1), new Map()])
      case 'mul': return linE(e.a, post).map(l => new Map([...l].map(([v, c]) => [v, c * e.k])))
      case 'min': case 'max': return uniq([...linE(e.a, post), ...linE(e.b, post)])
      case 'if': return uniq([...linE(e.then, post), ...linE(e.else, post)])
      case 'prod': case 'tup': case 'proj': return []
      case 'get': {
        const name = e.map.endsWith("'") && maps.has(e.map.slice(0, -1)) ? e.map.slice(0, -1) : e.map
        if (!maps.has(name)) return []
        const w = (post || name !== e.map) ? m.step.maps?.[name] : undefined
        // (the cell as it was first: a step writes few)
        if (w) return uniq([new Map([[name, 1]]), ...linE(w.value, false)])
        return [new Map([[name, 1]])]
      }
    }
  }
  const flags: Record<string, C> = {}
  // (a quantified flag as the goals read it, its 0/1 variable ?f: a flag after it may read it, 2PC's go1 reads noGo)
  for (const [f, c] of Object.entries(m.step.flags ?? {})) flags[f] = c.op === 'all' ? {op: '=', a: x(`?${f}`), b: n(1)} : substC(c, {vars: {}, maps: {}, flags})
  const inline = (c: C) => substC(c, {vars: {}, maps: {}, flags})
  const atomsOfC = (c: C, post: boolean, out: Lin[]): void => {
    if (c.op === 'and' || c.op === 'or') { c.xs.forEach(y => atomsOfC(y, post, out)); return }
    if (c.op === 'not') { atomsOfC(c.x, post, out); return }
    if (c.op !== '<' && c.op !== '<=' && c.op !== '=') return
    for (const a of linE(c.a, post)) for (const b of linE(c.b, post)) if (out.length < 1000) out.push(plus(a, b, -1))
  }
  const condsOfE = (e: E, out: Lin[]): void => {
    if (e.op === 'if') { atomsOfC(inline(e.c), false, out); condsOfE(e.then, out); condsOfE(e.else, out) }
    else if (e.op === 'add' || e.op === 'sub' || e.op === 'min' || e.op === 'max' || e.op === 'prod') { condsOfE(e.a, out); condsOfE(e.b, out) }
    else if (e.op === 'mul') condsOfE(e.a, out)
  }
  // (each law its own: its comparisons, their eliminations and its share of the directions, taken in turn)
  const sources: Lin[][] = [], guards: Lin[] = []
  for (const l of laws) { const b: Lin[] = []; atomsOfC(inline(l.holds), true, b); sources.push(b) }
  for (const sl of stepLaws) {
    const b: Lin[] = []
    atomsOfC(inline(sl.then), false, b); sources.push(b)
    for (const w of sl.when === undefined ? [] : Array.isArray(sl.when) ? sl.when : [sl.when]) atomsOfC(inline(w), false, guards)
  }
  Object.values(flags).forEach(c => atomsOfC(c, false, guards))
  if (m.assume) atomsOfC(inline(m.assume), false, guards)
  Object.values(m.step.state ?? {}).forEach(e => condsOfE(e, guards))
  const reads = (l: Lin) => [...l].filter(([v, c]) => c && inputs.has(v)).map(([v]) => v)
  const dir = (l: Lin): Rel | undefined => {
    const coef: [number, number][] = []
    for (const i of coords) {
      const a = atoms[i]!, [pos, neg] = a.parts, cp = l.get(pos![0]) ?? 0
      if (neg && (l.get(neg[0]) ?? 0) !== -cp) return undefined
      if (cp) coef.push([i, cp])
    }
    const rest = [...l].filter(([v, c]) => c && v !== '1' && !coef.some(([i]) => atoms[i]!.parts.some(([q]) => q === v)))
    if (rest.length || coef.length < 2) return undefined
    const g = coef.reduce((acc, [, cc]) => gcd(acc, cc), 0), t = coef.map(([i, cc]) => [i, cc / g] as [number, number])
    return {coef: t[0]![1] > 0 ? t : t.map(([i, cc]) => [i, -cc] as [number, number]), d: 0}
  }
  const per = sources.map(bad => {
    const found = new Map<string, Rel>()
    let front = bad
    for (let round = 0; round < 3 && front.length; round++) {
      const next: Lin[] = []
      for (const f of front) {
        const vs = reads(f)
        if (!vs.length) { const r = dir(f); if (r) found.set(JSON.stringify(r.coef), r); continue }
        if (round === 2) continue
        const v = vs[0]!
        for (const g of guards) {
          const gv = g.get(v) ?? 0, fv = f.get(v)!
          if (!gv || next.length > 2000) continue
          next.push(plus(new Map([...f].map(([k2, c]) => [k2, c * gv])), g, -fv))
        }
      }
      front = next
    }
    return [...found.values()]
  })
  const out = new Map<string, Rel>()
  for (let i = 0; per.some(l => i < l.length); i++) for (const l of per) if (i < l.length) out.set(JSON.stringify(l[i]!.coef), l[i]!)
  return [...out.values()]
}

// The linear comparisons a machine's conditions make over the state alone (its assumption, its step's conditions and the
// laws), over the atoms given (an integer atom's two parts with opposite coefficients), each as Σ t·v ≤ d beside its
// negation (an equality's two sides and theirs): the directions a bound of the join may take beside the atoms' own,
// and the literals of a cube at a point.
type Rel = {coef: [number, number][], d: number}
function comparisons(m: Machine, laws: Law[], atoms: Atom[], coords: number[], more: C[] = []): Rel[] {
  const termOf = new Map(atoms.flatMap(a => (a.term ? [[JSON.stringify(a.term), a.parts[0]![0]] as const] : []))), cellParts = new Set(atoms.flatMap(a => (a.cell ? a.parts.map(([q]) => q) : [])))
  const lin = (e: E, k: number, out: Map<string, number>): boolean => {
    const t = termOf.size && e.op !== 'var' && e.op !== 'const' ? termOf.get(JSON.stringify(e)) : undefined
    if (t) { out.set(t, (out.get(t) ?? 0) + k); return true }
    // (a map's cell at any key as the cell: a comparison over cells is one at a key)
    if (e.op === 'get' && cellParts.has(e.map)) { out.set(e.map, (out.get(e.map) ?? 0) + k); return true }
    if (e.op === 'const') { out.set('1', (out.get('1') ?? 0) + k * e.value); return true }
    if (e.op === 'var') { out.set(e.name, (out.get(e.name) ?? 0) + k); return true }
    if (e.op === 'add') return lin(e.a, k, out) && lin(e.b, k, out)
    return e.op === 'mul' && lin(e.a, k * e.k, out)
  }
  // A request's value that some step puts in a state variable as it is (a clause's head argument, say) stands for that
  // variable: a comparison over the request then reads as one over the state it makes.
  const inputTo = new Map<string, string>()
  const leaves = (e: E, to: string): void => { if (e.op === 'var') { if (m.inputs.includes(e.name) && !inputTo.has(e.name)) inputTo.set(e.name, to) } else if (e.op === 'if') { leaves(e.then, to); leaves(e.else, to) } }
  for (const [v, e] of Object.entries(m.step.state ?? {})) leaves(e.op === 'sub' ? e.a : e, v)
  // A request's value a step adds to a state variable (bn + db, the clock moved): beside that variable, with its
  // coefficient, the two read as the variable after the step, a value of the state.
  const incr = new Map<string, Set<string>>()
  const adds = (e: E, v: string): void => {
    if (e.op === 'if') { adds(e.then, v); adds(e.else, v); return }
    if (e.op !== 'add') return
    for (const [p, q] of [[e.a, e.b], [e.b, e.a]] as const) if (p.op === 'var' && p.name === v && q.op === 'var' && m.inputs.includes(q.name)) { if (!incr.has(q.name)) incr.set(q.name, new Set()); incr.get(q.name)!.add(v) }
  }
  if (env.GDP_JOIN_CLOCKS !== '0') for (const [v, e] of Object.entries(m.step.state ?? {})) adds(e, v)
  const found = new Map<string, Rel>()
  const visitE = (e: E): void => {
    if (e.op === 'if') { visitC(e.c); visitE(e.then); visitE(e.else) } else if (e.op === 'add' || e.op === 'sub' || e.op === 'min' || e.op === 'max' || e.op === 'prod') { visitE(e.a); visitE(e.b) } else if (e.op === 'mul') visitE(e.a)
  }
  const visitC = (c: C): void => {
    if (c.op === 'and' || c.op === 'or') { c.xs.forEach(visitC); return }
    if (c.op === 'not') { visitC(c.x); return }
    if (c.op !== '<' && c.op !== '<=' && c.op !== '=') return
    visitE(c.a); visitE(c.b)
    const l0 = new Map<string, number>()
    if (!lin(c.a, 1, l0) || !lin(c.b, -1, l0)) return
    for (const [u, vs] of incr) { const k = l0.get(u); if (k && [...vs].some(v => l0.get(v) === k)) l0.delete(u) }
    const l = new Map<string, number>()
    for (const [v, k] of l0) { const w = inputTo.get(v) ?? v; l.set(w, (l.get(w) ?? 0) + k) }
    const coef: [number, number][] = []
    for (const i of coords) {
      const a = atoms[i]!, [pos, neg] = a.parts, cp = l.get(pos![0]) ?? 0
      if (neg && (l.get(neg[0]) ?? 0) !== -cp) return
      if (cp) coef.push([i, cp])
      l.delete(pos![0]); if (neg) l.delete(neg[0])
    }
    const k0 = l.get('1') ?? 0
    l.delete('1')
    if ([...l.values()].some(v => v !== 0) || !coef.length) return
    const g = coef.reduce((acc, [, cc]) => gcd(acc, cc), 0), t = coef.map(([i, cc]) => [i, cc / g] as [number, number])
    const d = Math.floor((c.op === '<' ? -k0 - 1 : -k0) / g), u = t.map(([i, cc]) => [i, -cc] as [number, number])
    for (const r of [{coef: t, d}, {coef: u, d: -d - 1}, ...(c.op === '=' ? [{coef: u, d: -d}, {coef: t, d: d - 1}] : [])]) if (Number.isSafeInteger(r.d)) found.set(JSON.stringify(r), r)
  }
  if (m.assume) visitC(m.assume)
  Object.values(m.step.flags ?? {}).forEach(visitC)
  Object.values(m.step.state ?? {}).forEach(visitE)
  laws.forEach(l => visitC(l.holds))
  more.forEach(visitC)
  return [...found.values()]
}

export function inferLaws(target: AnyRule | Machine, laws: Law[], stepLaws: StepLaw[] = [], opts: InferOptions = {}): Inferred {
  if (opts.work !== undefined && (opts.ms !== undefined || opts.wall !== undefined || opts.timed || opts.runsMs !== undefined)) throw new RangeError('choose an explicit work budget or a legacy ms/wall/timed budget, not both')
  if (typeof opts.work === 'number' && (!Number.isFinite(opts.work) || opts.work < 0)) throw new RangeError('work budget must be finite and nonnegative')
  // Repeated rounds and minimization can ask the same root goal again. Keep only
  // completed trees for this search, keyed by exact hypotheses and prover modes.
  const started = fullWork(), observed: InferenceObservation = {}
  let result: Inferred | undefined
  const run = () => {
    const enteredAt = countedSearchNow(), enteredWork = fullWork()
    observed.snapshot = () => ({samples: 0, candidates: 0, alive: 0, proofs: 0, ms: Math.round(countedSearchNow() - enteredAt), work: Math.max(0, fullWork() - enteredWork), stopped: true})
    try {
    const out = withTrees(() => quietly(() => withDeadline(clock() + (opts.work === undefined ? (opts.wall === undefined ? opts.ms ?? 20000 : Math.max(0, opts.wall - countedSearchNow())) : Infinity), () => inferLawsSearch(target, laws, stepLaws, opts, observed))))
    // A completed source refusal is terminal, but never proof authority or
    // metadata to clean up. Preserve its exact object and refusal fields.
    if (completedSourceRefusal(out)) return out
    if (completedSearch(out)) {
      const {termination: _statsTermination, ...stats} = out.stats
      const {stopped: _stopped, termination: _termination, context: _context, ...completed} = out
      void _statsTermination; void _stopped; void _termination; void _context
      return retainFrom({...completed, stats: {...stats, stopped: false}}, [out])
    }
    return out.stats.termination ? stoppedSearch({...out, context: observed.context?.() ?? searchContext(out)}, out.stats.termination) : out
    } catch (error) {
      observed.last ??= observed.snapshot?.(); observed.lastContext ??= observed.context?.()
      // A watchdog must not hide a rejected work admission while this work
      // owner is still active. This check does not admit or execute new work.
      if (error instanceof WatchdogExpired) checkBudget(error.termination.phase)
      throw error
    }
  }
  try { return withSearchWatchdog(opts.watchdogMs, () => result = opts.work === undefined ? run() : withBudget(opts.work, run)) }
  catch (error) {
    if (error instanceof WatchdogExpired) { checkBudget(error.termination.phase); checkWatchdog(error.termination.phase) }
    else if (error instanceof BudgetExpired) checkWorkEndpoint(error.phase)
    else throw error
    if (error instanceof WatchdogExpired) {
      if (completedSearch(result) || result?.stopped && result.termination) return result!
      // Retained before final statistics/trace polls: those observations may
      // throw before the outer result assignment ever receives the verdict.
      if (observed.completed) return observed.completed
    }
    const termination: SearchTermination = error instanceof WatchdogExpired ? error.termination : {kind: 'work-exhausted', phase: error.phase, scope: 'search'}
    return {...stoppedSearch({...result, ...opts.first, proven: false, checked: false, stuck: 'unknown', ...((observed.lastContext ?? observed.context?.()) ? {context: observed.lastContext ?? observed.context?.()} : {})}, termination), found: [], stats: {...(observed.last ?? result?.stats ?? {samples: 0, candidates: 0, alive: 0, proofs: 0, ms: 0, work: Math.max(0, fullWork() - started)}), stopped: true, termination}}
  }
}
function inferLawsSearch(target: AnyRule | Machine, laws: Law[], stepLaws: StepLaw[], opts: InferOptions, observed: InferenceObservation): Inferred {
  try { return withEvaluationAdmission(() => inferLawsSearchIn(target, laws, stepLaws, opts, observed)) }
  catch (error) { observed.last = observed.snapshot?.(); observed.lastContext = observed.context?.(); throw error }
}
function inferLawsSearchIn(target: AnyRule | Machine, laws: Law[], stepLaws: StepLaw[], opts: InferOptions, observed: InferenceObservation): Inferred {
  checkWorkEndpoint('inference entry')
  // (GDP_INFER_TRACE=2: each phase's progress too, to stderr)
  const stderrWrite = (line: string) => {
    const p = (globalThis as {process?: {stderr?: {write?: (s: string) => void}}}).process
    if (p?.stderr?.write) p.stderr.write(line)
    else console.error(line.replace(/\n$/, ''))
  }
  if (env.GDP_INFER_TRACE === '2' && !opts.progress) opts = {...opts, progress: (phase, info) => stderrWrite(`[infer ${phase}] ${JSON.stringify(info)}\n`)}
  const t0 = countedSearchNow(), work0 = fullWork(), ms = opts.work === undefined ? opts.ms ?? 20000 : Infinity, wallUntil = opts.work === undefined ? opts.wall ?? t0 + ms : Infinity
  // Divisor declarations are mutable rule metadata. Keep a private copy even
  // when withSumsOf would return the original rule: candidate search and returned
  // remainder laws must not add arithmetic facts to the caller's next proof.
  const baseRule = isRule(target) ? target.withDivisors() : undefined
  const rule = baseRule?.withSumsOf(laws, stepLaws)
  // The clock the budgets read (counted milliseconds since the start, or wall time where `timed`), and the stop.
  const timed = !!opts.timed, w0 = work.n, used = {tries: 0, rows: 0, evals: 0, watched: 0, erows: 0, etries: 0}
  const now = (): number => (timed ? countedSearchNow() - t0
    : used.tries / inferRates.tries + used.rows / inferRates.rows + used.evals / inferRates.evals + used.watched / inferRates.watched + (work.n - w0) / inferRates.work)
  // searchNow's domain is captured with this endpoint, before nested counted
  // proof calls can change it. Do not classify a stop from stats.ms or its text.
  const stopDomain = inWorkScope() ? 'counted' : 'real'
  let stopped = false, termination: SearchTermination | undefined
  const stop = () => {
    checkWorkEndpoint('inference poll')
    if (!stopped && countedSearchNow() > wallUntil) {
      stopped = true
      termination = {kind: stopDomain === 'real' ? 'wall-deadline' : 'work-exhausted', phase: 'inference poll', scope: 'stage'}
    }
    return stopped
  }
  // The engine's clock (the stage below, from the small instance on): counted as `now` is, with the EPR path's work
  // (kernel/epr.ts's eprMeter) and the views' rows beside it, so that every choice it makes by its budget (a BFS cut, the
  // filter, a goal's cap, a round's growth) is the same on any machine; the wall (`stop`, `until` past `ms`) only ends it.
  // It starts at the engine's start (`eS`), and its budget, `eUntil`, is fixed there from what the join counted: 0.9
  // of what is left of `ms` once the join's count is taken at 0.3 a millisecond (the join's rates count its work
  // 2 to 14 times faster than a Modal container does it), so the engine ends within the wall on a container somewhat
  // slower than Modal's usual; past `eUntil` it stops as it would past the wall, at the same place on any machine.
  let eS = {now: 0, epr: eprMeter.n, erows: 0, etries: 0, full: searchWork()}, eUntil = ms
  const vnow = (): number => (timed ? now() : (used.etries - eS.etries) / inferRates.etries + (eprMeter.n - eS.epr) / inferRates.epr + (used.erows - eS.erows) / inferRates.erows + (searchWork() - eS.full) / inferRates.efull)
  const meters = () => ({real: Math.round(countedSearchNow() - t0), v: Math.round(vnow()), now: Math.round(now()), full: Math.round(fullWork()), epr: eprMeter.n - eS.epr, erows: used.erows, etries: used.etries, tries: used.tries, rows: used.rows, evals: used.evals, work: work.n - w0})
  const until = ms
  let tp = countedSearchNow(), cp = 0, wp = w0
  const trace = (what: string, o: Record<string, number | string | boolean> = {}) => {
    if (!inferTrace) return
    const t = countedSearchNow(), c = now()
    stderrWrite(`[infer] ${what} ${JSON.stringify({ms: Math.round(t - tp), counted: Math.round(c - cp), work: work.n - wp, ...used, ...o})}\n`)
    tp = t; cp = c; wp = work.n
  }
  if (baseRule) { const ks = divisorsIn([...laws, ...stepLaws] as never); if (ks.size) { baseRule.dividesBy(...ks); if (rule && rule !== baseRule) rule.dividesBy(...ks) } }
  const m = rule ? rule.machine : target as Machine
  let proofs = 0
  let sampleCount = () => 0, candidateCount = () => 0, aliveCount = () => 0
  // Read actual partial counters while their owning clock scope is still live.
  // Before an array exists its observed population is genuinely zero.
  observed.snapshot = () => ({samples: sampleCount(), candidates: candidateCount(), alive: aliveCount(), proofs, ms: Math.round(countedSearchNow() - t0), work: Math.max(0, fullWork() - work0), stopped: true})
  // The rule (or machine) the kernel proves the candidates with: once a remainder is among them, one that declares
  // div$k and mod$k for its divisors (all declarations stay on the private rule copy).
  // Only the laws proven read: a search none of whose chosen candidates is a remainder proves with the rule as it is.
  const byDivisors = new Map<string, {r?: AnyRule, m: Machine}>()
  const forLaws = (ls: Law[]): {r?: AnyRule, m: Machine} => {
    const ks = [...divisorsIn(ls.map(l => l.holds))].filter(k2 => !m.fns?.[modName(k2)]).sort((a, b) => a - b), key = ks.join(',')
    let out = byDivisors.get(key)
    if (!out) { const r2 = ks.length ? rule?.withDivisors(...ks) : rule; out = {r: r2, m: r2 ? r2.machine : withArithmetic(m, [], ks)}; byDivisors.set(key, out) }
    return out
  }
  // (`fast`: the set's proof asked again after a drop, kernel/prove.ts's proveSetFast: what was settled kept where it stands)
  const prove = (ls: Law[], fast = false): Verdict => {
    proofs++
    const {r: searchRule, m: mm} = forLaws(ls)
    // Inference proves candidates about the mathematical model. Calling the public
    // source finalizer here rejects its invented (unbound) support laws before the
    // outer source proof can validate the user's laws. Keep kind/sum normalization,
    // and let the outer proveRule/proveSteps call enforce source validation once.
    const normalized = searchRule?.withSumsOf(ls, stepLaws)
    const model = normalized?.machine ?? mm
    const given = normalized ? [...normalized.kindLaws().filter(k => !ls.some(l => l.name === k.name)), ...ls] : ls
    const out = stepLaws.length ? proveStepLaws(model, given, stepLaws) : (fast ? proveSetFast : proveLaws)(model, given)
    const verdict = verdictOf(out)
    // Engine callbacks can observe a completed whole family before enumProof
    // or last receives it. Retain only a proof of EVERY caller law, with the
    // exact additional laws it used; a proved candidate alone is not success.
    if (verdict.proven && verdict.checked && laws.every(law => ls.includes(law)))
      observed.completed = retainFrom({...verdict, found: ls.filter(law => !laws.includes(law)).map(law => ({law, text: law.name})), stats: completedStats(sampleCount(), candidateCount(), aliveCount())}, [verdict], {kind: 'inference', original: m, laws})
    return verdict
  }
  const completedStats = (samples: number, candidates: number, alive: number): Inferred['stats'] =>
    ({samples, candidates, alive, proofs, ms: Math.round(countedSearchNow() - t0), work: Math.max(0, fullWork() - work0), stopped: false})
  const stats = (samples: number, candidates: number, alive: number) => {
    stop()
    // This is the actual local search-budget predicate, not reported elapsed
    // time. wall:Infinity disables only the separate scheduling stop.
    if (!termination && now() >= until) termination = {kind: timed && stopDomain === 'real' ? 'wall-deadline' : 'work-exhausted', phase: 'inference allowance', scope: 'stage'}
    return {samples, candidates, alive, proofs, ms: Math.round(countedSearchNow() - t0), work: Math.max(0, fullWork() - work0), stopped: stopped || termination !== undefined, ...(termination ? {termination} : {})}
  }
  let earlyRefutation: Verdict | undefined
  const refuteLaws = (opts.refuteLaws ?? laws).filter(l => !l.some?.length)
  const tryEarlyRefute = opts.cubes || !refuteLaws.length ? undefined : (opts.refute ?? (baseRule ? cand => replayVerifiedRefutation(baseRule, laws, stepLaws, cand) : undefined))
  // The old public prover's first pass also sampled reachable counterexamples.
  // Keep that negative model evidence without invoking a source finalizer.
  const refuted = !opts.first && !opts.cubes && rule ? refuteModelByRuns(rule, laws, stepLaws, baseRule) : undefined
  const evRefuted = !opts.first && !opts.cubes && !refuted?.run && opts.everystate
    ? falsifyMachineWithEverystate(target, laws, opts.everystate, {stepLaws}) : undefined
  const evAsRefuted = evRefuted ? {
    goal: `${evRefuted.law} @step (a run of ${evRefuted.depth} steps from the start)`,
    witness: evRefuted.witness,
    run: {
      params: evRefuted.params,
      trace: evRefuted.trace.map(inp => Object.fromEntries(Object.entries(inp).map(([k2, v2]) => [k2, typeof v2 === 'number' ? v2 : Object.fromEntries(v2)]))),
    },
  } : undefined
  const coverLaws = rule ? [...rule.kindLaws().filter(k => !laws.some(l => l.name === k.name)), ...laws] : laws
  const coverRefusal = !refuted?.run && !evAsRefuted ? refusedSumCover(m, coverLaws) : undefined
  const first = opts.first ?? (refuted?.run ? {proven: false, checked: false, stuck: 'sat', ...refuted} as Verdict
    : evAsRefuted ? {proven: false, checked: false, stuck: 'sat', ...evAsRefuted} as Verdict
    : coverRefusal ? {proven: false, checked: false, goal: coverRefusal.goal, stuck: 'unknown', why: coverRefusal.why} as Verdict
    : opts.cubes ? {proven: false, checked: false} as Verdict : prove(laws))
  observed.context = () => searchContext(first)
  if ((first.proven && first.checked) || first.run) {
    const completed = observed.completed = retainFrom({...first, found: [], stats: completedStats(0, 0, 0)}, [first])
    return retainFrom({...completed, stats: stats(0, 0, 0)}, [completed])
  }
  if (coverRefusal) return {...first, found: [], stats: stats(0, 0, 0)}

  // --- runs ------------------------------------------------------------------------------------------------------------
  const run = interpret(m), stepSample = sampleStep(m, run), rand = seeded(17), kinds = rule ? rule.kindsOfState() : []
  const given = rule ? [...rule.kindLaws().filter(k => !laws.some(l => l.name === k.name)), ...laws] : laws
  const randomParams = (bound: number, r: Rand = rand): Env => (rule ? rule.randomParams(r, bound) : Object.fromEntries(m.params.map(p => [p, r(bound + 1)])))
  const randomInput = (params: Env, bound: number, r: Rand = rand): Request => (rule ? rule.randomInput(r, bound, params)
    : {...Object.fromEntries(m.inputs.map(i => [i, r(bound + 1)])), ...Object.fromEntries((m.inputMaps ?? []).map(i => [i, new Map<number, number>()]))})
  type Sample = {params: Env, st: State}
  // (each state once: a machine with no requests walks one path, and its copies pushed out the caller's states (opts.seen))
  const samples: Sample[] = [], cap = 3000, keys: string[] = [], held = new Set<string>()
  sampleCount = () => samples.length
  const mapsText = (st: State) => JSON.stringify(Object.values(st.maps).map(c => [...c]))
  let offered = 0
  // (how many states offered held each value of each state variable: `rare`, below)
  const stateVars = Object.keys(m.state), seenAt = stateVars.map(() => new Map<number, number>()), withMaps = Object.keys(m.maps ?? {}).length > 0
  const keep = (s: Sample) => {
    offered++
    stateVars.forEach((v, i) => { const x2 = s.st.scalars[v] ?? 0; seenAt[i]!.set(x2, (seenAt[i]!.get(x2) ?? 0) + 1) })
    const k = JSON.stringify([s.params, s.st.scalars, s.st.defaults ?? 0]) + mapsText(s.st), i = held.has(k) ? -1 : samples.length < cap ? samples.length : rand(4) === 0 ? rand(cap) : -1
    if (i < 0) return
    if (i < samples.length) held.delete(keys[i]!)
    samples[i] = s; keys[i] = k; held.add(k)
  }
  for (const st of opts.seen ?? []) if (!m.params.length) keep({params: {}, st})
  const everystateRows: Sample[] = !opts.cubes && opts.everystate ? sampleStatesWithEverystate(target, opts.everystate, {maxStates: 1000}) : []
  for (const row of everystateRows) keep(row)
  // Initial scalar bounds come from exploration, not the later small-instance
  // cube filter. A supplied finite row set cannot replace that exploration for
  // counters or stored numeric inputs. Boolean control has no missing numeric
  // levels; keep the original walk for every other scalar transition.
  const boolControl = (e: E, key: string): boolean => e.op === 'const' ? e.value === 0 || e.value === 1
    : e.op === 'var' ? e.name === key : e.op === 'if' && boolControl(e.then, key) && boolControl(e.else, key)
  const finiteControl = Object.entries(m.state).every(([key, initial]) => initial.op === 'const'
    && (initial.value === 0 || initial.value === 1) && boolControl(m.step.state?.[key] ?? x(key), key))
  const supplied = !!opts.cubes && !!opts.rows?.length && finiteControl
  if (supplied) for (const row of opts.rows!) keep(row)
  trace('start')
  // Counted: `runs` requests tried at least, and on until as many states as the samples hold were offered (a trial offers
  // its start at least), the trials at most `runs` or that many. Timed: `runsMs` of wall time.
  // (a rule of relations: its steps by domainStep, its params small: a relation's tuples grow as a power of them; its
  // runs the least, the engine's small instance its samples)
  const relStep = domainStep(m)
  const runsTimed = timed || opts.runsMs !== undefined, runsUntil = Math.min(wallUntil, countedSearchNow() + (opts.runsMs ?? 500)), least = opts.runs ?? (relStep ? 2000 : Math.min(inferRuns, Math.max(2000, 4 * ms)))
  const moreRuns = (trial: number) => !supplied && (runsTimed ? countedSearchNow() < runsUntil : trial < (relStep ? 400 : Math.max(cap, least)) && (used.tries < least || offered < cap) && !stop())
  let trials = 0
  // (an assumption with "there exists", a value the request brings, may admit no request at a small bound, a multiple
  // of 5 but 0, say: a trial whose steps moved nothing doubles the bound at once)
  const skolems = m.inputs.some(i => i.startsWith('some$a'))
  for (let trial = 0, bound = 2, stuck = false; moreRuns(trial); trial++, bound = trial % 20 === 0 || stuck ? (bound >= 1024 ? 2 : bound * 2) : bound) {
    checkWorkEndpoint('inference trial')
    stuck = false; trials++
    // (a rule with maps: one trial in four goes on from a sample, of 64 drawn, holding the value of a state variable the
    // fewest states offered held, its requests at the smallest bound. The hull's bounds come from the states past the
    // usual, which runs from the start seldom reach (a ticket lock's service at 2 in 2 to 9 of 3,000 samples, the join
    // then dropping the forms they left too tight one at a time), and a key or two at a time step on from them. On rules
    // of scalars alone, CHC's and ITS's programs, measured, it cost more than it found: s_split_22 29 -> 7 of 40 seeds)
    const rare = withMaps && trial % 4 === 3 && stateVars.length > 0 && samples.length >= 64
    let params: Env, st: State
    if (rare) {
      const v = rand(stateVars.length), seen = (q: Sample) => seenAt[v]!.get(q.st.scalars[stateVars[v]!] ?? 0) ?? 0
      let q0 = samples[rand(samples.length)]!
      for (let q = 1; q < 64; q++) { const o = samples[rand(samples.length)]!; if (seen(o) < seen(q0)) q0 = o }
      ;({params, st} = q0)
    } else {
      // (params at a bound of their own every other trial, at 0 one in twenty: a small budget with large costs, all-0 params)
      params = randomParams(trial % 20 === 1 ? 0 : relStep ? Math.min(bound, 4) : trial % 2 ? bound : 2 ** rand(11))
      if (m.pre && !evalC(m.pre, params, {scalars: {}, maps: {}}, m)) continue
      try { st = run.init(params) } catch { continue }
      keep({params, st})
    }
    let took = 0
    for (let d = 0, tries = 0; d < 40 && tries < 200; tries++) {
      checkWorkEndpoint('inference sample')
      used.tries++
      const input = randomInput(params, rare ? 2 : bound)
      let next: State
      try { if (relStep) { const n2 = relStep(params, st, input); if (!n2) continue; next = n2 } else { const sampled = stepSample(params, st, input); if (!sampled) continue; next = sampled } } catch { break }
      d++
      if (JSON.stringify(next.scalars) !== JSON.stringify(st.scalars) || mapsText(next) !== mapsText(st)) { keep({params, st: next}); took++ }
      st = next
    }
    stuck = skolems && took === 0
  }

  opts.progress?.('runs', {samples: samples.length, trials})
  trace('runs', {samples: samples.length, trials})

  // --- atoms and rows --------------------------------------------------------------------------------------------------
  const scalars = Object.keys(m.state), stateSet = new Set(scalars), mapNames = Object.keys(m.maps ?? {}), mapSet = new Set(mapNames)
  const atoms: Atom[] = []
  const add = (name: string, has: (p: string) => boolean, param: boolean, cell: boolean) => {
    if (name.endsWith('$neg') && has(name.slice(0, -4))) return
    const neg = `${name}$neg`, int = has(neg)
    atoms.push({name: cell ? `${name}[k]` : name, parts: int ? [[name, 1], [neg, -1]] : [[name, 1]], param, int, cell})
  }
  for (const name of scalars) add(name, p => stateSet.has(p), false, false)
  for (const name of m.params) add(name, p => m.params.includes(p), true, false)
  for (const name of mapNames) add(name, p => mapSet.has(p), false, true)
  // The terms the laws and the step laws read that aren't linear (max(attempts, 1), a ∸ b, a product, a function's
  // value, a choice of two), over the state and params alone: each a value of its own, read at every row, so that a form
  // bounds it as it bounds a variable (the law's own comparison, tightened where the samples say). The largest such
  // terms, not their parts.
  {
    const named = (n: string) => stateSet.has(n) || m.params.includes(n)
    const okE = (e: E): boolean => e.op === 'const' || (e.op === 'var' ? named(e.name) : e.op === 'mul' ? okE(e.a) : e.op === 'if' ? okC(e.c) && okE(e.then) && okE(e.else)
      : e.op === 'get' ? !!m.fns?.[e.map] && okE(e.key) : e.op === 'tup' || e.op === 'proj' ? false : okE(e.a) && okE(e.b))
    const okC = (c: C): boolean => (c.op === 'and' || c.op === 'or' ? c.xs.every(okC) : c.op === 'not' ? okC(c.x) : c.op === '<' || c.op === '<=' || c.op === '=' ? okE(c.a) && okE(c.b) : false)
    const seenT = new Set<string>()
    const visitE = (e: E): void => {
      if (e.op === 'var' || e.op === 'const') return
      if (e.op !== 'add' && e.op !== 'mul' && okE(e)) { const k = JSON.stringify(e); if (!seenT.has(k)) { seenT.add(k); atoms.push({name: showE(e), parts: [[`$t${seenT.size - 1}`, 1]], param: false, int: false, cell: false, term: e}) } return }
      if (e.op === 'mul') visitE(e.a); else if (e.op === 'if') { visitC(e.c); visitE(e.then); visitE(e.else) } else if (e.op === 'get') visitE(e.key); else { visitE(e.a); if ('b' in e) visitE(e.b) }
    }
    const visitC = (c: C): void => { if (c.op === 'and' || c.op === 'or') c.xs.forEach(visitC); else if (c.op === 'not') visitC(c.x); else if (c.op === '<' || c.op === '<=' || c.op === '=') { visitE(c.a); visitE(c.b) } }
    const lawConds = [...laws.map(l => l.holds), ...stepLaws.flatMap(sl => [sl.then, ...(sl.when === undefined ? [] : Array.isArray(sl.when) ? sl.when : [sl.when])])]
    for (const c of lawConds) if (!c.op.startsWith('all')) visitC(c)
    // and a product of two naturals the rule, its laws or its step laws multiply (u·w of the state and the params, a
    // monomial as the kernel's arithmetic reads it: (top + 2)·window's top·window), its value its factors' product; a
    // bound over it is linear for the kernel, which multiplies the factors' rows where a goal needs the product's facts
    for (const [u, w] of monomialsOf(m, lawConds, new Set([...scalars, ...m.params].filter(p => !stateSet.has(`${p}$neg`) && !m.params.includes(`${p}$neg`))))) {
      const e: E = {op: 'prod', a: x(u), b: x(w)}, k = JSON.stringify(e)
      if (!seenT.has(k)) { seenT.add(k); atoms.push({name: `${u}·${w}`, parts: [[`$t${seenT.size - 1}`, 1]], param: false, int: false, cell: false, term: e}) }
    }
  }
  const termAtoms = atoms.filter(a => a.term)
  // a row's term atoms' values, at its state (a term whose value the interpreter can't take: 0)
  const termFns = termAtoms.map(a => compileE(a.term!, m))
  const withTerms = (env: Env, st: State): Env => {
    if (!termAtoms.length) return env
    termAtoms.forEach((a, i) => { try { env[a.parts[0]![0]] = termFns[i]!(env, st) } catch { env[a.parts[0]![0]] = 0 } })
    return env
  }
  const A = atoms.length, cellAtoms = atoms.flatMap((a, i) => (a.cell ? [i] : []))
  const valueOf = (a: Atom, env: Env) => { let s = 0; for (const [p, sign] of a.parts) s += sign * (env[a.cell ? AT + p : p] ?? 0); return s }
  // The pairs' rows (the join's, where the rule composes two keys into one), once the pair atoms are made.
  const views: View[] = []
  const cellOf = (st: State, map: string, key: number) => st.maps[map]?.get(key) ?? st.defaults?.[map] ?? m.maps![map]!
  // The scalar rows (one per state reached), and the cell rows (one per state and key a map holds, and one fresh key).
  const keysIn = (st: State) => { const ks = new Set<number>(); for (const c of Object.values(st.maps)) for (const k of c.keys()) ks.add(k); return [...ks] }
  // A state read from a kernel model names some cells (`named`, map|key); the others it leaves free (any value), so a form
  // is judged there only at rows whose cells it reads the model names (`unnamed`: a row's cells it doesn't), and no
  // fresh key. Elsewhere every cell is the state's.
  const named = new WeakMap<State, Set<string>>(), unnamed = new WeakMap<Env, Set<string>>()
  const mark = (row: Env, st: State, cells: [string, string, number][]) => { const nm = named.get(st); if (nm) { const u = new Set(cells.filter(([, mp, k]) => !nm.has(`${mp}|${k}`)).map(([q]) => q)); if (u.size) unnamed.set(row, u) } return row }
  const cellRows = (params: Env, st: State): Env[] => {
    if (!mapNames.length) return []
    const ks = keysIn(st), fresh = ks.length ? Math.max(...ks) + 1 : 0
    return [...ks, ...(named.has(st) ? [] : [fresh])].map(k => mark(withTerms({...params, ...st.scalars, [K]: k, ...Object.fromEntries(mapNames.map(mp => [AT + mp, cellOf(st, mp, k)]))}, st), st, mapNames.map(mp => [AT + mp, mp, k])))
  }
  const rowsS = samples.map(s => withTerms({...s.params, ...s.st.scalars}, s.st))
  const rowsK: Env[] = []
  for (const s of samples) { if (rowsK.length > 6000) break; rowsK.push(...cellRows(s.params, s.st)) }
  const valsS = atoms.map(a => Float64Array.from(rowsS, r => valueOf(a, r))), valsK = atoms.map(a => Float64Array.from(rowsK, r => valueOf(a, r)))
  const kindOf = new Map(kinds.map(([name, k]) => [name, k]))
  // Modes: a yes/no, a choice, or a state natural (or cell) no run took past a few values (`few`, a view's literals too).
  type Mode = {atom: number, values: number[], choice?: readonly string[], bool?: boolean}
  const modes: Mode[] = []
  atoms.forEach((a, i) => {
    if (a.param || a.int || a.term) return
    const k = a.cell ? undefined : kindOf.get(a.name), seenValues = [...new Set(a.cell ? valsK[i]! : valsS[i]!)].sort((p, q) => p - q)
    const decoded = k?.vars(a.name).length === 1 ? k.decode(a.name, {[a.name]: 0}) : undefined
    const values = (k as unknown as {values?: readonly string[]} | undefined)?.values
    if (typeof decoded === 'boolean') modes.push({atom: i, values: [0, 1], bool: true})
    else if (typeof decoded === 'string' && values) modes.push({atom: i, values: values.map((_, j) => j), choice: values})
    else if (!k && seenValues.length && few(seenValues)) modes.push({atom: i, values: seenValues})
  })
  const modeOf = (i: number) => modes.find(mo => mo.atom === i)

  // --- candidates ----------------------------------------------------------------------------------------------------
  const consts = [...new Set([...constantsOf(m, laws), ...(opts.constants ?? [])].map(Math.abs))].filter(k => k > 0).sort((p, q) => p - q)
  const mags = [...new Set([1, 2, 3, ...consts.filter(k => k > 3 && k <= 1000).slice(0, 4)])]
  const bounds = [...new Set([...consts, ...consts.flatMap(a => consts.map(b => a * b)), ...consts.flatMap(a => consts.map(b => a + b))].flatMap(k => [k, -k])), 0].sort((p, q) => p - q)
  const maxCandidates = opts.maxCandidates ?? 60000
  // The shapes: every coefficient vector over up to three atoms, coprime; a scalar form reads a state variable, a
  // cell form a cell (and at most one scalar).
  const shapes: {coef: [number, number][], cells: boolean}[] = []
  const pick = (terms: number, ms: number[], pool: number[], ok: (acc: [number, number][]) => boolean, cells: boolean) => {
    const cs = ms.flatMap(k => [k, -k])
    const go = (from: number, acc: [number, number][]) => {
      if (shapes.length > maxCandidates) return
      if (acc.length === terms) { if (ok(acc) && acc.reduce((g, [, c]) => gcd(g, c), 0) === 1) shapes.push({coef: [...acc], cells}); return }
      for (let i = from; i < pool.length; i++) for (const c of cs) go(i + 1, [...acc, [pool[i]!, c]])
    }
    go(0, [])
  }
  const choose = (k: number, of: number) => { let r = 1; for (let i = 0; i < k; i++) r = r * (of - i) / (i + 1); return r }
  // A choice's index orders its values arbitrarily: it is a guard, or alone (a bound on it reads as the values it
  // allows), never a term among others.
  const plain = atoms.flatMap((a, i) => (a.cell ? [] : [i])), terms = plain.filter(i => !modeOf(i)?.choice), P = terms.length
  const scalarOk = (acc: [number, number][]) => acc.some(([i]) => !atoms[i]!.param)
  pick(1, [1], plain, scalarOk, false)
  pick(2, choose(2, P) * 4 * mags.length ** 2 <= maxCandidates / 4 ? mags : [1], terms, scalarOk, false)
  if (choose(3, P) * 8 * mags.length ** 3 <= maxCandidates / 2) pick(3, mags, terms, scalarOk, false)
  else if (choose(3, P) * 8 <= maxCandidates / 2) pick(3, [1], terms, scalarOk, false)
  // Small ledgers often split one quantity across three buckets. Include
  // four-term unit directions even with the affine join disabled. Cap the
  // added search independently and leave room for the existing map forms.
  if (!cellAtoms.length && P >= 4 && choose(4, P) * 16 <= Math.min(1024, maxCandidates - shapes.length))
    pick(4, [1], terms, scalarOk, false)
  // (a map at a composed key and a map at a plain one read at one key are of two sorts: Leader[k] against
  // VoteRequestMsg[k], a pair relation's raw key, is no law of the rule's)
  const pairMaps = new Set(pairingOf(m)?.n ? keySorts(m, laws, pairingOf(m)).composedMaps : []), pairOf = (i: number) => pairMaps.has(atoms[i]!.parts[0]![0])
  const sortedCells = (acc: [number, number][]) => { const cs = acc.filter(([i]) => atoms[i]!.cell); return cs.every(([i]) => pairOf(i)) || cs.every(([i]) => !pairOf(i)) }
  if (cellAtoms.length) {
    const all = atoms.flatMap((_, i) => (modeOf(i)?.choice ? [] : [i])), cellOk = (acc: [number, number][]) => acc.some(([i]) => atoms[i]!.cell) && acc.filter(([i]) => !atoms[i]!.cell).length <= 1 && sortedCells(acc)
    pick(1, [1], cellAtoms, () => true, true)
    pick(2, [1], all, cellOk, true)
    // (and a cell against a scalar a param apart: a time a key holds and a window against the clock, until[k] + E <= now)
    const apart = (acc: [number, number][]) => { const c = acc.filter(([i]) => atoms[i]!.cell), p = acc.filter(([i]) => atoms[i]!.param), s = acc.filter(([i]) => !atoms[i]!.cell && !atoms[i]!.param); return c.length === 1 && p.length === 1 && s.length === 1 && c[0]![1] === -s[0]![1] }
    if (choose(3, A) * 8 <= maxCandidates / 4) pick(3, [1], all, acc => sortedCells(acc) && (cellOk(acc) && acc.filter(([i]) => atoms[i]!.cell).length >= 2 || apart(acc)), true)
  }
  const sizeOf = (coef: [number, number][]) => coef.length * 100 + coef.reduce((s, [, c]) => s + Math.abs(c), 0)
  const forms: Form[] = []
  candidateCount = () => forms.length
  const NS = rowsS.length, NK = rowsK.length
  const at = (coef: [number, number][], vals: Float64Array[], j: number) => { observeCubeTest(); let s = 0; for (let q = 0; q < coef.length; q++) { const t = coef[q]!; s += t[1] * vals[t[0]]![j]! } return s }
  const keyNots = plain.filter(i => !atoms[i]!.param && !atoms[i]!.int && !atoms[i]!.term)
  // The guards: the choices first, then yes/nos, then small naturals, at most eight; each shape's largest value per
  // guard in one pass over (at most 3,000 of) the rows: with each state kept once a stride skips states, not copies, and a
  // guard's bound past a skipped one is no law (break_safe's i1 + 1 <= i0 → 27 <= i0). Building candidates takes at most
  // a quarter of the time.
  const guards = [...modes].sort((p, q) => Number(!!q.choice) - Number(!!p.choice) || Number(!!q.bool) - Number(!!p.bool)).slice(0, 8)
  const strideS = Math.max(1, Math.ceil(NS / 3000)), strideK = Math.max(1, Math.ceil(NK / 3000))
  const colS = new Float64Array(NS), colK = new Float64Array(NK)
  // Each guard's largest value of a shape, by the guard's value: b[v] = max(b[v] ?? -Infinity, value) at every row, as a map
  // filled in the rows' order would hold it. A guard's values are mostly small naturals, so those are kept in a table (64
  // a guard and kind: `slot` is 2g for every row, 2g + 1 for the written ones) with the order each was first met, any
  // other value in a map beside it; `filled` then writes the map itself, each value at its first row's place.
  const SMALL = 64, tableMax = new Float64Array(guards.length * 2 * SMALL), tableSeen = new Uint8Array(guards.length * 2 * SMALL)
  const small = (v: number) => v >= 0 && v < SMALL && Number.isInteger(v)
  let firsts: number[][] = [], others: (Map<number, number> | undefined)[] = []
  const raise = (slot: number, v: number, value: number) => {
    if (small(v)) {
      const cell = slot * SMALL + v
      if (tableSeen[cell]) tableMax[cell] = Math.max(tableMax[cell]!, value)
      else { tableSeen[cell] = 1; tableMax[cell] = Math.max(-Infinity, value); firsts[slot]!.push(v) }
    } else {
      const other = others[slot] ?? (others[slot] = new Map<number, number>()), old = other.get(v)
      if (old === undefined) firsts[slot]!.push(v)
      other.set(v, Math.max(old ?? -Infinity, value))
    }
  }
  const filled = (b: Map<number, number>, slot: number) => { for (const v of firsts[slot]!) b.set(v, small(v) ? tableMax[slot * SMALL + v]! : others[slot]!.get(v)!) }
  const buildUntil = opts.cubes ? 0 : Math.min(until, now() + (until - now()) / 4)
  for (const [n_, {coef, cells}] of shapes.entries()) {
    if (forms.length > maxCandidates || (n_ % 256 === 0 && (now() > buildUntil || stop()))) break
    const vals = cells ? valsK : valsS, N = cells ? NK : NS, rows = cells ? rowsK : rowsS
    used.rows += N + (coef.length > 2 ? 0 : Math.ceil(N / (cells ? strideK : strideS)))
    // (the shape's value at each row, kept for the guards' pass below)
    const col = cells ? colK : colS, d = shapeColumn(coef, vals, N, col)
    if (!Number.isFinite(d)) continue
    forms.push({coef, d, cells, size: sizeOf(coef) + (cells ? 10 : 0)})
    // The rule's constants just above the largest value reached, a bound a run may not have hit.
    for (const b of bounds.filter(b => b > d).slice(0, 2)) forms.push({coef, d: b, cells, size: sizeOf(coef) + 1 + (cells ? 10 : 0)})
    // (a cell form's one cell, a natural that starts at 0 and takes many values, bounded above: each guard also where it
    // was written, off 0; a cell of a few values has a guard at each already)
    const one = cells ? coef.filter(([i]) => atoms[i]!.cell) : [], c1 = one[0]?.[0] ?? -1
    const w = one.length === 1 && one[0]![1] > 0 && !atoms[c1]!.int && !modeOf(c1) && m.maps?.[atoms[c1]!.parts[0]![0]] === 0 ? c1 : -1
    if (coef.length > 2 && w < 0) continue
    used.rows += coef.length > 2 ? Math.ceil(N / strideK) : 0
    const here = guards.filter(mode => !coef.some(([i]) => i === mode.atom) && (cells ? !atoms[mode.atom]!.cell || sortedCells([...coef, [mode.atom, 1]]) : !atoms[mode.atom]!.cell))
    const most = here.map(() => new Map<number, number>()), away = cells ? keyNots.map(() => -Infinity) : []
    const mostW = here.map(() => new Map<number, number>()), awayW = keyNots.map(() => -Infinity)
    let written = -Infinity
    tableSeen.fill(0); firsts = here.flatMap(() => [[], []]); others = []
    // (the pass as a function of its own, for the optimizing compilers: see shapeColumn)
    const guardPass = () => {
      for (let j = 0; j < N; j += cells ? strideK : strideS) {
        observeCubeTest()
        const value = col[j]!, wj = w >= 0 && vals[w]![j]! >= 1
        if (wj) written = Math.max(written, value)
        for (let g = 0; g < here.length; g++) { const v = vals[here[g]!.atom]![j]!; raise(2 * g, v, value); if (wj) raise(2 * g + 1, v, value) }
        // At every key but a scalar's: the largest value away from that key.
        if (cells) keyNots.forEach((s, g) => { if (rows[j]![K] !== valsK[s]![j]) { away[g] = Math.max(away[g]!, value); if (wj) awayW[g] = Math.max(awayW[g]!, value) } })
      }
    }
    guardPass()
    for (let g = 0; g < here.length; g++) { filled(most[g]!, 2 * g); filled(mostW[g]!, 2 * g + 1) }
    // (a cell a param apart from a scalar: its guards only where it was written, below)
    if (coef.length <= 2) {
      here.forEach((mode, g) => { for (const [value, dv] of most[g]!) if (mode.values.includes(value) && dv < d) forms.push({coef, d: dv, cells, guard: {atom: mode.atom, value}, size: sizeOf(coef) + 50}) })
      keyNots.forEach((s, g) => { if (cells && Number.isFinite(away[g]!) && away[g]! < d) forms.push({coef, d: away[g]!, cells, guard: {keyNot: s}, size: sizeOf(coef) + 60}) })
    }
    // Where the cell was written (a key no step wrote holds its start: until[k] is 0, or ...), alone and beside each
    // guard, where that bounds it lower; at the largest value there and the constant above it, or, below 0, at 0 (a run
    // seldom meets a bound between two times: until[k] + E <= now, reached at the instant its lease ends).
    if (w < 0 || !Number.isFinite(written)) continue
    // (only where it bounds lower than the guard's own form, which a shape of three has none of)
    const wr: At = {atom: w, value: 1, hi: Infinity}, near = (dv: number) => (dv < 0 ? [0] : [dv, ...bounds.filter(b => b > dv).slice(0, 1)]), alone = (v: number) => (coef.length > 2 ? Infinity : v)
    if (written < d) for (const dv of near(written)) if (dv < d) forms.push({coef, d: dv, cells, guard: wr, size: sizeOf(coef) + 55})
    here.forEach((mode, g) => { for (const [value, dv] of mostW[g]!) if (mode.values.includes(value) && dv < Math.min(written, alone(most[g]!.get(value)!))) for (const e of near(dv)) forms.push({coef, d: e, cells, guard: {atom: mode.atom, value}, also: [wr], size: sizeOf(coef) + 65}) })
    keyNots.forEach((s, g) => { if (Number.isFinite(awayW[g]!) && awayW[g]! < Math.min(written, alone(away[g]!))) for (const e of near(awayW[g]!)) forms.push({coef, d: e, cells, guard: {keyNot: s}, also: [wr], size: sizeOf(coef) + 70}) })
  }
  for (const mode of modes) if (!atoms[mode.atom]!.cell) for (const value of mode.values) if (NS && !valsS[mode.atom]!.includes(value)) forms.push({coef: [], d: 0, cells: false, unreachable: {atom: mode.atom, value}, size: 1})
  // Remainders: a value, or the sum or difference of two, at one remainder by k in every run (or in every run where a
  // guard holds), k each divisor the rule and its laws read (modBy, divBy) and 2: x mod 2 = 0 for a counter that steps
  // by 2, the parity of a sum that two counters keep. No form above states one (no linear bound does).
  // The moduli: the divisors the rule and its laws read, then 2, 3, 4 and the rule's own constants up to 64 (six in all).
  const divisors = [...new Set([...[...divisorsIn([...machineTerms(m), ...laws.map(l => l.holds)])].filter(k => k >= 2 && k <= 1_000_000).sort((p, q) => p - q), 2, 3, 4, ...consts.filter(k => k > 4 && k <= 64)])].slice(0, 6)
  const modAtoms = terms.filter(i => !atoms[i]!.param && !modeOf(i)?.bool && !atoms[i]!.term), modShapes: [number, number][][] = modAtoms.map(i => [[i, 1]])
  if (modAtoms.length * (modAtoms.length - 1) <= 2000) for (const [a, i] of modAtoms.entries()) for (const j of modAtoms.slice(a + 1)) modShapes.push([[i, 1], [j, 1]], [[i, 1], [j, -1]])
  const residue = (v: number, k: number) => ((v % k) + k) % k
  // A shape whose runs reached two values or fewer is a bound's (above), not a remainder's.
  const varied = (coef: [number, number][]) => { const vs = new Set<number>(); for (let j = 0; j < NS && vs.size < 3; j += strideS) { used.rows++; vs.add(at(coef, valsS, j)) } return vs.size >= 3 }
  for (const coef of NS && opts.remainders !== false ? modShapes.filter(varied) : []) for (const k of divisors) {
    if (forms.length > maxCandidates || now() > buildUntil || stop()) break
    const all = new Set<number>(), byGuard = guards.map(() => new Map<number, Set<number>>())
    used.rows += Math.ceil(NS / strideS)
    for (let j = 0; j < NS; j += strideS) {
      const r = residue(at(coef, valsS, j), k)
      all.add(r)
      guards.forEach((mode, g) => { const v = valsS[mode.atom]![j]!, b = byGuard[g]!; if (!b.has(v)) b.set(v, new Set()); b.get(v)!.add(r) })
    }
    const size = sizeOf(coef) + 30 + k
    if (all.size === 1) { forms.push({coef, d: 0, cells: false, mod: {k, r: [...all][0]!}, size}); continue }
    guards.forEach((mode, g) => { if (coef.some(([i]) => i === mode.atom)) return; for (const [value, rs] of byGuard[g]!) if (rs.size === 1 && mode.values.includes(value)) forms.push({coef, d: 0, cells: false, guard: {atom: mode.atom, value}, mod: {k, r: [...rs][0]!}, size: size + 50}) })
  }
  // Congruences, where remainders are off: a state value (or the sum or difference of two) whose every sample leaves
  // one remainder by a constant of the rule's (2 first), with at least three values reached: ∃k. v = c·k + r. The
  // remainder above says the same without a quantifier, so the kernel proves it as it stands (no witness to choose),
  // under a guard where only some runs keep it, and Lean states it with %: that is the form tried by default.
  if (opts.remainders === false && opts.existentials !== false && NS) {
    const mods = [...new Set([2, 3, 4, ...consts.filter(k => k > 4 && k <= 64)])].slice(0, 6)
    const congOf = (coef: [number, number][]) => {
      const vs = new Set<number>()
      used.rows += NS
      for (let j = 0; j < NS; j++) vs.add(at(coef, valsS, j))
      if (vs.size < 3) return
      const nat = coef.every(([i, c]) => !atoms[i]!.int && c > 0), list = [...vs]
      for (const c of mods) {
        const r = ((list[0]! % c) + c) % c
        if (list.every(x => ((x % c) + c) % c === r) && (!nat || list.every(x => x >= r))) forms.push({coef, d: 0, cells: false, cong: {mod: c, rest: r}, size: sizeOf(coef) + 40 + c})
      }
    }
    const st = plain.filter(i => !atoms[i]!.param && !modeOf(i))
    for (const i of st) congOf([[i, 1]])
    if (st.length <= 24) for (const [a, i] of st.entries()) for (const j of st.slice(a + 1)) { congOf([[i, 1], [j, 1]]); congOf([[i, 1], [j, -1]]) }
  }
  opts.progress?.('candidates', {atoms: A, shapes: shapes.length, forms: forms.length})
  trace('candidates', {forms: forms.length})

  // --- how a form reads, and as a law ------------------------------------------------------------------------------------
  const nameOf = (i: number) => atoms[i]!.name
  const shownValue = (i: number, value: number) => { const mo = modeOf(i); return mo?.choice ? (mo.choice[value] ?? String(value)) : mo?.bool ? (value === 1 ? 'yes' : 'no') : String(value) }
  const sides = (f: Form) => {
    const term = ([i, c]: [number, number]) => `${Math.abs(c) === 1 ? '' : `${Math.abs(c)}·`}${nameOf(i)}`
    const left = f.coef.filter(([, c]) => c > 0), right = f.coef.filter(([, c]) => c < 0)
    return {left, right, l: [...left.map(term), ...(f.d < 0 ? [String(-f.d)] : [])].join(' + ') || '0', r: [...right.map(term), ...(f.d > 0 ? [String(f.d)] : [])].join(' + ') || '0'}
  }
  // A bound on a choice alone reads as the values it allows.
  const allowedValues = (f: Form) => {
    const only = f.coef.length === 1 ? modeOf(f.coef[0]![0]) : undefined
    if (!only?.choice) return undefined
    const c = f.coef[0]![1]
    return only.values.filter(v => c * v <= f.d)
  }
  // (a form about every key says so first)
  const viewText = (v: View, t: string) => v.vars.reduce((acc, k2, i) => acc.replaceAll(k2, v.names[i]!), t).replace(/free\d+\$enum/g, '_')
  // (the free parts a view's form reads, keys of its law beside the view's, and their sort bounds)
  const freeOf = (f: Form, v: View): string[] => (v.proj ? [...new Set(atomsIn(f).flatMap(i => (atoms[i]!.place !== undefined ? v.proj![atoms[i]!.place!]?.free ?? [] : [])))] : [])
  const freeBoundsOf = (f: Form, v: View): C[] => {
    if (!v.proj) return []
    const out: C[] = [], seen = new Set<number>()
    for (const i of atomsIn(f)) {
      const p = atoms[i]!.place
      if (p === undefined || seen.has(p)) continue
      seen.add(p)
      const bs = v.proj[p]?.bounds
      if (bs) out.push(...bs)
    }
    return out
  }
  const frameOf = (f: Form, v: View): C => { const bs = freeBoundsOf(f, v); return bs.length ? all(v.frame, ...bs) : v.frame }
  const textOf = (f: Form): string => {
    if (f.cells) return `every k: ${textIn(f)}`
    if (f.view === undefined) return textIn(f)
    const v = views[f.view]!
    return `every ${v.names.join(', ')}${v.frame.op === 'and' && !v.frame.xs.length ? '' : ` with ${viewText(v, showC(v.frame))}`}: ${textIn(f)}`
  }
  const textIn = (f: Form): string => {
    const atText = (g: At) => (g.hi === undefined ? `${nameOf(g.atom)} is ${shownValue(g.atom, g.value)}` : g.hi === Infinity ? `${g.value} <= ${nameOf(g.atom)}` : `${nameOf(g.atom)} in ${g.value}..${g.hi}`)
    if (f.never) return `never ${f.never.map(atText).join(' and ')}`
    if (f.nevers) return `never ${f.nevers.map(c => c.map(atText).join(' and ')).join('; nor ')}`
    if (f.cube) return `never ${f.cube.map(l => ('at' in l ? atText(l.at) : (({l: a, r: b}) => `${a} <= ${b}`)(sides({coef: l.lin.coef, d: l.lin.d, cells: false, size: 0})))).join(' and ')}`
    if (f.also) return `${f.also.map(atText).join(' and ')} → ${textIn({...f, also: undefined})}`
    if (f.unreachable) return f.unreachable.hi === undefined ? `${nameOf(f.unreachable.atom)} is never ${shownValue(f.unreachable.atom, f.unreachable.value)}` : `never ${atText(f.unreachable)}`
    if (f.cong) return `∃k. ${f.coef.map(([i, c], j) => `${j ? (c > 0 ? ' + ' : ' − ') : c < 0 ? '−' : ''}${nameOf(i)}`).join('')} = ${f.cong.mod}·k${f.cong.rest ? ` + ${f.cong.rest}` : ''}`
    const {l, r} = sides(f), within = allowedValues(f)
    const body = f.mod ? `${f.coef.map(([i, c], j) => `${c < 0 ? (j ? ' − ' : '−') : j ? ' + ' : ''}${nameOf(i)}`).join('')} mod ${f.mod.k} = ${f.mod.r}` : within ? `${nameOf(f.coef[0]![0])} is ${within.map(v => shownValue(f.coef[0]![0], v)).join(' or ')}` : `${l} <= ${r}`
    const under = f.when ? (({l: wl, r: wr}) => `${wl} <= ${wr} → `)(sides({coef: f.when.coef, d: f.when.d, cells: false, size: 0})) : ''
    const guarded = !f.guard ? under + body : 'keyNot' in f.guard ? `k = ${nameOf(f.guard.keyNot)} or ${body}` : `${atText(f.guard)} → ${under}${body}`
    return guarded
  }
  const sum = (es: E[]): E => es.reduce((p, q) => plus(p, q), n(0))
  // Each congruence its own witness's name (each may be a ghost of the machine).
  const someNames = new Map<Form, string>(), someName = (f: Form) => { let k = someNames.get(f); if (!k) someNames.set(f, (k = `${SOME}${someNames.size}`)); return k }
  const part = (a: Atom, p: string): E => (a.term ?? (a.place !== undefined ? get(p.slice(2, p.lastIndexOf(AT)), views[a.view!]!.places[a.place]!) : a.cell ? get(p, x(KEY)) : x(p)))
  const partsOf = (f: Form, sign: 1 | -1): E[] => f.coef.flatMap(([i, c]) => atoms[i]!.parts.filter(([, s]) => s * c * sign > 0).map(([p]) => { const e = part(atoms[i]!, p); return Math.abs(c) === 1 ? e : times(Math.abs(c), e) }))
  // Σ c·v ≤ d over naturals: the positive parts on the left, the negative ones and d on the right (an integer's
  // negative part goes to the other side of its sign).
  const condOf = (f: Form): C => {
    // Not at a value, one-sided where it can be (less splitting for the kernel): a natural not 0 is at least 1, and a
    // yes/no or a choice not at its last value is below it (its kind's law bounds it).
    const notAt = (i: number, value: number, hi?: number): C => {
      const e = part(atoms[i]!, atoms[i]!.parts[0]![0]), mo = modeOf(i), lastValue = mo?.bool ? 1 : mo?.choice ? mo.choice.length - 1 : undefined
      // (a level: below its first value, or past its last)
      if (hi !== undefined) return any(...(value > 0 ? [atMost(e, n(value - 1))] : []), ...(hi < Infinity ? [atMost(n(hi + 1), e)] : []))
      return value === 0 ? atMost(n(1), e) : value === lastValue ? atMost(e, n(value - 1)) : not(same(e, n(value)))
    }
    if (f.never) return any(...f.never.map(g => notAt(g.atom, g.value, g.hi)))
    if (f.nevers) return all(...f.nevers.map(c => any(...c.map(g => notAt(g.atom, g.value, g.hi)))))
    if (f.cube) return not(all(...f.cube.map(l => ('at' in l ? same(part(atoms[l.at.atom]!, atoms[l.at.atom]!.parts[0]![0]), n(l.at.value)) : condOf({coef: l.lin.coef, d: l.lin.d, cells: false, size: 0})))))
    if (f.also) return any(...f.also.map(g => notAt(g.atom, g.value, g.hi)), condOf({...f, also: undefined}))
    if (f.unreachable) return notAt(f.unreachable.atom, f.unreachable.value, f.unreachable.hi)
    if (f.mod) {
      // Σ c·v = P − N over naturals (P the positive parts, N the negative ones), whose remainder by k is that of the
      // natural P + (k − 1)·N.
      const {k: dk, r} = f.mod, neg = partsOf(f, -1), e = get(modName(dk), sum([...partsOf(f, 1), ...neg.map(t => times(dk - 1, t))]))
      const body = same(e, n(r))
      return !f.guard ? body : 'keyNot' in f.guard ? any(same(x(KEY), x(atoms[f.guard.keyNot]!.parts[0]![0])), body) : any(notAt(f.guard.atom, f.guard.value, f.guard.hi), body)
    }
    // Σ = c·k + r, k = SOME (an integer's two parts where Σ reads an integer or a difference): the negative parts and
    // c·k's negative part on the other side.
    if (f.cong) {
      const k = someName(f), intK = f.coef.some(([i, c]) => atoms[i]!.int || c < 0), ck = times(f.cong.mod, x(k)), ckNeg = times(f.cong.mod, x(`${k}$neg`))
      return same(sum([...partsOf(f, 1), ...(intK ? [ckNeg] : [])]), sum([...partsOf(f, -1), ck, ...(f.cong.rest ? [n(f.cong.rest)] : [])]))
    }
    const lhs = sum([...partsOf(f, 1), ...(f.d < 0 ? [n(-f.d)] : [])]), rhs = sum([...partsOf(f, -1), ...(f.d > 0 ? [n(f.d)] : [])])
    // Under a condition Σ ≤ d: its negation, −Σ ≤ −d − 1, or the body.
    const body = f.when ? any(condOf({coef: f.when.coef.map(([i, c]) => [i, -c]), d: -f.when.d - 1, cells: false, size: 0}), atMost(lhs, rhs)) : atMost(lhs, rhs)
    return !f.guard ? body : 'keyNot' in f.guard ? any(same(x(KEY), x(atoms[f.guard.keyNot]!.parts[0]![0])), body) : any(notAt(f.guard.atom, f.guard.value, f.guard.hi), body)
  }
  // A view's frame as builder code (its keys by their names; comparisons of a name with a name or a constant), and the
  // state and params it reads.
  const frameSource = (v: View): {binder: string, src: string, reads: string[]} | undefined => {
    const ren = new Map(v.vars.map((k2, i) => [k2, v.names[i]!])), reads: string[] = []
    const name = (t: E) => (t.op !== 'var' ? undefined : ren.get(t.name) ?? (reads.push(t.name), t.name))
    const c = (t: C): string | undefined => {
      if (t.op === 'not') { const y = c(t.x); return y && `${y}.not()` }
      if (t.op === 'and') { const xs = t.xs.map(c); return xs.length && xs.every(Boolean) ? xs.slice(1).reduce((a, b) => `${a}.and(${b})`, xs[0]!) : undefined }
      if (t.op !== '<' && t.op !== '<=' && t.op !== '=') return undefined
      const a = name(t.a), b = t.b.op === 'const' ? String(t.b.value) : name(t.b)
      return a && b ? `${a}.${t.op === '<' ? 'lt' : t.op === '<=' ? 'atMost' : 'eq'}(${b})` : undefined
    }
    const src = c(v.frame)
    return src ? {binder: v.names.length === 1 ? v.names[0]! : `(${v.names.join(', ')})`, src, reads} : undefined
  }
  // The builder call, for a rule whose atoms are its own variables (naturals, or integers alone).
  const sourceOf = (f: Form, text: string): string | undefined => {
    if (!rule || f.when || f.mod || f.also || f.never || f.nevers || f.cube || [...f.coef.map(([i]) => i), ...(f.guard && 'atom' in f.guard ? [f.guard.atom] : [])].some(i => atoms[i]!.term)) return undefined
    const used = [...new Set([...f.coef.map(([i]) => i), ...(f.guard ? ['keyNot' in f.guard ? f.guard.keyNot : f.guard.atom] : []), ...(f.unreachable ? [f.unreachable.atom] : [])])]
    const ints = f.coef.filter(([i]) => atoms[i]!.int).length
    if (ints && ints !== f.coef.length) return undefined
    // (a view's cell: its map at x or at y, a view of one or two plain keys whose frame compares names and constants)
    const fr = f.view !== undefined ? frameSource(views[f.view]!) : undefined
    if (f.view !== undefined && (!views[f.view]!.printable || !fr)) return undefined
    const mapOf = (i: number) => { const a = atoms[i]!, p = a.parts[0]![0]; return a.place !== undefined ? p.slice(2, p.lastIndexOf(AT)) : p }
    const ref = (i: number) => (atoms[i]!.place !== undefined ? `${mapOf(i)}.at(${atoms[i]!.place === 0 ? 'x' : 'y'})` : atoms[i]!.cell ? `${atoms[i]!.parts[0]![0]}.at(k)` : nameOf(i))
    // (a cell of a map of yes/nos, at k or at x or y, reads as its 0/1 term too)
    const boolCell = (i: number) => (atoms[i]!.cell || atoms[i]!.place !== undefined) && rule.kindsOfCells().some(([mp, kd]) => mp === mapOf(i) && kd === bool)
    const val = (i: number) => { const mo = modeOf(i); return mo?.choice && !atoms[i]!.cell ? `${ref(i)}.index` : (mo?.bool && !atoms[i]!.cell) || boolCell(i) ? `${ref(i)}.n` : ref(i) }
    // (a yes/no, a cell of yes/nos too, as itself or its negation; a level of any value by its number)
    const cond = (i: number, value: number, hi?: number) => {
      const mo = modeOf(i), v = val(i)
      if (hi !== undefined) return hi === Infinity ? `${v}.atLeast(${value})` : `${v}.atLeast(${value}).and(${v}.atMost(${hi}))`
      return mo?.choice && !atoms[i]!.cell ? `${ref(i)}.is('${mo.choice[value]}')` : (mo?.bool && !atoms[i]!.cell) || boolCell(i) ? (value === 1 ? ref(i) : `${ref(i)}.not()`) : `${v}.eq(${value})`
    }
    const args = `({${[...new Set([...used.map(i => (atoms[i]!.cell || atoms[i]!.place !== undefined ? mapOf(i) : nameOf(i))), ...(fr?.reads ?? [])])].join(', ')}})`
    const wrap = (body: string) => (f.cells ? `forall(k => ${body})` : fr ? `forall(${fr.binder} => ${fr.src}.implies(${body}))` : body)
    if (f.unreachable) return `r.law('${text}', ${args} => ${cond(f.unreachable.atom, f.unreachable.value, f.unreachable.hi)}.not())`
    if (f.cong) {
      if (f.coef.length !== 1 || f.coef[0]![1] !== 1) return undefined
      const intK = atoms[f.coef[0]![0]]!.int
      return `r.law('${text}', ${args} => exists(${intK ? 'int, ' : ''}k => ${val(f.coef[0]![0])}.eq(k.times(${f.cong.mod})${f.cong.rest ? `.plus(${f.cong.rest})` : ''})))`
    }
    const term = (ts: [number, number][], k: number) => {
      const parts = ts.map(([i, c]) => (Math.abs(c) === 1 ? val(i) : `${val(i)}.times(${Math.abs(c)})`))
      if (!parts.length) return String(k)
      return parts.slice(1).reduce((acc, p) => `${acc}.plus(${p})`, parts[0]!) + (k > 0 ? `.plus(${k})` : '')
    }
    const {left, right} = sides(f)
    const body = left.length ? `${term(left, Math.max(0, -f.d))}.atMost(${term(right, Math.max(0, f.d))})` : `${term(right, Math.max(0, f.d))}.atLeast(${Math.max(0, -f.d)})`
    const guarded = !f.guard ? body : 'keyNot' in f.guard ? `k.eq(${nameOf(f.guard.keyNot)}).or(${body})` : `${cond(f.guard.atom, f.guard.value, f.guard.hi)}.implies(${body})`
    return `r.law('${text}', ${args} => ${wrap(guarded)})`
  }

  // --- evaluating a form ---------------------------------------------------------------------------------------------
  // (each row's atom values read once, however many forms are evaluated there: rows are never changed once made)
  const valuesAt = new WeakMap<Env, Float64Array>()
  const atomsByField = new Map<string, [number, number][]>()
  let indexedAtoms = 0
  // (the last row's values are asked for again by the next form: one comparison in place of a lookup)
  let lastEnv: Env | undefined, lastValues: Float64Array | undefined
  const valuesOf = (env: Env): Float64Array => {
    if (env === lastEnv) return lastValues!
    const vs = valuesOf0(env)
    lastEnv = env; lastValues = vs
    return vs
  }
  const valuesOf0 = (env: Env): Float64Array => {
    let vs = valuesAt.get(env)
    if (!vs) {
      // Before any view columns exist the original dense scan is cheaper.
      if (atoms.length === A) {
        vs = new Float64Array(A)
        for (let i = 0; i < A; i++) vs[i] = valueOf(atoms[i]!, env)
        valuesAt.set(env, vs); return vs
      }
      // Views add atoms incrementally. Most belong to other views and read
      // absent fields (zero); visit only this row's fields, preserving indices.
      for (; indexedAtoms < atoms.length; indexedAtoms++) {
        const a = atoms[indexedAtoms]!
        for (const [p, sign] of a.parts) {
          const field = a.cell ? AT + p : p
          if (!atomsByField.has(field)) atomsByField.set(field, [])
          atomsByField.get(field)!.push([indexedAtoms, sign])
        }
      }
      vs = new Float64Array(atoms.length)
      for (const [field, value] of Object.entries(env)) for (const [i, sign] of atomsByField.get(field) ?? []) vs[i] = vs[i]! + sign * value
      valuesAt.set(env, vs)
    }
    return vs
  }
  const holdsRow = (f: Form, env: Env): boolean => {
    observeCubeTest()
    used.evals++
    return holdsValues(f, env, valuesOf(env))
  }
  const holdsValues = (f: Form, env: Env, vs: Float64Array): boolean => {
    if (f.never) return f.never.some(g => off(g, vs[g.atom]!))
    if (f.nevers) return f.nevers.every(c => c.some(g => off(g, vs[g.atom]!)))
    if (f.cube) return !f.cube.every(l => ('at' in l ? vs[l.at.atom] === l.at.value : l.lin.coef.reduce((acc, [i, c]) => acc + c * vs[i]!, 0) <= l.lin.d))
    if (f.also?.some(g => off(g, vs[g.atom]!))) return true
    if (f.unreachable) return off(f.unreachable, vs[f.unreachable.atom]!)
    if (f.cong) {
      let v = 0
      for (const [i, c] of f.coef) v += c * vs[i]!
      const nat = f.coef.every(([i, c]) => !atoms[i]!.int && c > 0)
      return ((v - f.cong.rest) % f.cong.mod + f.cong.mod) % f.cong.mod === 0 && (!nat || v >= f.cong.rest)
    }
    if (f.guard) {
      if ('keyNot' in f.guard) { if (env[K] === vs[f.guard.keyNot]) return true }
      else if (off(f.guard, vs[f.guard.atom]!)) return true
    }
    if (f.when) { let w = 0; for (const [i, c] of f.when.coef) w += c * vs[i]!; if (w > f.when.d) return true }
    let s = 0
    const coef = f.coef
    for (let q = 0; q < coef.length; q++) { const t = coef[q]!; s += t[1] * vs[t[0]]! }
    return f.mod ? residue(s, f.mod.k) === f.mod.r : s <= f.d
  }
  // At a state: a cell form at every key the maps hold and a fresh one.
  type Point = {scalar: Env, cells: Env[], views: Env[][]}
  const noRows: Env[] = []
  const pointOf = (params: Env, st: State): Point => ({scalar: withTerms({...params, ...st.scalars}, st), cells: cellRows(params, st), views: views.map(v => v.rowsOf(params, st))})
  // (the atoms a form reads)
  const atomsIn = (f: Form): number[] => [...f.coef.map(([i]) => i), ...(f.guard && 'atom' in f.guard ? [f.guard.atom] : []), ...(f.also ?? []).map(a => a.atom), ...(f.never ?? []).map(a => a.atom), ...(f.unreachable ? [f.unreachable.atom] : []), ...(f.nevers ?? []).flat().map(a => a.atom), ...(f.cube ?? []).flatMap(l => ('at' in l ? [l.at.atom] : l.lin.coef.map(([i]) => i)))]
  const judgedBy = (f: Form, u: Set<string> | undefined) => !u || !atomsIn(f).some(i => atoms[i]!.parts.some(([q]) => u.has(atoms[i]!.cell ? AT + q : q)))
  const judged = (f: Form, r: Env) => judgedBy(f, unnamed.get(r))
  // A form at every row of a point's rows it is judged at, as `rows.every(r => !judged(f, r) || holdsRow(f, r))`: each
  // row's unnamed cells (fixed when the row is made, `mark`) and its values (fixed once read, `valuesOf`) are kept beside
  // the rows, one lookup a form in place of two a row. A slot is believed only while it holds the row it was read for.
  type RowsMemo = {rows: Env[], unnamed: (Set<string> | undefined)[], values: (Float64Array | undefined)[]}
  const rowsMemo = new WeakMap<Env[], RowsMemo>()
  let lastRows: Env[] | undefined, lastMemo: RowsMemo | undefined
  const holdsRows = (f: Form, rows: Env[]): boolean => {
    const n = rows.length
    if (!n) return true
    let memo = rows === lastRows ? lastMemo! : rowsMemo.get(rows)
    if (!memo) rowsMemo.set(rows, memo = {rows: [], unnamed: [], values: []})
    lastRows = rows; lastMemo = memo
    for (let j = 0; j < n; j++) {
      const r = rows[j]!
      if (memo.rows[j] !== r) { memo.rows[j] = r; memo.unnamed[j] = unnamed.get(r); memo.values[j] = undefined }
      if (!judgedBy(f, memo.unnamed[j])) continue
      observeCubeTest()
      used.evals++
      if (!holdsValues(f, r, memo.values[j] ?? (memo.values[j] = valuesOf(r)))) return false
    }
    return true
  }
  const holdsAt = (f: Form, p: Point) => (f.view !== undefined ? holdsRows(f, p.views[f.view] ?? noRows) : f.cells ? holdsRows(f, p.cells) : holdsRow(f, p.scalar))
  // A kernel witness as a point: its scalars, and a cell row per key it reads a map at.
  const witnessPoint = (w: Record<string, number>): Point => {
    const scalar: Env = Object.fromEntries([...scalars, ...m.params].map(v => [v, w[v] ?? 0]))
    withTerms(scalar, {scalars: scalar, maps: {}})
    const byKey = new Map<number, Env>(), named: Record<string, number> = {...Object.fromEntries([...scalars, ...m.params, ...m.inputs].map(v => [v, 0])), ...w}
    for (const [name, value] of Object.entries(w)) {
      const br = name.indexOf('[')
      if (br < 0 || !name.endsWith(']') || !mapSet.has(name.slice(0, br))) continue
      const key = keyValue(name, named)
      if (key === undefined) continue
      const row = byKey.get(key) ?? {...scalar, [K]: key}
      row[AT + name.slice(0, br)] = value
      byKey.set(key, row)
    }
    return {scalar, cells: [...byKey.values()], views: []}
  }
  // A kernel witness's map cells, each at the key it names (the others at the map's constant).
  const mapsOf = (w: Record<string, number>): State['maps'] => {
    const out: State['maps'] = Object.fromEntries(mapNames.map(mp => [mp, new Map<number, number>()]))
    // (a name the model leaves out is 0, as the state's and the request's are read)
    const named: Record<string, number> = {...Object.fromEntries([...scalars, ...m.params, ...m.inputs].map(v => [v, 0])), ...w}
    for (const [name, value] of Object.entries(w)) {
      const br = name.indexOf('[')
      if (br < 0 || !name.endsWith(']') || !mapSet.has(name.slice(0, br))) continue
      const key = keyValue(name, named)
      if (key !== undefined) out[name.slice(0, br)]!.set(key, value)
    }
    return out
  }

  // A kernel witness's function values (a function the kernel knows by its facts alone: the model's own), the steps and
  // the views reading them where it names them and the interpreter's elsewhere, within f.
  const withFnsOf = <T>(w: Record<string, number>, f: () => T): T => {
    const fns = m.fns, saved: [string, Fn][] = [], named: Record<string, number> = {...Object.fromEntries([...scalars, ...m.params, ...m.inputs].map(v => [v, 0])), ...w}
    for (const [name, fn] of Object.entries(fns ?? {})) {
      if (fn.call || fn.recur) continue
      const table: Record<number, number> = {}
      for (const [c, v] of Object.entries(w)) if (c.startsWith(`${name}[`) && c.endsWith(']')) { const key = keyValue(c, named); if (key !== undefined) table[key] = v }
      if (Object.keys(table).length) { saved.push([name, fn]); fns![name] = {...fn, js: `(k) => (${JSON.stringify(table)})[k] ?? (${fn.js})(k)`} }
    }
    try { return f() } finally { for (const [name, fn] of saved) fns![name] = fn }
  }
  // A kernel witness's request: its inputs, and each map it carries at the cells the model names (a quorum).
  const requestOf = (w: Record<string, number>): Request => {
    const out: Request = Object.fromEntries(m.inputs.map(i => [i, w[i] ?? 0])), named: Record<string, number> = {...Object.fromEntries([...scalars, ...m.params, ...m.inputs].map(v => [v, 0])), ...w}
    for (const q of m.inputMaps ?? []) {
      const cells = new Map<number, number>()
      for (const [name, value] of Object.entries(w)) if (name.startsWith(`${q}[`) && name.endsWith(']')) { const key = keyValue(name, named); if (key !== undefined) cells.set(key, value) }
      out[q] = cells
    }
    return out
  }

  // --- Houdini on the runs' neighbors ----------------------------------------------------------------------------------
  const reflexTable = getActiveProofReflexTable()
  const reflexCandOn = reflexTable.enabled && reflexTable.candidateScale > 0 && reflexTable.candidateCap > 0
  const reflexBonusMemo = new WeakMap<Form, number>()
  const reflexBonus = (f: Form): number => {
    if (!reflexCandOn) return 0
    const hit = reflexBonusMemo.get(f)
    if (hit !== undefined) return hit
    const guardIsKeyNot = !!(f.guard && 'keyNot' in f.guard)
    const guardIsWritten = !!(f.guard && !('keyNot' in f.guard) && f.guard.hi === Infinity && f.guard.value === 1)
    const feat = classifyInferCandidate({
      coef: f.coef,
      d: f.d,
      cells: f.cells,
      ...(f.view !== undefined ? {viewArity: views[f.view]?.vars.length} : {}),
      hasGuard: !!f.guard,
      guardIsKeyNot,
      guardIsWritten,
      hasWhen: !!f.when,
      hasAlso: !!f.also?.length,
      hasNever: !!f.never?.length,
      hasNevers: !!f.nevers?.length,
      hasUnreachable: !!f.unreachable,
      ...(f.cube ? {cubeLen: f.cube.length} : {}),
      ...(f.mod ? {modDivisor: f.mod.k} : {}),
      ...(f.cong ? {congMod: f.cong.mod} : {}),
      isParamAt: idx => atoms[idx]?.param === true,
      isCellAt: idx => atoms[idx]?.cell === true,
    })
    const score = scoreCandidateFeatures(feat, reflexTable)
    reflexBonusMemo.set(f, score)
    return score
  }
  // (a map keyed by tuples is read at its tuples only: a form about every key reads it at one key, which no law can)
  const tupleMaps = new Set(Object.entries(m.relations ?? {}).filter(([, srt]) => srt.length > 1).map(([mp]) => mp))
  walk([m.step, m.assume ?? null, ...laws.map(l => l.holds)], o => { if (o.op === 'get' && (o.key as E | undefined)?.op === 'tup') tupleMaps.add(String(o.map)) })
  const plainKeyed = (f: Form) => f.view !== undefined || !atomsIn(f).some(i => atoms[i]!.cell && tupleMaps.has(atoms[i]!.parts[0]![0]))
  let alive = forms.filter(plainKeyed).sort((p, q) => (p.size - reflexBonus(p)) - (q.size - reflexBonus(q))).slice(0, maxCandidates)
  aliveCount = () => alive.length
  const ctis: Point[] = []
  // (a law about keys is evaluated at every tuple of the state's keys, as watch does: counted as that many evaluations)
  const lawful = (params: Env, st: State) => {
    const k = keysOf(4, st).length, cost = given.reduce((s, l) => s + (l.forall ? k ** (1 + (l.keys?.length ?? 0)) : 0), 0)
    // (a state whose laws' tuples cost more than a million evaluations is no sample: one such check took sharded_kv's whole
    // budget, five keys at 40 values)
    if (cost > 1e6) return false
    used.watched += given.length
    used.evals += cost
    try { return given.every(l => watch(m, run, l, params, 4).start(st)) } catch { return false }
  }
  // (none on a rule of relations: its moves change a cell at a tuple's code, and its laws are read at every tuple of the
  // codes a state holds, a power of them; the engine's small instance is where its samples are)
  // (the forms alive that a point breaks, each killed; a function of its own for the optimizing compilers: see shapeColumn)
  const breaks = (post: Point, killed: Set<Form>): boolean => {
    let broke = false
    for (const f of alive) if (!killed.has(f) && !holdsAt(f, post)) { killed.add(f); broke = true }
    return broke
  }
  const hasRelations = !!Object.keys(m.relations ?? {}).length
  const protoTune = getProtocolTuning(reflexTable)
  const houdiniShare = laws.some(l => l.keys?.length) ? protoTune.houdiniMultiKeyShare : 0.25
  const houdiniUntil = opts.cubes || relStep || hasRelations ? 0 : Math.min(until, now() + Math.max(250, (until - now()) * houdiniShare))
  for (let quiet = 0; samples.length && now() < houdiniUntil && !stop() && quiet < 3;) {
    const killed = new Set<Form>()
    for (let tries = 0; tries < 400 && now() < houdiniUntil && !stop(); tries++) {
      const base = samples[rand(samples.length)]!, scal = {...base.st.scalars}, maps = {...base.st.maps}
      for (let k = 0, moves = 1 + rand(2); k < moves; k++) {
        if (mapNames.length && rand(2) === 0) {
          const mp = mapNames[rand(mapNames.length)]!, ks = keysIn(base.st), key = ks.length && rand(3) ? ks[rand(ks.length)]! : rand(5)
          const cells = new Map(maps[mp] ?? []); cells.set(key, Math.max(0, cellOf(base.st, mp, key) + (rand(7) - 3))); maps[mp] = cells
        } else if (scalars.length) { const v = scalars[rand(scalars.length)]!; scal[v] = Math.max(0, scal[v]! + (rand(7) - 3)) }
      }
      const st: State = {...base.st, scalars: scal, maps}, pre = pointOf(base.params, st)
      if (!alive.every(f => killed.has(f) || holdsAt(f, pre)) || !lawful(base.params, st)) continue
      const input = randomInput(base.params, 4)
      let next: State
      try { if (!allowed(m, run, base.params, st, input)) continue; next = run.step(base.params, st, input) } catch { continue }
      const post = pointOf(base.params, next)
      const broke = breaks(post, killed)
      if (!broke && !lawful(base.params, next)) ctis.push(pre)
    }
    quiet = killed.size ? 0 : quiet + 1
    alive = alive.filter(f => !killed.has(f))
  }

  opts.progress?.('houdini', {alive: alive.length, ctis: ctis.length})
  trace('houdini', {alive: alive.length})

  // --- the kernel ----------------------------------------------------------------------------------------------------
  const lawOf = new Map<Form, Law>()
  const someOf = (f: Form): string[] => (!f.cong ? [] : f.coef.some(([i, c]) => atoms[i]!.int || c < 0) ? [someName(f), `${someName(f)}$neg`] : [someName(f)])
  const lawFor = (f: Form) => {
    let l = lawOf.get(f)
    // (about two keys: where the frame holds of them)
    const v = f.view !== undefined ? views[f.view]! : undefined
    if (!l) lawOf.set(f, (l = {name: textOf(f), holds: v ? substC(any(not(frameOf(f, v)), condOf(f)), defsOf(v)) : condOf(f), ...(f.cells ? {forall: KEY} : v ? {forall: v.vars[0]!, keys: [...v.vars.slice(1).filter((_, i) => !v.defs?.[i + 1]), ...freeOf(f, v)]} : {}), ...(f.cong ? {some: someOf(f)} : {})}))
    return l
  }
  const names = new Set(given.map(l => l.name))
  alive = alive.filter(f => !names.has(textOf(f)))
  let pool = alive.slice(), chosen: Form[] = []
  // (the enumeration's set, proven where the join found nothing: the answer, the search below not run)
  let enumProof: Verdict | undefined
  // (the ∃ law the engine's set proved with, its ghost's: reported in `found` with the cubes, so the verdict's laws prove
  // again as they are, and export to Lean)
  let enumSome: Law[] = []
  const goalName = (g: string) => g.replace(/ @[^@]*$/, '')
  let last: Verdict = first
  // Keep the original first verdict immutable; later candidate failures must
  // not replace its SAT/goal/witness provenance.
  const slow = Math.max(3000, ms / 10)
  // A point a form is false at; a cell form is judged only at rows that read every map it reads.
  const reads = (f: Form, r: Env) => f.coef.every(([i]) => !atoms[i]!.cell || atoms[i]!.parts.every(([q]) => AT + q in r))
  const falseAt = (f: Form, p: Point) => (f.cells ? p.cells.some(r => reads(f, r) && !holdsRow(f, r)) : !holdsRow(f, p.scalar))
  // (a remainder or a congruence only where no bound of the candidates rules the point out, before the counterexample's own forms:
  // false at half the states a run doesn't reach, it would otherwise be chosen first everywhere)
  const best = (p: Point, congs = false) => {
    let pickF: Form | undefined, score = -Infinity
    for (const f of pool) {
      if (chosen.includes(f) || !!(f.cong || f.mod) !== congs || !falseAt(f, p)) continue
      const s = ctis.reduce((k, c) => k + (falseAt(f, c) ? 1 : 0), 0) * 1000 - f.size + reflexBonus(f)
      if (s > score) (pickF = f, score = s)
    }
    return pickF
  }
  // A counterexample to induction no candidate rules out: forms false at it that every sample meets under a condition
  // it meets too (one value, or a sum or difference of two, at most a threshold: 0, ±1, or its own value there), the
  // choice (loc, say) at its value there as the guard. A condition no sample meets gives its negation instead. Only the
  // eight values most unusual at it are read (furthest past the samples in its guard, then the rarest there).
  const choiceMode = modes.find(mo => mo.choice && !atoms[mo.atom]!.cell)
  const condAtoms = plain.filter(i => !atoms[i]!.param && i !== choiceMode?.atom)
  const fromCti = (p: Point): Form[] => fromCti0(p).filter(plainKeyed)
  const fromCti0 = (p: Point): Form[] => {
    const end = Math.min(until, now() + Math.max(300, (until - now()) / 8))
    const sc = p.scalar, pv = (coef: [number, number][]) => { let v = 0; for (const [i, c] of coef) v += c * valueOf(atoms[i]!, sc); return v }
    const gv = choiceMode ? valueOf(atoms[choiceMode.atom]!, sc) : undefined
    const inGuard: number[] = []
    for (let j = 0; j < NS; j++) if (gv === undefined || valsS[choiceMode!.atom]![j] === gv) inGuard.push(j)
    const unusual = (i: number) => {
      const v = valueOf(atoms[i]!, sc)
      let lo = Infinity, hi = -Infinity, same = 0
      for (const j of inGuard) { const w = valsS[i]![j]!; if (w < lo) lo = w; if (w > hi) hi = w; if (w === v) same++ }
      return [Math.max(0, lo - v, v - hi), -same] as const
    }
    const focus = condAtoms.map(i => ({i, u: unusual(i)})).sort((a, b) => b.u[0] - a.u[0] || b.u[1] - a.u[1]).slice(0, 8).map(x => x.i)
    // Over the focus: one or two values with the magnitudes, three with ±1.
    const bodies: {coef: [number, number][]}[] = []
    const signed = (ks: number[]) => ks.flatMap(k => [k, -k])
    for (const [a, i] of focus.entries()) {
      bodies.push({coef: [[i, 1]]}, {coef: [[i, -1]]})
      for (const [b2, k] of focus.slice(a + 1).entries()) {
        for (const c1 of signed(mags)) for (const c2 of signed(mags)) if (gcd(c1, c2) === 1) bodies.push({coef: [[i, c1], [k, c2]]})
        for (const q of focus.slice(a + b2 + 2)) for (const c1 of [1, -1]) for (const c2 of [1, -1]) for (const c3 of [1, -1]) bodies.push({coef: [[i, c1], [k, c2], [q, c3]]})
      }
    }
    const conds: [number, number][][] = []
    for (const [a, i] of focus.entries()) {
      conds.push([[i, 1]], [[i, -1]])
      for (const k of focus.slice(a + 1)) conds.push([[i, 1], [k, -1]], [[i, -1], [k, 1]], [[i, 1], [k, 1]])
    }
    const out: Form[] = [], guard = choiceMode ? {atom: choiceMode.atom, value: gv!} : undefined
    for (const coef of conds) {
      const here = pv(coef)
      for (const d of [...new Set([here, 0, 1, -1])].filter(d => here <= d)) {
        if (now() > end || stop()) break
        const rows: number[] = []
        used.rows += inGuard.length
        for (const j of inGuard) if (at(coef, valsS, j) <= d) rows.push(j)
        const when = {coef, d}, base = sizeOf(coef) + 80
        if (!rows.length) { out.push({coef: coef.map(([i, c]) => [i, -c]), d: -d - 1, cells: false, ...(guard ? {guard} : {}), size: base}); continue }
        const stride = Math.max(1, Math.ceil(rows.length / 600))
        for (const [q, sh] of bodies.entries()) {
          if (q % 256 === 0 && (now() > end || stop())) break
          const v = pv(sh.coef)
          used.rows += Math.ceil(rows.length / stride)
          let most = -Infinity, ok = true
          for (let t = 0; t < rows.length; t += stride) { const w = at(sh.coef, valsS, rows[t]!); if (w >= v) { ok = false; break } if (w > most) most = w }
          if (ok && Number.isFinite(most)) out.push({coef: sh.coef, d: most, cells: false, ...(guard ? {guard} : {}), when, size: base + sizeOf(sh.coef)})
        }
      }
    }
    // A stride may skip a sample that breaks a form: each is checked again at every sample in its guard.
    return out.sort((x, y) => x.size - y.size).slice(0, 2000).filter(f => inGuard.every(j => holdsRow(f, rowsS[j]!))).slice(0, 400)
  }

  // --- the join: an inductive invariant from the samples' hull (experiment: GDP_JOIN=1) -------------------------------------
  // Per value of the choice (loc), the affine hull of the samples there (its equalities, exact) and the largest value of
  // each direction (each value up and down, and pairs of them where there are few); the kernel's counterexample to the
  // induction of them all, replayed, is a state they allow whose successor they don't: it is joined in (the hull grows to
  // hold it, a bound rises to the next of the rule's constants, past three rises a bound is dropped), and so are the
  // states short walks from it reach, until the kernel proves them inductive. The caller's laws are then proven with
  // them assumed, and what their proofs read (and what those read, in turn) is the answer.
  const pool0 = pool.slice(), ctis0 = ctis.length
  if (joinOn && NS) try {
    // (a rule of relations: no round of the join, whose hulls and bounds state no law of a relation's tuples; the engine's)
    const noJoin = opts.join === 0 || hasRelations
    const jT0 = countedSearchNow()
    let jUntil = Math.min(until, now() + (until - now()) * (noJoin ? 0 : opts.join ?? joinShare))
    // The control state: the choice (loc) and, where they are few, the yes/nos (a program counter in bits), each of its
    // values reached a part of its own.
    const jChoice = modes.find(mo => mo.choice && !atoms[mo.atom]!.cell), bits = modes.filter(mo => mo.bool && !atoms[mo.atom]!.cell && !atoms[mo.atom]!.param)
    const locsReached = jChoice ? new Set(valsS[jChoice.atom]!).size : 1
    const keyModes = [...(jChoice ? [jChoice] : []), ...(bits.length && bits.length <= joinBits && locsReached * 2 ** bits.length <= joinKeys ? bits : [])]
    // Beside them, on demand (`refine`, below), the levels the rule's own comparisons with a constant cut a value into
    // (Ts ≤ 1 or past it, inflight 0 or more, a yes/no param): a value's level is a control value as a choice's is, the
    // value itself still a coordinate. The conditions read: the assumption, the step's terms and flags, the laws and the
    // step laws; a cut the runs' values all fall on one side of splits no samples and is left out.
    type Ctl = {atom: number, cuts: number[], top: number}
    const stepConds = stepLaws.flatMap(sl => [sl.then, ...(sl.when === undefined ? [] : Array.isArray(sl.when) ? sl.when : [sl.when])])
    const read = new Set([...laws.map(l => l.holds), ...stepConds].flatMap(c => [...JSON.stringify(c).matchAll(/"name":"([^"]+)"/g)].map(q => q[1]!)))
    const levelsOf = (cand: number[], vals: Float64Array[]): Ctl[] => {
      const cutsOf = new Map<number, Set<number>>()
      for (const {coef, d} of comparisons(m, laws, atoms, cand, stepConds)) {
        if (coef.length !== 1) continue
        const [i, c] = coef[0]!, t = c > 0 ? Math.floor(d / c) : Math.ceil(-d / -c) - 1
        if (t >= 0 && Number.isSafeInteger(t)) { if (!cutsOf.has(i)) cutsOf.set(i, new Set()); cutsOf.get(i)!.add(t) }
      }
      const name = (i: number) => (atoms[i]!.cell ? atoms[i]!.parts[0]![0] : atoms[i]!.name)
      const order = [...cutsOf.keys()].sort((a, b) => Number(read.has(name(b))) - Number(read.has(name(a))) || cutsOf.get(a)!.size - cutsOf.get(b)!.size)
      return (env.GDP_JOIN_LEVELS === '0' ? [] : order).flatMap(i => {
        const vs = vals[i]!, cuts = [...cutsOf.get(i)!].filter(t => vs.some(v => v <= t) && vs.some(v => v > t)).sort((a, b) => a - b)
        return cuts.length ? [{atom: i, cuts, top: Infinity}] : []
      })
    }
    const levelOf = (c: Ctl, v: number) => { let k = 0; while (k < c.cuts.length && c.cuts[k]! < v) k++; return k }
    const atOf = (c: Ctl, level: number): At => {
      const lo = level === 0 ? 0 : c.cuts[level - 1]! + 1, hi = level === c.cuts.length ? c.top : c.cuts[level]!
      return lo === hi ? {atom: c.atom, value: lo} : {atom: c.atom, value: lo, hi}
    }
    // The pairs: where the rule composes two keys into one (Link[N·a + b] beside Known[a], Known[b]), the cells at two
    // keys x and y and at N·x + y, a row per two keys a state holds (or the parts of a composed key it holds, or a fresh
    // one) that the frame (the assumption's of a and b) allows: their forms laws at every two keys.
    // Where no key is composed but a caller's law is about several keys (two counted approvals by distinct reviewers, two
    // holders of one lock), the same space over two distinct keys x ≠ y: the cells at x and at y (`n` 0, no third place).
    const pairing = mapNames.length ? pairingOf(m) ?? ([...laws, ...stepLaws].some(l => l.keys?.length) ? {n: 0, c: 0, frame: not(same(x(KEY), x(KEY2)))} : undefined) : undefined
    const cellLevels = !noJoin && pairing ? levelsOf(cellAtoms.filter(i => !atoms[i]!.int), valsK) : []
    // A view's atoms (each map at each place it is read at there) and rows: each assignment of its keys to keys a state
    // holds (by sort: the keys of the maps read at the key's place, the parts of composed keys there, and a fresh one;
    // per key at most `per`), the frame met, each map's cell at each of its places.
    // The join's rows of a space of keys (the cells, a view): rows alike but for their keys once, up to 6,000. The hull
    // and the levels read only which rows there are, so the cap holds as many of the samples' kinds of rows as it can.
    const distinctRows = (rowsOf: (params: Env, st: State) => Env[]): Env[] => {
      const rows: Env[] = [], seen = new Set<string>(), fresh = (r: Env) => { let t = ''; for (const q in r) if (q !== K) t += `${r[q]},`; return !seen.has(t) && !!seen.add(t) }
      for (const s2 of samples) { if (rows.length > 6000) break; rows.push(...rowsOf(s2.params, s2.st).filter(fresh)) }
      return rows
    }
    // (a relation projected: each state's tuples decoded once)
    const tuplesOf = new WeakMap<State, Map<string, number[][]>>()
    const projected = (st: State, pj: Proj, want: number[]): number => {
      let by = tuplesOf.get(st)
      if (!by) tuplesOf.set(st, (by = new Map()))
      let ts = by.get(pj.mp)
      if (!ts) { ts = []; for (const [k, c] of st.maps[pj.mp] ?? []) if (c >= 1) ts.push(tupleOf(k, pj.n)); by.set(pj.mp, ts) }
      return ts.some(t => want.every((w, i) => w < 0 || t[i] === w)) ? 1 : 0
    }
    const addView = (v: Omit<View, 'atoms' | 'rows' | 'rowsOf'>, mapsAt: string[][], valuesOf2: (st: State) => number[][], per: number, extra: {name: string, term: E}[] = [], product = false) => {
      const vi = views.length, va: number[] = []
      // (`extra`: values of its keys that are atoms too, a key or a function of one: e ≤ Ep[a], idn(x) < idn(y))
      extra.forEach((t, j) => { va.push(atoms.length); atoms.push({name: t.name, parts: [[`$x${vi}:${j}`, 1]], param: false, int: false, cell: false, term: t.term, view: vi}) })
      mapsAt.forEach((mps, place) => {
        for (const i of cellAtoms) {
          const a = atoms[i]!
          if (!mps.includes(a.parts[0]![0])) continue
          va.push(atoms.length)
          atoms.push({name: `${a.parts[0]![0]}[${viewText(v as View, showE(v.places[place]!))}]`, parts: a.parts.map(([q, sg]) => [`${AT}${AT}${q}${AT}${vi}:${place}`, sg] as [string, 1 | -1]), param: false, int: a.int, cell: false, place, view: vi})
        }
      })
      const compiled = {defs: (v.defs ?? []).map(d => (d ? compileE(d, m) : undefined)), frame: compileC(v.frame, m), places: v.places.map((p, i) => (v.proj?.[i] ? () => 0 : compileE(p, m))), extra: extra.map(t => compileE(t.term, m)),
        xs: extra.map((_, j) => `$x${vi}:${j}`), qs: mapsAt.map((mps, place) => mps.map(mp => `${AT}${AT}${mp}${AT}${vi}:${place}`))}
      const rowsOf = (params: Env, st: State, full = false): Env[] => {
        // (`per` values a key; the engine's views (`product`) at most per^keys rows a state, 64 at least, the fewer-valued
        // sorts' keys taking all of theirs and the cut on the most-valued: a sort's values past a few are still read where
        // another sort has few; a model's state, every row up to 1024, so that its diagram is read at the keys it names)
        const all2 = valuesOf2(st).map(vs => (named.has(st) ? vs.slice(0, -1) : vs)), lens = all2.map(vs => (product ? vs.length : Math.min(per, vs.length))), most = !product || full ? Infinity : named.has(st) ? 1024 : Math.max(64, per ** all2.length)
        for (let size = lens.reduce((a, b) => a * b, 1); size > most;) { const i = lens.indexOf(Math.max(...lens)); if (lens[i]! <= 1) break; size = size / lens[i]! * (lens[i]! - 1); lens[i]!-- }
        const cand = all2.map((vs, i) => vs.slice(0, lens[i])), out: Env[] = []
        // (the frame, places and extra terms compiled once a view (`compiled`); one env the keys are set in, as each
        // assignment's own copy was: a level reads only the keys above it)
        const go = (i: number, env: Env): void => {
          checkWorkEndpoint('inference view bindings')
          if (i === v.vars.length) {
            try { if (!compiled.frame(env, st)) return } catch { return }
            const row: Env = {...params, ...st.scalars}, cells: [string, string, number][] = []
            row[K] = env[v.vars[0]!]!
            compiled.extra.forEach((f, j) => { try { row[compiled.xs[j]!] = f(env, st) } catch { row[compiled.xs[j]!] = 0 } })
            mapsAt.forEach((mps, place) => { const pj = v.proj?.[place]; if (pj) { const q = compiled.qs[place]![0]!, val = projected(st, pj, pj.at.map(k => (k < 0 ? -1 : env[v.vars[k]!]!))); row[q] = val; if (!val) cells.push([q, pj.mp, -1]); return }
              const key = compiled.places[place]!(env, st); mps.forEach((mp, h) => { const q = compiled.qs[place]![h]!; row[q] = cellOf(st, mp, key); cells.push([q, mp, key]) }) })
            used.erows++
            out.push(mark(withTerms(row, st), st, cells))
            return
          }
          const def = compiled.defs[i]
          if (def) { try { env[v.vars[i]!] = def(env, st) } catch { return } go(i + 1, env); return }
          for (const k2 of cand[i]!) { env[v.vars[i]!] = k2; go(i + 1, env) }
        }
        go(0, {...params, ...st.scalars})
        return out
      }
      // (an engine view's rows are read off the small states where it is enumerated, not kept here)
      views.push({...v, atoms: va, rows: product ? [] : distinctRows(rowsOf), rowsOf})
    }
    // The pairs: where the rule composes two keys into one (Link[N·a + b] beside Known[a], Known[b]), the cells at two
    // keys x and y and at N·x + y, a row per two keys a state holds (or the parts of a composed key it holds, or a fresh
    // one) that the frame (the assumption's of a and b) allows: their forms laws at every two keys.
    // Where no key is composed but a caller's law is about several keys (two counted approvals by distinct reviewers, two
    // holders of one lock), the same space over two distinct keys x ≠ y: the cells at x and at y (`n` 0, no third place).
    const callerLaws = [...laws, ...stepLaws.map(sl => ({name: sl.name, holds: sl.then, ...(sl.forall ? {forall: sl.forall} : {}), ...(sl.keys ? {keys: sl.keys} : {})}) as Law)]
    const sorts = mapNames.length ? keySorts(m, callerLaws, pairing) : undefined
    // (the maps keyed by tuples are read at their tuples, in the engine's views alone)
    const flat = mapNames.filter(mp => !sorts?.tupled.has(mp))
    if (!noJoin && pairing && flat.length) {
      const P = pairing, composed = plus(times(P.n, x(KEY)), x(KEY2)), places = P.n ? [x(KEY), x(KEY2), P.c ? plus(composed, n(P.c)) : composed] : [x(KEY), x(KEY2)]
      // (by sort, where the rule composes: a row's maps at x, a column's at y, the composed maps at the composed key)
      const sorted = P.n && sorts ? [sorts.plainMaps(sorts.find('hi')), sorts.plainMaps(sorts.find('lo')), sorts.composedMaps] : undefined
      const held = (st: State) => {
        const ks = new Set<number>()
        for (const mp of flat) for (const k of st.maps[mp]?.keys() ?? []) { ks.add(k); if (P.n && k >= P.c) { ks.add(Math.floor((k - P.c) / P.n)); ks.add((k - P.c) % P.n) } }
        const xs = [...ks, ks.size ? Math.max(...ks) + 1 : 0]
        return [xs, xs]
      }
      addView({vars: [KEY, KEY2], names: ['x', 'y'], places, covers: P.n ? [[0], [1], [0, 1]] : [[0], [1]], frame: P.frame, need: P.n ? 1 : 2, printable: !P.n}, sorted ?? places.map(() => flat), held, 24)
    }
    // A view of each caller's law about several keys that the pairs don't hold (three keys: two holders of a lock and
    // the lock; two keys of one sort where the pairs relate two sorts): its keys, each of the sort its reads give it
    // (keySorts: a sort is the places a key is read at, the rule's keys read alike as one), its places the composed keys
    // its reads name and each map read at a plain key of a key's sort, its frame its own guards on its keys and the keys
    // of one sort distinct.
    if (!noJoin && sorts) {
      const seen = new Set<string>()
      for (const l of callerLaws) {
        const bound = l.forall ? [l.forall, ...(l.keys ?? [])] : []
        if (!bound.length || bound.length > 4) continue
        const shape = sorts.shape(l, bound)
        if (!shape) continue
        const reads = (g: C) => bound.filter(b2 => JSON.stringify(g).includes(`"name":"${b2}"`)), moving = shape.guards.some((g: C) => sorts.moving(g, bound))
        // A key's domain that moves (its guards that read no other key but the state or params: k < size, j < next): a
        // view of that key alone, the cells of its sort at it where the domain holds (the cells' space reads every key a
        // state holds, a map written at every key holding its value past the domain too).
        for (const b2 of bound) {
          const dom = shape.guards.filter((g: C) => reads(g).length === 1 && reads(g)[0] === b2 && sorts.moving(g, bound)), mps = sorts.plainMaps(sorts.sortOf(l, b2))
          if (!dom.length || !mps.length) continue
          const frame = all(...dom.map((g: C) => substC(g, {vars: {[b2]: x(KEY)}, maps: {}, flags: {}}))), sig = JSON.stringify([sorts.sortOf(l, b2), frame])
          if (seen.has(sig)) continue
          seen.add(sig)
          addView({vars: [KEY], names: ['x'], places: [x(KEY)], covers: [[0]], frame, need: 1, printable: true}, [mps], st => [sorts.valuesAt(st, sorts.sortOf(l, b2))], 64)
        }
        // (two keys the pairs already relate: a row and a column of the composed key, or two plain keys where no domain
        // of the law's moves)
        if (bound.length < 2 || (bound.length === 2 && pairing && ((!pairing.n && !moving) || (shape.composites.length === 1 && sorts.sortOf(l, bound[0]!) !== sorts.sortOf(l, bound[1]!))))) continue
        const vars = bound.map((_, i) => (i ? `key${i + 1}$found` : KEY)), ren = Object.fromEntries(bound.map((b2, i) => [b2, x(vars[i]!)]))
        const places: E[] = [], mapsAt: string[][] = [], covers: number[][] = []
        for (const [a2, b2] of shape.composites) { places.push(sorts.compose(ren[a2]!, ren[b2]!)); mapsAt.push(sorts.composedMaps); covers.push([bound.indexOf(a2), bound.indexOf(b2)]) }
        bound.forEach((b2, i) => { const mps = sorts.plainMaps(sorts.sortOf(l, b2)); if (mps.length) { places.push(x(vars[i]!)); mapsAt.push(mps); covers.push([i]) } })
        const distinct = bound.flatMap((b2, i) => bound.slice(i + 1).flatMap((c2, j) => (sorts.sortOf(l, b2) === sorts.sortOf(l, c2) ? [not(same(x(vars[i]!), x(vars[i + 1 + j]!)))] : [])))
        const frame = all(...shape.guards.map((g: C) => substC(g, {vars: ren, maps: {}, flags: {}})), ...distinct)
        const sig = JSON.stringify([bound.map(b2 => sorts.sortOf(l, b2)), covers, mapsAt, frame])
        if (seen.has(sig) || !places.length) continue
        seen.add(sig)
        const per = Math.max(2, Math.floor(64 ** (1 / bound.length)))
        // (printed where its places are its two keys, x and y)
        const printable = bound.length === 2 && places.length === 2 && places.every((p2, i) => p2.op === 'var' && p2.name === vars[i])
        addView({vars, names: ['x', 'y', 'z', 'w'].slice(0, bound.length), places, covers, frame, need: bound.length, printable}, mapsAt,
          st => bound.map(b2 => sorts.valuesAt(st, sorts.sortOf(l, b2))), per)
      }
    }
    // The directions over some values: each value up and down, pairs of them where there are few, the rule's own
    // comparisons over the state (a guard, the query's condition) and the laws' preimages, each both ways.
    const directions = (cs: number[]): [number, number][][] => {
      const out: [number, number][][] = []
      for (const i of cs) out.push([[i, 1]], [[i, -1]])
      if (cs.length <= joinPairs) for (const [a2, i] of cs.entries()) for (const j of cs.slice(a2 + 1)) for (const [c1, c2] of [[1, 1], [1, -1], [-1, 1], [-1, -1]] as const) out.push([[i, c1], [j, c2]])
      const known = new Set(out.map(t => JSON.stringify(t))), pre = preimages(m, laws, stepLaws, atoms, cs)
      for (const {coef} of [...comparisons(m, laws, atoms, cs), ...pre]) if (coef.length > 1) for (const u of coef[0]![1] > 0 ? [coef, coef.map(([i, c]) => [i, -c] as [number, number])] : []) {
        const k2 = JSON.stringify(u)
        if (!known.has(k2) && out.length < 2 * cs.length + 4 * joinPairs * joinPairs + 64) { known.add(k2); out.push(u) }
      }
      return out
    }
    // Widening with thresholds: a bound a counterexample breaks rises to the next of the rule's constants (their sums and
    // products the first time, the constants alone after), and past that it is dropped.
    const fine = bounds, coarse = [...new Set([0, ...consts.flatMap(k => [k, -k])])].sort((p2, q2) => p2 - q2)
    type Group = {eqs: bigint[][], hi: number[], raised: number[]}
    const normal = (e: bigint[]) => { let g2 = 0n; for (const x2 of e) g2 = bgcd(g2, x2); if (g2 > 1n) for (let k = 0; k < e.length; k++) e[k]! /= g2; const lead = e.find(x2 => x2 !== 0n); if (lead !== undefined && lead < 0n) for (let k = 0; k < e.length; k++) e[k] = -e[k]!; return e }
    const dirValue = (t: [number, number][], vs: Float64Array | number[]) => { observeCubeTest(); let v = 0; for (const [i, c] of t) v += c * vs[i]!; return v }
    let joins = 0, neversBroken = 0
    // A space of the join: the states (one row each, the scalars), or, for a rule with maps, the cells at a key (a row per
    // key a state's maps hold and a fresh one: the scalars and that key's cells), its control state, its coordinates
    // and directions, and per control state the hull and the bounds. A space's forms are laws of the state, or, of the
    // cells, laws at every key (those that read a cell; the others are the states' space's).
    const space = (kind: 'state' | 'cells' | number) => {
      const cells = kind === 'cells', view = typeof kind === 'number' ? views[kind]! : undefined
      const ctl: Ctl[] = keyModes.map(mo => ({atom: mo.atom, cuts: mo.values.slice(0, -1), top: mo.values.at(-1)!}))
      const exactAtoms = new Set(keyModes.map(mo => mo.atom)), own = cells ? [...plain, ...cellAtoms] : view ? [...plain, ...view.atoms] : plain
      // (a pair's cells take their map's cells' levels)
      const levelable = view ? cellLevels.flatMap(c => view.atoms.filter(i => atoms[i]!.parts[0]![0].slice(2, atoms[i]!.parts[0]![0].lastIndexOf(AT)) === atoms[c.atom]!.parts[0]![0]).map(i => ({...c, atom: i})))
        : levelsOf(own.filter(i => !exactAtoms.has(i) && !atoms[i]!.int && (!cells || atoms[i]!.cell)), cells ? valsK : valsS)
      const coords = own.filter(i => !exactAtoms.has(i)), CN = coords.length, dirs = directions(coords)
      const groups = new Map<string, Group>()
      let keyAtoms = ctl.map(c => c.atom)
      const residual = (e: bigint[], vs: Float64Array | number[]) => { observeCubeTest(); let r = e[CN]!; for (let k = 0; k < CN; k++) if (e[k]) r += e[k]! * BigInt(vs[coords[k]!]!); return r }
      const join = (g: string, vs: Float64Array | number[], widen: boolean, into = groups) => {
        let grp = into.get(g)
        if (!grp) {
          grp = {eqs: coords.map((i, k) => { const e = Array.from({length: CN + 1}, () => 0n); e[k] = 1n; e[CN] = -BigInt(vs[i]!); return e }), hi: dirs.map(t => dirValue(t, vs)), raised: dirs.map(() => 0)}
          into.set(g, grp); return
        }
        const rs = grp.eqs.map(e => residual(e, vs)), nz = rs.flatMap((r, k) => (r !== 0n ? [k] : []))
        if (nz.length) {
          const piv = nz.reduce((p2, k) => (grp!.eqs[k]!.filter(x2 => x2 !== 0n).length < grp!.eqs[p2]!.filter(x2 => x2 !== 0n).length ? k : p2)), pe = grp.eqs[piv]!, pr = rs[piv]!
          for (const k of nz) if (k !== piv) grp.eqs[k] = normal(grp.eqs[k]!.map((x2, q2) => pr * x2 - rs[k]! * pe[q2]!))
          grp.eqs.splice(piv, 1)
        }
        dirs.forEach((t, k) => {
          const v = dirValue(t, vs)
          if (v <= grp!.hi[k]!) return
          if (!widen) { grp!.hi[k] = v; return }
          const n2 = ++grp!.raised[k]!, up = (n2 === 1 ? fine : coarse).find(b2 => b2 >= v)
          grp!.hi[k] = n2 > joinRaises || up === undefined ? Infinity : up
        })
        joins++
      }
      // an equality of the hull that is a form: at most joinSparse values, small coefficients
      const emitted = (e: bigint[]) => { let nz = 0; for (let k = 0; k < CN; k++) if (e[k]) { nz++; if (e[k]! > BigInt(joinCoef) || e[k]! < -BigInt(joinCoef)) return false } return nz > 0 && nz <= joinSparse && Number.isSafeInteger(Number(e[CN]!)) }
      const keyOf = (vs: Float64Array | number[]) => ctl.map(c => levelOf(c, vs[c.atom]!)).join(',')
      const combosOf = () => ctl.reduce<number[][]>((acc, c) => acc.flatMap(k2 => c.cuts.concat(0).map((_, lv) => [...k2, lv])), [[]])
      let combos = combosOf()
      // a control value by its level (as the keys hold it) as the values it stands for
      const atLevel = (a: At): At => atOf(ctl[keyAtoms.indexOf(a.atom)]!, a.value)
      // a point's rows in this space
      const vecs = (p: Point): Float64Array[] => (cells ? p.cells.map(valuesOf) : view ? (p.views[kind as number] ?? []).map(valuesOf) : [valuesOf(p.scalar)])
      const add = (p: Point, widen: boolean) => { for (const v of vecs(p)) join(keyOf(v), v, widen) }
      const rows = (cells ? distinctRows(cellRows) : view ? view.rows : rowsS).map(valuesOf)
      for (const v of rows) join(keyOf(v), v, false)
      opts.progress?.('join start', {space: kind, control: ctl.map(c => `${nameOf(c.atom)}:${c.cuts.join('/')}`).join(' '), groups: groups.size, dirs: dirs.length, coords: CN})
      // The control states no state reached, as fewer and smaller cubes (a program counter in bits: Spacer's clauses there
      // read two or three of its bits): each cube's values dropped one at a time, the yes/nos first, while it holds at no
      // control state reached, then the cubes another cube's values include left out. Together they say what the cubes
      // of every value say (the control state is one reached), but a goal reads fewer of them, and each of them less.
      const primes = (nev: At[][]): At[][] => {
        const reachedKeys = [...groups.keys()].map(k2 => k2.split(',').map(Number))
        const holdsAtSome = (c: At[]) => reachedKeys.some(vs => c.every(a => vs[keyAtoms.indexOf(a.atom)] === a.value))
        const out: At[][] = []
        for (const ats of nev) {
          let c = ats
          for (const a of [...ats.slice(1), ats[0]!]) {
            if (c.length <= 1) break
            const fewer = c.filter(b2 => b2 !== a)
            if (!holdsAtSome(fewer)) c = fewer
          }
          out.push(c)
        }
        const key2 = (c: At[]) => c.map(a => `${a.atom}=${a.value}`).sort().join('&')
        const uniq = [...new Map(out.map(c => [key2(c), c])).values()].sort((a, b) => a.length - b.length)
        return uniq.filter((c, i) => !uniq.slice(0, i).some(d => d.every(a => c.some(b2 => b2.atom === a.atom && b2.value === a.value))))
      }
      const forms = (push: (f: Form) => void) => {
        // (of the cells: only what reads one)
        // (over two plain keys, a form that reads one of them alone is the cells' form, which every key's instance covers)
        const keep = (f: Form) => {
          const read = atomsIn(f)
          const covered = new Set(read.flatMap(i => (atoms[i]!.place !== undefined ? view!.covers[atoms[i]!.place!]! : [])))
          if (kind === 'state' || (view ? covered.size >= view.need : read.some(i => atoms[i]!.cell))) push(view ? {...f, view: kind as number} : f)
        }
        // (a choice's value no state reached: one form, whatever the yes/nos; the control states no state reached, one form
        // for all, where there are several: each alone needs the others to be inductive, a goal each where one does)
        const reachedFirst = new Set([...groups.keys()].map(k2 => k2.split(',')[0])), nev: At[][] = []
        for (const combo of combos) {
          if (combo.length > 1 && !reachedFirst.has(String(combo[0]))) { if (combo.slice(1).every(v => v === 0)) nev.push([{atom: keyAtoms[0]!, value: combo[0]!}]); continue }
          const lv = combo.map((value, k) => ({atom: keyAtoms[k]!, value})), ats = lv.map(atLevel), grp = groups.get(combo.join(','))
          const guard = ats.length ? {guard: ats[0]!, ...(ats.length > 1 ? {also: ats.slice(1)} : {})} : {}
          if (!grp) { if (lv.length) nev.push(lv); continue }
          for (const e of grp.eqs) {
            if (!emitted(e)) continue
            const coef: [number, number][] = []
            for (let k = 0; k < CN; k++) if (e[k]) coef.push([coords[k]!, Number(e[k]!)])
            const d = -Number(e[CN]!)
            keep({coef, d, cells, ...guard, size: 0}); keep({coef: coef.map(([i, c]) => [i, -c]), d: -d, cells, ...guard, size: 0})
          }
          dirs.forEach((t, k) => {
            const hi = grp.hi[k]!
            if (!Number.isFinite(hi)) return
            // constant on the hull (the equalities say it), or a yes/no's own range
            const neg = dirs.findIndex(u => u.length === t.length && u.every(([i, c], q2) => i === t[q2]![0] && c === -t[q2]![1]))
            if (neg >= 0 && grp.hi[neg] === -hi) return
            if (t.length === 1 && modeOf(t[0]![0])?.bool && (t[0]![1] > 0 ? hi >= 1 : hi >= 0)) return
            keep({coef: t, d: hi, cells, ...guard, size: 0})
          })
        }
        // (once broken, each its own form from then on, so that a state joined in changes only the forms that
        // read its own control state, not every proof that read them all)
        if (nev.length > 1 && joinNevers && neversBroken < joinNeversBreaks) keep({coef: [], d: 0, cells, nevers: nev.map(c => c.map(atLevel)), size: 1})
        else for (const lvs of joinPrime ? primes(nev) : nev) { const ats = lvs.map(atLevel); keep({coef: [], d: 0, cells, ...(ats.length > 1 ? {never: ats} : {unreachable: ats[0]!}), size: 1}) }
      }
      // The control refined on demand (as CEGAR refines its predicates, here read off the rule): a counterexample to a
      // caller's law that the set allows and nothing rules out lies among the samples of its control state. A level of a
      // value the rule compares with a constant whose part of those samples and of the states joined in leaves it out
      // (past its hull or a bound, or with no state there at all) becomes a control value, and every state is joined
      // again: of those, the one that leaves out the most of the last counterexamples, then the one of fewest levels;
      // within joinKeys control states.
      // (2: left out with no state at its level, or by a form that reads what the laws read; 1: by another form; 0: not)
      const lawCoord = coords.map(i => read.has(atoms[i]!.cell ? atoms[i]!.parts[0]![0] : atoms[i]!.name))
      const lawDir = dirs.map(t => t.some(([i]) => lawCoord[coords.indexOf(i)]))
      const outOf = (c: Ctl, p: Point, all: Float64Array[]): number => Math.max(0, ...vecs(p).map(pv => {
        const key = keyOf(pv), side = all.filter(v => keyOf(v) === key && levelOf(c, v[c.atom]!) === levelOf(c, pv[c.atom]!))
        used.rows += all.length
        if (!side.length) return 2
        const tmp = new Map<string, Group>()
        for (const v of side) join('', v, false, tmp)
        const grp = tmp.get('')!
        let out = 0
        for (const e of grp.eqs) if (emitted(e) && residual(e, pv) !== 0n) out = Math.max(out, e.some((x2, k) => k < CN && x2 !== 0n && lawCoord[k]) ? 2 : 1)
        dirs.forEach((t, k) => { if (dirValue(t, pv) > grp.hi[k]!) out = Math.max(out, lawDir[k] ? 2 : 1) })
        return out
      }))
      const scored: string[] = []
      // (the samples' states alone: the states joined in are successors of states the coarser control allowed, which
      // the finer may not; the join starts again from the samples)
      const refine = (recent: Point[]): boolean => {
        scored.length = 0
        const all = rows
        let pick: Ctl | undefined, score = 0
        for (const c of levelable) {
          if (keyAtoms.includes(c.atom) || combos.length * (c.cuts.length + 1) > joinKeys) continue
          const first = outOf(c, recent[0]!, all)
          if (!first) continue
          const sc = recent.slice(1).reduce((k, q) => k + outOf(c, q, all), first) * 100 - c.cuts.length
          scored.push(`${nameOf(c.atom)}:${sc}`)
          if (sc > score) (pick = c, score = sc)
        }
        if (!pick) return false
        ctl.push(pick); keyAtoms = ctl.map(c2 => c2.atom); combos = combosOf()
        groups.clear()
        for (const v of all) join(keyOf(v), v, false)
        return true
      }
      // More directions (a form's own preimage), each bounded per control state by the states there, kept only where they
      // leave the point out (the bounds already there, widened or not, as they were).
      const deepen = (more: Rel[], reached: Point[], p: Point): boolean => {
        const known = new Set(dirs.map(t => JSON.stringify(t))), fresh = more.flatMap(r => [r.coef, r.coef.map(([i, c]) => [i, -c] as [number, number])]).filter(t => !known.has(JSON.stringify(t)) && t.every(([i]) => coords.includes(i)))
        if (!fresh.length) return false
        const his = new Map<string, number[]>()
        for (const v of [...rows, ...reached.flatMap(vecs)]) {
          const g = keyOf(v), h = his.get(g) ?? fresh.map(() => -Infinity)
          fresh.forEach((t, k) => { h[k] = Math.max(h[k]!, dirValue(t, v)) })
          his.set(g, h)
        }
        used.rows += rows.length
        if (!vecs(p).some(v => { const h = his.get(keyOf(v)); return !h || fresh.some((t, k) => dirValue(t, v) > h[k]!) })) return false
        dirs.push(...fresh); lawDir.push(...fresh.map(t => t.some(([i]) => lawCoord[coords.indexOf(i)])))
        for (const [g, grp] of groups) { const h = his.get(g) ?? fresh.map(() => -Infinity); grp.hi.push(...h); grp.raised.push(...fresh.map(() => 0)) }
        return true
      }
      return {cells, add, forms, refine, deepen, coords, control: () => `${ctl.map(c => nameOf(c.atom)).join(' ')} (${scored.join(' ')})`, groups}
    }
    const spaces = noJoin ? [] : [space('state'), ...(mapNames.length && cellAtoms.length ? [space('cells')] : []), ...views.flatMap((v, i) => (v.rows.length ? [space(i)] : []))]
    const formsNow = (): Form[] => {
      const out: Form[] = [], seenT = new Set<string>()
      const push = (f: Form) => { const t = textOf(f); if (!seenT.has(t) && !names.has(t)) { seenT.add(t); out.push(f) } }
      for (const sp of spaces) sp.forms(push)
      return out
    }
    let rounds = 0, why = '', set: Form[] = []
    const params0: Env = {}
    // Beside the hull, forms of the candidates' that rule out a counterexample to the caller's laws (a state the set
    // allows whose successor breaks one): Houdini's, dropped when a counterexample's successor breaks them.
    const extras: Form[] = [], negs: Point[] = [], reached: Point[] = []
    let tried = 0
    // A caller's law broken after a step, or a step law by the step (`pre` and `input` its own).
    const breaks = (params: Env, st: State, pre?: State, input?: Request) => laws.some(l => { try { return !evalC(l.holds, params, st, m) } catch { return true } })
      || (!!pre && !!input && stepLaws.some(sl => { try { return !watch(m, run, sl, params, 4).step(pre, input, st) } catch { return true } }))
    // A request the rule allows at a state, found by the kernel (a model of the assumption there), some inputs fixed at
    // random first; the walks from a counterexample take these where random requests aren't allowed.
    const flagless = !Object.keys(m.step.flags ?? {}).length && !!m.assume
    // A kernel search's budget: wall time where the search is timed, else counted in the kernel's work (inferRates.work
    // a millisecond), so that what it finds doesn't depend on the machine.
    const budgeted = <T>(ms2: number, f: (until2: number) => T): T => (timed ? f(countedSearchNow() + Math.max(200, Math.min(ms2, wallUntil - countedSearchNow())))
      : counted(inferRates.work, () => f(clock() + ms2)))
    const requestAt = (params: Env, st: State): Request | undefined => {
      const vars: Record<string, E> = {}
      for (const [v, val] of Object.entries({...params, ...st.scalars})) vars[v] = n(val)
      for (let tries = 0; tries < 2; tries++) {
        const fix: C[] = []
        if (tries === 0) for (const i of m.inputs) if (rand(3) === 0) fix.push(same(x(i), n([0, 1, 2, ...Object.values(st.scalars)][rand(3 + scalars.length)]!)))
        const o = budgeted(joinRequestMs, until2 => grow({name: 'a request', hyps: [substC(m.assume!, {vars, maps: {}, flags: {}}), ...fix]}, new Map(), {nodes: 0, until: until2, units: false}))
        if (!('tree' in o) && o.stuck === 'sat' && o.witness) return Object.fromEntries(m.inputs.map(i => [i, o.witness![i] ?? 0])) as Request
      }
      return undefined
    }
    // Houdini on the cone of the caller's laws: each goal proven with the whole set assumed, beginning with the caller's
    // laws, then each form their trees read (usedHyps), breadth first; a proof stands while every form it read is still
    // in the set (the set only weakens). A goal's counterexample is a state the set allows: its successor is joined in
    // (or, breaking a caller's law, a candidate that rules the state out is added). Every goal of the cone proven, the
    // cone is inductive with the caller's laws, and it is the answer.
    const stood = new Map<string, string[]>(), blocked = new Set<string>(), callers = new Set([...laws, ...stepLaws].map(l => l.name))
    let cone: Form[] = [], dropped = 0
    const deepened = new Set<string>(), sameAgain = new Map<string, string>()
    // A state reached from one the set allows: joined in, and every extra false there dropped.
    const reach = (p2: Point) => {
      if (reached.length < 2000) reached.push(p2)
      for (const sp of spaces) sp.add(p2, true)
      for (let k = extras.length - 1; k >= 0; k--) if (!holdsAt(extras[k]!, p2)) { const f = extras[k]!; extras.splice(k, 1); pool = pool.filter(g2 => g2 !== f); dropped++ }
    }
    // A goal's step with these forms assumed (beside the caller's laws and the kinds'): its tree and the forms it read, or
    // the kernel's model.
    // A goal's hypotheses that are laws, by the law (the facts, the precondition and, for a law's step, the assumption
    // before them; a law about every key none, at no instances).
    const lawsFrom = (m0: Machine, ls: Law[], stepGoal: boolean, inst: Instances) => {
      const at = new Map<number, number>(), mm = plainOf(m0)
      let h = assumed(mm.facts ?? [], inst).length + (mm.pre ? 1 : 0) + (!stepGoal && mm.assume ? 1 : 0)
      ls.forEach((l, k) => { for (let q = assumed([l], inst).length; q > 0; q--) at.set(h++, k) })
      return at
    }
    // (a step law's goal: its step from a state the set allows)
    const stepLawOf = new Map(stepLaws.map(sl => [sl.name, sl]))
    // (the engine runs after a join that finds nothing, on a rule whose scalars the runs held at few values: below)
    let follows: boolean | undefined, cubesOut: Form[] | undefined
    const engineFollows = () => (follows ??= !!sorts && callerLaws.some(l => l.keys?.length) && atoms.every((a, i) => a.cell || a.param || !!a.term || a.view !== undefined || i >= valsS.length || new Set(valsS[i]).size <= 4))
    const stepWith = (name: string, form: Form | undefined, ctx: Form[]) => {
      const ctxLaws = [...ctx, ...(form ? [form] : [])].map(lawFor), ls = [...given, ...ctxLaws], mm = forLaws(ctxLaws).m, sl = form ? undefined : stepLawOf.get(name)
      const idx = form ? ls.length - 1 : ls.findIndex(l => l.name === name)
      // (a rule with maps: the laws about every key at the instances the prover would read them at)
      const inst: Instances = !mapNames.length ? {} : sl ? stepLawInstances(mm, ls)(sl) : lawInstances(mm, ls, idx)
      const goalOf = (i2: Instances) => [sl ? stepLawObligations(mm, ls, i2, sl)[0]! : obligations(mm, ls, {[ls[idx]!.name]: i2}, idx)[1]!]
      type Asked = {used?: string[], stuck?: string, witness?: Record<string, number>, g: Goal}
      // (a model that breaks a law or a flag at a tuple of the goal's keys it wasn't assumed at: the goal asked again with
      // those instances; kernel/prove.ts's withModels)
      const ask = ([g]: Goal[], at: Instances): Asked => {
        const lawAt = lawsFrom(mm, ls, !!sl, at), used: string[] = []
        const read = (h: number) => { const k = lawAt.get(h); if (k !== undefined && k >= given.length && k !== idx && !used.includes(ls[k]!.name)) used.push(ls[k]!.name) }
        // First a model alone of the CDCL search (no tree unfolded): refuted, the hypotheses its leaves read are those
        // a tree would (the set's proof is the kernel's below, as before); a model is the counterexample; else the prover.
        if (joinCore) {
          const quick = budgeted(joinQueryMs / 4, until2 => growCdcl(g!, new Map(), {nodes: 0, until: until2}, {model: true, core: true})) as Refuted
          if (!('tree' in quick) && quick.why === REFUTED && quick.core) {
            for (const h of quick.core) read(h)
            return {used, g: g!}
          }
          if (!('tree' in quick) && quick.stuck === 'sat' && quick.witness) return {stuck: 'sat', witness: quick.witness, g: g!}
        }
        // (where the engine follows, the usual search cut at joinGrowWork of the cost model's units and its EPR decisions at
        // joinGrowEpr units: the proving joins' searches take under a second (decentralized lock's sums pass, 0.8 s, 217k
        // units and 1.6k), and an unknown one ran 13 s (wo's every k: Leader[k] <= VoteRequestMsg[k], 1.2M and 647k), the
        // engine's time; counted, where a 2 s wall used to end it, so the join ends where it ends on any machine)
        const follow = engineFollows()
        const out = withEprCap(follow ? joinGrowEpr : Infinity, () => withSearchWork(follow ? searchWork() + joinGrowWork : Infinity, () => budgeted(joinQueryMs, until2 => grow(g!, new Map(), {nodes: 0, until: until2}))))
        if (!('tree' in out)) return {stuck: out.stuck, witness: out.stuck === 'sat' ? out.witness : undefined, g: g!}
        for (const h of usedHyps(g!, out.tree)) read(h)
        return {used, g: g!}
      }
      let at = inst
      const {result} = withModels<Asked>(mm, ls, inst, i2 => (at = i2, goalOf(i2)), gs => ask(gs, at), x => (mapNames.length && x.stuck === 'sat' && x.witness ? {goal: x.g, w: x.witness} : undefined), x => !!x.used || (x.stuck === 'sat' && !!x.witness), (x, _why) => ({g: x.g, stuck: 'unknown'}))
      return result.used ? {used: result.used} : {stuck: result.stuck, witness: result.witness}
    }
    const stateOf = (w: Record<string, number>): {params: Env, st: State} => {
      const st: State = {scalars: Object.fromEntries(scalars.map(v => [v, w[v] ?? 0])), maps: mapsOf(w)}
      named.set(st, new Set(Object.entries(st.maps).flatMap(([mp, cells]) => [...cells.keys()].map(k => `${mp}|${k}`))))
      return {params: m.params.length ? Object.fromEntries(m.params.map(p => [p, w[p] ?? 0])) : params0, st}
    }
    // (a step from a model's state names what it named and the cells the step wrote)
    const stepNamed = (st: State, next: State) => { const nm = named.get(st); if (nm) named.set(next, new Set([...nm, ...Object.entries(next.maps).flatMap(([mp, cells]) => [...cells].filter(([k, v]) => st.maps[mp]?.get(k) !== v).map(([k]) => `${mp}|${k}`))])) }
    // --- cubes: a point the samples leave out, as literals -------------------------------------------------------------
    const ctrl = modes.filter(mo => (mo.choice || mo.bool) && !atoms[mo.atom]!.cell && !atoms[mo.atom]!.param).map(mo => mo.atom)
    // (the rule's own comparisons first, then each value, then pairs: of two directions that leave out as many samples
    // the first is taken, so a bound the runs' depth sets, i0 <= 1 where they went 1 deep, gives way to the relation
    // that holds at every depth, i0 <= i1)
    const lc = plain.filter(i => !atoms[i]!.param && !ctrl.includes(i)), D0 = noJoin ? [] : directions(lc), own = 2 * lc.length + (lc.length <= joinPairs ? 2 * lc.length * (lc.length - 1) : 0)
    const D = [...D0.slice(own), ...D0.slice(0, own)]
    const dot = (t: [number, number][], v: ArrayLike<number>) => { let s2 = 0; for (const [i, c] of t) s2 += c * v[i]!; return s2 }
    const litHolds = (l: Lit, v: ArrayLike<number>) => ('at' in l ? v[l.at.atom] === l.at.value : dot(l.lin.coef, v) <= l.lin.d)
    const inCube = (c: Lit[], v: ArrayLike<number>) => c.every(l => litHolds(l, v))
    const vecKey = (v: ArrayLike<number>) => v instanceof Float64Array ? v.join(',') : Array.from(v).join(',')
    const S: Float64Array[] = noJoin ? [] : rowsS.map(r => valuesOf(r)), sampled = new Set(S.map(vecKey))
    let initVec: Float64Array | undefined
    try { if (!noJoin && !m.params.length) initVec = valuesOf(pointOf({}, run.init({})).scalar) } catch { initVec = undefined }
    if (initVec && !sampled.has(vecKey(initVec))) { S.push(initVec); sampled.add(vecKey(initVec)) }
    const addSample = (v: Float64Array) => { const k2 = vecKey(v); if (!sampled.has(k2)) { sampled.add(k2); S.push(v) } }
    // a state from a point's values: an integer's two naturals normalized (the kernel's model may leave both above 0)
    const stateAt = (w: Record<string, number>): State => {
      const sc: Env = Object.fromEntries(scalars.map(v => [v, w[v] ?? 0]))
      for (const a of atoms) if (a.int && !a.param && !a.cell) { const [p, q] = [a.parts[0]![0], a.parts[1]![0]], v = (sc[p] ?? 0) - (sc[q] ?? 0); sc[p] = Math.max(0, v); sc[q] = Math.max(0, -v) }
      return {scalars: sc, maps: mapsOf(w)}
    }
    const vecOf = (st: State) => valuesOf(pointOf({}, st).scalar)
    // The cube of a point the samples leave out: its control literals and the rule's own comparisons true there (where
    // no sample is, a location the runs never reached, a cube of its control values alone isn't blocked: its
    // predecessors take it back to the samples; the comparisons are what a predecessor's guards say, as Spacer's
    // projections read them), then the direction that leaves out the most samples still in, its bound as weak as
    // leaves them out, until none is in (undefined: none leaves out the rest).
    const ruleLits: Lit[] = !noJoin && joinAtoms ? comparisons(m, laws, atoms, lc).map(lin => ({lin})) : []
    const cubeOf = (v: Float64Array): Lit[] | undefined => {
      const lits: Lit[] = ctrl.map(i => ({at: {atom: i, value: v[i]!}}))
      for (const l of ruleLits) if (litHolds(l, v)) lits.push(l)
      let alive = S.filter(s2 => inCube(lits, s2))
      while (alive.length) {
        let best = -1, bestN = 0
        for (let q = 0; q < D.length; q++) { const tv = dot(D[q]!, v); let cnt = 0; for (const s2 of alive) if (dot(D[q]!, s2) > tv) cnt++; if (cnt > bestN) (bestN = cnt, best = q) }
        if (best < 0) return undefined
        const t = D[best]!, tv = dot(t, v)
        let d = Infinity
        for (const s2 of alive) { const w2 = dot(t, s2); if (w2 > tv && w2 - 1 < d) d = w2 - 1 }
        lits.push({lin: {coef: t, d}})
        alive = alive.filter(s2 => dot(t, s2) <= d)
      }
      return lits
    }
    // A literal true at v and false at u (a control value first, then the direction u is furthest past v in), its
    // bound v's own (a bound just short of u would creep up one reached state at a time).
    const apart = (v: Float64Array, u: Float64Array): Lit | undefined => {
      for (const i of ctrl) if (v[i] !== u[i]) return {at: {atom: i, value: v[i]!}}
      let best: Lit | undefined, gap = 0
      for (const t of D) { const g2 = (dot(t, u) - dot(t, v)) / t.reduce((acc, [, c]) => acc + Math.abs(c), 0); if (g2 > gap) (gap = g2, best = {lin: {coef: t, d: dot(t, v)}}) }
      return best
    }
    // Literals put back from `from` until no sample is in the cube (false where a sample can't be left out).
    const outOfSamples = (c: Lit[], from: Lit[]): boolean => {
      for (let alive = S.filter(s2 => inCube(c, s2)); alive.length;) {
        let best: Lit | undefined, bestN = 0
        for (const l of from) { if (c.includes(l)) continue; let cnt = 0; for (const s2 of alive) if (!litHolds(l, s2)) cnt++; if (cnt > bestN) (bestN = cnt, best = l) }
        if (!best) return false
        c.push(best); alive = alive.filter(s2 => litHolds(best!, s2))
      }
      return true
    }
    const formOf = (c: Lit[], view?: number): Form => ({coef: [], d: 0, cells: false, cube: c, size: 1, ...(view !== undefined ? {view} : {})})
    // (a view's key read only by order literals bounding it from below (Ep[x] + 1 <= y, y nowhere else): a value past the
    // small instance's always has that literal, so the cube is a stronger one in disguise, and false where that is: no such
    // cube. One bounded from above alone is 0 there, the cube a true one (started is 0 and y + 1 <= Ep[x]: Ep is 0 before
    // init))
    const oneSided = (c: Lit[], vi: number): boolean => {
      const v = views[vi]!, side = new Map<string, number>(), held = new Set<string>()
      for (const l of c) for (const [a, k] of 'at' in l ? [[l.at.atom, 0] as [number, number]] : l.lin.coef) {
        const at = atoms[a]!
        if (at.place !== undefined) for (const ki of v.covers[at.place] ?? []) held.add(v.vars[ki]!)
        else if (at.term?.op === 'var' && k) { const s0 = side.get(at.term.name), dir = Math.sign(k); side.set(at.term.name, s0 === undefined || s0 === dir ? dir : 2) }
        else if (at.term) walk(at.term, o => { if (o.op === 'var') held.add(String(o.name)) })
      }
      return [...side].some(([nm, d]) => d === -1 && !held.has(nm))
    }
    const witnessStep = (w: Record<string, number>): {pre: State, post?: State} => {
      const pre = stateAt(w), input = requestOf(w)
      try { return {pre, post: run.step({}, pre, input)} } catch { return {pre} }
    }
    // Is the cube's negation inductive relative to these laws (the caller's and the kinds' beside)? Its literals after
    // the step are hypotheses of their own, so the refutation's core names those it read.
    const queryWith = (c: Lit[], frame: Law[], view?: number): {ok: true, core: Set<number>} | {ok: false, pre: State, post?: State} | undefined => {
      const f = formOf(c, view), own = lawFor(f), names2 = new Set([own.name]), ls = [...given, ...frame.filter(l => !names2.has(l.name) && !!names2.add(l.name)), own], mm = forLaws(ls).m
      // (a view's cube at the keys the prover would assume it and the rest at)
      const g = obligations(mm, ls, view !== undefined ? {[own.name]: lawInstances(mm, ls, ls.length - 1)} : {}, ls.length - 1)[1]!, last = g.hyps.at(-1)!
      const inner = last.op === 'not' && last.x.op === 'not' && last.x.x.op === 'and' && last.x.x.xs.length === c.length ? last.x.x.xs : undefined
      const tails = inner ?? [last], hyps = [...g.hyps.slice(0, -1), ...tails], base = hyps.length - tails.length
      const out = budgeted(joinCubeMs, until2 => growCdcl({name: 'a cube', hyps}, new Map(), {nodes: 0, until: until2}, {model: true, core: true})) as Refuted
      if ('tree' in out) return {ok: true, core: new Set(c.map((_, j) => j))}
      if (out.why === REFUTED) return {ok: true, core: inner && out.core ? new Set(out.core.filter(h => h >= base).map(h => h - base)) : new Set(c.map((_, j) => j))}
      if (out.stuck === 'sat' && out.witness) return {ok: false, ...witnessStep(out.witness)}
      return undefined
    }
    // A counterexample to a caller's law: its cube (its control state, the rule's comparisons and the bounds that keep
    // the samples out), blocked relative to the set (the set assumed before the step, and the cube's own negation, as
    // IC3's relative induction), its literals after the step those the refutation read (its core), the samples and the
    // start kept out. A predecessor the set allows into the cube: its own cube blocked first (a few deep), else the
    // cube made smaller to leave the predecessor's successor out. Each cube blocked is a form of the set (a
    // disjunction: never all its literals), which the join keeps or drops as any other.
    let cubed = 0, cubeWhy = ''
    // IC3's generalization of a cube blocked (Bradley's down, literal dropping as Een, Mishchenko and Brayton's): the
    // literals taken out a part at a time (half of them, then quarters, ..., then one by one), a part kept out where the
    // cube without it still leaves the start and the samples out and is still blocked relative to the same laws (the
    // refutation's core then cutting it further); within joinDownQueries queries. A cube's core reads most of its
    // literals where the step's terms are a chain of ifs (research/dag: a refutation's core is nearly its whole path), so
    // the core alone leaves a cube of every control value; Spacer's clauses on these tasks read two to four.
    const stateOut = (c: Lit[]) => !(initVec && inCube(c, initVec)) && !S.some(s2 => inCube(c, s2))
    const down = (c: Lit[], frame: Law[], out: (c: Lit[]) => boolean = stateOut, view?: number): Lit[] => {
      let cur = c, queries = 0
      for (let part = Math.ceil(cur.length / 2); part >= 1 && queries < joinDownQueries && now() < jUntil && !stop(); part = part === 1 ? 0 : Math.ceil(part / 2)) {
        for (let i = 0; i < cur.length && cur.length > 1 && queries < joinDownQueries && now() < jUntil && !stop();) {
          const cand = [...cur.slice(0, i), ...cur.slice(i + part)]
          if (!cand.length || !out(cand)) { i += part; continue }
          queries++
          const r = queryWith(cand, frame, view)
          if (!r?.ok) { i += part; continue }
          const cut = cand.filter((_, j) => r.core.has(j))
          cur = cut.length && out(cut) ? cut : cand
        }
      }
      return cur
    }
    const blockCube = (v: Float64Array, depth: number, within: Form[]): Form[] => {
      let c = cubeOf(v)
      const made: Form[] = []
      if (!c) cubeWhy = sampled.has(vecKey(v)) ? 'a sample' : 'inside'
      // (relative to as little of the set as will do, as the join's goals are: the forms that rule out each
      // predecessor found, doubling, then the whole set)
      let ctx: Form[] = []
      for (let tries = 0; c && tries < joinCubeTries && now() < jUntil && !stop(); tries++) {
        const r = queryWith(c, [...ctx, ...made].map(lawFor).filter(l => l.name !== textOf(formOf(c!))))
        if (!r) { cubeWhy = 'unknown'; break }
        if (r.ok) {
          const c2 = c.filter((_, j) => r.core.has(j))
          if (initVec && inCube(c2, initVec)) { const l = c.find(l2 => !litHolds(l2, initVec!)); if (l) c2.push(l) }
          const c3 = outOfSamples(c2, c) ? c2 : c
          made.push(formOf(joinDown ? down(c3, [...ctx, ...made].map(lawFor).filter(l => l.name !== textOf(formOf(c3)))) : c3))
          break
        }
        if (!r.post) { cubeWhy = 'no step'; break }
        const pv = vecOf(r.pre), qv = vecOf(r.post)
        const ruling = within.filter(f => !f.cells && !ctx.includes(f) && !holdsRow(f, {...r.pre.scalars}))
        if (ruling.length) { ctx = [...ctx, ...ruling.slice(0, Math.max(joinAdd, ctx.length))]; tries--; continue }
        if (!inCube(c, qv)) { cubeWhy = 'outside'; break }
        const sub = depth > 0 && !sampled.has(vecKey(pv)) ? blockCube(pv, depth - 1, [...within, ...made]) : []
        if (sub.length) { made.push(...sub); continue }
        // (a predecessor the runs reached: its successor is reached too, a sample now)
        if (sampled.has(vecKey(pv))) addSample(qv)
        const l = apart(v, qv)
        if (!l) { cubeWhy = 'reached'; break }
        c = [...c, l]
        cubeWhy = 'tries'
      }
      return made
    }
    // A view's cube (two holders, two tickets): a row of a counterexample no sample's row is, as literals over the view's
    // cells (each few-valued cell at its value, each equality between two cells of one map that holds there, then the
    // bounds that leave the samples' rows out), blocked as the state's cubes are (its negation proven relative to the
    // set, the literals it doesn't need taken out): a law at every tuple of the view's keys. The disjunctions a hull
    // can't say (two waiting threads' tickets differ) are such cubes.
    const viewSpaces = noJoin ? [] : views.map(v => {
      const R = v.rows.slice(0, 3000).map(valuesOf), seen = new Set(R.map(vecKey)), mapOf = (i: number) => atoms[i]!.parts[0]![0].slice(2, atoms[i]!.parts[0]![0].lastIndexOf(AT))
      const own = v.atoms.filter(i => !atoms[i]!.int), few = own.filter(i => new Set(R.map(r => r[i])).size <= 3)
      const eqs: Lit[] = own.flatMap((i, a2) => own.slice(a2 + 1).filter(j => mapOf(i) === mapOf(j) && !few.includes(i)).flatMap(j => [{lin: {coef: [[i, 1], [j, -1]] as [number, number][], d: 0}}, {lin: {coef: [[j, 1], [i, -1]] as [number, number][], d: 0}}]))
      const dirs = own.filter(i => !few.includes(i)).flatMap(i => [[[i, 1]], [[i, -1]]] as [number, number][][])
      let starts: Float64Array[] = []
      try { if (!m.params.length) starts = v.rowsOf({}, run.init({})).map(valuesOf) } catch { starts = [] }
      const out = (c: Lit[]) => !starts.some(x2 => inCube(c, x2)) && !R.some(x2 => inCube(c, x2))
      return {R, seen, few, eqs, dirs, out}
    })
    const viewCube = (p: Point): Form[] => {
      for (const [vi, V] of viewSpaces.entries()) for (const r of (p.views[vi] ?? []).slice(0, 8)) {
        const x2 = valuesOf(r)
        if (V.seen.has(vecKey(x2))) continue
        const c: Lit[] = [...V.few.map(i => ({at: {atom: i, value: x2[i]!}})), ...V.eqs.filter(l => litHolds(l, x2))]
        for (let alive = V.R.filter(y => inCube(c, y)); alive.length;) {
          let best: [number, number][] | undefined, bestN = 0
          for (const t of V.dirs) { const tv = dot(t, x2); let cnt = 0; for (const y of alive) if (dot(t, y) > tv) cnt++; if (cnt > bestN) (bestN = cnt, best = t) }
          if (!best) break
          const d = dot(best, x2)
          c.push({lin: {coef: best, d}}); alive = alive.filter(y => dot(best!, y) <= d)
        }
        if (!V.out(c)) continue
        // (relative to the forms proven so far, as little of the set as will do; else the whole set, ungeneralized)
        const proven = set.filter(f => stood.has(textOf(f))).map(lawFor), r2 = queryWith(c, proven, vi)
        if (r2?.ok) return [formOf(joinDown ? down(c, proven, V.out, vi) : c, vi)]
        if (queryWith(c, set.map(lawFor), vi)?.ok) return [formOf(c, vi)]
      }
      return []
    }
    // The template (DistAI's): per sort, as many keys as the most places of that sort one map or a caller's law reads; a
    // view of each sub-template of one to four keys (each plain map at each key of its sort, each composed map at each
    // row and column key, a column's keys below N, keys of one sort distinct). Its cubes: each set of at most three
    // literals (a few-valued cell or scalar at a value, its largest as "at least") no row of the samples or the start is
    // in, minimal, reading every key, one per renaming of a sort's keys, the fewest literals first.
    const known = new Map<number, {R: Float64Array[], lits: Lit[]}>()
    // (each enumerated view's keys' sorts: minimal implication's renamings)
    const viewSorts = new Map<number, string[]>()
    const viewPats = new Map<number, (number[] | undefined)[]>()
    // (order literals that can't hold together, p ≤ q + d around a cycle summing below 0: a cube nothing is in)
    const contradicts = (c: Lit[]) => {
      const e = c.flatMap(l => ('lin' in l && l.lin.coef.length === 2 && l.lin.coef[0]![1] === 1 && l.lin.coef[1]![1] === -1 ? [[l.lin.coef[0]![0], l.lin.coef[1]![0], l.lin.d] as const] : []))
      const ns = [...new Set(e.flatMap(([p, q]) => [p, q]))], dist = new Map(ns.map(q => [q, 0]))
      for (let k = 0; k <= ns.length; k++) for (const [p, q, d] of e) if (dist.get(q)! + d < dist.get(p)!) { if (k === ns.length) return true; dist.set(p, dist.get(q)! + d) }
      return false
    }
    const smallReq: {params: Env, combos: Request[]}[] = []
    // (each pool cube's near misses: rows of the filter's larger instances where every literal but one holds)
    const nearMiss = new Map<Form, number>()
    let smallAll: Sample[] = []
    // (a small state run under another table of a function: its params' table, the rule's functions swapped while it is read)
    const tableOf = new WeakMap<Env, Record<string, Fn>>()
    const withTable = <T>(params: Env, f: () => T): T => {
      const tb = tableOf.get(params)
      if (!tb || !m.fns) return f()
      const saved = Object.entries(tb).map(([k]) => [k, m.fns![k]!] as [string, Fn])
      Object.assign(m.fns, tb)
      try { return f() } finally { for (const [k, fn] of saved) m.fns[k] = fn }
    }
    // (a rule of relations: its small instance, rows and pool bounded, so a large one ends unknown within its memory)
    const rel = !!Object.keys(m.relations ?? {}).length
    let freeCount = 0, grown: (q: string) => number = () => 0
    const popcount = (w: number) => { w -= (w >>> 1) & 0x55555555; w = (w & 0x33333333) + ((w >>> 2) & 0x33333333); return (((w + (w >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24 }
    // Semantic dependencies include maps hidden in expressions and derived view keys.
    const relationalSupport = rel && new Set(Object.values(m.relations ?? {}).flat()).size > 1
    const imagePlaces = new Map<string, Map<number, Set<string>>>()
    for (const [mp,w] of Object.entries(m.step.maps ?? {})) {
      const width = m.relations?.[mp]?.length
      if (!width) continue
      const mark = (i: number, e: E) => { if (e.op !== 'get') return; if (!imagePlaces.has(mp)) imagePlaces.set(mp,new Map()); const at = imagePlaces.get(mp)!; if (!at.has(i)) at.set(i,new Set()); at.get(i)!.add(e.map) }
      if ('each' in w) { const p = eachParts(w,width); walk(p.value,o => { const c = o as unknown as C; if (c.op === '=') for (const [a,b] of [[c.a,c.b],[c.b,c.a]] as [E,E][]) if (a.op === 'var' && p.names.includes(a.name)) mark(p.names.indexOf(a.name),b) }) }
      else tupleParts(w.key).forEach((e,i) => mark(i,e))
    }
    const bridges = new WeakMap<Form, {observed: boolean, premise: string, cost: number}>()
    const dependencies = new WeakMap<Form, string[]>()
    const semanticMaps = (f: Form): string[] => {
      let ms = dependencies.get(f)
      if (!ms) { const names = new Set<string>(); walk(lawFor(f).holds, o => { if (o.op === 'get') names.add(String(o.map)) }); ms = [...names].sort(); dependencies.set(f, ms) }
      return ms
    }
    const controlOf = (f: Form) => atomsIn(f).filter(i => atoms[i]!.place === undefined && !atoms[i]!.cell && !atoms[i]!.term && !atoms[i]!.param).map(i => `${atoms[i]!.name}:${JSON.stringify(f.cube!.filter(l => atomsIn(formOf([l])).includes(i)))}`).sort().join()
    const familyOf = (f: Form) => {
      return `${semanticMaps(f).join()}|${controlOf(f)}|${bridges.get(f)?.premise ?? ''}|${views[f.view!]!.defs ? views[f.view!]!.vars.length : 0}`
    }
    const bitWrite = (mp: string, e: E): boolean => e.op === 'if' ? bitWrite(mp,e.then) && bitWrite(mp,e.else) : e.op === 'get' ? e.map === mp : e.op === 'const' && (e.value === 0 || e.value === 1)
    const bitMaps = new Set(Object.entries(m.step.maps ?? {}).filter(([mp,w]) => !m.relations?.[mp] && bitWrite(mp,w.value)).map(([mp])=>mp))
    const readySupport = (f: Form) => !views[f.view!]!.defs && f.cube!.some(l => 'lin' in l && l.lin.d === -1 && l.lin.coef.length === 1 && l.lin.coef[0]![1] === -1 && bitMaps.has(atoms[l.lin.coef[0]![0]]!.parts[0]?.[0].split(AT)[2] ?? ''))
    const fieldSupport = (f: Form) => !views[f.view!]!.defs && f.cube!.some(l => {
      if (!('at' in l) || l.at.value !== 0) return false
      const t = atoms[l.at.atom]!.term, v = views[f.view!]!, sorts = viewSorts.get(f.view!)!
      if (t?.op !== 'if' || t.c.op !== '=') return false
      return ([[t.c.a,t.c.b],[t.c.b,t.c.a]] as [E,E][]).some(([a,b]) => a.op === 'get' && a.key.op === 'var' && b.op === 'var' && sorts[v.vars.indexOf(a.key.name)] === sorts[v.vars.indexOf(b.name)])
    }) && atomsIn(f).some(i => m.relations?.[atoms[i]!.parts[0]?.[0].split(AT)[2] ?? ''])
    // Basic setup/range support first, then connected implications. Derived
    // copies must not crowd the simpler facts out of the fixed-size frontier.
    const diagonalUnit = (f: Form): boolean => {
      if (f.cube!.length !== 1) return false
      const is = atomsIn(f)
      if (is.length !== 1) return false
      const pl = atoms[is[0]!]!.place
      if (pl === undefined) return false
      const pat = (viewPats.get(f.view!)?.[pl] ?? []).filter(k => k >= 0)
      return pat.length > new Set(pat).size
    }
    const supportOrder = (f: Form): number => {
      if (controlOf(f)) return views[f.view!]!.defs ? 1 : 0
      if (readySupport(f) || f.cube!.some(l => atomsIn(formOf([l])).some(i => atoms[i]!.name.includes(' in range')))) return 0
      if (diagonalUnit(f)) return views[f.view!]!.defs ? 1 : 0
      if (fieldSupport(f) || (views[f.view!]!.defs && f.cube!.length === 1 && views[f.view!]!.vars.length <= 2)) return 1
      const bridge = bridges.get(f)
      return bridge ? bridge.observed || f.cube!.length === 3 ? 1 : 2 : 3
    }
    const diagonalCost = (f: Form) => atomsIn(f).filter(i => { const t=atoms[i]!.term; if(t?.op!=='if'||t.c.op!=='=')return false; return [[t.c.a,t.c.b],[t.c.b,t.c.a]].some(([a,b])=>a!.op==='get'&&a!.key.op==='var'&&b!.op==='var'&&a!.key.name===b!.name) }).length
    const diverse = (fs: Form[]): Form[] => {
      const groups = new Map<string, Form[]>()
      const rScore = (f: Form) => reflexCandOn ? scoreCubeCandidate(f.cube!.length, views[f.view!]!.vars.length, semanticMaps(f).length > 0, false, reflexTable) : 0
      for (const f of [...fs].sort((a,b) => supportOrder(a)-supportOrder(b) || a.cube!.length-b.cube!.length || (readySupport(a) && readySupport(b) ? diagonalCost(a)-diagonalCost(b) : 0) || (bridges.get(a)?.cost ?? 0)-(bridges.get(b)?.cost ?? 0) || Number(!!views[a.view!]!.defs)-Number(!!views[b.view!]!.defs) || (controlOf(a) || readySupport(a) ? views[a.view!]!.vars.length-views[b.view!]!.vars.length : views[b.view!]!.vars.length-views[a.view!]!.vars.length) || rScore(b)-rScore(a))) { const k = familyOf(f); if (!groups.has(k)) groups.set(k, []); groups.get(k)!.push(f) }
      const out: Form[] = [], kinds = [...groups.values()].sort((a,b) => supportOrder(a[0]!)-supportOrder(b[0]!))
      for (let i=0; i<3; i++) for (const fs of kinds) if (fs[i] && supportOrder(fs[i]!) < 3) out.push(fs[i]!)
      out.sort((a,b) => supportOrder(a)-supportOrder(b))
      const chosen = new Set(out)
      for (let i=0; out.length<fs.length; i++) for (const fs of kinds) if (fs[i] && !chosen.has(fs[i]!)) out.push(fs[i]!)
      return out
    }
    const enumerated = (): Form[] => {
      const ks = keySorts(m, callerLaws, pairing, true), comp = ks.composedMaps.length && pairing?.n ? [ks.find('hi'), ks.find('lo')] : undefined
      const multi = [...ks.arity].map(([mp, k]) => ({mp, slots: Array.from({length: k}, (_, i) => ks.find(`${mp}:${i}`))}))
      const ss = [...new Set([...ks.plainRead.map(mp => ks.find(`M:${mp}`)), ...(comp ?? []), ...multi.flatMap(q => q.slots)])]
      // (a map's values of a key's sort, and the sorts an order compares: e < Ep[a] makes Ep's values epochs, ordered)
      const vp = new Map<string, string>(), vf = (a: string): string => { const q = vp.get(a); return q === undefined || q === a ? a : vf(q) }
      const node = (e: E): string | undefined => (e.op === 'var' ? (m.inputs.includes(e.name) ? ks.find(e.name) : m.params.includes(e.name) ? `P:${e.name}` : undefined) : e.op === 'get' && (mapSet.has(e.map) || m.fns?.[e.map]) ? `V:${e.map}` : undefined)
      const ord = new Set<string>(), leaves = (e: E): E[] => (e.op === 'if' ? [...leaves(e.then), ...leaves(e.else)] : [e])
      const relate = (a?: string, b?: string, less = false) => { if (a && b) { const ra = vf(a), rb = vf(b); if (ra !== rb) vp.set(ra, rb); if (less) ord.add(vf(b)) } }
      // (on a rule of relations a key below a param is bounded, not ordered: its sort's size is the param's, below)
      const bounded = (e: E) => !!Object.keys(m.relations ?? {}).length && e.op === 'var' && m.params.includes(e.name)
      walk([m.step, m.assume], o => { const c = o as unknown as C; if (c.op === '<' || c.op === '<=' || c.op === '=') relate(node(c.a), node(c.b), c.op !== '=' && !bounded(c.a) && !bounded(c.b)) })
      // A function value indexing a map (plain, tuple, or radix key) shares that key slot's sort even when no explicit
      // comparison equates it (e.g. Pending[pk(idn(n), n)] when a guard comparing idn(n) with m is absent).
      const radixTerms = (e: E, k: number, out2: {term: E, coef: number}[]): boolean => {
        if (e.op === 'const') return true
        if (e.op === 'var' || (e.op === 'get' && !!m.fns?.[e.map])) { out2.push({term: e, coef: k}); return true }
        if (e.op === 'mul') return radixTerms(e.a, k * e.k, out2)
        if (e.op === 'add') return radixTerms(e.a, k, out2) && radixTerms(e.b, k, out2)
        return false
      }
      const relateKeyFns = (mp: string, key: E) => {
        if (key.op === 'get' && m.fns?.[key.map] && ks.plainRead.includes(mp)) { relate(`V:${key.map}`, ks.find(`M:${mp}`)); return }
        if (key.op === 'tup' && ks.tupled.has(mp)) { tupleParts(key).forEach((p2, i) => { if (p2.op === 'get' && m.fns?.[p2.map]) relate(`V:${p2.map}`, ks.find(`${mp}:${i}`)) }); return }
        if (pairing?.n) {
          const ts: {term: E, coef: number}[] = []
          if (!radixTerms(key, 1, ts) || ts.length < 2) return
          ts.sort((a, b) => b.coef - a.coef)
          if (!ts.every((t, i) => t.coef === pairing.n ** (ts.length - 1 - i))) return
          const ar = ks.arity.get(mp)
          ts.forEach((t, i) => {
            if (t.term.op !== 'get' || !m.fns?.[t.term.map]) return
            const slot = ar === ts.length ? ks.find(`${mp}:${i}`) : ts.length === 2 && ks.composedMaps.includes(mp) ? ks.find(i === 0 ? 'hi' : 'lo') : undefined
            if (slot) relate(`V:${t.term.map}`, slot)
          })
        }
      }
      walk([m.step, m.assume], o => { if (o.op === 'get' && o.map && (o.map as string) in (m.maps ?? {})) relateKeyFns(o.map as string, o.key as E) })
      for (const [mp, w] of Object.entries(m.step.maps ?? {})) {
        if ('each' in w) walk(w.value, o => {
          if (o.op === '=') {
            const [a, b] = [o.a as E, o.b as E]
            if (a.op === 'var' && a.name === w.each) relateKeyFns(mp, b)
            else if (b.op === 'var' && b.name === w.each) relateKeyFns(mp, a)
          }
        })
        else relateKeyFns(mp, w.key)
      }
      // (a param that bounds a sort's keys, k < p, is that sort's size in the small instance; a param a key equals, a write
      // at every key at it (k = first) or a read at it, is an element of that sort, which pins it against renaming)
      const bounding = new Map<string, Set<string>>(), elementOf = new Map<string, string>()
      walk([m.step, m.assume], o => { const c = o as unknown as C; if ((c.op === '<' || c.op === '<=') && c.b.op === 'var' && m.params.includes(c.b.name) && c.a.op === 'var' && m.inputs.includes(c.a.name)) bounding.set(c.b.name, new Set([...(bounding.get(c.b.name) ?? []), ks.find(c.a.name)])) })
      for (const [mp, w] of Object.entries(m.step.maps ?? {})) {
        const srt = ks.plainRead.includes(mp) ? ks.find(`M:${mp}`) : undefined
        if (srt && 'each' in w) walk(w.value, o => { const c = o as unknown as C; if (c.op === '=' && c.a.op === 'var' && c.b.op === 'var') { const q = c.a.name === w.each ? c.b.name : c.b.name === w.each ? c.a.name : undefined; if (q && m.params.includes(q)) elementOf.set(q, srt) } })
      }
      walk([m.step, m.assume], o => { const e = o as unknown as E; if (e.op === 'get' && e.key.op === 'var' && m.params.includes(e.key.name) && ks.plainRead.includes(e.map)) elementOf.set(e.key.name, ks.find(`M:${e.map}`)) })
      for (const [mp, w] of Object.entries(m.step.maps ?? {})) {
        for (const l of leaves(w.value)) relate(`V:${mp}`, node(l))
        const vs = ks.find(`V:${mp}`)
        if (ss.includes(vs)) relate(`V:${mp}`, vs)
      }
      const valueSort = (mp: string) => ss.find(q => vf(q) === vf(`V:${mp}`)), ordered = (q: string) => [...ord].some(o => vf(o) === vf(q))
      // (a function of a key whose values are a composed map's rows: Pending[idn(x)·N + y])
      const fnHi = Object.keys(m.fns ?? {}).filter(f => comp && ss.includes(ks.find(`F:${f}`)) && vf(`V:${f}`) === vf(comp[0]!))
      const placesOf = (s: string) => (comp ? comp.filter(c => c === s).length + fnHi.filter(f => ks.find(`F:${f}`) === s).length : 0)
      // (a two-part map whose row is a function's value: the function's argument and the column, places of their sorts)
      const fnRows = Object.keys(m.fns ?? {}).flatMap(f => multi.filter(q => q.slots.length === 2 && ss.includes(ks.find(`F:${f}`)) && vf(`V:${f}`) === vf(q.slots[0]!)).map(q => ({f, q})))
      const rowPlaces = (s: string) => fnRows.filter(({f}) => ks.find(`F:${f}`) === s).length + fnRows.filter(({q}) => q.slots[1] === s).length
      const width = ss.map(s => Math.min(3, Math.max(ordered(s) ? 2 : 0, ks.plainMaps(s).length ? 1 : 0, placesOf(s) + (placesOf(s) >= 2 ? 1 : 0), ...multi.map(q => { const c = q.slots.filter(c2 => c2 === s).length; return c + (c >= 2 ? 1 : 0) }), rowPlaces(s) + (rowPlaces(s) >= 2 ? 1 : 0), ...callerLaws.map(l => [l.forall, ...(l.keys ?? [])].filter(b => b && ks.sortOf(l, b) === s).length))))
      // (a key's own bounds and domain: a caller's law's guards on one key of the sort, k < 64, k < size)
      const bounds = new Map<string, C[]>()
      for (const l of callerLaws) {
        const b = [l.forall, ...(l.keys ?? [])].filter((q): q is string => !!q)
        for (const g of b.length ? ks.shape(l, b).guards : []) {
          const one = b.filter(q => JSON.stringify(g).includes(`"name":"${q}"`)), s = one.length === 1 ? ks.sortOf(l, one[0]!) : undefined
          if (s) bounds.set(s, [...(bounds.get(s) ?? []), substC(g, {vars: {[one[0]!]: x(KEY)}, maps: {}, flags: {}})])
        }
      }
      if (relationalSupport && m.assume) {
        const conjuncts = (c: C): C[] => c.op === 'and' ? c.xs.flatMap(conjuncts) : [c]
        for (const c of conjuncts(m.assume)) if ((c.op === '<' || c.op === '<=') && c.a.op === 'var' && m.inputs.includes(c.a.name) && c.b.op === 'var' && m.params.includes(c.b.name)) {
          const s = ks.find(c.a.name), g = substC(c, {vars: {[c.a.name]: x(KEY)}, maps: {}, flags: {}})
          if (!(bounds.get(s) ?? []).some(h => JSON.stringify(h) === JSON.stringify(g))) bounds.set(s, [...(bounds.get(s) ?? []), g])
        }
      }
      opts.progress?.('join template', {sorts: ss.map((s, i) => `${s}:${width[i]}`).join(' '), multi: multi.map(q => `${q.mp}:${q.slots.join(',')}`).join(' ')})
      // The small instance (BRAB's, DuoAI's simulation made complete): each key sort its first 2 to 3 elements (its width),
      // an ordered one 0..3, a function's values over its argument's, params small, each input over its sort's elements
      // (a carried set over their subsets, any other over the values a few draws give), every reachable state by BFS up
      // to 20,000 states and a seventh of what is left; its states the views' rows first.
      // (an instance: the small one (`grow` none, the samples), or `grow` more elements of a sort within `share` ms, its
      // BFS uncut and its own draws (the pool's data filter))
      // (`visit`: each new state as the BFS finds it, which ends the BFS by answering false: the filter reads as it goes)
      const instance = (grow: (q: string) => number, share: number | undefined, rnd: Rand, cap = 2_000_000, visit?: (q: Sample) => boolean) => {
        let halt = false
        const base = share === undefined, most = base ? (rel ? 8_000 : 20_000) : cap, combosMax = base ? 2048 : 16_384, reqs: {params: Env, combos: Request[]}[] = []
        const size = (q: string) => Math.max(2, Math.min(3, width[ss.indexOf(q)] ?? 2)) + grow(q), keyDom = (q: string) => Array.from({length: ordered(q) ? 4 + grow(q) : size(q)}, (_, i) => i)
        const fnDom = (q: string) => Object.keys(m.fns ?? {}).filter(f => vf(`V:${f}`) === vf(q) && ss.includes(ks.find(`F:${f}`))).flatMap(f => keyDom(ks.find(`F:${f}`)).map(k => { try { return fnValue(m.fns![f]!, k) } catch { return 0 } }))
        const domOf = (v: string, drawn: Set<number>): number[] => { const q = ks.find(v); return ss.includes(q) ? (fnDom(q).length ? fnDom(q) : keyDom(q)) : [...drawn].sort((a, b) => a - b) }
        const pvs = new Map<string, Env>()
        for (let t = 0; t < 200 && pvs.size < (base ? 4 : 8); t++) {
          // (a param a sort's keys are compared with, n < size, is that sort's size in the instance)
          const p = randomParams(2, rnd)
          for (const q of m.params) {
            const el = elementOf.get(q), srts = ss.filter(r => vf(r) === vf(`P:${q}`))
            if (el && ss.includes(el)) p[q] = keyDom(el)[rnd(keyDom(el).length)]!
            else if (bounding.has(q) && [...bounding.get(q)!].some(r => ss.includes(r))) p[q] = Math.min(...[...bounding.get(q)!].filter(r => ss.includes(r)).map(r => keyDom(r).length))
            else if (srts.length) { const d = keyDom(srts[0]!); p[q] = d[rnd(d.length)]! }
          }
          if ((m.pre && !evalC(m.pre, p, {scalars: {}, maps: {}}, m)) || m.params.some(q => ss.includes(ks.find(q)) && !domOf(q, new Set()).includes(p[q]!))) continue
          pvs.set(JSON.stringify(p), p)
        }
        const t3 = vnow(), seen = new Set<string>(), small: Sample[] = []
        let end2 = vnow() + (share ?? Math.min(4000, (eUntil - vnow()) / 7))
        let cut = false
        const symConfig = symCanonOn
          ? analyzeMachineSymmetry({
              machine: m,
              sorts: ss,
              keySorts: ks,
              ...(pairing ? {pairing: {n: pairing.n, c: pairing.c}} : {}),
              ordered,
              valueSort,
              elementOf,
              bounding,
              paramSortEq: (p2, q) => vf(`P:${p2}`) === vf(q),
            })
          : undefined
        const sortSizesFor = (params: Env) => {
          const out2 = new Map<string, number>()
          for (const q of ss) {
            let sz = keyDom(q).length
            for (const [pName, bSorts] of bounding) {
              if (bSorts.has(q) && params[pName] !== undefined && params[pName]! > 0 && params[pName]! < sz) sz = params[pName]!
            }
            out2.set(q, sz)
          }
          return out2
        }
        // (a state's key: its cells off the map's default, in key order, the least under the renamings of each symmetric
        // sort's elements: a sort the step neither orders, nor computes on (a function's argument, a param's bound), nor
        // stores in a cell or a scalar; every map's key read as its parts' sorts, else no renaming)
        const layout = new Map<string, string[]>()
        for (const mp of Object.keys(m.maps ?? {})) {
          const ar = ks.arity.get(mp)
          if (ks.plainRead.includes(mp)) layout.set(mp, [ks.find(`M:${mp}`)])
          else if (ks.composedMaps.includes(mp) && pairing?.n) layout.set(mp, [ks.find('hi'), ks.find('lo')])
          else if (ar && (pairing?.n || ks.tupled.has(mp))) layout.set(mp, Array.from({length: ar}, (_, i) => ks.find(`${mp}:${i}`)))
        }
        const stored = new Set(m.inputs.filter(i => JSON.stringify(m.step.state ?? {}).includes(`"name":"${i}"`)).map(i => ks.find(i)))
        const pinned = new Set(elementOf.values()), sym = layout.size === Object.keys(m.maps ?? {}).length ? ss.filter(q => !pinned.has(q) && !ordered(q) && !valueSort2(q) && !stored.has(q) && !Object.keys(m.fns ?? {}).some(f => ks.find(`F:${f}`) === q) && !m.params.some(p2 => vf(`P:${p2}`) === vf(q))) : []
        function valueSort2(q: string) { return Object.keys(m.maps ?? {}).some(mp => valueSort(mp) === q) }
        const perms = (k: number): number[][] => (k <= 1 ? [[0]] : perms(k - 1).flatMap(p2 => Array.from({length: k}, (_, i) => [...p2.slice(0, i), k - 1, ...p2.slice(i)])))
        let rens: Map<string, number[]>[] = [new Map()]
        if (!(symCanonOn && symConfig?.active)) {
          for (const q of sym) { const next = rens.flatMap(r2 => perms(size(q)).map(pm => new Map([...r2, [q, pm]]))); if (next.length > 36) break; rens = next }
        }
        const renKey = (mp: string, k: number, ren: Map<string, number[]>): number => {
          const lay = layout.get(mp)
          if (!lay || !ren.size) return k
          if (lay.length === 1) { const pm = ren.get(lay[0]!); return pm && k < pm.length ? pm[k]! : k }
          if (ks.tupled.has(mp)) { const ds = tupleOf(k, lay.length).map((d, i) => { const pm = ren.get(lay[i]!); return pm && d < pm.length ? pm[d]! : d }); return ds.slice(0, -1).reduceRight((b, a) => cpair(a, b), ds.at(-1)!) }
          if (k < pairing!.c) return k
          const digits: number[] = []
          for (let i = 0, r = k - pairing!.c; i < lay.length; i++, r = Math.floor(r / pairing!.n)) digits.unshift(i === lay.length - 1 ? r : r % pairing!.n)
          return pairing!.c + digits.reduce((acc, d, i) => { const pm = ren.get(lay[i]!); return acc * pairing!.n + (pm && d < pm.length ? pm[d]! : d) }, 0)
        }
        const textAt = (q: Sample, ren: Map<string, number[]>) => !ren.size ? sampleStateText(q.params, q.st, m.maps ?? {}) : JSON.stringify([q.params, q.st.scalars, Object.entries(q.st.maps).map(([mp, cells]) => { const d = q.st.defaults?.[mp] ?? m.maps?.[mp] ?? 0; return [...cells].filter(([, v]) => v !== d).map(([k, v]) => [renKey(mp, k, ren), v]).sort((a, b) => a[0]! - b[0]!) }), q.st.defaults ?? null])
        // (the state's own text first, its renamings' only for a text not seen)
        const canon = new Map<string, string>(), stateKeys = new WeakMap<State, {params: Env, key: string}>(), cacheStates = !Object.values(m.step.maps ?? {}).some(w => 'each' in w)
        const keyOf3 = (q: Sample) => {
          // Memoize point-write samples only; bulk writes can reconstruct defaults. Params are fixed here.
          const was = cacheStates ? stateKeys.get(q.st) : undefined
          if (was?.params === q.params) return was.key
          const own = sampleStateText(q.params, q.st, m.maps ?? {})
          let best = canon.get(own)
          if (best === undefined) {
            if (symCanonOn && symConfig?.active) {
              best = canonicalStateKey(q.params, q.st, m.maps ?? {}, symConfig, sortSizesFor(q.params))
            } else {
              best = own
              for (const ren of rens) { if (!ren.size) continue; const t = textAt(q, ren); if (t < best) best = t }
            }
            canon.set(own, best)
          }
          if (cacheStates) stateKeys.set(q.st, {params: q.params, key: best})
          return best
        }
        // (the step compiled once: core/machine.ts's JavaScript, its assumption refusing a request as `allowed` does)
        // (a function the kernel knows by its facts alone (no recurrence, no call) on a template sort: its own table and a
        // few others that keep its facts on the sort's keys (its values reversed, and each turned by one), each run as its
        // own machine; their states' rows read under their table. One table alone is a fact of it, not of the rule: ring's
        // ids, every node past another one's below it)
        const tables: {m: Machine, run: typeof run, js: ReturnType<typeof fastStep> | ReturnType<typeof domainStep>, fns: Record<string, Fn>}[] = [{m, run, js: fastStep(m) ?? relStep, fns: {}}]
        for (const [f, fn] of Object.entries(m.fns ?? {})) {
          const arg = ks.find(`F:${f}`)
          if (fn.call || fn.recur || (fn.arity ?? 1) !== 1 || !ss.includes(arg) || m.history || m.counts) continue
          const dom = keyDom(arg), vals = dom.map(k => { try { return fnValue(fn, k) } catch { return 0 } }), turn = (vs: number[]) => [...vs.slice(1), vs[0]!]
          for (const vs of [[...vals].reverse(), turn(vals), turn([...vals].reverse())]) {
            const fn2: Fn = {...fn, js: `(k) => (${JSON.stringify(Object.fromEntries(dom.map((k, i) => [k, vs[i]])))})[k] ?? (${fn.js})(k)`}, m2: Machine = {...m, fns: {...m.fns, [f]: fn2}}
            const keeps = (m.facts ?? []).every(fc => { const b = [fc.forall, ...(fc.keys ?? [])].filter((q): q is string => !!q); return b.reduce<number[][]>(acc => acc.flatMap(t2 => dom.map(k => [...t2, k])), [[]]).every(t => { try { return evalC(fc.holds, Object.fromEntries(b.map((q, k) => [q, t[k]!])), {scalars: {}, maps: {}}, m2) } catch { return false } }) })
            if (keeps && tables.length < 4) tables.push({m: m2, run: interpret(m2), js: fastStep(m2), fns: {[f]: fn2}})
          }
        }
        const stepIn = (tb: typeof tables[number], params: Env, st: State, input: Request): State | undefined => {
          checkWorkEndpoint('inference instance step')
          try { if (tb.js) return tb.js(params, st, input); return allowed(tb.m, tb.run, params, st, input) ? tb.run.step(params, st, input) : undefined } catch { return undefined }
        }
        const stepOf = (params: Env, st: State, input: Request) => stepIn(tables[0]!, params, st, input)
        const others: Sample[] = []
        const parent = tryEarlyRefute ? new WeakMap<State, [State, Request]>() : undefined
        const pathOf = (st: State): Request[] | undefined => {
          if (!parent) return undefined
          const out2: Request[] = [], seenSt = new Set<State>()
          for (let at = st; ;) {
            if (seenSt.has(at)) return undefined
            seenSt.add(at)
            const from = parent.get(at)
            if (!from) return out2.reverse()
            out2.push(from[1]); at = from[0]
          }
        }
        const checkInstanceState = (params: Env, st: State, bCheck: number): boolean => {
          if (!tryEarlyRefute || earlyRefutation) return !!earlyRefutation
          for (const law of refuteLaws) {
            let ok = true
            try { ok = holdsAtSmall(m, law, params, st, bCheck) } catch (e) { if (e instanceof WallExpired || e instanceof BudgetExpired || e instanceof WatchdogExpired) throw e; continue }
            if (ok) continue
            const trace = pathOf(st)
            if (!trace) continue
            const before = parent!.get(st)?.[0]
            const verified = tryEarlyRefute({law, params, state: st, ...(before ? {before} : {}), trace})
            if (verified) { earlyRefutation = verified; halt = true; return true }
          }
          return false
        }
        // Tiny-param refutation probe (never alters `smallAll` or candidate cubes): explores the smallest pre-valid
        // param valuations (values in {1, 2}) with a bounded 600-state BFS + walks so small-domain counterexamples
        // (e.g. 2-node ring or 2-node/1-packet switch) are caught in milliseconds without blowing up the main instance.
        if (base && tryEarlyRefute && !earlyRefutation && m.params.length && !stop()) {
          const tinyPvs = new Map<string, Env>()
          const tinyVals = [2, 1]
          const enumP = (idx: number, acc: Env) => {
            if (tinyPvs.size >= 4) return
            if (idx === m.params.length) {
              if (pvs.has(JSON.stringify(acc))) return
              try { if (m.pre && !evalC(m.pre, acc, {scalars: {}, maps: {}}, m)) return } catch { return }
              tinyPvs.set(JSON.stringify(acc), {...acc})
              return
            }
            const q = m.params[idx]!
            for (const val of tinyVals) { acc[q] = val; enumP(idx + 1, acc) }
          }
          enumP(0, {})
          const tinyEnd = vnow() + Math.min(250, Math.max(50, (end2 - vnow()) / 8))
          const sr = selectorReads(m)
          for (const params of tinyPvs.values()) {
            if (earlyRefutation || vnow() >= tinyEnd || stop()) break
            const bCheck = Math.max(4, ...Object.values(params).filter(v2 => v2 <= 8))
            const boundBy = (i: string) => [...bounding].find(([, v2]) => v2.has(ks.find(i)))?.[0]
            const tinyDom = (i: string): number[] => {
              const bParam = boundBy(i)
              if (bParam !== undefined && (params[bParam] ?? 0) <= 4) return Array.from({length: Math.max(1, params[bParam]!)}, (_, k) => k)
              const q = ks.find(i)
              const fnVals = Object.keys(m.fns ?? {}).filter(f => vf(`V:${f}`) === vf(q) && ss.includes(ks.find(`F:${f}`)))
                .flatMap(f => {
                  const argSort = ks.find(`F:${f}`), argBound = [...bounding].find(([, v2]) => v2.has(argSort))?.[0]
                  const n2 = argBound !== undefined ? Math.max(1, Math.min(4, params[argBound] ?? 2)) : 2
                  return Array.from({length: n2}, (_, k) => { try { return fnValue(m.fns![f]!, k) } catch { return 0 } })
                })
              if (fnVals.length) return [...new Set(fnVals)]
              const drawn2 = new Set<number>()
              for (let t2 = 0; t2 < 40; t2++) { const inp = randomInput(params, 2, rnd); if (typeof inp[i] === 'number') drawn2.add(inp[i] as number) }
              return drawn2.size ? [...drawn2].sort((a, b) => a - b) : [0, 1]
            }
            const doms2: [string, (number | Map<number, number>)[]][] = m.inputs.map(i => [i, tinyDom(i)])
            for (const q of m.inputMaps ?? []) { const ks2 = [0, 1]; doms2.push([q, Array.from({length: 4}, (_, b2) => new Map(ks2.filter((_, j) => b2 >> j & 1).map(k => [k, 1] as [number, number])))]) }
            let combos2: Request[] = [{}]
            const selIdx2 = sr ? doms2.findIndex(([i]) => i === sr.selector) : -1
            if (sr && selIdx2 >= 0) {
              const [selName, selVals] = doms2[selIdx2]!, built: Request[] = []
              for (const sv of selVals) {
                if (typeof sv !== 'number') continue
                const live = sr.readsFor(sv)
                let part: Request[] = [{[selName]: sv}]
                for (const [i, d] of doms2) {
                  if (i === selName) continue
                  const vals = live.has(i) ? d : d.slice(0, 1)
                  part = part.flatMap(c => vals.map(v2 => ({...c, [i]: v2})))
                  if (part.length > 512) part = Array.from({length: 512}, () => part[rnd(part.length)]!)
                }
                built.push(...part)
              }
              combos2 = built.length ? built : [{}]
            } else {
              for (const [i, d] of doms2) combos2 = combos2.flatMap(c => d.map(v2 => ({...c, [i]: v2})))
            }
            if (combos2.length > 512) combos2 = Array.from({length: 512}, () => combos2[rnd(combos2.length)]!)
            let st0: State
            try { st0 = run.init(params) } catch { continue }
            const qTiny = [st0], seenTiny = new Set<string>([sampleStateText(params, st0, m.maps ?? {})])
            if (checkInstanceState(params, st0, bCheck)) break
            for (let qi2 = 0; !earlyRefutation && qi2 < qTiny.length && qTiny.length < 600 && vnow() < tinyEnd && !stop(); qi2++) {
              const cur = qTiny[qi2]!
              for (const input of combos2) {
                if (vnow() >= tinyEnd) break
                const next = stepOf(params, cur, input)
                if (!next) continue
                const tk2 = sampleStateText(params, next, m.maps ?? {})
                if (!seenTiny.has(tk2)) {
                  seenTiny.add(tk2); qTiny.push(next)
                  if (parent) parent.set(next, [cur, input])
                  if (checkInstanceState(params, next, bCheck)) break
                }
              }
            }
          }
        }
        for (const params of pvs.values()) {
          if (halt) break
          const bCheck = Math.max(4, ...Object.values(params).filter(v2 => v2 <= 8), ...ss.map(s => keyDom(s).length))
          const drawn = new Map<string, Set<number>>(m.inputs.map(i => [i, new Set<number>()]))
          for (let t = 0; t < 200; t++) { const inp = randomInput(params, 2, rnd); for (const i of m.inputs) if (typeof inp[i] === 'number') drawn.get(i)!.add(inp[i] as number) }
          // (an input no template sort holds, bounded by a param (n1 < size): every value below it)
          const boundBy = (i: string) => [...bounding].find(([, v2]) => v2.has(ks.find(i)))?.[0]
          const doms: [string, (number | Map<number, number>)[]][] = m.inputs.map(i => [i, !ss.includes(ks.find(i)) && boundBy(i) !== undefined && (params[boundBy(i)!] ?? 0) <= 8 ? Array.from({length: params[boundBy(i)!] ?? 0}, (_, k) => k) : domOf(i, drawn.get(i)!)])
          for (const q of m.inputMaps ?? []) { const ks2 = keyDom(ks.find(`M:${q}`)); doms.push([q, Array.from({length: 2 ** ks2.length}, (_, b) => new Map(ks2.filter((_, j) => b >> j & 1).map(k => [k, 1] as [number, number])))]) }
          let combos: Request[] = [{}]
          const sr = selectorReads(m)
          const selIdx = sr ? doms.findIndex(([i]) => i === sr.selector) : -1
          if (sr && selIdx >= 0) {
            const [selName, selVals] = doms[selIdx]!
            const built: Request[] = []
            for (const sv of selVals) {
              if (typeof sv !== 'number') continue
              const live = sr.readsFor(sv)
              let part: Request[] = [{[selName]: sv}]
              for (const [i, d] of doms) {
                if (i === selName) continue
                const vals = live.has(i) ? d : d.slice(0, 1)
                part = part.flatMap(c => vals.map(v2 => ({...c, [i]: v2})))
                if (part.length > combosMax * 4) part = Array.from({length: combosMax}, () => part[rnd(part.length)]!)
              }
              built.push(...part)
            }
            combos = built.length ? built : [{}]
          } else {
            for (const [i, d] of doms) combos = combos.flatMap(c => d.map(v2 => ({...c, [i]: v2})))
          }
          if (combos.length > combosMax) combos = Array.from({length: combosMax}, () => combos[rnd(combos.length)]!)
          reqs.push({params, combos})
          if (base) smallReq.push({params, combos})
          if (base) opts.progress?.('join small domains', {params: JSON.stringify(params), doms: doms.map(([i, d]) => `${i}:${d.length > 8 ? d.length : d.map(v2 => (typeof v2 === 'number' ? v2 : 'map')).join('/')}`).join(' '), combos: combos.length})
          let st0: State
          try { st0 = run.init(params) } catch { continue }
          const tB = vnow(), queue = [{params, st: st0}], qi = {at: 0}, bfsEnd = vnow() + (end2 - vnow()) * 0.75 / (pvs.size - reqs.length + 1)
          seen.add(keyOf3(queue[0]!)); small.push(queue[0]!)
          if (checkInstanceState(params, st0, bCheck)) break
          if (visit && !visit(queue[0]!)) halt = true
          // (a BFS that won't finish (a quarter of its share gone, 1 s at least, and its queue still a quarter of what it
          // found): cut there, the walks half a second after; an instance it does finish is what it was)
          const cutAt = base ? tB + Math.max(1000, (bfsEnd - tB) / 4) : Infinity
          while (!halt && qi.at < queue.length && small.length < most && vnow() < bfsEnd) {
            if (vnow() > cutAt && (queue.length - qi.at) * 4 >= small.length) { end2 = Math.min(end2, vnow() + 500); break }
            const q0 = queue[qi.at++]!
            for (const input of combos) {
              used.etries++
              const next = stepOf(params, q0.st, input)
              if (!next) continue
              const q1 = {params, st: next}, k1 = keyOf3(q1)
              if (!seen.has(k1)) {
                seen.add(k1); small.push(q1); queue.push(q1)
                if (parent) parent.set(next, [q0.st, input])
                if (checkInstanceState(params, next, bCheck)) break
                if (visit && !visit(q1)) { halt = true; break }
              }
            }
          }
          if (qi.at < queue.length) cut = true
          queue.length = 0
          // (the other tables: a BFS each from the same start, within the same share)
          for (const tb of tables.slice(1)) {
            if (halt) break
            let s0: State
            try { s0 = tb.run.init(params) } catch { continue }
            const p2 = {...params}, q2 = [{params: p2, st: s0}], q2i = {at: 0}, seen2 = new Set([keyOf3(q2[0]!)]), end3 = Math.min(end2, vnow() + (bfsEnd - tB))
            tableOf.set(p2, tb.fns); others.push(q2[0]!)
            while (!halt && q2i.at < q2.length && others.length < most && vnow() < end3) {
              const q0 = q2[q2i.at++]!
              for (const input of combos) { used.etries++; const next = stepIn(tb, p2, q0.st, input); if (!next) continue; const q1 = {params: p2, st: next}, k1 = keyOf3(q1); if (!seen2.has(k1)) { seen2.add(k1); others.push(q1); q2.push(q1); if (visit && !visit(q1)) { halt = true; break } } }
            }
          }
        }
        // (then random walks from its last states, deeper than the BFS's levels reach: each step the first of a few
        // requests that changes the state, to the end of its share)
        const bfs = small.length
        for (let t = 0; !halt && cut && reqs.length && small.length < most && vnow() < end2; t++) {
          const from = small[Math.max(0, small.length - 1 - rnd(Math.min(small.length, 64)))]!, req = reqs.find(q => q.params === from.params)
          if (!req) break
          const bCheck = Math.max(4, ...Object.values(from.params).filter(v2 => v2 <= 8), ...ss.map(s => keyDom(s).length))
          let at = from.st
          for (let d = 0; !halt && d < 40 && vnow() < end2; d++) {
            let next: State | undefined, usedInput: Request | undefined
            for (let k = 0; k < 16 && !next; k++) {
              const input = req.combos[rnd(req.combos.length)]!
              used.etries++
              const s2 = stepOf(from.params, at, input)
              if (s2 && keyOf3({params: from.params, st: s2}) !== keyOf3({params: from.params, st: at})) { next = s2; usedInput = input }
            }
            if (!next) break
            const prev = at
            at = next
            const q1 = {params: from.params, st: at}, k1 = keyOf3(q1)
            if (!seen.has(k1)) {
              seen.add(k1); small.push(q1)
              if (parent && usedInput) parent.set(at, [prev, usedInput])
              if (checkInstanceState(from.params, at, bCheck)) break
            }
          }
        }
        opts.progress?.('join meters', {at: base ? 'small' : 'filter bfs', ...meters()})
        if (base) opts.progress?.('join small instance', {states: small.length, bfs, params: pvs.size, symmetric: symCanonOn && symConfig?.active ? symConfig.symmetricSorts.join() : sym.slice(0, rens.length > 1 ? sym.length : 0).join(), ms: Math.round(vnow()), took: Math.round(vnow() - t3)})
        return {small, others, bfs, cut, params: pvs.size, ms: Math.round(vnow() - t3)}
      }
      {
        let r0 = instance(() => 0, undefined, rand)
        if (earlyRefutation) return []
        // (a relation no state of the small instance holds a tuple of (a start its states never reach: three nodes can't
        // all be linked in pairs): the instance one element larger in one sort, the first that fills every relation)
        const none = (r: typeof r0) => Object.entries(m.relations ?? {}).some(([mp, srts]) => srts.length > 1 && ![...r.small, ...r.others].some(q => [...(q.st.maps[mp]?.values() ?? [])].some(c => c >= 1)))
        // (the sort with the most places in the relations first)
        const placesOf2 = (q: string) => [...ks.arity.keys()].filter(mp => ks.tupled.has(mp)).reduce((k, mp) => k + Array.from({length: ks.arity.get(mp)!}, (_, i) => ks.find(`${mp}:${i}`)).filter(t => t === q).length, 0)
        if (none(r0)) for (const s1 of [...ss].sort((a, b) => placesOf2(b) - placesOf2(a))) { if (stop() || earlyRefutation) break; const g1 = (q: string) => (q === s1 ? 1 : 0), req = smallReq.length; const r1 = instance(g1, undefined, rand); if (earlyRefutation) return []; if (!none(r1)) { smallReq.splice(0, req); r0 = r1; grown = g1; break } smallReq.length = req }
        const own = [...r0.small, ...r0.others], most = new Map<string, number>()
        samples.unshift(...r0.small)
        for (const q of own) for (const [mp, cs] of Object.entries(q.st.maps)) for (const c of cs.values()) most.set(mp, Math.max(most.get(mp) ?? 0, c))
        // (the rows given, where their cells take values the small instance's do (a yes/no's 1 at least): more states, not
        // more values, so the literals the cubes are made of are the instance's own)
        smallAll = [...[...(opts.rows ?? []), ...everystateRows].filter(q => Object.entries(q.st.maps).every(([mp, cs]) => [...cs.values()].every(c => c <= Math.max(1, most.get(mp) ?? 1)))), ...own]
      }
      // (a map read at a key of one sort whose values are keys of another, offset by a constant (Src[p] = n + 1): its
      // value at a key, less the offset, a key of the values' sort)
      const derived = Object.entries(m.step.maps ?? {}).flatMap(([mp, w]) => {
        if (!ks.plainRead.includes(mp) || !(mp in (m.maps ?? {}))) return []
        const key = ks.find(`M:${mp}`), sort = ks.find(`V:${mp}`)
        if (!ss.includes(key) || !ss.includes(sort) || key === sort) return []
        const leaves = (e: E): E[] => (e.op === 'if' ? [...leaves(e.then), ...leaves(e.else)] : [e])
        const offs = new Set(leaves(w.value).flatMap(l => (l.op === 'get' && l.map === mp ? [] : l.op === 'var' ? [0] : l.op === 'add' && l.a.op === 'var' && l.b.op === 'const' ? [l.b.value] : l.op === 'const' && l.value === 0 ? [] : [-1])))
        if (offs.size !== 1 || offs.has(-1)) return []
        const c = [...offs][0]!
        return [{mp, key, sort, at: (k: E): E => (c ? {op: 'sub', a: get(mp, k), b: n(c)} : get(mp, k))}]
      })
      const out: Form[] = []
      // Demand-driven relation uniqueness check over `smallAll` (keeps the 3-key cap on general multi-relation views):
      // detect relations with global singleton (`|active(R)| <= 1`) or single-slot functional uniqueness (`arity >= 3`,
      // one slot determines the rest) so 4/5-key uniqueness laws are expressed via sort-bounded 2/3-key projections.
      const singletonRels = new Set<string>(), funcRels = new Map<string, number[]>()
      if (Object.keys(m.relations ?? {}).length && smallAll.length) {
        for (const q of multi) {
          if (!ks.tupled.has(q.mp) || !m.relations?.[q.mp] || q.slots.length < 2) continue
          const ar = q.slots.length
          let anyActive = false, isSingleton = true
          const funcOk = ar >= 3 ? Array.from({length: ar}, () => true) : []
          for (const s0 of smallAll) {
            const cells = s0.st.maps[q.mp]
            if (!cells || !cells.size) continue
            const active: number[][] = []
            for (const [k2, v2] of cells) if (v2 >= 1) active.push(tupleOf(k2, ar))
            if (!active.length) continue
            anyActive = true
            if (active.length > 1) {
              isSingleton = false
              for (let p = 0; p < funcOk.length; p++) {
                if (!funcOk[p]) continue
                const seenSlot = new Set<number>()
                for (const t of active) {
                  if (seenSlot.has(t[p]!)) { funcOk[p] = false; break }
                  seenSlot.add(t[p]!)
                }
              }
            }
            if (!isSingleton && funcOk.every(ok => !ok)) break
          }
          if (!anyActive) continue
          if (isSingleton) singletonRels.add(q.mp)
          else {
            const ps = funcOk.flatMap((ok, p) => (ok ? [p] : []))
            if (ps.length) funcRels.set(q.mp, ps)
          }
        }
      }
      for (const counts of width.reduce<number[][]>((acc, w) => acc.flatMap(c => Array.from({length: w + 1}, (_, k) => [...c, k])), [[]])) {
        const keys0 = ss.flatMap((s, i) => Array.from({length: counts[i]!}, () => s)), vars0 = keys0.map((_, i) => `key${i + 1}$enum`)
        // (on a rule of relations three keys at most, a map's value as a fourth: the cubes over its tuples read no more)
        if (!keys0.length || keys0.length > (Object.keys(m.relations ?? {}).length ? 3 : 5) || stop()) continue
        // (a view of all the maps first; where its literals are too many, a view of each tuple map alone and of each two,
        // beside the maps of plain keys: a cube reads two or three literals, so two relations at a time hold it)
        // (and a view of these keys with a map's value at one of them as one more key, of the values' sort: Src(q) − 1,
        // a node a packet holds, at a relation's parts: Pend(q, c, _) ∧ ¬T(Src(q) − 1, c, Src(q) − 1). Distinct from the
        // view's keys of that sort, as they are from each other: where it is one of them, the smaller view's cube says it)
        type Der = {mp: string, src: number, sort: string, term: E}
        const tries: {only?: Set<string>, onlyMaps?: Set<string>, der?: Der}[] = [{}, ...derived.flatMap(d => keys0.flatMap((s, i) => (s === d.key && keys0.filter(t => t === s).length === 1 && multi.some(q => ks.tupled.has(q.mp) && q.slots.includes(d.sort)) ? [{der: {mp: d.mp, src: i, sort: d.sort, term: d.at(x(vars0[i]!))}}] : [])))]
        for (let ti = 0; ti < tries.length && !stop(); ti++) {
        const {only, onlyMaps, der} = tries[ti]!, inView = (mp: string) => (!only || !ks.tupled.has(mp) || only.has(mp)) && (!onlyMaps || onlyMaps.has(mp))
        const keys = der ? [...keys0, `D:${der.mp}`] : keys0, vars = der ? [...vars0, `der${ti}$enum`] : vars0, slot = der ? [...keys0, der.sort] : keys0
        const places: E[] = [], mapsAt: string[][] = [], covers: number[][] = [], pats: (number[] | undefined)[] = [], proj: (Proj | undefined)[] = []
        keys.forEach((s, i) => { if (ks.plainMaps(s).length) { places.push(x(vars[i]!)); mapsAt.push(ks.plainMaps(s)); covers.push([i]) } })
        const compMaps = comp ? ks.composedMaps.filter(inView) : []
        if (comp && compMaps.length) keys.forEach((a, i) => keys.forEach((b, j) => { if (a === comp[0] && b === comp[1]) { places.push(ks.compose(x(vars[i]!), x(vars[j]!))); mapsAt.push(compMaps); covers.push(i === j ? [i] : [i, j]) } }))
        for (const q of multi) if (inView(q.mp)) for (const t of q.slots.reduce<number[][]>((acc, s) => acc.flatMap(p => slot.flatMap((k2, j) => (k2 === s ? [[...p, j]] : []))), [[]])) { pats[places.length] = t; places.push(ks.keyOf(q.mp, t.map(j => x(vars[j]!)))); mapsAt.push([q.mp]); covers.push([...new Set(t)]) }
        // (a relation's tuple with the view's keys at some of its parts, each once, the others free: P(x, _, y, _), the
        // relation projected on the parts the view reads)
        // (a map's value as a key there or not: Pend(q, c, _) beside T(Src(q), c, Src(q)))
        const place1 = (acc: number[][], s: string, i: number) => acc.flatMap(p => q2!.slots.flatMap((s2, pos) => (s2 === s && p[pos] === -1 ? [p.map((y, k) => (k === pos ? i : y))] : [])))
        let q2: typeof multi[number] | undefined
        for (const q of multi) if (inView(q.mp) && ks.tupled.has(q.mp) && m.relations?.[q.mp] && keys0.length < q.slots.length)
          for (const t of (q2 = q, ((base: number[][]) => (der ? [...base, ...place1(base, der.sort, keys0.length)] : base))(keys0.reduce<number[][]>((acc, s, i) => place1(acc, s, i), [q.slots.map(() => -1)]))).concat(keys0.length === 1 && !der && singletonRels.has(q.mp) ? [q.slots.map(() => -1)] : [])) {
            if (!t.includes(-1)) continue
            const free: string[] = [], freeBounds: C[] = []
            t.forEach((k, pos) => {
              if (k >= 0) return
              const fv = `free${++freeCount}$enum`, s = q.slots[pos]!
              free.push(fv)
              if (((comp && s === comp[1]) || multi.some(q3 => !ks.tupled.has(q3.mp) && q3.slots.slice(1).includes(s))) && !bounds.has(s)) freeBounds.push(atMost(x(fv), n(pairing!.n - 1)))
              for (const g of [...new Set((bounds.get(s) ?? []).map(g2 => JSON.stringify(substC(g2, {vars: {[KEY]: x(fv)}, maps: {}, flags: {}}))))]) freeBounds.push(JSON.parse(g) as C)
            })
            const fr = [...free]
            pats[places.length] = t; proj[places.length] = {mp: q.mp, n: t.length, at: t, free, ...(freeBounds.length ? {bounds: freeBounds} : {})}
            places.push(tuple(t.map(k => x(k < 0 ? fr.shift()! : vars[k]!)))); mapsAt.push([q.mp]); covers.push([...new Set(t.filter(k => k >= 0))])
          }
        for (const f of fnHi) if (compMaps.length) keys.forEach((a, i) => keys.forEach((b, j) => { if (a === ks.find(`F:${f}`) && b === comp![1]) { places.push(ks.compose(get(f, x(vars[i]!)), x(vars[j]!))); mapsAt.push(compMaps); covers.push(i === j ? [i] : [i, j]) } }))
        // (and a two-part map's row a function of a key, as a composed map's: Pending[idn(x)·N + y])
        for (const {f, q} of fnRows)
          if (inView(q.mp)) keys.forEach((a, i) => keys.forEach((b, j) => { if (a === ks.find(`F:${f}`) && b === q.slots[1]) { places.push(ks.composeAll([get(f, x(vars[i]!)), x(vars[j]!)])); mapsAt.push([q.mp]); covers.push(i === j ? [i] : [i, j]) } }))
        const names = [...['x', 'y', 'z', 'w', 'u'].slice(0, keys0.length), ...(der ? [`${der.mp}(${'xyzwu'[der.src]})`] : [])], fns = Object.keys(m.fns ?? {}).filter(f => ordered(`V:${f}`) && ss.includes(ks.find(`F:${f}`)))
        const extra: {name: string, term: E, eq?: number[]}[] = [...keys.flatMap((q, i) => (ordered(q) ? [{name: names[i]!, term: x(vars[i]!)}] : [])), ...fns.flatMap(f => keys.flatMap((q, i) => (q === ks.find(`F:${f}`) ? [{name: `${f}(${names[i]})`, term: get(f, x(vars[i]!))}] : [])))]
        // (on a rule of relations, a map's value at a key that is a key of a sort the view holds, beside each such key: is
        // it that key (Link(x) = x, Src(q) = y), a 0 or a 1)
        if (Object.keys(m.relations ?? {}).length) keys0.forEach((s0, i) => { for (const mp of ks.plainMaps(s0)) { const sv = ks.find(`V:${mp}`); if (sv !== s0 && !ss.includes(sv)) continue; slot.forEach((s1, j) => { if (s1 === sv && !(der?.src === i && der?.mp === mp && (j === keys0.length || keys0[j] === der.sort))) extra.push({name: `${mp}(${names[i]})=${names[j]}`, term: {op: 'if', c: same(get(mp, x(vars[i]!)), x(vars[j]!)), then: n(1), else: n(0)}, eq: [...new Set([i, j, ...(j === keys0.length && der ? [der.src] : [])])]}) }) } })
        if (relationalSupport) keys0.forEach((s, i) => { for (const mp of ks.plainMaps(s)) {
          const sv = ks.find(`V:${mp}`), gs = bounds.get(sv)
          if (gs?.length) extra.push({name: `${mp}(${names[i]}) in range`, term: {op: 'if', c: substC(all(...gs), {vars: {[KEY]: get(mp, x(vars[i]!))}, maps: {}, flags: {}}), then: n(1), else: n(0)}, eq: [i]})
        } })
        let frame = all(...keys.flatMap((s, i) => [...(((comp && s === comp[1]) || multi.some(q => !ks.tupled.has(q.mp) && q.slots.slice(1).includes(s))) && !bounds.has(s) ? [atMost(x(vars[i]!), n(pairing!.n - 1))] : []), ...[...new Set((bounds.get(s) ?? []).map(g => JSON.stringify(substC(g, {vars: {[KEY]: x(vars[i]!)}, maps: {}, flags: {}}))))].map(t => JSON.parse(t) as C), ...keys.slice(0, i).flatMap((t, j) => (t === s ? [not(same(x(vars[j]!), x(vars[i]!)))] : []))]))
        // (a view with more than 48 places of tuple maps has more than 96 literals of its tuples alone: split at once)
        const tm0 = [...new Set(mapsAt.flat().filter(mp => ks.tupled.has(mp)))]
        if (!only && !onlyMaps && tm0.length > 1 && mapsAt.filter(mps => mps.some(mp => ks.tupled.has(mp))).length > 48) {
          if (treewidthViewsOn) {
            const pInfos = mapsAt.flatMap((mps, pi) => mps.filter(mp => ks.tupled.has(mp)).map(mp => ({id: pi, map: mp, reads: covers[pi] ?? [], litEstimate: proj[pi] ? 1 : 2})))
            for (const plan of planFactoredSubViews(keys.length, pInfos, 96)) tries.push({only: new Set(plan.maps), der})
          } else {
            tries.push(...tm0.map(mp => ({only: new Set([mp]), der})), ...(tm0.length > 2 ? tm0.flatMap((a, i) => tm0.slice(i + 1).map(b => ({only: new Set([a, b]), der}))) : []))
          }
          continue
        }
        if (der) { covers.forEach(c => { if (c.includes(keys0.length) && !c.includes(der.src)) c.push(der.src) }); frame = all(frame, ...keys0.flatMap((s, i) => (s === der.sort ? [not(same(x(vars[keys0.length]!), x(vars0[i]!)))] : []))) }
        const vi = views.length
        addView({vars, names, places, covers, frame, need: keys.length, printable: false, ...(proj.length ? {proj} : {}), ...(der ? {defs: [...vars0.map(() => undefined), der.term]} : {})}, mapsAt, st => keys.map(s => ks.valuesAt(st, s)), Math.max(2, Math.floor(64 ** (1 / keys.length))), extra, true)
        // (the rows: every small state's, distinct, at most 20,000; the view's own rows stop at its first states, the shallow
        // ones, so a deep state's (a leader's) would be left out)
        viewSorts.set(vi, keys)
        viewPats.set(vi, pats)
        const v = views[vi]!, R: Float64Array[] = [], seenRows = new Set<string>()
        // Deduplicate by the atoms this view's literals can read, not by the
        // growing zero-filled columns of every previously enumerated view.
        const rowAtoms = [...v.atoms, ...modes.filter(mo => !atoms[mo.atom]!.cell && !atoms[mo.atom]!.param).map(mo => mo.atom)]
        for (const q of smallAll.length ? smallAll : []) { if (R.length >= (rel ? 8_000 : 20_000)) break; for (const row of withTable(q.params, () => v.rowsOf(q.params, q.st))) { const r = valuesOf(row), k2 = relationalSupport ? rowAtoms.map(i => r[i]).join(',') : vecKey(r); if (!seenRows.has(k2)) { seenRows.add(k2); R.push(r) } } }
        if (!R.length) R.push(...distinctRows(v.rowsOf).slice(0, 3000).map(valuesOf))
        try { if (!m.params.length) R.push(...v.rowsOf({}, run.init({})).map(valuesOf)) } catch { /* (the samples hold the start) */ }
        // (each literal with the rows it is true at, as bits; `id` its atoms, `name` its text under a renaming of the keys)
        const W = Math.ceil(R.length / 32), lits: {lit: Lit, id: string, name: (ren: number[]) => string, spec: CubeLiteralSpec, reads: number[], bits: Uint32Array, before?: [number, number], state: boolean}[] = []
        const where = (i: number) => { const pl = atoms[i]!.place; return pl === undefined ? [] : covers[pl]! }
        // (an extra atom's key, and its function where it is one)
        const keyOf2 = (i: number) => { const t = atoms[i]!.term; return t?.op === 'var' ? v.vars.indexOf(t.name) : t?.op === 'get' && t.key.op === 'var' ? v.vars.indexOf(t.key.name) : -1 }
        const fnOf = (i: number) => { const t = atoms[i]!.term; return t?.op === 'get' ? t.map : undefined }
        // (a tuple's place by its parts, the free ones _: T(x, y, x) and T(x, x, y) are two)
        const termTexts = new Map<string,string>()
        const term = (i: number, ren: number[]): string => {
          const key = `${i}:${ren.join(',')}`, old = termTexts.get(key); if(old!==undefined)return old
          const a=atoms[i]!, value = a.place !== undefined ? `${a.parts[0]![0].split(AT)[2]}[${(pats[a.place] ?? where(i)).map(k => (k < 0 ? '_' : ren[k])).join()}]` : keyOf2(i) >= 0 ? `${fnOf(i) ?? ''}#${ren[keyOf2(i)]}` : a.term ? JSON.stringify(a.term,(k,v)=>{const j=k==='name'?vars.indexOf(v):-1;return j>=0?vars[ren[j]!]:v}) : `s${i}`
          termTexts.set(key,value);return value
        }
        const atomSpecs = new Map<number, CubeLiteralSpec>()
        const atomSpec = (i: number): CubeLiteralSpec => {
          let sp = atomSpecs.get(i)
          if (sp) return sp
          const a = atoms[i]!
          if (a.place !== undefined) {
            const pat = pats[a.place] ?? where(i)
            const mp = a.parts[0]![0].split(AT)[2]!
            sp = {tag: `P:${mp}[${pat.map(k => (k < 0 ? '_' : '*')).join(',')}]`, args: pat.filter(k => k >= 0)}
          } else if (keyOf2(i) >= 0) {
            sp = {tag: `F:${fnOf(i) ?? ''}`, args: [keyOf2(i)]}
          } else if (a.term) {
            const args: number[] = []
            const tmpl = JSON.stringify(a.term, (k, val) => {
              if (k === 'name' && typeof val === 'string') {
                const j = vars.indexOf(val)
                if (j >= 0) { args.push(j); return `$${args.length - 1}` }
              }
              return val
            })
            sp = {tag: `T:${tmpl}`, args}
          } else {
            sp = {tag: `S:${i}`, args: []}
          }
          atomSpecs.set(i, sp)
          return sp
        }
        const eqAt = new Map(extra.flatMap((t, j) => (t.eq ? [[v.atoms[j]!, t.eq] as [number, number[]]] : [])))
        const reads = (i: number) => eqAt.get(i) ?? (keyOf2(i) >= 0 ? [keyOf2(i)] : where(i))
        const add = (lit: Lit, id: string, name: (ren: number[]) => string, spec: CubeLiteralSpec, rd: number[], holds: (r: Float64Array) => boolean, before?: [number, number]) => {
          const bits = new Uint32Array(W)
          R.forEach((r, k) => { if (holds(r)) bits[k >> 5]! |= 1 << (k & 31) })
          lits.push({lit, id, name, spec, reads: rd, bits, ...(before ? {before} : {}), state: ('at' in lit ? [lit.at.atom] : lit.lin.coef.map(([a]) => a)).some(a => atoms[a]!.place !== undefined || eqAt.has(a) || (!atoms[a]!.term && !atoms[a]!.param))})
        }
        const paramValued = new Set([...bounding.values()].flatMap(s => [...s]))
        const valued = (i: number) => atoms[i]!.place !== undefined && !!valueSort(atoms[i]!.parts[0]![0].split(AT)[2]!)
        const nilValued = (i: number) => valued(i) || (atoms[i]!.place !== undefined && paramValued.has(ks.find(`V:${atoms[i]!.parts[0]![0].split(AT)[2]!}`)))
        for (const i of [...v.atoms.filter(j => !atoms[j]!.int && (!atoms[j]!.term || eqAt.has(j))), ...modes.filter(mo => !atoms[mo.atom]!.cell && !atoms[mo.atom]!.param).map(mo => mo.atom)]) {
          // (a relation's tuple: in it or not, whether or not the rows take both: "never in it" is a cube of one literal)
          const rel = atoms[i]!.place !== undefined && ks.tupled.has(atoms[i]!.parts[0]![0].split(AT)[2]!) && !!m.relations?.[atoms[i]!.parts[0]![0].split(AT)[2]!]
          const vals = rel || eqAt.has(i) ? [0, 1] : [...new Set(R.map(r => r[i]!))].sort((a, b) => a - b)
          // (a value of a key's sort: 0 and >= 1 (nil vs non-nil), beside any order literals below)
          // (a projected place: only that it holds)
          for (const value of atoms[i]!.place !== undefined && proj[atoms[i]!.place!] ? [1] : nilValued(i) ? [...vals.filter(q => q === 0), ...(vals.some(q => q > 0) ? [1] : [])] : vals.length <= 3 || few(vals) ? vals : []) {
            const top = value > 0 && (nilValued(i) || value === vals.at(-1))
            const sp = atomSpec(i)
            add(top ? {lin: {coef: [[i, -1]], d: -value}} : {at: {atom: i, value}}, `${i}`, ren => `${term(i, ren)}=${value}`, {tag: `${sp.tag}=${value}`, args: sp.args}, reads(i), r => (top ? r[i]! >= value : r[i] === value))
          }
        }
        // (an ordered sort's keys and values compared: t ≤ u and u < t, of a key and a value or two values)
        const ts = v.atoms.filter(i => keyOf2(i) >= 0 || valued(i))
        const sortOf2 = (i: number) => vf(fnOf(i) ? `V:${fnOf(i)}` : keyOf2(i) >= 0 ? keys[keyOf2(i)]! : valueSort(atoms[i]!.parts[0]![0].split(AT)[2]!)!)
        for (const [a2, i] of ts.entries()) for (const j of ts.slice(a2 + 1)) {
          if (sortOf2(i) !== sortOf2(j) || (relationalSupport && !ordered(sortOf2(i)))) continue
          // (two keys of one sort are distinct: one before the other)
          const keysOnly = !fnOf(i) && !fnOf(j) && atoms[i]!.place === undefined && atoms[j]!.place === undefined
          for (const [p, q] of [[i, j], [j, i]] as const) {
            const sp = atomSpec(p), sq = atomSpec(q)
            for (const d of keysOnly ? [-1] : [0, -1]) add({lin: {coef: [[p, 1], [q, -1]], d}}, `${i}~${j}`, ren => `${term(p, ren)}<=${d}+${term(q, ren)}`, {tag: `O:${sp.tag}<=${d}+${sq.tag}`, args: [...sp.args, ...sq.args]}, [...reads(p), ...reads(q)], r => r[p]! - r[q]! <= d, keysOnly ? [keyOf2(p), keyOf2(q)] : undefined)
          }
        }
        used.rows += R.length * lits.length
        // (a literal true at every row is in no minimal cube, and one true at none is a cube alone: the others count)
        const ones = (b: Uint32Array) => { let c = 0; for (const w of b) c += popcount(w); return c }, informative = lits.filter(l => { const c = ones(l.bits); return c > 0 && c < R.length })
        opts.progress?.('join view', {keys: keys.join(), ...(only ? {only: [...only].join()} : onlyMaps ? {only: [...onlyMaps].join()} : {}), places: places.length, lits: lits.length, informative: informative.length, rows: R.length, names: lits.map(l => l.name(keys.map((_, i) => i))).join(' ').slice(0, 900)})
        if (informative.length > 96) {
          const tm = [...new Set(mapsAt.flat().filter(mp => ks.tupled.has(mp)))]
          if (!only && !onlyMaps && tm.length > 1) {
            if (treewidthViewsOn) {
              const pInfos = mapsAt.flatMap((mps, pi) => mps.filter(mp => ks.tupled.has(mp)).map(mp => ({id: pi, map: mp, reads: covers[pi] ?? [], litEstimate: proj[pi] ? 1 : 2})))
              for (const plan of planFactoredSubViews(keys.length, pInfos, 96)) tries.push({only: new Set(plan.maps), der})
            } else {
              tries.push(...tm.map(mp => ({only: new Set([mp]), der})), ...(tm.length > 2 ? tm.flatMap((a, i) => tm.slice(i + 1).map(b => ({only: new Set([a, b]), der}))) : []))
            }
          } else if (treewidthViewsOn && !only && !onlyMaps) {
            const multiMaps = [...new Set(mapsAt.flat().filter(mp => !ks.plainRead.includes(mp)))]
            if (multiMaps.length > 1) {
              const pInfos = mapsAt.flatMap((mps, pi) => mps.filter(mp => !ks.plainRead.includes(mp)).map(mp => ({id: pi, map: mp, reads: covers[pi] ?? [], litEstimate: 2})))
              for (const plan of planFactoredSubViews(keys.length, pInfos, 96)) tries.push({onlyMaps: new Set(plan.maps), der})
            }
          }
          continue
        }
        const empty = (b: Uint32Array) => !bitIntersects([b]), and = bitIntersection
        const none = (ls: number[]) => !bitIntersects(ls.map(l => lits[l]!.bits))
        // (a renaming of a sort's keys moves each literal to the place its keys go to)
        let permsCache: number[][] | undefined
        const getPerms = () => (permsCache ??= keys.reduce<number[][]>((acc, s) => acc.flatMap(p => keys.flatMap((t, j) => (t === s && !p.includes(j) ? [[...p, j]] : []))), [[]]))
        const canon = symCanonOn
          ? (ls: readonly number[]) => canonicalizeCube(keys, ls.map(l => lits[l]!.spec))
          : (ls: readonly number[]) => getPerms().map(ren => ls.map(l => lits[l]!.name(ren)).sort().join('&')).sort()[0]!
        const seen = new Set<string>(), found: number[][] = []
        // A derived key adds frame disequalities `der != key_i` only when `keys0` contains at least one key of `der.sort`;
        // otherwise a cube that does not directly read `keys0.length` is a pure duplicate of the base view.
        const derConstrains = !!der && keys0.some(s => s === der.sort)
        const dfs = (from: number, chosen: number[], size: number, bits?: Uint32Array, most = 400) => {
          for (let j = from; j < lits.length && found.length < most; j++) {
            if (chosen.some(c => lits[c]!.id === lits[j]!.id)) continue
            const now2 = [...chosen, j], next = lits[j]!.bits
            // A leaf only asks whether any row holds the cube. Stop at its first witness,
            // without materializing a bitmap (also for each minimality check).
            if (now2.length < size) { const b = bits ? and(bits, next) : next; if (!empty(b)) dfs(j + 1, now2, size, b, most); continue }
            if (bitIntersects(bits ? [bits, next] : [next]) || now2.some((_, k) => now2.length > 1 && none(now2.filter((__, q) => q !== k)))) continue
            // (a cube reading no state (keys and functions alone) is a fact of the functions' tables, or false: none)
            if (contradicts(now2.map(l => lits[l]!.lit)) || !now2.some(l => lits[l]!.state) || oneSided(now2.map(l => lits[l]!.lit), vi)) continue
            const read = new Set(now2.flatMap(l => lits[l]!.reads)), k2 = canon(now2)
            if (der && derConstrains && read.has(der.src)) read.add(keys0.length)
            if (read.size === keys.length && !seen.has(k2)) { seen.add(k2); found.push(now2) }
          }
        }
        // (four literals where a view's literals are few: a ring's order of three keys with what holds there)
        const all0 = lits.map(l => l.lit)
        // Small samples may make a premise empty without making it impossible. Retain
        // cross-relation implications as alternatives to that stronger empty law.
        if (relationalSupport) {
          const mapAt = (j: number) => { const is = atomsIn(formOf([lits[j]!.lit])); return is.length === 1 && atoms[is[0]!]!.place !== undefined ? atoms[is[0]!]!.parts[0]![0].split(AT)[2] : undefined }
          const pos = lits.flatMap((l,j) => 'lin' in l.lit && l.lit.lin.d === -1 && l.lit.lin.coef.length === 1 && l.lit.lin.coef[0]![1] === -1 && mapAt(j) ? [j] : [])
          const neg = lits.flatMap((l,j) => 'at' in l.lit && l.lit.at.value === 0 && m.relations?.[mapAt(j) ?? ''] && ones(l.bits) < R.length ? [j] : [])
          const controls = lits.flatMap((l,j) => atomsIn(formOf([l.lit])).some(i => atoms[i]!.place === undefined && !atoms[i]!.cell && !atoms[i]!.term && !atoms[i]!.param) ? [j] : [])
          const keep = (js: number[], p: number) => {
            if (der && !derConstrains && !js.some(j => lits[j]!.reads.includes(keys0.length))) return
            if (new Set(js.flatMap(j => lits[j]!.reads)).size !== keys.length || !none(js) || contradicts(js.map(j => lits[j]!.lit))) return
            const f = formOf(js.map(j => lits[j]!.lit), vi)
            const posAtom = atomsIn(formOf([lits[p]!.lit]))[0]!, pattern = pats[atoms[posAtom]!.place!] ?? []
            const repeated = js.reduce((sum,j) => { const a=atomsIn(formOf([lits[j]!.lit]))[0]!, ps=(pats[atoms[a]!.place!]??[]).filter(k=>k>=0); return sum+ps.length-new Set(ps).size },0)
            const excess = keys0.filter((_,k) => !lits[p]!.reads.includes(k)).length
            const missingImage = der ? js.filter(j => j !== p && !lits[j]!.reads.includes(keys0.length)).length : 0
            let wrongRole = 0
            if (der) for (const j of js.filter(j => j !== p)) { const a = atomsIn(formOf([lits[j]!.lit]))[0]!, pat = pats[atoms[a]!.place!] ?? []; for (const [pos, maps] of imagePlaces.get(mapAt(j) ?? '') ?? []) if (maps.has(der.mp)) wrongRole += pat[pos] === keys0.length ? -1 : 1 }
            bridges.set(f, {observed: !empty(lits[p]!.bits), premise: `${mapAt(p)}:${js.length}`, cost: excess * 100 + wrongRole * 20 + missingImage * 10 + (pattern.includes(keys0.length) ? 5 : 0) + repeated * 2 + keys0.length}); out.push(f)
          }
          for (const p of pos) {
            if (!empty(lits[p]!.bits)) for (const c of controls) keep([p,c], p)
            for (const a of neg) if (mapAt(a) !== mapAt(p) && lits[a]!.reads.some(k => lits[p]!.reads.includes(k))) {
              keep([p,a], p)
              if (der && (opts.cubes ?? 3) >= 3) for (const b of neg) if (b > a && mapAt(b) !== mapAt(a) && mapAt(b) !== mapAt(p)) keep([p,a,b], p)
            }
          }
        }
        dfs(0, [], 1)
        const found1 = found.map(ls => ls.map(l => lits[l]!.lit))
        found.length = 0
        lits.splice(0, lits.length, ...informative)
        // Cube-only callers discard wider cubes at the API boundary. Do not build
        // or data-filter them first: use the requested width during enumeration.
        const requestedWidth = opts.cubes || Infinity
        const maxWidth = Math.min(requestedWidth, lits.length <= 40 ? 4 : 3)
        if (treewidthViewsOn) {
          const sizes: number[] = []
          for (let sz = 2; sz <= maxWidth; sz++) sizes.push(sz)
          const twRes = enumerateFactoredCubes({
            numKeys: keys.length,
            lits,
            sizes,
            maxCubes: 400,
            ...(der && derConstrains ? {derivedKey: {src: der.src, target: keys0.length}} : {}),
            canonicalKey: canon,
            isValidCube: ls => !contradicts(ls.map(l => lits[l]!.lit)) && !oneSided(ls.map(l => lits[l]!.lit), vi),
            seenKeys: seen,
            shouldStop: stop,
          })
          found.push(...twRes.cubes)
        } else {
          for (let size = 2; size <= maxWidth; size++) dfs(0, [], size)
        }
        // (where they are more: the four-literal cubes with a chain of three keys of one sort, a < b < c (betweenness, and a
        // cycle's turns of it), the two order literals and any two others, 200 at most; and the doubled patterns below)
        if (lits.length > 40 && requestedWidth >= 4) {
          const at = found.length
          lits.forEach((a, i) => lits.forEach((b, j) => { if (a.before && b.before && a.before[1] === b.before[0] && a.before[0] !== b.before[1] && found.length < at + 200) { const ab = and(a.bits, b.bits); if (!empty(ab)) dfs(0, [i, j], 4, ab, at + 200) } }))
          // (and "two of a pattern are one", DuoAI's: a two-literal pattern some row has, beside its image under a renaming of
          // the view's keys within their sorts (Transfer[z, x] and Ep[x] < z, twice: two live transfers), 200 at most)
          const byName = new Map(lits.map((l, i) => [l.name(keys.map((_, k) => k)), i])), at2 = found.length
          for (const ren of getPerms().filter(r => r.some((k, i) => k !== i))) for (let i = 0; i < lits.length && found.length < at2 + 200; i++) for (let j = i + 1; j < lits.length && found.length < at2 + 200; j++) {
            const i2 = byName.get(lits[i]!.name(ren)), j2 = byName.get(lits[j]!.name(ren))
            if (i2 === undefined || j2 === undefined || new Set([i, j, i2, j2]).size < 4 || lits[i]!.id === lits[j]!.id || empty(and(lits[i]!.bits, lits[j]!.bits))) continue
            const ls2 = [i, j, i2, j2]
            if (!none(ls2) || ls2.some((_, k) => none(ls2.filter((__, q) => q !== k))) || contradicts(ls2.map(l => lits[l]!.lit)) || oneSided(ls2.map(l => lits[l]!.lit), vi)) continue
            const read = new Set(ls2.flatMap(l => lits[l]!.reads)), k2 = canon(ls2)
            if (read.size === keys.length && !seen.has(k2)) { seen.add(k2); found.push(ls2) }
          }
        }
        known.set(vi, {R, lits: all0})
        out.push(...[...found1, ...found.map(ls => ls.map(l => lits[l]!.lit))].map(c => formOf(c, vi)))
        }
      }
      // Emit demand-driven projected uniqueness cubes for relations passing the `smallAll` singleton / functional check.
      if ((singletonRels.size || funcRels.size) && !stop()) {
        const boundsFor = (fv: string, s: string): C[] => {
          const out2: C[] = []
          if (((comp && s === comp[1]) || multi.some(q3 => !ks.tupled.has(q3.mp) && q3.slots.slice(1).includes(s))) && !bounds.has(s)) out2.push(atMost(x(fv), n(pairing!.n - 1)))
          for (const g of [...new Set((bounds.get(s) ?? []).map(g2 => JSON.stringify(substC(g2, {vars: {[KEY]: x(fv)}, maps: {}, flags: {}}))))]) out2.push(JSON.parse(g) as C)
          return out2
        }
        const emitPairCube = (q: typeof multi[number], sharedPos: number | undefined, diffPos: number) => {
          const keys = sharedPos === undefined ? [q.slots[diffPos]!, q.slots[diffPos]!] : [q.slots[sharedPos]!, q.slots[diffPos]!, q.slots[diffPos]!]
          const vars = keys.map((_, i) => `key${i + 1}$enum`), names = ['x', 'y', 'z'].slice(0, keys.length)
          const iA = sharedPos === undefined ? 0 : 1, iB = sharedPos === undefined ? 1 : 2
          const makeProj = (diffIdx: number): {place: E, pj: Proj} => {
            const pat = q.slots.map((_, pos) => (pos === sharedPos ? 0 : pos === diffPos ? diffIdx : -1))
            const free: string[] = [], freeBounds: C[] = []
            pat.forEach((k, pos) => {
              if (k >= 0) return
              const fv = `free${++freeCount}$enum`
              free.push(fv)
              freeBounds.push(...boundsFor(fv, q.slots[pos]!))
            })
            const fr = [...free]
            return {place: tuple(pat.map(k => x(k < 0 ? fr.shift()! : vars[k]!))), pj: {mp: q.mp, n: pat.length, at: pat, free, ...(freeBounds.length ? {bounds: freeBounds} : {})}}
          }
          const pA = makeProj(iA), pB = makeProj(iB)
          const places = [pA.place, pB.place], mapsAt = [[q.mp], [q.mp]]
          const covers = [sharedPos === undefined ? [iA] : [0, iA], sharedPos === undefined ? [iB] : [0, iB]]
          const proj: (Proj | undefined)[] = [pA.pj, pB.pj]
          const frame = all(...keys.flatMap((s, i) => boundsFor(vars[i]!, s)), not(same(x(vars[iA]!), x(vars[iB]!))))
          const vi = views.length
          addView({vars, names, places, covers, frame, need: keys.length, printable: false, proj}, mapsAt, st => keys.map(s => ks.valuesAt(st, s)), Math.max(2, Math.floor(64 ** (1 / keys.length))), [], true)
          viewSorts.set(vi, keys)
          const v = views[vi]!
          if (v.atoms.length !== 2) return
          const lits: Lit[] = v.atoms.map(a => ({lin: {coef: [[a, -1]], d: -1}}))
          let ok = true
          for (const s0 of smallAll) {
            for (const row of withTable(s0.params, () => v.rowsOf(s0.params, s0.st))) {
              if (valueOf(atoms[v.atoms[0]!]!, row) >= 1 && valueOf(atoms[v.atoms[1]!]!, row) >= 1) { ok = false; break }
            }
            if (!ok) break
          }
          if (ok) out.push(formOf(lits, vi))
        }
        for (const q of multi) {
          if (singletonRels.has(q.mp)) {
            for (let p = 0; p < q.slots.length; p++) emitPairCube(q, undefined, p)
          } else {
            const fps = funcRels.get(q.mp)
            if (fps) for (const sp of fps) for (let dp = 0; dp < q.slots.length; dp++) if (dp !== sp) emitPairCube(q, sp, dp)
          }
        }
      }
      const seenText = new Set<string>(), made1 = out.filter(f => { const t = textOf(f); return !set.some(g => textOf(g) === t) && !seenText.has(t) && !!seenText.add(t) })
      const made0 = rel && made1.length > 600 ? (relationalSupport ? diverse(made1) : [...made1].sort((a,b) => a.cube!.length-b.cube!.length)).slice(0, 600) : made1
      return env.GDP_POOL !== '0' ? dataFilter(made0) : made0
      // The pool's data filter (DuoAI's junk killed by data before any solver call; research/protocols/engine/DESIGN.md,
      // gen/pool): each cube asked at every reachable state of larger instances, one more element of every sort and then
      // of each sort alone, within a budget of its own (3 s, at most a tenth of what is left: half an instance's share its
      // BFS, uncut, the rest reading its states); a cube some row of such a state is in is no law, and goes
      function dataFilter(pool: Form[]): Form[] {
        // (in states, not time, so that a slow machine reads what a fast one does: each instance's states read as its BFS
        // finds them, until they stop killing, `quiet` (150) states in a row that kill no cube (ring's kills come up to its
        // 529th state, wo's to its 271st, distributed's to its 152nd), `most5` (1,000) at most;
        // its BFS ends there, a share of the engine's clock (30 s, a third of what is left) its outer bound. A slow
        // container that read fewer states left ring's pool at 47–61 cubes, not 44, and its first round past the wall:
        // research/protocols/engine/DESIGN.md, gen/laneA)
        const t5 = vnow(), share = Math.min(Number(env.GDP_POOL_MS ?? 30_000), (eUntil - t5) / 3)
        const quiet = Number(env.GDP_POOL_QUIET ?? 150), least5 = Number(env.GDP_POOL_LEAST ?? 0), most5 = Number(env.GDP_POOL_STATES ?? 1_000)
        const litAt = (l: Lit, r: Env) => ('at' in l ? valueOf(atoms[l.at.atom]!, r) === l.at.value : l.lin.coef.reduce((s2, [i, c]) => s2 + c * valueOf(atoms[i]!, r), 0) <= l.lin.d)
        const plans: ((q: string) => number)[] = [q => grown(q) + 1, ...(ss.length > 1 ? ss.map(s2 => (q: string) => grown(q) + (q === s2 ? 1 : 0)) : [])]
        let live = pool, states = 0
        for (const [k, grow] of plans.entries()) {
          if (!live.length || stop()) break
          const killed = new Set<Form>(), byView = new Map<number, Form[]>()
          for (const f of live) byView.set(f.view!, [...(byView.get(f.view!) ?? []), f])
          // Each literal is shared by many cubes. Read it once per row, lazily, retaining
          // the original cube/row order and the exact near-miss counts before a kill.
          const tables = new Map([...byView].map(([vi, fs]) => [vi, samplePredicates(fs.map(f => f.cube!), l => JSON.stringify(l), litAt)]))
          let read = 0, still = 0, lastKill = 0
          const r = instance(grow, share, seeded(29 + k), most5, q => {
            if (read >= most5 || (read >= (k ? 0 : least5) && still >= quiet) || stop()) return false
            states++; read++
            const before = killed.size
            for (const [vi, fs] of byView) {
              const alive = fs.filter(f => !killed.has(f))
              if (!alive.length) continue
              const rows = withTable(q.params, () => views[vi]!.rowsOf(q.params, q.st, true))
              const table = tables.get(vi)!, holds = table.on(rows)
              for (let fi = 0; fi < fs.length; fi++) {
                const f = fs[fi]!
                if (killed.has(f)) continue
                let near = 0
                for (let ri = 0; ri < rows.length; ri++) {
                  let off = 0
                  for (const l of table.groups[fi]!) if (!holds(l, ri) && ++off > 1) break
                  if (off === 0) { killed.add(f); break }
                  if (off === 1) near++
                }
                if (near) nearMiss.set(f, (nearMiss.get(f) ?? 0) + near)
              }
            }
            if (killed.size > before) lastKill = read
            still = killed.size > before ? 0 : still + 1
            return read < most5 && (read < (k ? 0 : least5) || still < quiet)
          })
          opts.progress?.('join meters', {at: `filter read ${k}`, read, lastKill, bfs: r.small.length + r.others.length, ...meters()})
          if (earlyRefutation) return []
          live = live.filter(f => !killed.has(f))
          // (no instance after one that kills nothing; GDP_POOL_STOP=0 runs them all)
          if (env.GDP_POOL_STOP !== '0' && k > 0 && !killed.size) break
        }
        opts.progress?.('join pool', {made: pool.length, left: live.length, states, ms: Math.round(vnow() - t5), real: Math.round(countedSearchNow() - t0)})
        return live
      }
    }
    // The control refined on demand (as CEGAR refines its predicates, here read off the rule): a counterexample to a
    // caller's law that the set allows and nothing rules out lies among the samples of its control state. A level of a
    // value the rule compares with a constant (the first, of the values the laws read first, whose levels keep the control
    // states within joinKeys) whose part of those samples and of the states joined in leaves it out (past its hull or a
    // bound, or with no state there at all) becomes a control value, and every state is joined again.
    const refine = (p: Point): boolean => { const recent = [p, ...negs.slice(-8)]; used.rows += recent.length; const ok = spaces.some(sp => sp.refine(recent)); if (ok) { stood.clear(); reached.length = 0 } return ok }
    // The engine, after a join that found nothing, on a rule of keyed maps whose scalars take few values (no counters;
    // research/protocols/engine/DESIGN.md): the template's cubes (DuoAI's ∀ candidates, research/protocols/enum/
    // DESIGN.md) read off the small instance, those the caller's and the kinds' laws don't imply; then Houdini, the
    // caller's laws first, every cube assumed: the CDCL search's refutation (its core settles the goal while the laws it
    // read stay) or model, else the proof path's. A model the interpreter reads as a real step out of the goal drops its
    // cube; one out of the caller's law from a state no small state is has its diagrams blocked as cubes, the caller asked
    // again first (IC3's order); the caller's law unproven otherwise ends it. A round with nothing real drops the
    // unsettled. The set is then proven, its trees kept. Later rounds leave a sums pass its reserve (core/dsl.ts's:
    // decentralized lock's) while the caller's law fails from the set.
    const engine = () => {
    if (sorts && callerLaws.some(l => l.keys?.length) && now() < until && !stop()) {
      if (!timed) { eS = {now: now(), epr: eprMeter.n, erows: used.erows, etries: used.etries, full: searchWork()}; eUntil = engineShare * (ms - 0.3 * eS.now) }
      opts.progress?.('join engine', {wall: Math.round(vnow()), eUntil: Math.round(eUntil)})
      opts.progress?.('join meters', {at: 'engine', ...meters()})
      // (a sums pass's reserve where one follows: 10 s, or a quarter of what is left where less is)
      const v0 = views.length, reserve = rule?.withMapSums(false) ? Math.min(10_000, (eUntil - vnow()) / 4) : 0
      const implied = (f: Form) => {
        const v = views[f.view!]!, sk = {vars: Object.fromEntries([...v.vars.filter((_, i) => !v.defs?.[i]), ...freeOf(f, v)].map(k => [k, x(`${k}#`)])), maps: {}, flags: {}}, hyps = [substC(substC(frameOf(f, v), defsOf(v)), sk), not(substC(substC(condOf(f), defsOf(v)), sk))]
        for (const l of given) {
          const b = [l.forall, ...(l.keys ?? [])].filter((q): q is string => !!q)
          if (v.vars.length ** b.length > 64) return false
          for (const t of b.reduce<string[][]>(acc => acc.flatMap(t2 => v.vars.map(k => [...t2, k])), [[]])) hyps.push(substC(l.holds, {vars: Object.fromEntries(b.map((q, k) => [q, sk.vars[t[k]!]!])), maps: {}, flags: {}}))
        }
        return 'tree' in withWall(wallUntil, () => budgeted(joinQueryMs / 8, until2 => grow({name: 'implied', hyps}, new Map(), {nodes: 0, until: until2})))
      }
      // (the cubes that read a map the caller's laws read first)
      const callerMaps = new Set(laws.flatMap(l => [...JSON.stringify(l.holds).matchAll(/"map":"([^"]+)"/g)].map(q => q[1]!)))
      const near = (f: Form) => (f.cube!.some(l => atomsIn(formOf([l])).some(i => callerMaps.has(atoms[i]!.parts[0]![0].split(AT)[2] ?? ''))) ? 0 : 1)
      // (the rounds over the data-filtered pool cut to its minimal cubes)
      const enumCubes = enumerated()
      if (earlyRefutation) return
      const minPool = env.GDP_POOL !== '0' ? minimal(enumCubes) : {kept: enumCubes, by: new Map<Form, Form[]>()}, made = minPool.kept
      if (opts.cubes) { cubesOut = made; return }
      const tEngine = vnow()
      let cubes: Form[] = []
      // (in turn by the maps a cube reads, those reading the caller's first: one of each kind before a second of any; in
      // a kind, the fewer literals first (DuoAI's minimal clauses), then the cube over more distinct keys (the law its
      // diagonal case is a case of))
      const mapsOfCube = (f: Form) => relationalSupport ? familyOf(f) : [...new Set(f.cube!.flatMap(l => atomsIn(formOf([l])).map(i => atoms[i]!.parts[0]![0].split(AT)[2] ?? '')))].sort().join()
      const byMaps = new Map<string, Form[]>()
      const width2 = (f: Form) => views[f.view!]!.vars.length
      const cubeReflex = (g: Form) => reflexCandOn ? scoreCubeCandidate(g.cube!.length, width2(g), mapsOfCube(g).length > 0, near(g) === 0, reflexTable) : 0
      for (const f of [...made].sort((a, b) => near(a) - near(b) || a.cube!.length - b.cube!.length || width2(b) - width2(a) || cubeReflex(b) - cubeReflex(a))) { const k2 = mapsOfCube(f); byMaps.set(k2, [...(byMaps.get(k2) ?? []), f]) }
      // (each turn the kinds in order of their own first cube: its fewer literals, then whether it reads the caller's maps)
      const kinds2 = [...byMaps.values()].sort((a, b) => a[0]!.cube!.length - b[0]!.cube!.length || near(a[0]!) - near(b[0]!)), turns: Form[] = []
      for (let i = 0; turns.length < made.length; i++) for (const fs of kinds2) if (fs[i]) turns.push(fs[i]!)
      // (every cube of at most two literals first, DuoAI's minimal clauses, the turns' order kept within each part)
      if (relationalSupport) turns.splice(0, turns.length, ...diverse(made)); else turns.sort((a, b) => Math.min(a.cube!.length, 3) - Math.min(b.cube!.length, 3))
      // (round 0 the minimal cubes, at most 24, or the whole enumeration where it is 16 or fewer; the rest by relevance to
      // the counterexamples, IC3's order)
      const whole = made.length <= 16
      for (const f of turns) { if (cubes.length >= (relationalSupport ? 96 : 24) || stop()) break; if ((whole || f.cube!.length <= (relationalSupport ? 3 : 2)) && !names.has(textOf(f)) && !implied(f)) cubes.push(f) }
      opts.progress?.('join enumerated', {views: views.length - v0, cubes: cubes.length, ms: Math.round(vnow())})
      opts.progress?.('join meters', {at: 'enumerated', ...meters()})
      opts.progress?.('join cubes', {cubes: cubes.map(textOf).join(' | ')})
      opts.progress?.('join made', {cubes: made.map(textOf).join(' | ')})
      // (a goal's proof within the search's own end, on the cost model's clock: a counted search inside it keeps the end)
      // (a goal's cap, on the engine's clock: the kernel's counted deadline and the EPR path's counted cap, so that the
      // goal ends at the same place on any machine; the search's wall, only its outer end)
      const within = <T>(end: number, f: () => T): T => { const left = Math.max(0, end - vnow()); return withWall(wallUntil, () => withEprCap(left * inferRates.epr, () => counted(fullRate, () => withDeadline(clock() + left, f), true))) }
      // (a model's values past the rule's constants renamed onto small ones in order, a gap kept up to 64: the step then
      // runs at every key, and the model's equalities, order, +1 and comparisons with the constants are kept)
      const top = Math.max(1024, ...[...JSON.stringify([m.step, m.assume ?? null, m.pre ?? null]).matchAll(/"value":(\d+)/g)].map(q => Number(q[1])))
      const smallOf = (w: Record<string, number>): Record<string, number> => {
        const big = [...new Set(Object.values(w).filter(v => v > top))].sort((a, b) => a - b)
        if (!big.length) return w
        const to = new Map<number, number>()
        big.forEach((v, i) => to.set(v, i ? to.get(big[i - 1]!)! + Math.min(64, v - big[i - 1]!) : top + 1))
        return Object.fromEntries(Object.entries(w).map(([c, v]) => [c, to.get(v) ?? v]))
      }
      const realCti = (w0: Record<string, number>, f: Form | undefined, others: Form[]) => { const w = smallOf(w0); return withFnsOf(w, () => {
        const {params, st} = stateOf(w), read = new Set([...others, f].map(g => g?.view))
        // (a model's cells past the keys the interpreter steps at every key, a million, left out)
        for (const cells of Object.values(st.maps)) for (const k of [...cells.keys()]) if (k > 1_000_000) cells.delete(k)
        const at = (s2: State): Point => ({scalar: withTerms({...params, ...s2.scalars}, s2), cells: [], views: views.map((v, i) => (read.has(i) ? v.rowsOf(params, s2) : []))})
        let post: State
        if (vnow() > eUntil) return false
        try { const next = relStep ? relStep(params, st, requestOf(w)) : run.step(params, st, requestOf(w)); if (!next) return false; post = next; stepNamed(st, post) } catch { return false }
        if (vnow() > eUntil) return false
        const before = at(st)
        if (!others.every(g => holdsAt(g, before))) return false
        lastPre = {params, st, w}
        if (!f) return breaks(params, post, st, requestOf(w))
        return (at(post).views[f.view!] ?? []).some(r => judged(f, r) && !holdsRow(f, r))
      }) }
      // (a cube false at a start: its start goal's model, judged at the interpreter's own start at the model's params (a
      // start is reachable, so it is a real counterexample); such a cube is not asked, nor kept)
      const startBad = new Map<Form, boolean>()
      // (the law at the model's keys, at the interpreter's start for the model's params, with the model's function values
      // where they keep the facts at those keys)
      const badAtStart = (f: Form, w0: Record<string, number>) => { const w = smallOf(w0), l = lawFor(f); return withFnsOf(w, () => { const {params} = stateOf(w); try {
        const st = run.init(params), env2: Env = {...params, ...st.scalars}
        for (const k of [l.forall, ...(l.keys ?? [])]) if (k) env2[k] = w[k] ?? w[`${k}#`] ?? 0
        const vals = [...new Set([l.forall, ...(l.keys ?? [])].filter((k): k is string => !!k).map(k => env2[k]!))]
        for (const fct of m.facts ?? []) { const b = [fct.forall, ...(fct.keys ?? [])].filter((q): q is string => !!q); if (vals.length ** b.length > 4096) return false
          for (const t of b.reduce<number[][]>(acc => acc.flatMap(t2 => vals.map(v => [...t2, v])), [[]])) if (!evalC(fct.holds, {...env2, ...Object.fromEntries(b.map((q, k) => [q, t[k]!]))}, st, m)) return false }
        return !evalC(l.holds, env2, st, m)
      } catch { return false } }) }
      const atStart = (f: Form): boolean => {
        let b = startBad.get(f)
        if (b === undefined) {
          const ls2 = [...given, lawFor(f)], g = obligations(forLaws(ls2).m, ls2, {}, given.length)[0]!
          const q = budgeted(joinQueryMs / 32, until2 => growCdcl(g, new Map(), {nodes: 0, until: until2}, {model: true, wall: wallUntil})) as Refuted
          b = !('tree' in q) && q.stuck === 'sat' && !!q.witness && badAtStart(f, q.witness)
          startBad.set(f, b)
        }
        return b
      }
      // (a counterexample's diagram (UPDR's, IC3PO's): in each template view, a row of its state no reachable small state's
      // row is, as the literals true there, generalized by taking out each literal while no small state's row is inside;
      // blocked as a law ¬diagram, at most four a counterexample)
      let lastPre: {params: Env, st: State, w: Record<string, number>} | undefined
      const reachedRows = new Map<number, Set<string>>()
      const diagrams = (pre: {params: Env, st: State}): Form[] => {
        const out2: Form[] = []
        for (const [vi, k] of known) {
          const seenR = reachedRows.get(vi) ?? new Set(k.R.map(vecKey)); reachedRows.set(vi, seenR)
          // (a model names some cells: the literals over those alone)
          for (const row of views[vi]!.rowsOf(pre.params, pre.st)) {
            const r = valuesOf(row)
            if (!unnamed.get(row) && seenR.has(vecKey(r))) continue
            let c = k.lits.filter(l => litHolds(l, r) && judged(formOf([l], vi), row))
            if (!c.length || k.R.some(y => inCube(c, y))) continue
            for (const l of [...c]) { const c2 = c.filter(x2 => x2 !== l); if (c2.length && !k.R.some(y => inCube(c2, y))) c = c2 }
            if (c.length <= 5 && !k.R.some(y => inCube(c, y)) && !oneSided(c, vi)) out2.push(formOf(c, vi))
            if (out2.length >= 4) return out2
          }
        }
        return out2
      }
      // ∀∃ (DuoAI's): where the caller's counterexample is a reachable small state's row in every view, a law
      // A → ∃y. B(y): A the scalars' literals (or none), B one or two literals of a one-key view at y, true at every small
      // state (A there, some key has B), B not at every key. Its witness a ghost (a value at the start, 0, and after
      // each step: an input where an update of a map B reads takes its branch, else the value before), the first that
      // holds along random runs of the small instance; then the ghost a state variable of the machine Houdini reads, its
      // law a goal, and the final proof the ∃ law with that witness (core/exists.ts's).
      type Ghost = {name: string, start: E, step: E, plain: Law, some: Law}
      let ghost: Ghost | undefined, ghosts: Ghost[] | undefined
      const ghosted = new WeakMap<Machine, Machine>()
      const withGhost = (mm: Machine): Machine => {
        if (!ghost) return mm
        let g = ghosted.get(mm)
        if (!g) { g = {...mm, state: {...mm.state, [ghost.name]: ghost.start}, step: {...mm.step, state: {...mm.step.state, [ghost.name]: ghost.step}}}; ghosted.set(mm, g) }
        return g
      }
      const ghostsOf = (): Ghost[] => {
        const out3: Ghost[] = []
        const states = samples.slice(0, 3000), conds = new Map<string, C>()
        for (const w of Object.values(m.step.maps ?? {})) walk(w.value, o => { if (o.op === 'if' && conds.size < 16) conds.set(JSON.stringify(o.c), o.c as C) })
        for (const [vi, k] of known) {
          const v = views[vi]!
          if (v.vars.length !== 1 || stop()) continue
          const keyed = (l: Lit) => atomsIn(formOf([l])).some(i => atoms[i]!.place !== undefined || !!atoms[i]!.term)
          if (k.lits.some(l => atomsIn(formOf([l])).some(i => atoms[i]!.place !== undefined && !!v.proj?.[atoms[i]!.place!]))) continue
          const As = [[], ...k.lits.filter(l => !keyed(l)).map(l => [l])], Bs0 = k.lits.filter(keyed)
          const off = (l: Lit) => !('at' in l) || l.at.value !== 0
          const Bs = [...Bs0.map(l => [l]), ...Bs0.flatMap((l, i) => Bs0.slice(i + 1).map(l2 => [l, l2]))].filter(b => !contradicts(b) && b.some(off))
          const rowsAt = states.map(q => v.rowsOf(q.params, q.st).map(valuesOf))
          for (const A of As) for (const B of Bs) {
            if (out3.length >= 6) return out3
            let some2 = false, notAll = false, ok = true
            for (const rows of rowsAt) {
              if (!rows.length || !inCube(A, rows[0]!)) continue
              some2 = true
              if (!rows.some(r => inCube(B, r))) { ok = false; break }
              if (!rows.every(r => inCube(B, r))) notAll = true
            }
            if (!ok || !some2 || !notAll) continue
            const y = `some$enum${vi}`, sub = {vars: {[v.vars[0]!]: x(y)}, maps: {}, flags: {}}
            const holds = any(...(A.length ? [condOf(formOf(A, vi))] : []), all(substC(v.frame, sub), substC(not(condOf(formOf(B, vi))), sub)))
            const name = `${A.length ? textOf(formOf(A, vi)) + ' else ' : ''}some ${textOf(formOf(B, vi))}`
            // (the witness: along random runs of the small instance, the first ghost the law holds at)
            witness: for (const c of [all(), ...conds.values()]) for (const i of m.inputs) {
              const step: E = {op: 'if', c, then: x(i), else: x(y)}
              let held2 = 0, bad = false
              for (const {params, combos} of smallReq) for (let walk2 = 0; walk2 < 40 && !bad; walk2++) {
                let st: State, g = 0
                try { st = run.init(params) } catch { break }
                for (let d = 0; d < 30 && !bad; d++) {
                  const input = combos[rand(combos.length)]!
                  try {
                    if (!allowed(m, run, params, st, input)) continue
                    const env2: Env = {...params, ...st.scalars, ...Object.fromEntries(m.inputs.map(i2 => [i2, input[i2] as number])), [y]: g}, seen2 = carriedView(m, st, input)
                    for (const [fl, c2] of Object.entries(m.step.flags ?? {})) env2[`?${fl}`] = evalC(c2, env2, seen2, m) ? 1 : 0
                    const next = run.step(params, st, input)
                    g = evalE(step, env2, seen2, m); st = next
                    if (evalC(holds, {...params, ...st.scalars, [y]: g}, st, m)) held2++; else bad = true
                  } catch { continue }
                }
              }
              if (bad || held2 < 50) continue
              out3.push({name: y, start: n(0), step, plain: {name, holds}, some: {name, holds, some: [y], witness: {ghost: {[y]: {start: n(0), step}}}}})
              break witness
            }
          }
        }
        return out3
      }
      // (a goal the CDCL search refuted, by the laws its core read: settled while each is still in the set, Houdini's
      // cores)
      // (`stands`: the goals proven since the set last lost a law; a set that only grows keeps their proofs)
      // (a goal's proof had every cube in the set as it stood: a drop takes back the proofs since the dropped cube came in)
      const settled = new Map<string, string[]>(), kept2 = new Set<Form>(), stands = new Set<string>(), provenAt = new Map<string, number>(), addedAt = new Map<Form, number>()
      const unstand = (gs: Iterable<Form>) => { const r = Math.min(...[...gs].map(g => addedAt.get(g) ?? 0)); for (const [nm, at] of provenAt) if (at >= r) { stands.delete(nm); provenAt.delete(nm) } }
      let held = false
      // (the counterexamples so far, each a state the set must rule out, the caller's and then the cubes' kept unsure (PDR's
      // obligations): the enumeration's cubes false there are the relevant ones, the most of the caller's first, then the
      // most of the cubes'; and the goals a round can afford, a quarter of what is left at the last round's cost a goal)
      type Pre = {params: Env, st: State, w: Record<string, number>}
      const pres: Pre[] = [], subs: Pre[] = [], preAt = new WeakMap<object, Point>()
      let perGoal = 0, houdinied = false
      const engineStart = vnow()
      const ptOf = (q: Pre) => { let pt = preAt.get(q); if (!pt) { pt = withFnsOf(q.w, () => pointOf(q.params, q.st)); preAt.set(q, pt) } return pt }
      // (a kernel model's state, its values past the rule's constants renamed small, its cells past a million left out)
      const preOf = (wit: Record<string, number>): Pre => { const w2 = smallOf(wit); return withFnsOf(w2, () => { const {params, st} = stateOf(w2); for (const cells of Object.values(st.maps)) for (const k of [...cells.keys()]) if (k > 1_000_000) cells.delete(k); return {params, st, w: w2} }) }
      // (the cubes dropped, never asked again: false at a start)
      const dead = new Set<string>()
      // (IC3's frames: a cube whose relative induction fails without a counterexample from a start is not dropped but
      // pending: out of the set the others assume, asked again (pushed) with the set and itself once the set has changed
      // since its last try, back in the set where that proves; twice at most)
      const pending = new Set<Form>(), tried = new Map<Form, string>(), backs = new Map<Form, number>()
      const versionOf = () => cubes.map(textOf).sort().join('|')
      // (what blocks a counterexample's state: the enumeration's minimal cubes false there (the antichain is the
      // generalization), or that may be (cells the model leaves unnamed), four at most (the frames' pushes prune the wrong
      // ones; distributed's needed blockers ranked 2nd to 4th): the false first, then those false at
      // the most of the counterexamples' states so far, then the fewest literals; else its diagrams)
      const seenCtis: Pre[] = []
      // (every cube ranked in the top eight at some counterexample: the pool a fixpoint's Houdini runs over)
      const pool = new Set<Form>()
      const blockers = (pre: Pre): Form[] => {
        const pt = ptOf(pre), pts = (seenCtis.push(pre), seenCtis.slice(-16).map(ptOf)), bs: Form[] = []
        const scored = made.filter(g => !dead.has(textOf(g)) && !pending.has(g)).map(g => ({g, f: !holdsAt(g, pt) ? 2 : mayFail(g, pt) ? 1 : 0})).filter(q => q.f).map(({g, f}) => ({g, k: f * 1024 + pts.filter(p2 => !holdsAt(g, p2)).length}))
        const ranked = scored.sort((a, b) => b.k - a.k || a.g.cube!.length - b.g.cube!.length || width2(b.g) - width2(a.g) || cubeReflex(b.g) - cubeReflex(a.g))
        for (const {g} of ranked.slice(0, 8)) pool.add(g)
        for (const {g} of ranked) { if (bs.length >= 4) break; if (!bs.some(h => textOf(h) === textOf(g)) && !atStart(g)) bs.push(g) }
        return bs.length ? bs : withFnsOf(pre.w, () => diagrams(pre)).filter(g => !dead.has(textOf(g)) && !atStart(g))
      }
      // (a cube that may be false at a counterexample: at a row where it reads cells the model doesn't name, every literal
      // the model does name in its pattern)
      const mayFail = (g: Form, pt: Point) => g.view !== undefined && (pt.views[g.view] ?? []).some(r => !judged(g, r) && g.cube!.every(l => { const h = formOf([l], g.view); return !judged(h, r) || !holdsRow(h, r) }))
      const relevant = (room: number, kept: Form[]): Form[] => {
        if (room <= 0 || !pres.length && !subs.length) return []
        const have = new Set([...kept.map(textOf), ...dead, ...[...pending].map(textOf)]), pts = pres.map(ptOf), sts = subs.slice(-32).map(ptOf)
        const scored = made.filter(g => !have.has(textOf(g)) && !names.has(textOf(g))).map(g => ({g, k: pts.filter(pt => !holdsAt(g, pt)).length * 4096 + pts.filter(pt => mayFail(g, pt)).length * 64 + sts.filter(pt => !holdsAt(g, pt)).length})).filter(q => q.k > 0)
        // (ties: the fewer literals, then reflex priority, then the fewer keys, the more particular law)
        scored.sort((a, b) => b.k - a.k || a.g.cube!.length - b.g.cube!.length || width2(a.g) - width2(b.g) || cubeReflex(b.g) - cubeReflex(a.g))
        const out3: Form[] = []
        for (const {g} of scored) { if (out3.length >= room || stop()) break; if (!implied(g) && !atStart(g)) out3.push(g) }
        return out3
      }
      // (minimal implication, DuoAI's: a cube B goes where a kept cube A's law implies B's law: A's keys sent into B's one
      // to one within each sort, each literal of A entailed by one of B's (the same; the same sum at a bound no larger; a
      // value at least A's bound); `by`, B's kept impliers)
      function minimal(pool: Form[]): {kept: Form[], by: Map<Form, Form[]>} {
        const letters = ['x', 'y', 'z', 'w', 'u'], tok = /\b([xyzwu])\b/g
        type L2 = {sum: string, d: number, at?: number}
        const litsOf = (f: Form, ren: number[]): L2[] => f.cube!.map(l => {
          const nm = (i: number) => atoms[i]!.name.replace(tok, (_, c: string) => letters[ren[letters.indexOf(c)]!]!)
          return 'at' in l ? {sum: nm(l.at.atom), d: 0, at: l.at.value} : {sum: l.lin.coef.map(([i, c]) => `${c}*${nm(i)}`).sort().join('+'), d: l.lin.d}
        })
        // (a projected place's free part, _, matches any key there: P[x, x, y, y] in it entails P[x, _, y, _] in it)
        const pat = new Map<string, RegExp>(), same3 = (a: string, b: string) => a === b || (a.includes('_') && (pat.get(a) ?? (pat.set(a, new RegExp(`^${a.replace(/[.*+?^${}()|[\]\\]/g, '\\$&').replace(/_/g, '(?:[xyzwu_]|\\w+\\([xyzwu]\\))')}$`)), pat.get(a)!)).test(b))
        const entails = (b: L2, a: L2) => (a.at !== undefined ? b.at !== undefined && b.sum === a.sum && b.at === a.at
          : b.at !== undefined ? same3(a.sum, `-1*${b.sum}`) && -b.at <= a.d : same3(a.sum, b.sum) && b.d <= a.d)
        const sortsOf = (f: Form) => viewSorts.get(f.view!) ?? []
        const maps2 = (sa: string[], sb: string[]): number[][] => sa.reduce<number[][]>((acc, s2) => acc.flatMap(r => sb.flatMap((t2, j) => (t2 === s2 && !r.includes(j) ? [[...r, j]] : []))), [[]])
        const own = new Map(pool.map(f => [f, litsOf(f, sortsOf(f).map((_, i) => i))]))
        const sameFamilyOrDer = (a: Form, b: Form) =>
          familyOf(a) === familyOf(b) ||
          (!views[a.view!]!.defs && !!views[b.view!]!.defs &&
            semanticMaps(a).join() === semanticMaps(b).join() &&
            controlOf(a) === controlOf(b) &&
            (bridges.get(a)?.premise ?? '') === (bridges.get(b)?.premise ?? ''))
        const implies = (a: Form, b: Form) => a !== b && (!relationalSupport || sameFamilyOrDer(a, b)) && maps2(sortsOf(a), sortsOf(b)).some(ren => { const la = litsOf(a, ren), lb = own.get(b)!; return la.every(x2 => lb.some(y2 => entails(y2, x2))) })
        // (ties: the cube with more free parts first, the weaker one, so the particular ones it implies go)
        const frees = (f: Form) => f.cube!.reduce((k, l) => k + atomsIn(formOf([l])).filter(i => atoms[i]!.name.includes('_')).length, 0)
        const order = [...pool].sort((p2, q2) => p2.cube!.length - q2.cube!.length || sortsOf(p2).length - sortsOf(q2).length || frees(q2) - frees(p2))
        const kept: Form[] = [], by = new Map<Form, Form[]>()
        for (const b of order) if (!kept.some(a => implies(a, b))) kept.push(b)
        for (const b of pool) if (!kept.includes(b)) by.set(b, kept.filter(a => implies(a, b)))
        return {kept: pool.filter(f => kept.includes(f)), by}
      }
      // The top-down phase (DuoAI's, research/protocols/engine/DESIGN.md gen/ring2, gen/ring3): the filtered minimal
      // pool, not given, not implied by the caller's laws, not false at a start; Houdini, each round every cube's goal with
      // the others assumed (decideLaw, a short cap first, the undecided again at a longer one only where the round would
      // end with no drop), every failure dropped at once, a cube a dropped one implied back where nothing kept implies it,
      // and only the goals whose proofs read a dropped cube asked again; then the caller's goals, the cone (their support,
      // closed under each cube's; a cube with no known support asked with the cone alone, a model's pre-state bringing in
      // the fixpoint's cubes false there), and prove() of the cone. A fixpoint that doesn't prove leaves the rounds below.
      // (by default where the pool is past what the rounds' first round takes, 24, and Houdini can afford it, 64: GDP_TD=1
      // always, GDP_TD=0 never)
      if ((env.GDP_TD === '1' || (env.GDP_TD !== '0' && made.length > 24 && made.length <= protoTune.tdMaxPool)) && !stop()) withTrees(() => withStrict(() => {
        const T0 = vnow(), ph = (o: Record<string, unknown>) => opts.progress?.('join td', {...o, td: Math.round(vnow() - T0), ...meters()})
        const by = minPool.by, q1 = Number(env.GDP_TD_Q1 ?? joinQueryMs * protoTune.tdQueryRatio), q2 = Number(env.GDP_TD_Q2 ?? q1)
        ph({phase: 'start', made: made.length, before: Math.round(tEngine - t0)})
        const fresh = (f: Form) => !names.has(textOf(f)) && !dead.has(textOf(f)) && !implied(f) && !atStart(f)
        let hs = made.filter(fresh)
        ph({phase: 'pool', cubes: hs.length})
        const uses = new Map<string, string[]>(), undecided = new Set<Form>(), reasked = new Set<Form>()
        let asked = new Set<Form>(hs)
        for (let r = 0; hs.length && vnow() < eUntil && !stop(); r++) {
          const ls = [...given, ...hs.map(lawFor)], mm = forLaws(ls).m, failed = new Set<Form>(), tr = vnow(), at = new Map(hs.map((f, i) => [f, given.length + i]))
          const ask = (f: Form, ms2: number) => {
            if (vnow() > eUntil) { undecided.add(f); return }
            const dl = within(Math.min(eUntil, vnow() + ms2), () => decideLaw(mm, ls, at.get(f)!))
            if (!dl) { undecided.add(f); return }
            undecided.delete(f)
            if (dl.proven) uses.set(textOf(f), dl.uses); else { failed.add(f); uses.delete(textOf(f)) }
          }
          // (a goal left undecided is kept, as optimistic Houdini keeps it, and asked again only once a round has dropped
          // nothing: a drop's round would ask it again at the same cap for nothing most rounds)
          let todo = r === 0 ? hs : hs.filter(f => asked.has(f) && !undecided.has(f))
          // (the goals with the most near misses in the larger instances first, and a failure dropped at
          // once, the round's later goals asked with the smaller set)
          if (env.GDP_TD_ORDER !== '0') {
            todo = [...todo].sort((a2, b2) => (nearMiss.get(b2) ?? 0) - (nearMiss.get(a2) ?? 0) || cubeReflex(b2) - cubeReflex(a2))
            let cur = hs.filter(f => !failed.has(f))
            for (const f of todo) {
              if (vnow() > eUntil) { undecided.add(f); continue }
              const ls2 = [...given, ...cur.map(lawFor)], dl = within(Math.min(eUntil, vnow() + q1), () => decideLaw(mm, ls2, given.length + cur.indexOf(f)))
              if (!dl) { undecided.add(f); continue }
              undecided.delete(f)
              if (dl.proven) uses.set(textOf(f), dl.uses); else { failed.add(f); uses.delete(textOf(f)); cur = cur.filter(g => g !== f) }
            }
          } else for (const f of todo) ask(f, q1)
          let second = 0
          // (each once: only re-ask undecided cubes when a longer cap `q2 > q1` is configured or `r > 0` where `hs` shrank)
          if (!failed.size && undecided.size && (q2 > q1 || r > 0)) for (const f of hs.filter(g => undecided.has(g) && !reasked.has(g))) { second++; reasked.add(f); ask(f, Math.max(q1, q2)) }
          ph({phase: 'round', round: r, cubes: hs.length, asked: todo.length, second, failed: failed.size, undecided: undecided.size, ms: Math.round(vnow() - tr)})
          if (!failed.size) break
          for (const f of failed) dead.add(textOf(f))
          const gone = new Set([...failed].map(textOf)), inSet = new Set(hs.filter(f => !failed.has(f)))
          const back = [...by].filter(([b, as]) => !inSet.has(b) && !dead.has(textOf(b)) && as.some(a => failed.has(a)) && !as.some(a => inSet.has(a))).map(([b]) => b).filter(fresh)
          hs = [...inSet, ...back]
          // (only the goals whose proofs read a dropped cube, the new ones, and the undecided are asked again)
          asked = new Set([...back, ...hs.filter(f => !uses.has(textOf(f)) || uses.get(textOf(f))!.some(u => gone.has(u)))])
        }
        if (stop() || vnow() > eUntil) { ph({phase: 'out of time'}); return }
        // (GDP_TD_DECIDED=1: the cubes Houdini left undecided out before the caller's goals: the cone of decided cubes)
        if (env.GDP_TD_DECIDED === '1') hs = hs.filter(f => !undecided.has(f))
        const tc = vnow(), need = new Set<string>()
        const callerFrom = (): boolean => {
          need.clear()
          const ls = [...given, ...hs.map(lawFor), ...(ghost ? [ghost.plain] : [])], mm = withGhost(forLaws(ls).m)
          for (const l of [...laws, ...(ghost ? [ghost.plain] : [])]) {
            const dl = within(Math.min(eUntil, vnow() + joinQueryMs), () => decideLaw(mm, ls, ls.findIndex(k => k.name === l.name)))
            if (!dl?.proven) return false
            for (const u of dl.uses) need.add(u)
          }
          return true
        }
        let callerOk = callerFrom()
        if (!callerOk && !ghosts) { ghosts = ghostsOf(); for (ghost = ghosts.shift(); ghost && !(callerOk = callerFrom()); ghost = ghosts.shift()); }
        const close = () => { for (const todo = [...need]; todo.length;) for (const u of uses.get(todo.pop()!) ?? []) if (!need.has(u)) { need.add(u); todo.push(u) } }
        close()
        for (let it = 0; callerOk && it < 8 && vnow() < eUntil && !stop(); it++) {
          const inCone = hs.filter(f => need.has(textOf(f))), open = inCone.filter(f => !uses.has(textOf(f)))
          if (!open.length) break
          const ls = [...given, ...inCone.map(lawFor), ...(ghost ? [ghost.plain] : [])], mm = withGhost(forLaws(ls).m)
          let grew = 0, settledN = 0
          for (const f of open) {
            if (vnow() > eUntil) break
            const dl = within(Math.min(eUntil, vnow() + q2), () => decideLaw(mm, ls, ls.findIndex(k => k.name === textOf(f))))
            if (dl?.proven) { uses.set(textOf(f), dl.uses); settledN++; continue }
            if (!dl || !dl.goal.endsWith('@step')) continue
            const pt = ptOf(preOf(dl.witness))
            for (const g of hs) if (!need.has(textOf(g)) && !holdsAt(g, pt)) { need.add(textOf(g)); grew++ }
          }
          close()
          if (!grew && !settledN) break
        }
        let cut = hs.filter(f => need.has(textOf(f)))
        ph({phase: 'cone', fixpoint: hs.length, undecided: undecided.size, caller: callerOk ? 1 : 0, cone: cut.length, undecidedInCone: cut.filter(f => undecided.has(f)).length, ms: Math.round(vnow() - tc)})
        if (callerOk) for (let k = 0; k < 24 && vnow() < eUntil && !stop(); k++) {
          const t2 = vnow(), setLaws = [...laws, ...cut.map(lawFor), ...(ghost ? [ghost.some] : [])]
          const h0 = memoHits.n, m0 = memoHits.miss
          let v = within(t0 + ms, () => prove(setLaws, true))
          const hits = memoHits.n - h0, misses = memoHits.miss - m0, fastMs = Math.round(vnow() - t2), fast = v.proven && v.checked ? 1 : 0, fastAt = String(v.goal ?? '').slice(0, 100)
          if (!(v.proven && v.checked)) v = within(t0 + ms, () => prove(setLaws))
          const at = String(v.goal ?? ''), g = v.proven && v.checked ? undefined : cut.find(c => at.startsWith(`${textOf(c)} @`))
          ph({phase: 'prove', cubes: cut.length, proven: v.proven && v.checked ? 1 : 0, ms: Math.round(vnow() - t2), fastMs, fast, hits, misses, setKey: memoHits.setKey, tdKey: env.GDP_MEMO_TRACE ? machineKey(forLaws([...given, ...cut.map(lawFor)]).m) : '', diff: env.GDP_MEMO_TRACE ? ((x: string, y: string) => { let i = 0; while (i < x.length && x[i] === y[i]) i++; return `${i}: ${x.slice(Math.max(0, i - 60), i + 60)} || ${y.slice(Math.max(0, i - 60), i + 60)}` })(JSON.stringify(forLaws([...given, ...cut.map(lawFor)]).m), memoHits.setJson) : '', fastAt, at: at.slice(0, 100)})
          if (v.proven && v.checked) { why = 'inductive'; cone = cut; enumProof = v; enumSome = ghost ? [ghost.some] : []; cubes = cut; break }
          if (!g) break
          cut = cut.filter(c => c !== g)
        }
      }))
      for (let round = 0, over = false; !over && cubes.length && !stop(); round++) withTrees(() => {
        // (one cube once: a cube in the set is not pending, and a text in the set once)
        cubes = cubes.filter((g, i) => !atStart(g) && cubes.findIndex(h => textOf(h) === textOf(g)) === i)
        for (const g of cubes) if (pending.has(g) || [...pending].some(h => textOf(h) === textOf(g))) for (const h of [...pending]) if (textOf(h) === textOf(g)) pending.delete(h)
        for (const g of cubes) if (!addedAt.has(g)) addedAt.set(g, round)
        const stand = (nm: string) => { stands.add(nm); provenAt.set(nm, round) }
        // (DuoAI's: the Houdini fixpoint of the relevant candidates, once, with 40% of the engine's time left: the set, the pending cubes and every cube a
        // counterexample ranked in its top eight, a cube the fast proof fails at dropped (the usual proof where it fails at
        // a cube the rounds proved), until the whole proves or the time is out)
        // (on a rule of relations also at once, over round 0's cubes: each cube's own goal there runs to the EPR path's cap
        // on a relation of four places, where the set's proof reads them together)
        const early = round === 0 && !!Object.keys(m.relations ?? {}).length && !relationalSupport
        if (!enumProof && (early || (!houdinied && vnow() > eUntil - 0.4 * (eUntil - engineStart)))) {
          if (!early) houdinied = true
          let hs = [...new Map([...cubes, ...pending, ...pool].filter(g => !dead.has(textOf(g)) && !atStart(g)).map(g => [textOf(g), g])).values()]
          for (let k = 0; k < 200 && hs.length && vnow() < eUntil && !stop(); k++) {
            const t2 = vnow(), hl = [...laws, ...hs.map(lawFor), ...(ghost ? [ghost.some] : [])]
            // (the early one each proof within a quarter of what is left of the engine's: the rounds after it keep theirs)
            const hEnd = early ? Math.min(t0 + ms, vnow() + (eUntil - vnow()) / 4) : t0 + ms
            let v = within(hEnd, () => prove(hl, true))
            const at0 = String(v.goal ?? ''), g0 = v.proven && v.checked ? undefined : hs.find(c => at0.startsWith(`${textOf(c)} @`))
            // (or at a law the caller gave, a kind's: no cube to blame, so the usual proof's verdict)
            if (!(v.proven && v.checked) && (g0 ? at0.endsWith('@step') && stands.has(lawFor(g0).name) : true)) v = within(hEnd, () => prove(hl))
            const at = String(v.goal ?? ''), g = v.proven && v.checked ? undefined : hs.find(c => at.startsWith(`${textOf(c)} @`))
            opts.progress?.('join houdini', {cubes: hs.length, proven: v.proven && v.checked ? 1 : 0, ms: Math.round(vnow() - t2), at: at.slice(0, 100), ...(g ? {} : {stuck: String(v.stuck ?? ''), why: String(v.why ?? '').slice(0, 160)})})
            if (v.proven && v.checked) { why = 'inductive'; cone = hs; enumProof = v; enumSome = ghost ? [ghost.some] : []; cubes = hs; break }
            if (!g) break
            hs = hs.filter(c => c !== g)
          }
        }
        if (enumProof) { over = true; return }
        let asked = 0, cubeMs = 0, tGoal = 0
        // (later rounds less the sums pass's reserve, unless the caller's law holds from the set: Houdini's part, then)
        const kUntil = () => eUntil - (round && !held ? reserve : 0)
        const real = new Set<Form>(), unsure = new Set<Form>(), lsAll = [...given, ...cubes.map(lawFor), ...(ghost ? [ghost.plain] : [])], blocked2: Form[] = [], mmRound = withGhost(forLaws(lsAll).m), at2 = new Map(cubes.map((g, i) => [g, i]))
        const version = versionOf(), startReal = new Set<Form>(), promoted: Form[] = []
        let caller = false, complete = true, again = false, coneTried = false
        // (relative induction of the caller's cone first, IC3's: once the caller's goals (and the ∃ law's) are proven, the
        // cubes their proofs read, closed under each cube's own proof's, each asked (one undecided stays, its support
        // unknown), and the cone proven whole; a proof ends the rounds. A cone cube with a model, or the one the cone's
        // proof fails at, is left out and the caller asked again (Houdini over the cone), a few times. The memo keeps every
        // decision for the round's goals after it. GDP_IC3_CONE=0 off)
        const tryCone = (): boolean => {
          const t1 = vnow(), out2 = new Set<Form>()
          for (let it = 0; it < (relationalSupport ? 8 : 6); it++) {
            const cs = cubes.filter(c => !out2.has(c)), ls2 = it ? [...given, ...cs.map(lawFor), ...(ghost ? [ghost.plain] : [])] : lsAll, mm2 = it ? withGhost(forLaws(ls2).m) : mmRound
            const byName = new Map(cs.map(c => [textOf(c), c])), at3 = new Map(cs.map((c, i) => [c, given.length + i])), need = new Set<string>(), todo: string[] = []
            const ask = (i: number) => (vnow() > kUntil() || stop() ? undefined : within(Math.min(kUntil(), vnow() + (i < given.length ? joinQueryMs : joinQueryMs / 8)), () => decideLaw(mm2, ls2, i)))
            const add = (us: string[]) => { for (const u of us) if (!need.has(u)) { need.add(u); todo.push(u) } }
            for (const l of [...laws, ...(ghost ? [ghost.plain] : [])]) { const dl = ask(ls2.findIndex(k => k.name === l.name)); if (!dl?.proven) return false; add(dl.uses) }
            let open2 = 0, failed: Form | undefined
            while (todo.length && !failed) {
              const c = byName.get(todo.pop()!)
              if (!c) continue
              if (vnow() > kUntil() || stop()) return false
              const dl = ask(at3.get(c)!)
              if (!dl) { open2++; continue }
              if (dl.proven) add(dl.uses); else failed = c
            }
            if (failed) { out2.add(failed); if (relationalSupport) real.add(failed); opts.progress?.('join cone', {round, it, failed: textOf(failed).slice(0, 100), need: need.size, ms: Math.round(vnow() - t1)}); continue }
            const cut = cs.filter(c => need.has(textOf(c)))
            const v = within(t0 + ms, () => prove([...laws, ...cut.map(lawFor), ...(ghost ? [ghost.some] : [])], true))
            const at = String(v.goal ?? ''), g = v.proven && v.checked ? undefined : cut.find(c => at.startsWith(`${textOf(c)} @`))
            opts.progress?.('join cone', {round, it, cubes: cubes.length, cone: cut.length, undecided: open2, proven: v.proven && v.checked ? 1 : 0, ms: Math.round(vnow() - t1), at: at.slice(0, 100)})
            if (v.proven && v.checked) { why = 'inductive'; cone = cut; enumProof = v; enumSome = ghost ? [ghost.some] : []; cubes = cut; return true }
            if (!g) return false
            // The nominal-relation frontier drops its failed cone candidates.
            // Other engines may need them again after learning arithmetic support.
            out2.add(g); if (relationalSupport) real.add(g)
          }
          return false
        }
        {
          for (const goal of [...laws.map(l => l.name), ...(ghost ? [ghost.plain.name] : []), ...cubes]) {
            if (vnow() > kUntil() || stop()) { complete = false; break }
            const f = typeof goal === 'string' ? undefined : goal, ls = lsAll, others = cubes.filter(g => g !== f)
            const idx = f ? given.length + at2.get(f)! : ls.findIndex(l => l.name === goal), mm = mmRound
            if (f && !coneTried && env.GDP_IC3_CONE !== '0') { coneTried = true; if (tryCone()) { over = true; return } if (relationalSupport && real.size) break }
            if (f) held = true
            if ((f && kept2.has(f)) || stands.has(ls[idx]!.name)) continue
            const was = settled.get(ls[idx]!.name)
            if (was && was.every(n2 => ls.some(l => l.name === n2))) continue
            settled.delete(ls[idx]!.name)
            // (a goal decided by the EPR path alone first (a proof or a model, a cube's within a quarter of a join query, the
            // caller's within one); else a model or a refutation of the CDCL search alone, then the proof path's)
            if (f) { if (tGoal) cubeMs += vnow() - tGoal; tGoal = vnow(); asked++ } else tGoal = 0
            const tDl = vnow(), dlEnd = Math.min(kUntil(), vnow() + (f ? joinQueryMs / 8 : joinQueryMs)), dl = within(dlEnd, () => decideLaw(mm, ls, idx))
            // (the EPR path out of time on the caller's goal, or refuting it with a core the kernel's search didn't finish:
            // the proof path would be no quicker)
            const outOfTime = !dl && (vnow() - tDl >= 0.9 * (dlEnd - tDl) || decideNote.refuted)
            if (dl?.proven) { stand(ls[idx]!.name); continue }
            const hint = !dl ? decideNote.hint : undefined
            let isReal = !!dl && (f && dl.goal.endsWith('@start') ? badAtStart(f, dl.witness) : realCti(dl.witness, f, others)), wit = dl?.witness ?? hint?.witness
            if (f && isReal && dl!.goal.endsWith('@start')) startReal.add(f)
            // (a cube the EPR path ran out of time on: unsure at once, kept as optimistic Houdini keeps it; the CDCL search
            // after it would be no quicker)
            if (!dl && !hint && !(f && outOfTime)) {
              const inst = mapNames.length ? lawInstances(mm, ls, idx) : undefined, g = obligations(mm, ls, inst ? {[ls[idx]!.name]: inst} : {}, idx)[1]!
              // (the engine's wall too: a counted budget alone runs on past it, wo's 6 s)
              // (its share on the wall too: a counted budget of 2 s ran 8.8 s on wo's 3-key cubes)
              const quick = budgeted(joinQueryMs / 4, until2 => growCdcl(g, new Map(), {nodes: 0, until: until2}, {model: true, core: true, wall: wallUntil})) as Refuted
              if (!('tree' in quick) && quick.why === REFUTED && quick.core) { const lawAt = lawsFrom(mm, ls, false, inst ?? {}); settled.set(ls[idx]!.name, [...new Set([...quick.core].map(h => lawAt.get(h)).filter((k): k is number => k !== undefined && k >= given.length && k !== idx).map(k => ls[k]!.name))]) }
              if ('tree' in quick || quick.why === REFUTED) { stand(ls[idx]!.name); continue }
              // (the caller's law's model from the proof path alone: EPR's, real or with the instances that refute it)
              isReal = !!f && quick.stuck === 'sat' && !!quick.witness && realCti(quick.witness, f, others)
              if (quick.stuck === 'sat') wit = quick.witness
              // (a cube the EPR path doesn't decide: the CDCL search's answer alone; the caller's, the proof path's too)
              if (!isReal && !f && !outOfTime) {
                proofs++
                const r2 = within(Math.min(kUntil() - 2000, vnow() + Math.max(joinQueryMs * 1.25, (kUntil() - vnow()) / 2)), () => proveLaw(mm, ls, idx))
                if (r2.proven) { stand(ls[idx]!.name); continue }
                isReal = !!r2.witness && realCti(r2.witness, f, others)
                wit = r2.witness ?? wit
              }
            }
            // (a real counterexample from a state no small state is: its diagram blocked, the goal's laws kept)
            // (a blocker blocked already this round blocks as well: the goal kept, nothing new blocked; one in the set doesn't
            // (a model the set rules out is no counterexample to learn from))
            const fresh = (g: Form) => !blocked2.some(h => textOf(h) === textOf(g)) && !!blocked2.push(g)
            const outside = (g: Form) => !ls.some(l => l.name === textOf(g))
            const ds = isReal && lastPre ? blockers(lastPre).filter(outside) : []
            ds.filter(fresh)
            // (the caller's: blocked at once, IC3's order, the caller asked again before the cubes)
            if (ds.length && !f && lastPre) pres.push(lastPre)
            if (ds.length) { if (!f) { held = false; if (!ghosts) { ghosts = ghostsOf(); ghost = ghosts.shift(); if (ghost) opts.progress?.('join exists', {law: ghost.plain.name.slice(0, 160)}) } break } continue }
            // (a model the interpreter doesn't confirm: PDR's obligation at its state, its diagrams blocked and the goal kept
            // (the caller's asked again first) where a row of it no small state has; else unsure)
            if (!isReal && wit) {
              const pre = preOf(wit)
              const ds2 = blockers(pre).filter(outside)
              ds2.filter(fresh)
              if (ds2.length && !f) pres.push(pre)
              if (ds2.length) { if (!f) { held = false; break } continue }
              ;(f ? subs : pres).push(pre)
            } else if (!f && isReal && lastPre) pres.push(lastPre)
            // (the ∃ law's own goal unproven: it goes; the caller's unproven with no diagram (every view's rows reached, or no
            // model to read): the ∀∃ laws, once)
            if (!f && ghost && goal === ghost.plain.name) { opts.progress?.('join exists', {dropped: ghost.plain.name.slice(0, 120)}); ghost = ghosts?.shift(); stands.clear(); again = true; break }
            if (!f && !ghosts) { const t1 = vnow(); ghosts = ghostsOf(); ghost = ghosts.shift(); opts.progress?.('join exists', {law: ghost ? `${ghost.plain.name.slice(0, 160)}; ${ghost.name} := ${JSON.stringify(ghost.step).slice(0, 160)}` : 'none', ms: Math.round(vnow() - t1)}); if (ghost) { again = true; held = false; break } }
            if (!f) { caller = true; held = false; break }
            ;(isReal ? real : unsure).add(f)
          }
        }
        opts.progress?.('join enumerated', {round, cubes: cubes.length, real: real.size, unsure: unsure.size, caller: caller ? 1 : 0, diagrams: blocked2.length, ms: Math.round(vnow())})
        if (unsure.size) opts.progress?.('join unsure', {round, cubes: [...unsure].map(textOf).join(' | ')})
        // (optimistic Houdini: an unsure cube holds at every small state and every step from one (they are its rows), so
        // it stays; the set's proof decides, a cube it fails at dropped and the rounds go on)
        // (IC3's push: the pending cubes asked together, each with the set and every other pending one assumed (one frame),
        // those with a model out (an undecided one stays, as Houdini keeps it) and the rest asked again, until none has
        // one; what is left comes back into the set together.
        // Once the set has changed since the last push; each cube back twice at most)
        let frame = complete && !caller ? [...pending].filter(g => tried.get(g) !== version && (backs.get(g) ?? 0) < 2) : []
        const pushed = frame.length
        for (const g of frame) tried.set(g, version)
        for (let pass = 0; frame.length && pass < 4 && vnow() < kUntil() && !stop(); pass++) {
          frame = frame.filter((g, i) => !lsAll.some(l => l.name === textOf(g)) && frame.findIndex(h => textOf(h) === textOf(g)) === i)
          const lsP = [...lsAll, ...frame.map(lawFor)], mmP = withGhost(forLaws(lsP).m), failed = new Set<Form>()
          frame.forEach((g, i) => {
            if (vnow() > kUntil()) { failed.add(g); return }
            const dl = within(Math.min(kUntil(), vnow() + joinQueryMs / 8), () => decideLaw(mmP, lsP, lsAll.length + i))
            if (!dl || dl.proven) return
            failed.add(g)
            // (the push's counterexample an obligation, IC3's: blocked as a round's are, by the enumeration's cubes false
            // there, so that the next push has what it lacked)
            if (dl.goal.endsWith('@step')) for (const b of blockers(preOf(dl.witness))) if (!lsP.some(l => l.name === textOf(b)) && !pending.has(b) && !blocked2.some(h => textOf(h) === textOf(b))) blocked2.push(b)
          })
          if (!failed.size) { promoted.push(...frame); break }
          frame = frame.filter(g => !failed.has(g))
        }
        if (pending.size) opts.progress?.('join frames', {round, pending: pending.size, pushed, promoted: promoted.length})
        // (IC3's frames: a failing cube pending, not dropped, unless a start breaks it)
        const drops = new Set<Form>(real)
        for (const g of unsure) kept2.add(g)
        const demote = (gs: Iterable<Form>) => { for (const g of gs) { if (startReal.has(g)) dead.add(textOf(g)); else pending.add(g); addedAt.delete(g); tried.delete(g) } }
        const back = (): Form[] => { for (const g of promoted) { pending.delete(g); backs.set(g, (backs.get(g) ?? 0) + 1); addedAt.delete(g) } return promoted }
        // (the costliest round's mean a goal, 250 ms at least: round 0's minimal cubes are the cheapest)
        if (asked > 1) perGoal = Math.max(perGoal, 250, cubeMs / (asked - 1))
        // (the next round's new cubes: what a quarter of what is left affords past the goals it asks again, 8 at least)
        const grow = (kept: Form[]) => { const ask = kept.filter(g => !kept2.has(g) && !stands.has(lawFor(g).name)).length, afford = perGoal ? Math.floor((eUntil - vnow()) / (4 * perGoal)) : 16; return relevant(Math.max(8, Math.min(256 - kept.length, afford - ask)), kept) }
        const restoreSubsumed = (dropped: Set<Form>, keptNow: Form[]): Form[] => {
          if (!dropped.size || !minPool.by.size) return []
          const inNow = new Set(keptNow), inNames = new Set(keptNow.map(textOf)), out: Form[] = []
          for (const [b, as] of minPool.by) {
            if (inNow.has(b) || pending.has(b) || dead.has(textOf(b)) || names.has(textOf(b)) || inNames.has(textOf(b))) continue
            if (!as.some(a => dropped.has(a)) || as.some(a => inNow.has(a))) continue
            if (!implied(b) && !atStart(b)) { inNames.add(textOf(b)); out.push(b) }
          }
          return out
        }
        if (blocked2.length) { if (drops.size) unstand(drops); demote(drops); const kept = [...cubes.filter(g => !drops.has(g)), ...back(), ...blocked2], restored = restoreSubsumed(drops, kept); cubes = [...kept, ...restored, ...grow([...kept, ...restored])]; return }
        if (again) return
        // (the caller's law unproven with no diagram: the cubes its counterexamples make relevant, while there are some)
        if (caller && complete) { if (drops.size) unstand(drops); demote(drops); const kept = [...cubes.filter(g => !drops.has(g)), ...back()], restored = restoreSubsumed(drops, kept), more = grow([...kept, ...restored]); if (restored.length || more.length) { cubes = [...kept, ...restored, ...more]; return } }
        // (the set's proof, relative induction over the set: a cube it fails at dropped and the proof asked again at once, the
        // rounds again only where the caller's law fails or a cube's goal can't be named)
        const gone: Form[] = []
        let grown = false
        if (complete && !caller && !drops.size) for (let k = 0; k < 24 && !stop() && vnow() < eUntil; k++) {
          const t2 = vnow(), setLaws = [...laws, ...cubes.map(lawFor), ...(ghost ? [ghost.some] : [])]
          let v = within(t0 + ms, () => prove(setLaws, true))
          // (the fast proof failing at a cube whose own goal the rounds proved from this set: the two disagree, and the
          // usual proof decides (proveSetFast has a spurious model on ring's own-id law))
          const at0 = String(v.goal ?? ''), g0 = v.proven && v.checked ? undefined : cubes.find(c => at0.startsWith(`${textOf(c)} @`))
          if (g0 && at0.endsWith('@step') && stands.has(lawFor(g0).name)) v = within(t0 + ms, () => prove(setLaws))
          const at = String((v as {goal?: string}).goal ?? ''), g = v.proven && v.checked ? undefined : cubes.find(c => at.startsWith(`${textOf(c)} @`))
          opts.progress?.('join set', {cubes: cubes.length, exists: ghost ? 1 : 0, proven: v.proven && v.checked ? 1 : 0, ms: Math.round(vnow() - t2), at: at.slice(0, 120)})
          if (v.proven && v.checked) { why = 'inductive'; cone = cubes; enumProof = v; enumSome = ghost ? [ghost.some] : []; break }
          if (!g) break
          // (IC3's: the failing cube's model at its step, blocked by the enumeration's cubes false at its state where there
          // are some new ones, the cube kept and the rounds again; else the cube dropped)
          const wit2 = v.witness, bs = wit2 && at.endsWith('@step') ? blockers(preOf(wit2)).filter(b => !cubes.some(c => textOf(c) === textOf(b)) && ![...pending].some(c => textOf(c) === textOf(b)) && !dead.has(textOf(b)) && !atStart(b)) : []
          if (bs.length) { cubes = [...cubes, ...bs]; grown = true; break }
          if (wit2 && at.endsWith('@step')) subs.push(preOf(wit2))
          cubes = cubes.filter(c => c !== g); gone.push(g)
        }
        const droppedAll = new Set<Form>([...drops, ...gone])
        const nextBase = [...cubes.filter(g => !drops.has(g)), ...back()]
        const restored = restoreSubsumed(droppedAll, nextBase)
        if (!complete || caller || (!drops.size && !gone.length && !grown && !promoted.length && !pending.size && !restored.length) || enumProof) over = true
        if (drops.size || gone.length) unstand([...drops, ...gone])
        demote([...drops, ...gone])
        cubes = [...nextBase, ...restored]
        // (nothing changed and nothing left to push: the frames at their fixpoint, the set grown by relevance to the
        // counterexamples while there is something relevant)
        if (!enumProof && !drops.size && !gone.length && !grown && !promoted.length && [...pending].every(g => tried.get(g) === versionOf() || (backs.get(g) ?? 0) >= 2)) {
          const more = complete && !enumProof ? grow(cubes) : []; if (more.length) { cubes = [...cubes, ...more]; over = false } else over = true
        }
      })
    }
    }
    // (the cubes alone: the engine's enumeration on the small instance and the data filter, then out)
    if (opts.cubes) { engine(); return {...first, proven: false, found: (cubesOut ?? []).filter(f => f.cube!.length <= opts.cubes!).map(f => ({law: lawFor(f), text: textOf(f)})), stats: stats(0, 0, 0)} }
    if (opts.join === undefined && !noJoin && engineFollows()) {
      jUntil = Math.min(jUntil, now() + (until - now()) * protoTune.engineJoinShare)
    }
    let vacuousDrops = 0
    const vacuousLimit = protoTune.joinMaxVacuousDrops > 0 && engineFollows() ? protoTune.joinMaxVacuousDrops : 0
    for (;;) {
      // (`join` 0: no round, the engine's alone)
      if (noJoin) { why = 'time'; break }
      set = [...formsNow(), ...extras].filter(f => !blocked.has(textOf(f)))
      const byText = new Map(set.map(f => [textOf(f), f]))
      for (const [t, used] of stood) if (used.some(u => !byText.has(u))) stood.delete(t)
      const order = [...laws, ...stepLaws].map(l => l.name), inOrder = new Set(order)
      let todo: string | undefined
      for (let q = 0; q < order.length; q++) {
        const used = stood.get(order[q]!)
        if (!used) { todo = order[q]; break }
        for (const u of used) if (!inOrder.has(u)) { inOrder.add(u); order.push(u) }
      }
      if (todo === undefined) { why = 'inductive'; cone = order.filter(t => !callers.has(t)).map(t => byText.get(t)!); break }
      if (now() > jUntil || stop()) { why = 'time'; break }
      rounds++
      // The goal with as little of the set assumed as will do (relative induction, as IC3 has it): first none of it; a
      // counterexample the set rules out adds to what is assumed the forms that rule it out that the cone already has
      // (else those proven before, else the smallest), a few at a time; past a few tries, or stuck, the whole set. A
      // counterexample the whole set allows is one to learn from.
      const todoForm = callers.has(todo) ? undefined : byText.get(todo)!
      const inCone = new Set(order)
      const rank = (f: Form) => (inCone.has(textOf(f)) ? 0 : stood.has(textOf(f)) ? 1 : 2) * 1000 + f.coef.length * 10 + (f.never || f.nevers || f.also ? 1 : 0) - Math.round(reflexBonus(f) / 10)
      const whole = set.filter(f => f !== todoForm)
      let ctx: Form[] = [], witness: Record<string, number> | undefined, lastStuck = '', qms = 0, settled = false
      // (before the whole set, the forms proven so far beside the context: a proof there is a proof with the whole set,
      // at a fraction of its hypotheses; a model there, the whole set asked as before)
      const provenFirst = (): Form[] | undefined => { const ps = whole.filter(f => !ctx.includes(f) && stood.has(textOf(f))); return ps.length && ctx.length + ps.length < whole.length / 2 ? [...ctx, ...ps] : undefined }
      // (a few tries, more where the set is large: until the context would hold a sixteenth of it)
      const tries = Math.max(joinAttempts, Math.ceil(whole.length / 16 / joinAdd))
      for (let attempt = 0; attempt <= tries; attempt++) {
        if (attempt === tries && ctx !== whole) {
          const pf = provenFirst()
          if (pf) { const out = stepWith(todo, todoForm, pf); if ('used' in out) { stood.set(todo, out.used!); opts.progress?.('join', {round: rounds, set: set.length, ms: qms, proven: todo.slice(0, 60), reads: out.used!.length, ctx: pf.length, attempt}); settled = true; break } }
          ctx = whole
        }
        const tq = countedSearchNow(), out = stepWith(todo, todoForm, ctx)
        qms += Math.round(countedSearchNow() - tq)
        if ('used' in out) {
          stood.set(todo, out.used!)
          opts.progress?.('join', {round: rounds, set: set.length, ms: qms, proven: todo.slice(0, 60), reads: out.used!.length, ctx: ctx.length, attempt})
          settled = true; break
        }
        lastStuck = out.stuck!
        if (!out.witness) { if (ctx === whole) break; ctx = whole; attempt = tries - 1; continue }
        const w = out.witness, {params: pp0, st: st0} = stateOf(w), pre0 = pointOf(pp0, st0)
        if (ctx === whole) { witness = w; break }
        const ruling = whole.filter(f => !ctx.includes(f) && !holdsAt(f, pre0)).sort((p2, q2) => rank(p2) - rank(q2))
        if (!ruling.length) { witness = w; break }
        ctx = [...ctx, ...ruling.slice(0, joinAdd)]
      }
      if (settled) { vacuousDrops = 0; continue }
      if (!witness) {
        opts.progress?.('join', {round: rounds, set: set.length, ms: qms, result: lastStuck, goal: todo.slice(0, 60)})
        if (callers.has(todo)) { why = `stuck ${lastStuck}`; break }
        blocked.add(todo)
        if (vacuousLimit && ++vacuousDrops >= vacuousLimit) { why = 'vacuous'; break }
        continue
      }
      const w = witness, {params, st} = stateOf(w)
      if (todoForm?.nevers) neversBroken++
      const input = requestOf(w)
      let post: State | undefined
      try { post = run.step(params, st, input); stepNamed(st, post) } catch { post = undefined }
      const pre = pointOf(params, st)
      // A model the interpreter reads otherwise (a remainder's term the kernel left free, a value past what doubles hold):
      // for a form, its goal is set aside; for a caller's law, the state is still one to rule out.
      const outside = !post || set.some(f => !holdsAt(f, pre))
      if (outside && !callers.has(todo)) {
        blocked.add(todo); opts.progress?.('join', {round: rounds, set: set.length, ms: qms, result: 'outside', goal: todo.slice(0, 60)})
        if (vacuousLimit && ++vacuousDrops >= vacuousLimit) { why = 'vacuous'; break }
        continue
      }
      if (outside || breaks(params, post!, st, input)) {
        // the caller's law broken from a state the set allows: a candidate false there and at every state reached, the
        // one false at the most such states (then the smallest), or one made from it (fromCti); else its cube blocked,
        // as IC3 blocks one. Where no sample holds its control state (the samples say nothing of it) the cube comes first.
        negs.push(pre); ctis.push(pre)
        const pv = valuesOf(pre.scalar), alone = !S.some(s2 => ctrl.every(i => s2[i] === pv[i]))
        const cube = (): boolean => {
          if (outside || !joinCubes || !initVec || cubed >= joinCubeMax) return false
          const made = blockCube(pv, joinCubeDepth, set), fresh = made.filter((f, i) => !set.some(g2 => textOf(g2) === textOf(f)) && made.findIndex(g2 => textOf(g2) === textOf(f)) === i)
          opts.progress?.('join', {round: rounds, set: set.length, cubes: made.map(f => textOf(f).slice(0, 100)).join('; ') || `none: ${cubeWhy}`})
          cubed += fresh.length; extras.push(...fresh)
          return fresh.length > 0
        }
        if (alone && cube()) { vacuousDrops = 0; continue }
        // (the control refined first, where a level leaves the state out: the samples then say what holds there)
        if (!outside && refine(pre)) { vacuousDrops = 0; opts.progress?.('join', {round: rounds, refined: spaces.map(sp => sp.control()).join('; ')}); continue }
        const pick = (fs: Form[]) => { let bestF: Form | undefined, score = -Infinity; for (const f of fs) { if (f.cells || f.cong || extras.includes(f) || blocked.has(textOf(f)) || holdsAt(f, pre) || !reached.every(p2 => holdsAt(f, p2))) continue; const sc = negs.reduce((k2, c) => k2 + (holdsAt(f, c) ? 0 : 1), 0) * 1000 - f.size + reflexBonus(f); if (sc > score) (bestF = f, score = sc) } return bestF }
        const room = extras.length < joinExtras && tried < joinTries
        let next = room ? pick(pool) : undefined
        if (!next && room) { const made = fromCti(pre); pool.push(...made); next = pick(made) }
        if (next) tried++
        opts.progress?.('join', {round: rounds, set: set.length, ms: qms, target: next ? textOf(next).slice(0, 60) : 'none', ...(next ? {} : {outside: outside ? 1 : 0, goal: todo.slice(0, 120)})})
        if (!next && !alone && cube()) { vacuousDrops = 0; continue }
        // (where the state's cube isn't blocked, a view's)
        if (!next && joinCubes && !outside && cubed < joinCubeMax && views.length) {
          const made = viewCube(pre).filter(f => !set.some(g2 => textOf(g2) === textOf(f)))
          opts.progress?.('join', {round: rounds, set: set.length, viewCubes: made.map(f => textOf(f).slice(0, 120)).join('; ') || 'none'})
          if (made.length) { cubed += made.length; extras.push(...made); vacuousDrops = 0; continue }
        }
        // (a found form nothing strengthens is dropped, as Houdini drops one: the cone finds its way round it or fails on
        // a caller's law)
        if (!next && !callers.has(todo)) {
          blocked.add(todo)
          if (vacuousLimit && ++vacuousDrops >= vacuousLimit) { why = 'vacuous'; break }
          continue
        }
        if (!next) { why = 'target'; break }
        extras.push(next); vacuousDrops = 0; continue
      }
      const after = post!, postP = pointOf(params, after)
      // (a model the interpreter reads otherwise, a quotient's term the kernel left free, say: nothing to join, and the
      // goal is set aside)
      if (!set.some(f => !holdsAt(f, postP))) {
        // (a caller's goal: asked again, as before; the same counterexample again, a counted search's, has nothing to teach)
        if (callers.has(todo)) { const wk = JSON.stringify(w); if (sameAgain.get(todo) === wk) { why = 'no violation'; break } sameAgain.set(todo, wk) }
        blocked.add(todo); opts.progress?.('join', {round: rounds, set: set.length, ms: qms, result: 'no violation', goal: todo.slice(0, 60)})
        if (!callers.has(todo) && vacuousLimit && ++vacuousDrops >= vacuousLimit) { why = 'vacuous'; break }
        continue }
      // (a form's counterexample: its own preimage's directions first, bounded by the states, where they leave the
      // state out; else the state it steps to is joined in)
      if (todoForm && !deepened.has(todo)) {
        deepened.add(todo)
        const more = spaces.map(sp => sp.deepen(preimages(m, [lawFor(todoForm)], [], atoms, sp.coords), reached, pre)).some(Boolean)
        if (more && formsNow().some(f => !holdsAt(f, pre))) { stood.clear(); vacuousDrops = 0; opts.progress?.('join', {round: rounds, deepened: todo.slice(0, 60)}); continue }
      }
      const j0 = joins, d0 = dropped
      reach(postP)
      // short walks from the state joined: every state they reach is a successor of one the invariant holds at
      let walked = 0
      for (let t = 0, at = after, misses = 0; t < joinWalk && misses < 3; t++) {
        let inp: Request | undefined = randomInput(params, 4), next: State | undefined
        try { if (allowed(m, run, params, at, inp)) next = run.step(params, at, inp) } catch { next = undefined }
        if (!next && flagless) { inp = requestAt(params, at); try { if (inp) next = run.step(params, at, inp) } catch { next = undefined } }
        if (!next) { misses++; continue }
        if (breaks(params, next, at, inp)) break
        reach(pointOf(params, next)); at = next; walked++
      }
      if (joins > j0 || walked > 0) vacuousDrops = 0
      opts.progress?.('join', {round: rounds, set: set.length, ms: qms, goal: todo.slice(0, 60), joins: joins - j0, walked, dropped: dropped - d0})
    }
    // (a rule whose scalars the runs held at a few values each: no counter, the engine's shape)
    if (engineFollows() && why !== 'inductive') engine()
    opts.progress?.('join end', {rounds, set: set.length, why, cone: cone.length, ms: Math.round(countedSearchNow() - jT0), ...meters()})
    // (unproven, the search below begins as it would have: the candidates and the counterexamples as they were)
    if (why === 'inductive') chosen = cone
    else { pool = pool0; ctis.length = ctis0 }
  } catch (e) { checkWorkEndpoint('inference failure'); pool = pool0; ctis.length = ctis0; chosen = []; opts.progress?.('join failed', {why: String((e as Error).stack).slice(0, 1500)}) }
  // The search proves one law at a time (proveLaw), each with every law assumed, and keeps what it proved while laws
  // are only added (more laws assumed keep a proof a proof); dropping one forgets it all. Once every law is proven so,
  // the set is proven as a whole, by the rule's own prover: that verdict is the answer.
  // A law of the caller's (or a kind's) proven before any candidate was added stays proven whatever is added or dropped.
  const done = new Set<string>(), base = new Set<string>()
  const forget = () => { done.clear(); for (const b of base) done.add(b) }
  const drop = (f: Form) => { chosen = chosen.filter(g => g !== f); pool = pool.filter(g => g !== f); forget() }
  const search = (ls: Law[]): Verdict => {
    // (laws with "there exists" are proven as a set, their witnesses chosen together: core/exists.ts)
    if (ls.some(l => l.some?.length)) { const whole = prove([...laws, ...chosen.map(lawFor)]); if (!(whole.proven && whole.checked)) forget(); return whole }
    for (let i = 0; i < ls.length; i++) {
      if (done.has(ls[i]!.name)) continue
      proofs++
      const r = proveLaw(forLaws(ls).m, ls, i)
      if (!r.proven) return {proven: false, checked: false, goal: r.goal, stuck: r.stuck, ...(r.witness ? {witness: r.witness} : {})}
      done.add(ls[i]!.name)
      if (!chosen.length) base.add(ls[i]!.name)
    }
    if (stepLaws.length) { proofs++; const r = proveStepLaws(forLaws(ls).m, ls, stepLaws); if (!r.proven) return {proven: false, checked: false, ...(r.failed ? {goal: r.failed.goal, stuck: r.failed.stuck, ...(r.failed.witness ? {witness: r.failed.witness} : {})} : {})} }
    const whole = prove([...laws, ...chosen.map(lawFor)])
    if (!(whole.proven && whole.checked)) forget()
    return whole
  }
  // A cell form's mirror, −Σ ≤ −d beside Σ ≤ d under the same guard (its text).
  const mirrorText = (f: Form): string | undefined => (!f.cells || f.mod || f.cong || f.never || f.nevers || f.cube || f.unreachable || f.also || !f.coef.length ? undefined : textOf({...f, coef: f.coef.map(([i, c]) => [i, -c]), d: -f.d}))
  // Keep the checked family and its exact supports/custody before any local
  // progress, minimization, trace or statistics observation can stop us. A
  // later actual work refusal still propagates; this is not budget authority.
  const captureCompleted = (): Inferred => observed.completed = retainFrom({...last, found: [...chosen.map(f => { const law = lawFor(f), text = law.name, source = sourceOf(f, text); return {law, text, ...(source ? {source} : {})} }), ...(enumProof ? enumSome : []).map(law => ({law, text: law.name}))], stats: completedStats(samples.length, forms.length, alive.length)}, [last], {kind: 'inference', original: m, laws})
  if (earlyRefutation) {
    const completed = observed.completed = retainFrom({...earlyRefutation, found: [], stats: completedStats(samples.length, forms.length, alive.length)}, [earlyRefutation])
    return retainFrom({...completed, stats: stats(samples.length, forms.length, alive.length)}, [completed])
  }
  if (enumProof) { last = enumProof; captureCompleted() }
  for (let iter = 0; iter < 300 && !enumProof && now() < until && !stop(); iter++) {
    const began = now(), wall = countedSearchNow()
    // (each law proven alone, then the set as a whole: the same goals, grown once)
    last = withTrees(() => search([...given, ...chosen.map(lawFor)]))
    if (last.proven && last.checked) captureCompleted()
    const took = now() - began
    opts.progress?.('proof', {chosen: chosen.length, goal: last.goal ?? '', stuck: last.stuck ?? '', ms: Math.round(countedSearchNow() - wall), counted: Math.round(took)})
    if (last.proven && last.checked) break
    if (!last.goal) break
    const name = goalName(last.goal), stuckOn = chosen.find(f => lawFor(f).name === name)
    // (the join's control states no state reached, one law for all, unproven with every law of the set assumed (their
    // instances shared among more laws: a model none of the join's proofs met): each its own law, as the join has them
    // once one is broken)
    if (stuckOn?.nevers && !last.run) { chosen = chosen.flatMap(f => (f === stuckOn ? f.nevers!.map(c => ({...f, nevers: undefined, ...(c.length > 1 ? {never: c} : {unreachable: c[0]!})})) : [f])); forget(); continue }
    if (last.run) {
      // A real run breaks it: a candidate is false (dropped); a law of the caller's is false (the answer).
      if (!stuckOn) break
      drop(stuckOn); continue
    }
    // A proof the last candidate made slow (more cases to split) fails: that candidate goes.
    if (chosen.length && took > slow) { drop(chosen.at(-1)!); continue }
    const p = /@step|@\d+ steps/.test(last.goal) && last.witness ? witnessPoint(last.witness) : undefined
    if (p) ctis.push(p)
    let next = p ? best(p) : undefined
    if (!next && p) next = best(p, true)
    if (!next && p) { const t = countedSearchNow(), made = fromCti(p); pool.push(...made); next = best(p); opts.progress?.('cti', {forms: made.length, ms: Math.round(countedSearchNow() - t)}) }
    // (a cell form chosen with its mirror where that is alive: the equality both halves state at every key, neither
    // inductive without the other, as the real-world corpus's Timelock and blnk need; on CHC's scalar forms, measured,
    // it cost s_split tasks, so cell forms only)
    if (next) { chosen.push(next); const mt = inferHalves ? mirrorText(next) : undefined, mirror = mt && pool.find(g => !chosen.includes(g) && textOf(g) === mt); if (mirror) chosen.push(mirror); continue }
    // Stuck with no counterexample on a goal not a candidate's: the last candidate made it harder, so it goes.
    if (chosen.length && !stuckOn && !p) { drop(chosen.at(-1)!); continue }
    if (!stuckOn) break
    drop(stuckOn)
  }
  // Unproven: each congruence the runs left alive, with the laws alone (the counterexamples' choice may have gone to the
  // bounds instead), at most four.
  if (!(last.proven && last.checked)) {
    for (const f of alive.filter(g => g.cong).slice(0, 4)) {
      if (now() > until || stop()) break
      const v = prove([...laws, lawFor(f)])
      if (v.proven && v.checked) { chosen = [f]; last = v; captureCompleted(); break }
    }
  }
  trace('kernel', {chosen: chosen.length, proven: !!(last.proven && last.checked)})
  if (!(last.proven && last.checked)) { trace('end', {proven: false, stopped: stop()}); return {...last, found: [], stats: stats(samples.length, forms.length, alive.length)} }
  // Take out what the proof doesn't need, the last added first (not the engine's set: Houdini's, each cube minimal).
  for (const f of opts.minimize === false || enumProof ? [] : [...chosen].reverse()) {
    if (now() > until || stop()) break
    const without = chosen.filter(g => g !== f), v = prove([...laws, ...without.map(lawFor)])
    if (v.proven && v.checked) { chosen = without; last = v; captureCompleted() }
  }
  const kept = chosen.flatMap(f => (f.mod ? [f.mod.k] : []))
  if (kept.length) rule?.dividesBy(...kept)
  if (opts.reflexObserver) {
    const chosenSet = new Set(chosen)
    const surviving = chosen.map(lawFor)
    // Stratified uniform sample across all non-chosen candidates in `alive` to avoid size-order bias.
    const nonChosen = alive.filter(f => !chosenSet.has(f))
    const stride = Math.max(1, Math.floor(nonChosen.length / 256))
    const wasted: Law[] = []
    for (let i = 0; i < nonChosen.length && wasted.length < 256; i += stride) {
      wasted.push(lawFor(nonChosen[i]!))
    }
    opts.reflexObserver({surviving, wasted})
  }
  const completed = captureCompleted()
  trace('end', {proven: true, stopped: stop(), found: chosen.map(f => textOf(f)).join('; ')})
  return retainFrom({...completed, stats: stats(samples.length, forms.length, alive.length)}, [completed])
}
