// Step machines: the one source for a stateful rule (a budget, caps, a ledger). From a Machine the library derives
//   - interpret / compileJs: the runtime, as an interpreter and as generated JavaScript
//   - prove: each law by induction (holds at the start, one step preserves it), with every case decided by solver.ts
//   - search: real counterexample traces from the start, by bounded enumeration of short request sequences
// Arithmetic is linear: +, −, × by a constant, min, max, if. Maps are naturals indexed by naturals, every cell starting
// at the same value; a law about a map holds for every key x, and is proven at one arbitrary x (with the law assumed at
// every other key the step reads).
import {boundOf, crossFree, eachParts, finiteBound, finiteLawBound, historyMachine, tuple, keyTerm, mapArities, plainKey, scope, sumRuntime, tupleParts} from '../kernel/kernel.ts'
import {type Constraint, type Lin, type Verdict, add, env, eq, k, le, lt, nat, scale, show, solve, sub, v} from './solver.ts'
import {runtimeWall} from './runtime-wall.ts'
import {parseWordDivisionName, wordDivisionArgs, wordDivisionValue} from '../kernel/word-division.ts'
import {traceNow} from './trace-clock.ts'
import {coreMeter} from './meter.ts'
import {observeEval} from './work-observe.ts'
import {observeAst} from './meter.ts'
import {startWork} from './work-admission.ts'
import {completeWorkProfile} from './work-profile.ts'
import {createPrinter, runtimeFor} from './codegen.ts'


// The one generator of the repo's random draws: x' = (1103515245 x + 12345) mod 2^31, exact (Math.imul). In doubles
// the product passes 2^53 and rounds, which folds every seed into one of six short cycles (61 to 10,466 steps; 98.8% of
// seeds into the same one). Its period is 2^31 (core/rand.test.ts). Draws are its high bits (the low ones repeat with a
// short period). Every search, test, harness and fuzz draws from it.
export const lcg = (x: number): number => (Math.imul(x, 1103515245) + 12345) & 0x7fffffff
export type Rand = (k: number) => number
export const seeded = (seed: number): Rand => { let x = seed; return k => { x = lcg(x); return Math.floor(x / 2 ** 31 * k) } }
// Every object in a term, the term first.
export const walk = (t: unknown, f: (o: Record<string, unknown>) => void): void => {
  if (Array.isArray(t)) { for (const x of t) walk(x, f); return }
  if (!t || typeof t !== 'object') return
  const o = t as Record<string, unknown>
  f(o)
  for (const x of Object.values(o)) walk(x, f)
}
// Opt-in finite markers, including a law whose universal was pulled out by prenex.
// Unsupported evaluators use this to refuse rather than approximate its domain.
export const hasFinite = (value: unknown): boolean => {
  let found = false
  walk(value, o => { if (o.finite !== undefined && (o.op === 'all' || 'holds' in o)) found = true })
  return found
}
// Every object in a term once (arrays too), a part shared by several uses read at its first: a witness read at each of
// its uses in a goal is one object, and a walk of the goal written out would read it at each.
export const walkOnce = (t: unknown, f: (o: object) => void, before?: () => void): void => {
  const seen = new Set<object>()
  const go = (x: unknown): void => {
    if (!x || typeof x !== 'object' || seen.has(x)) return
    before?.(); seen.add(x); f(x)
    for (const y of Object.values(x)) go(y)
  }
  go(t)
}

export type E =
  | {op: 'var', name: string}
  | {op: 'const', value: number}
  | {op: 'add' | 'sub' | 'min' | 'max', a: E, b: E}
  | {op: 'mul', k: number, a: E}
  | {op: 'prod', a: E, b: E} // a product of two terms: only the kernel proves with it (its monomials as atoms)
  | {op: 'if', c: C, then: E, else: E}
  | {op: 'get', map: string, key: E}
  // A tuple of naturals as one natural: the Cantor pairing tri(a + b) + b (tri(s) = 0 + 1 + … + s), a bijection, so a
  // tuple key's cells are equal exactly when the keys are, part by part. An n-tuple nests to the right: tup(x1,
  // tup(x2, … tup(xn-1, xn))). `proj` reads a natural's pair back: its first part (k 0) or its second (k 1).
  | {op: 'tup', a: E, b: E}
  | {op: 'proj', k: 0 | 1, a: E}
export type C =
  | {op: '<' | '<=' | '=', a: E, b: E}
  | {op: 'and', xs: C[]}
  | {op: 'or', xs: C[]}
  | {op: 'not', x: C}
  | {op: 'flag', name: string} // a named condition of the step, decided once per step
  | {op: 'all', key: string, keys?: string[], c: C, witness?: E, finite?: string} // c at every key: only as a whole flag (a quantified flag), the key only as a map's key;
  // in a law, under a not (some key where a condition holds), `witness` may name the key (kernel/prove.ts). A flag may
  // hold at every tuple of keys (`keys` the further ones), each read on its own and compared with another plainly

export type Machine = {
  // Fixed-width failures are observable exceptions, never excluded assumptions.
  // Symbolic state updates include their rollback branch; runtimes throw before writes.
  primitiveFailure?: C
  // Exact arbitrary-precision bigint mode (set automatically for decimals past 8 places or bigint representations).
  bigint?: boolean
  name: string
  params: string[]
  inputs: string[]
  state: Record<string, E> // initial values, over params
  maps?: Record<string, number> // initial value of every cell
  inputMaps?: string[] // maps each request carries whole (a set of names, say), read like any map; every cell a natural
  step: {flags?: Record<string, C>, state?: Record<string, E>, maps?: Record<string, MapUpdate>}
  pre?: C // about the params alone: a precondition, holding at the start and at every step
  assume?: C // about each request (inputs, and params), e.g. a flag is 0 or 1; holds at a step, not at the start
  history?: History
  // Sums over a map's keys (kernel.ts's sumMachine, Sums.lean): each a state variable no step sets, worth at every state
  // the sum over every key of `term` read there (the term reads its maps at the key `key` alone: M.sum() is M[key]).
  sums?: Record<string, Sum>
  // Counts (kernel.ts's countedObligations, CountMachine.lean): each a map no step writes, at x the number Σ_{k < below}
  // body(k), read with `j` at x and `key` at k (a 0/1 body counts a set: the votes for x, a request's set). A request
  // reads each at its count at the request's view (its inputs, the state's maps, the maps it carries); a law reads one
  // whose bound and body read no request (no input, no carried map) as the state's count.
  counts?: Record<string, Counted>
  // Functions the rule reads and never writes, defined outside it (in Lean, say): each read like a map, at any key.
  // The kernel knows a function only through `facts`; the runtimes compute it with its `js`.
  fns?: Record<string, Fn>
  // What is given about the functions: laws over the params and the functions alone (at every key, with `forall`),
  // assumed in every goal and never proven here. The Lean export states them as the hypothesis they are.
  facts?: Law[]
  // Ordered collections: inputs the runtimes find in the state before the step, each the key where `where` holds that
  // is least by `by` (lexicographically, a part with `desc` the greatest first; the smaller key where all tie), and its
  // `some` 1 where there is such a key (else 0, the key 0). `key` is the key `where` and `by` are read at. To the
  // kernel each is an input like any other: what makes it the least is the rule's assumption (core/dsl.ts's least).
  leasts?: Record<string, Least>
  // Relations over sorts (core/dsl.ts's .relations): each a map keyed by tuples, with the sort of each place. A hint for
  // the provers' searches only (the kernel reads a tuple key by its parts, whatever their sorts).
  relations?: Record<string, string[]>
}
// (a part with `neg` is the integer e − neg, as Int keeps one: two naturals)
export type Least = {some: string, key: string, where: C, by: {e: E, neg?: E, desc?: boolean}[]}
// A function from a key to a natural. `js`: its JavaScript source (k => ...), what the runtimes call; `lean`: a Lean term
// of type Nat → Nat, for an export that proves the facts of this function in Lean.
// A function of several arguments is read at their pairing (core/dsl.ts's argsKey, left-nested (a + b)² + b), which the
// kernel and Lean reason about; `call`, its JavaScript on the `arity` arguments themselves, is what the runtimes call
// where a read's key is that pairing, so no paired key (which passes 2^53 at modest arguments) is ever computed.
export type Fn = {js: string, lean?: string, recur?: Recurrence, arity?: number, call?: string, direct?: DirectFn}
// Serializable, source-free implementations of library helpers. JavaScript is retained for generated-code mode.
type DirectImplementation = {kind: 'div', divisor: number} | {kind: 'mod', divisor: number} | {kind: 'const', value: number}
  | {kind: 'recur', name: string, args: string[], zero: E, next: E, uses: Record<string, Fn>}
export type DirectFn = DirectImplementation & {source: {js: string, arity: number, call?: string, descriptor: string}}
const directBody = (d: DirectImplementation): DirectImplementation => {
  switch (d.kind) {
    case 'div': case 'mod': return {kind: d.kind, divisor: d.divisor}
    case 'const': return {kind: d.kind, value: d.value}
    case 'recur': return {kind: d.kind, name: d.name, args: d.args, zero: d.zero, next: d.next, uses: d.uses}
  }
}
// Only runtime semantics belong in the snapshot, never Lean definitions or recurrence proof receipts.
const directDescriptor = (d: DirectImplementation): unknown => d.kind !== 'recur' ? directBody(d) : {
  ...directBody(d), uses: Object.fromEntries(Object.entries(d.uses).map(([name, fn]) => [name, {
    js: fn.js, arity: fn.arity ?? 1, call: fn.call, direct: fn.direct && directDescriptor(fn.direct),
  }])),
}
// Bind a library implementation to the exact source it replaces. Keep the association in JSON too: a WeakMap alone
// cannot recognize a serialized machine. Overridden source/arity/call is custom code, never the old implementation.
// This is a consistency check on trusted library metadata, not provenance or validation of arbitrary input.
export const bindDirect = (fn: Pick<Fn, 'js' | 'arity' | 'call'>, direct: DirectImplementation): DirectFn =>
  ({...directBody(direct), source: {js: fn.js, arity: fn.arity ?? 1, ...(fn.call === undefined ? {} : {call: fn.call}), descriptor: JSON.stringify(directDescriptor(direct))}})
type DirectSource = {js: string | ((...args: number[]) => number), arity?: number, call?: string, direct?: DirectFn}
export const directOf = (fn: DirectSource): DirectFn | undefined => {
  const d = fn.direct, s = d?.source
  if (!d || !s || s.js !== fn.js || s.arity !== (fn.arity ?? 1) || s.call !== fn.call) return undefined
  try {
    if (s.descriptor !== JSON.stringify(directDescriptor(d))) return undefined
    switch (d.kind) {
      case 'div': case 'mod': return Number.isSafeInteger(d.divisor) && d.divisor >= 1 ? d : undefined
      case 'const': return Number.isSafeInteger(d.value) && d.value >= 0 ? d : undefined
      case 'recur': return Array.isArray(d.args) && d.args.length + 1 === s.arity ? d : undefined
      default: return undefined
    }
  } catch { return undefined } // Malformed/cyclic metadata is not a source-free implementation.
}
export const sourceFreeFn = (fn: DirectSource): boolean => {
  const d = directOf(fn)
  return !!d && (d.kind !== 'recur' || Object.values(d.uses).every(sourceFreeFn))
}
// A function defined by a recurrence on its first argument: f(0, args) = zero, f(x + 1, args) = next, which reads x, prev
// (f(x, args)), the further arguments by name and the functions in `uses` by name (a map read at its key); each lemma
// reads x, fx and the arguments, each law between two points x, fx, y, fy (for every x <= y) and the arguments, all
// proven by induction where the function is made. The kernel knows the function by its facts alone; the Lean export
// defines it by the recurrence and proves them there.
export type Recurrence = {args: string[], zero: E, next: E, lemmas: {name: string, holds: C}[], between: {name: string, holds: C}[], uses: Record<string, {arity: number, lean?: string}>,
  // The machines the lemmas and the laws between were proven by (each with its laws), for the Lean export to check again.
  proofs?: {lemmas?: {machine: Machine, laws: Law[]}, between?: {machine: Machine, laws: Law[]}}}
// The events kept so far, each a record of some of its inputs (read as r.<input>). A sum is a state variable worth the
// sum over the history of a term of the record and the params (a count, a total); a query is an input worth the sum over
// the history of a term of the record, the params and the request's other inputs (what code reads from a log at the
// request's own time). A relation, `when` (params and the request's other inputs) implies a <= b (homogeneous, over sums
// and queries), may be assumed at every step once it holds for each single record: both sides are sums over one list.
// With `prune`, the runtimes drop a record once its `order` (a recorded input) plus `after` (a term over the params) is at
// most the request's: the kernel proves such a record adds nothing to any query, and the runtimes refuse a request whose
// order goes back.
export type History = {keep: C, record: string[], sums: Record<string, E>, queries: Record<string, E>, relations?: {when: C, holds: C}[], prune?: {order: string, after: E}}
// A sum over every key: `term` reads the maps only at `key` (M[key], a record's fields there), and is 0 where every map
// it reads holds its start value. The kernel keeps the sum exact (each step moves it to 0 when `reset` holds, else by
// the term's change at the keys the step writes) and gives every goal that the term at any key, with the keys a step
// writes, is at most the sum.
export type Sum = {key: string, term: E, reset?: C}
// A count: `j` the map's key, `key` the counted key, both bound (`below` reads j, not key; `body` reads both). Over two
// parameters (`lo` and `base`): the map at x is the count with j at x / base and lo at x % base, so a law reads it at the
// composed key base·a + b (b < base) of a relation (CountMachine.lean's atJ).
export type Counted = {j: string, key: string, below: E, body: E, lo?: string, base?: number}
// A step writes a map at one key, or at every key at once: `each` names the key, read in `value` only as a map's key
// (M[k]), so every key the maps hold nothing at reads alike.
export type MapUpdate = {key: E, value: E} | {each: string, value: E}
// A write at one key, for the parts that take no write at every key (the symbolic prover, the GPU synthesizers, the
// hand-written shader, the first Lean export): they refuse one by name.
export const pointWrite = (w: MapUpdate, where: string): {key: E, value: E} => { if ('each' in w) throw new Error(`${where} takes no write at every key`); return w }
// The same for a quantified flag.
export const noQuantifier = (where: string): never => { throw new Error(`${where} takes no quantified flag`) }
// A law: a condition on the state and params, and for a map law, `forall` names the key variable it holds at.
// `keys`: the further keys, for a law about every two keys or more (after `forall`). `stated`: the law as written, when
// `holds` is the stronger one the prover proved (some key named by a witness).
export type Law = {name: string, holds: C, forall?: string, keys?: string[], finite?: string, stated?: C, some?: string[], witness?: SomeWitness, ex?: SomeProof}
// "There exists" (core/exists.ts): a law with `some` is ∃ those naturals. holds (each read by name in `holds`; an
// integer is two of them, `x` and `x$neg`), after its `forall` key when it has one. The kernel never sees one: it is
// proven through a witness, `witness` if given, else one the prover finds: a term of the state for each (`terms`, the
// law proven is holds with them in place), or each a ghost of the machine (`ghost`: a value at the start, over the
// params, and after each step, over the state before, the request and the ghosts' own values before), the law proven
// is holds over the ghosts. `ex`, on the law the kernel proved, is what it states: ∃ vars. body, with `sub` the
// witnesses in place (holds = body with them substituted) or `ghost` (holds = body, its vars the machine's ghosts).
export type SomeWitness = {terms?: Record<string, E>, ghost?: Record<string, {start: E, step: E}>}
export type SomeProof = {vars: string[], body: C, sub?: Record<string, E>, ghost?: true, map?: {name: string, at: E}}

export {unreachable, tuple, tupleParts, part} from '../kernel/kernel.ts'

// Builders.
export const x = (name: string): E => (observeAst(()=>({op: 'var', name})))
export const n = (value: number): E => (observeAst(()=>({op: 'const', value})))
export const plus = (a: E, b: E): E => (observeAst(()=>({op: 'add', a, b})))
export const minus = (a: E, b: E): E => (observeAst(()=>({op: 'sub', a, b})))
export const times = (factor: number, a: E): E => (observeAst(()=>({op: 'mul', k: factor, a})))
export const min = (a: E, b: E): E => (observeAst(()=>({op: 'min', a, b})))
export const max = (a: E, b: E): E => (observeAst(()=>({op: 'max', a, b})))
export const prod = (a: E, b: E): E => (observeAst(()=>({op: 'prod', a, b})))
export const ite = (c: C, then: E, otherwise: E): E => (observeAst(()=>({op: 'if', c, then, else: otherwise})))
export const get = (map: string, key: E): E => (observeAst(()=>({op: 'get', map, key})))
// The pairing and its inverse as the runtimes compute them, exactly (Lean's cpair and cun): tri(a + b) + b, and back.
export const cpair = (a: number, b: number): number => { const s = a + b; return exactPair(s % 2 === 0 ? (s / 2) * (s + 1) + b : s * ((s + 1) / 2) + b) }
const exactPair = (v: number): number => { if (!Number.isSafeInteger(v)) throw new RangeError('a tuple key passed 2^53 - 1, past which the proofs over the naturals no longer describe the run'); return v }
export const cunpair = (z: number): [number, number] => {
  let s = Math.floor((Math.sqrt(8 * z + 1) - 1) / 2)
  while (s > 0 && tri(s) > z) s--
  while (tri(s + 1) <= z) s++
  const b = z - tri(s)
  return [s - b, b]
}
const tri = (s: number): number => (s % 2 === 0 ? (s / 2) * (s + 1) : s * ((s + 1) / 2))
export const less = (a: E, b: E): C => (observeAst(()=>({op: '<', a, b})))
export const atMost = (a: E, b: E): C => (observeAst(()=>({op: '<=', a, b})))
export const same = (a: E, b: E): C => (observeAst(()=>({op: '=', a, b})))
export const all = (...xs: C[]): C => (observeAst(()=>({op: 'and', xs})))
export const any = (...xs: C[]): C => (observeAst(()=>({op: 'or', xs})))
export const not = (c: C): C => (observeAst(()=>({op: 'not', x: c})))
export const bit = (name: string): C => any(same(x(name), n(0)), same(x(name), n(1)))

// --- division and remainder by a constant ------------------------------------------------------------------------
// x div k and x mod k, for a constant k >= 1, are reads of two functions of the rule, div$k and mod$k, at x. The kernel
// knows them by two facts: x = k·div$k(x) + mod$k(x), and mod$k(x) < k (both naturals, as every value is), which fix
// both values (Euclid's division), so a goal about them is Presburger arithmetic the kernel already decides: nothing
// new is trusted. The runtimes compute them as Math.floor(x / k) and x % k; the Lean export defines them as Lean's
// x / k and x % k and proves the two facts of those by omega.
export const divName = (k: number | bigint): string => `div$${k}`
export const modName = (k: number | bigint): string => `mod$${k}`
const arithRe = /^(div|mod)\$(\d+)$/
export const isArithmetic = (name: string): boolean => arithRe.test(name)
export const divisor = (k: number, what: string): number => {
  if (!Number.isSafeInteger(k) || k < 1) throw new RangeError(`${what} divides by a whole number at least 1, not ${k}`)
  return k
}
export const bigDivisor = (k: number | bigint, what: string): bigint => {
  if (typeof k === 'bigint') { if (k < 1n) throw new RangeError(`${what} divides by a whole number at least 1, not ${k}`); return k }
  if (!Number.isSafeInteger(k) || k < 1) throw new RangeError(`${what} divides by a whole number at least 1, not ${k}`)
  return BigInt(k)
}

// Arbitrary-precision naturals encoded inside standard E via base-10^9 Horner decomposition:
// every const.value and mul.k stays a tiny safe integer (< 10^9), so E, Kernel.lean, and Cert.lean need zero AST changes.
const BIG_RADIX = 1_000_000_000n
export function bigConstE(value: bigint): E {
  if (value < 0n) throw new RangeError(`${value} is not a natural`)
  if (value <= 9007199254740991n) return observeAst(() => ({op: 'const', value: Number(value)}))
  const limbs: number[] = []
  let rem = value
  while (rem > 0n) { limbs.push(Number(rem % BIG_RADIX)); rem /= BIG_RADIX }
  let e: E = observeAst(() => ({op: 'const', value: limbs.pop()!}))
  while (limbs.length) {
    const lo = limbs.pop()!
    e = observeAst(() => ({op: 'mul', k: 1_000_000_000, a: e}))
    if (lo !== 0) e = observeAst(() => ({op: 'add', a: e, b: observeAst(() => ({op: 'const', value: lo}))}))
  }
  return e
}
export function bigMulE(factor: bigint, a: E): E {
  if (factor < 0n) throw new RangeError(`${factor} is not a natural`)
  if (factor <= 9007199254740991n) return observeAst(() => ({op: 'mul', k: Number(factor), a}))
  const c = exactBigConst(a)
  if (c !== undefined) return bigConstE(factor * c)
  const limbs: number[] = []
  let rem = factor
  while (rem > 0n) { limbs.push(Number(rem % BIG_RADIX)); rem /= BIG_RADIX }
  const top = limbs.pop()!
  let e: E = top === 1 ? a : observeAst(() => ({op: 'mul', k: top, a}))
  while (limbs.length) {
    const lo = limbs.pop()!
    e = observeAst(() => ({op: 'mul', k: 1_000_000_000, a: e}))
    if (lo !== 0) {
      const term: E = lo === 1 ? a : observeAst<E>(() => ({op: 'mul', k: lo, a}))
      e = observeAst(() => ({op: 'add', a: e, b: term}))
    }
  }
  return e
}
// Exact value of a constant-only expression (recognizes Horner-encoded bigints cleanly).
export function exactBigConst(e: E): bigint | undefined {
  switch (e.op) {
    case 'const': return Number.isSafeInteger(e.value) && e.value >= 0 ? BigInt(e.value) : undefined
    case 'add': { const a = exactBigConst(e.a), b = exactBigConst(e.b); return a !== undefined && b !== undefined ? a + b : undefined }
    case 'mul': { if (!Number.isSafeInteger(e.k) || e.k < 0) return undefined; const a = exactBigConst(e.a); return a !== undefined ? BigInt(e.k) * a : undefined }
    case 'var': case 'sub': case 'prod': case 'min': case 'max': case 'if': case 'get': case 'tup': case 'proj': return undefined
  }
}

// The constants some terms divide by (safe integers; bigDivisorsIn handles divisors past 2^53 - 1).
export function divisorsIn(ts: readonly (E | C)[], out: Set<number> = new Set()): Set<number> {
  for (const t of ts) for (const m of JSON.stringify(t).matchAll(/"op":"get","map":"(?:div|mod)\$(\d+)"/g)) {
    const k = Number(m[1])
    if (Number.isSafeInteger(k)) out.add(k)
  }
  return out
}
export function bigDivisorsIn(ts: readonly (E | C)[], out: Set<bigint> = new Set()): Set<bigint> {
  for (const t of ts) for (const m of JSON.stringify(t).matchAll(/"op":"get","map":"(?:div|mod)\$(\d+)"/g)) {
    const k = BigInt(m[1]!)
    if (k > 9007199254740991n) out.add(k)
  }
  return out
}
// The two functions and their facts for each divisor: what a machine that divides by k declares.
export function arithmetic(ks: Iterable<number>): {fns: Record<string, Fn>, facts: Law[]} {
  const fns: Record<string, Fn> = {}, facts: Law[] = []
  for (const k of [...new Set(ks)].sort((a, b) => a - b)) {
    const d = divName(k), r = modName(k), key = `x$${r}`, at = (map: string): E => get(map, x(key))
    const quotient = {js: `x => Math.floor(x / ${k})`, lean: `fun x => x / ${k}`}, remainder = {js: `x => x % ${k}`, lean: `fun x => x % ${k}`}
    fns[d] = {...quotient, direct: bindDirect(quotient, {kind: 'div', divisor: k})}
    fns[r] = {...remainder, direct: bindDirect(remainder, {kind: 'mod', divisor: k})}
    facts.push({name: `${r}: x = ${k}·(x div ${k}) + x mod ${k}`, forall: key, holds: same(x(key), plus(times(k, at(d)), at(r)))},
      {name: `${r}: x mod ${k} < ${k}`, forall: key, holds: less(at(r), n(k))})
  }
  return {fns, facts}
}
export function bigArithmetic(ks: Iterable<bigint>): {fns: Record<string, Fn>, facts: Law[]} {
  const fns: Record<string, Fn> = {}, facts: Law[] = []
  for (const k of [...new Set(ks)].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0))) {
    const d = divName(k), r = modName(k), key = `x$${r}`, at = (map: string): E => get(map, x(key))
    fns[d] = {js: `x => BigInt(x) / ${k}n`, lean: `fun x => x / ${k}`}
    fns[r] = {js: `x => BigInt(x) % ${k}n`, lean: `fun x => x % ${k}`}
    facts.push({name: `${r}: x = ${k}·(x div ${k}) + x mod ${k}`, forall: key, holds: same(x(key), plus(bigMulE(k, at(d)), at(r)))},
      {name: `${r}: x mod ${k} < ${k}`, forall: key, holds: less(at(r), bigConstE(k))})
  }
  return {fns, facts}
}
// A machine with the functions and facts of every divisor its terms (or the laws given) read, those it lacks added.
export function withArithmetic(m: Machine, more: readonly (E | C)[] = [], ks: Iterable<number> = [], bigKs: Iterable<bigint> = []): Machine {
  const terms = [...machineTerms(m), ...more]
  const all = divisorsIn(more, divisorsIn(machineTerms(m), new Set(ks)))
  const allBig = bigDivisorsIn(terms, new Set(bigKs))
  const a1 = arithmetic([...all].filter(k => !m.fns?.[modName(k)]))
  const a2 = bigArithmetic([...allBig].filter(k => !m.fns?.[modName(k)]))
  const fns = {...a1.fns, ...a2.fns}, facts = [...a1.facts, ...a2.facts]
  if (!Object.keys(fns).length) return m
  return {...m, fns: {...m.fns, ...fns}, facts: [...(m.facts ?? []), ...facts]}
}
// Every term and condition a machine holds.
export const machineTerms = (m: Machine): (E | C)[] => [...Object.values(m.state), ...(m.primitiveFailure ? [m.primitiveFailure] : []), ...Object.values(m.step.flags ?? {}), ...Object.values(m.step.state ?? {}),
  ...Object.values(m.step.maps ?? {}).flatMap(w => ('key' in w ? [w.key, w.value] : [w.value])), ...(m.pre ? [m.pre] : []), ...(m.assume ? [m.assume] : []),
  ...(m.facts ?? []).map(f => f.holds), ...(m.sums ? Object.values(m.sums).flatMap(s => (s.reset ? [s.reset] : [])) : []), ...(m.history ? [m.history.keep, ...Object.values(m.history.sums), ...Object.values(m.history.queries), ...(m.history.relations ?? []).flatMap(r => [r.when, r.holds])] : [])]

// --- the runtime ---------------------------------------------------------------------------------------------------

// Both runtimes compute over the naturals the proofs are about only while values stay JavaScript's exact integers: every
// param and input must be a natural below 2^53, and a sum or product past 2^53 - 1 throws rather than rounds. A machine
// runs only once the kernel's scope check accepts it, and the runtimes read only the params and inputs it declares, so a
// misspelled name, a missing input or a stray one fails loudly instead of running as undefined.
//
// A machine with a history runs as kernel.ts's plain machine (its sums as state) beside the records it keeps: each
// query is computed from the records at the request's own time. With `prune`, a request whose order goes back is
// refused and the records the kernel proved spent are dropped.

// history and last only with a history (last only when it is pruned). A map reads its cells, and past them its
// default: the map's initial value until a write at every key sets a new one (defaults).
export type State = {scalars: Record<string, number>, maps: Record<string, Map<number, number>>, defaults?: Record<string, number>, history?: Env[], last?: number}
type Env = Record<string, number>
// A request: its inputs, and the maps it carries (a ReadonlyMap each, cells past it read 0).
export type Request = Record<string, number | ReadonlyMap<number, number>>
// A condition at every key, or a value at every key. Where the bound key is read only as a map's key, each key a map
// read holds a cell at, and one key past them all (where every map reads its default), are every case there is.
export const mapsIn = (t: E | C): string[] => [...new Set([...JSON.stringify(t).matchAll(/"op":"get","map":"([^"]+)"/g)].map(x => x[1]!))]
function keysAt(st: State, maps: string[]): number[] {
  const keys = new Set<number>()
  let past = 0
  for (const cells of Object.values(st.maps)) for (const key of cells.keys()) past = Math.max(past, key + 1)
  for (const map of maps) for (const key of st.maps[map]?.keys() ?? []) keys.add(key)
  return [...keys, past]
}
// Where it is read in key terms (k + e, k ∸ e, compared): the value changes only next to a breakpoint (a cell of a map
// read at a key term, or a compared value, shifted by the term's offset; and the offset itself for k ∸ e), so each
// breakpoint p with p - 1 .. p + 2, 0, and one past them all are every case: between two keys that are none of those,
// no comparison turns and no read moves onto a cell.
// A read at a tuple key whose i-th of n parts is a key term reads the i-th part of each cell's key (`part`).
export type Breaks = {reads: {map: string, off?: E, minus: boolean, part?: [number, number]}[], cmps: {value: E, off?: E, minus: boolean}[]}
const breaksCache = new WeakMap<object, Map<string, Breaks>>()
export function breaksOf(t: E | C, key: string): Breaks {
  const hit = breaksCache.get(t)?.get(key)
  if (hit) return hit
  const out: Breaks = {reads: [], cmps: []}
  const termOf = (e: E): {off?: E, minus: boolean} => (e.op === 'var' ? {minus: false} : e.op === 'add' ? {off: e.a.op === 'var' && e.a.name === key ? e.b : e.a, minus: false} : {off: (e as {b: E}).b, minus: true})
  const cmp = (a: E, b: E): boolean => {
    if (!keyTerm(a, key) && !keyTerm(b, key)) return false
    const [kt, other] = keyTerm(a, key) ? [a, b] : [b, a]
    out.cmps.push({value: other, ...termOf(kt)}); walk(other); return true
  }
  const walk = (u: E | C): void => {
    if (u.op === 'get' && keyTerm(u.key, key)) { out.reads.push({map: u.map, ...termOf(u.key)}); return }
    if (u.op === 'get' && u.key.op === 'tup') {
      const parts = tupleParts(u.key)
      parts.forEach((p, i) => { if (keyTerm(p, key)) out.reads.push({map: u.map, ...termOf(p), part: [i, parts.length]}); else walk(p) })
      return
    }
    if (u.op === '=' && u.a.op === 'tup' && u.b.op === 'tup') {
      const as = tupleParts(u.a), bs = tupleParts(u.b)
      if (as.length === bs.length) { as.forEach((a, i) => { if (!cmp(a, bs[i]!)) { walk(a); walk(bs[i]!) } }); return }
    }
    if ((u.op === '<' || u.op === '<=' || u.op === '=') && cmp(u.a, u.b)) return
    for (const v of Object.values(u)) if (v && typeof v === 'object') (Array.isArray(v) ? v : [v]).forEach(y => walk(y as E | C))
  }
  walk(t)
  if (!breaksCache.has(t)) breaksCache.set(t, new Map())
  breaksCache.get(t)!.set(key, out)
  return out
}
function breakKeys(b: Breaks, env: Env, st: State, m: Machine): number[] {
  const points = new Set<number>([0])
  for (const r of b.reads) {
    const d = r.off ? evalE(r.off, env, st, m) : 0
    for (const s0 of st.maps[r.map]?.keys() ?? []) { const s = r.part ? partsOf(s0, r.part[1])[r.part[0]]! : s0; if (r.minus) points.add(s + d); else if (s >= d) points.add(s - d) }
    if (r.minus) points.add(d)
  }
  for (const c of b.cmps) {
    const v = evalE(c.value, env, st, m), d = c.off ? evalE(c.off, env, st, m) : 0
    if (c.minus) { points.add(v + d); points.add(d) } else if (v >= d) points.add(v - d)
  }
  const keys = new Set<number>()
  for (const p of points) for (let i = -1; i <= 2; i++) if (p + i >= 0) keys.add(p + i)
  const sorted = [...keys].sort((a, b) => a - b)
  return [...sorted, sorted.at(-1)! + 1]
}
// A condition at every tuple of n keys: the breakpoints of each key (each read on its own, the comparisons between two
// of them set aside) together, each case with the n - 1 keys after it. Every stretch where no read moves and no
// comparison turns starts at one of those cases (a breakpoint, the key after one, or 0), so the keys after its start
// place n keys there in every order they can take; keys read only as a map's key need only the cells and one past them.
// Keys read only as a map's key and compared with each other: a read changes only at a cell, so each cell, the n keys
// after it (the stretch up to the next cell), 0 and the n after it, and past the last cell are every case.
function tupleKeys(c: Extract<C, {op: 'all'}>, env: Env, st: State, m: Machine): number[] {
  const names = boundOf(c)
  if (names.every(n => plainKey(c.c, n))) return keysAt(st, mapsIn(c.c))
  if (names.length === 1) return breakKeys(breaksOf(c.c, c.key), env, st, m)
  const body = crossFree(c.c, names)
  if (names.every(n => plainKey(body, n))) return spread([0, ...keysAt(st, mapsIn(c.c))], names.length + 1)
  const parts = names.map(n => breaksOf(body, n))
  return spread(breakKeys({reads: parts.flatMap(b => b.reads), cmps: parts.flatMap(b => b.cmps)}, env, st, m), names.length)
}
// A natural's n parts, read as an n-tuple (the inverse of cpair nested to the right).
export const partsOf = (z: number, n: number): number[] => {
  const out: number[] = []
  for (let i = 0; i + 1 < n; i++) { const [a, b] = cunpair(z); out.push(a); z = b }
  out.push(z)
  return out
}
const spread = (keys: number[], n: number): number[] => [...new Set(keys.flatMap(k => Array.from({length: n}, (_, i) => k + i)))].sort((a, b) => a - b)
export const naturalIn = (v: unknown, what: string): number => {
  if (typeof v !== 'number' || !Number.isSafeInteger(v) || v < 0) throw new RangeError(`${what} must be a natural below 2^53, not ${String(v)}`)
  return v
}
const exact = (v: number): number => {
  if (v > Number.MAX_SAFE_INTEGER) throw new RangeError('a value passed 2^53 - 1, past which the proofs over the naturals no longer describe the run')
  return v
}

// (a value is a number: a name like constructor or toString, read through an object's prototype, is no value of it)
const num = (x: unknown): number | undefined => (typeof x === 'number' ? x : undefined)
export function evalE(e: E, env: Env, st: State, m: Machine): number {
  observeEval()
  switch (e.op) {
    case 'var': { const v = num(env[e.name]) ?? num(st.scalars[e.name]); if (v === undefined) throw new Error(`no value for ${e.name}`); return v }
    case 'const': return e.value
    case 'add': return exact(evalE(e.a, env, st, m) + evalE(e.b, env, st, m))
    case 'sub': return Math.max(0, evalE(e.a, env, st, m) - evalE(e.b, env, st, m))
    case 'mul': return exact(e.k * evalE(e.a, env, st, m))
    case 'prod': return exact(evalE(e.a, env, st, m) * evalE(e.b, env, st, m))
    case 'min': return Math.min(evalE(e.a, env, st, m), evalE(e.b, env, st, m))
    case 'max': return Math.max(evalE(e.a, env, st, m), evalE(e.b, env, st, m))
    case 'if': return evalC(e.c, env, st, m) ? evalE(e.then, env, st, m) : evalE(e.else, env, st, m)
    case 'tup': return cpair(evalE(e.a, env, st, m), evalE(e.b, env, st, m))
    case 'proj': return cunpair(evalE(e.a, env, st, m))[e.k]
    case 'get': {
      const intrinsic = parseWordDivisionName(e.map)
      if (intrinsic) {
        const args = wordDivisionArgs(e.key, intrinsic.width)
        if (!args) throw new Error(`${e.map} needs a right-nested word division tuple key`)
        return wordDivisionValue(intrinsic.width, intrinsic.part, intrinsic.index, args.map(a => evalE(a, env, st, m)))
      }
      const fn = m.fns && Object.hasOwn(m.fns, e.map) ? m.fns[e.map] : undefined, args = fn?.call ? pairedArgs(e.key, fn.arity!) : undefined
      if (args) { const xs = args.map(a => evalE(a, env, st, m)); return naturalIn(callOf(fn!)(...xs), `${e.map}(${xs.join(', ')})`) }
      const key = evalE(e.key, env, st, m)
      return fn ? naturalIn(fnOf(fn)(key), `${e.map}(${key})`) : st.maps[e.map]!.get(key) ?? (st.defaults && Object.hasOwn(st.defaults, e.map) ? st.defaults[e.map] : undefined) ?? m.maps![e.map]!
    }
  }
}
// A function's value at a key (the GPU search tabulates functions with it).
export const fnValue = (fn: Fn, key: number): number => naturalIn(fnOf(fn)(key), `a function at ${key}`)
// Call a helper on its arguments, without computing their potentially enormous paired key.
export const fnCall = (fn: Fn, args: number[]): number => naturalIn(callOf(fn)(...args), 'a function call')
const directCall = (d: DirectFn): ((...args: number[]) => number) => {
  if (d.kind === 'div') return x => Math.floor(x / d.divisor)
  if (d.kind === 'mod') return x => x % d.divisor
  if (d.kind === 'const') return () => d.value
  // Match recurJs: check each completed step, memoize by the fixed arguments, restart for a smaller x.
  // Arithmetic inside an equation is evaluated just as in generated code; no paired key is needed for calls.
  const memo = new Map<string, [number, number]>()
  const value = (e: E, env: Env): number => {
    observeEval()
    switch (e.op) {
      case 'const': return e.value
      case 'var': return env[e.name]!
      case 'add': return value(e.a, env) + value(e.b, env)
      case 'sub': return Math.max(0, value(e.a, env) - value(e.b, env))
      case 'mul': return e.k * value(e.a, env)
      case 'prod': return value(e.a, env) * value(e.b, env)
      case 'min': return Math.min(value(e.a, env), value(e.b, env))
      case 'max': return Math.max(value(e.a, env), value(e.b, env))
      case 'if': return condition(e.c, env) ? value(e.then, env) : value(e.else, env)
      case 'get': {
        const intrinsic = parseWordDivisionName(e.map)
        if (intrinsic) {
          const args = wordDivisionArgs(e.key, intrinsic.width)
          if (!args) throw new Error('invalid compact word-division argument tuple')
          return wordDivisionValue(intrinsic.width, intrinsic.part, intrinsic.index, args.map(a => value(a, env)))
        }
        const fn = d.uses[e.map]!, args = pairedArgs(e.key, fn.arity ?? 1)
        return args ? callOf(fn)(...args.map(a => value(a, env))) : fnOf(fn)(value(e.key, env))
      }
      case 'tup': case 'proj': throw new Error('a recurrence takes no tuple key')
    }
  }
  const condition = (c: C, env: Env): boolean => {
    observeEval()
    switch (c.op) {
      case '<': return value(c.a, env) < value(c.b, env)
      case '<=': return value(c.a, env) <= value(c.b, env)
      case '=': return value(c.a, env) === value(c.b, env)
      case 'and': return c.xs.every(c => condition(c, env))
      case 'or': return c.xs.some(c => condition(c, env))
      case 'not': return !condition(c.x, env)
      case 'flag': case 'all': throw new Error('a recurrence takes no flag or quantifier')
    }
  }
  return (x, ...args) => {
    const key = args.join(), env: Env = Object.fromEntries(d.args.map((a, i) => [a, args[i]!]))
    let at = memo.get(key)
    if (!at || at[0] > x) at = [0, value(d.zero, env)]
    let prev = at[1]
    for (let i = at[0]; i < x; i++) {
      prev = value(d.next, {...env, x: i, prev})
      if (!Number.isSafeInteger(prev)) throw new RangeError(`${d.name} passes the safe integers`)
    }
    if (memo.size > 4096) memo.clear()
    memo.set(key, [x, prev])
    return prev
  }
}
// A function's implementation, compiled only when it has no direct representation.
type CachedFn<F> = {js: string, arity?: number, call?: string, direct?: DirectFn, value: F}
const currentFn = <F>(fn: Fn, cached: CachedFn<F> | undefined): F | undefined => cached && cached.js === fn.js && cached.arity === fn.arity && cached.call === fn.call && cached.direct === directOf(fn) ? cached.value : undefined
const cacheFn = <F>(fn: Fn, value: F): CachedFn<F> => ({js: fn.js, arity: fn.arity, call: fn.call, direct: directOf(fn), value})
const compiledFns = new WeakMap<Fn, CachedFn<(key: number) => number>>()
const fnOf = (fn: Fn): ((key: number) => number) => {
  let f = currentFn(fn, compiledFns.get(fn))
  if (!f) {
    if (directOf(fn)) {
      const call = callOf(fn), arity = fn.arity ?? 1
      f = key => {
        const args: number[] = []
        let z = key
        for (let i = 1; i < arity; i++) {
          let s = Math.floor(Math.sqrt(z))
          while (s * s > z) s--
          while ((s + 1) * (s + 1) <= z) s++
          const q = z - s * s
          args.unshift(q); z = s - q
        }
        return call(z, ...args)
      }
    } else f = compileFunction<(key: number) => number>(['k'], `return (${fn.js})(k)`)
    compiledFns.set(fn, cacheFn(fn, f))
  }
  return f
}
const compiledCalls = new WeakMap<Fn, CachedFn<(...args: number[]) => number>>()
const callOf = (fn: Fn): ((...args: number[]) => number) => {
  let f = currentFn(fn, compiledCalls.get(fn))
  if (!f) {
    const direct = directOf(fn)
    f = direct ? directCall(direct) : compileFunction<() => (...args: number[]) => number>([], `return (${fn.call ?? fn.js})`)()
    compiledCalls.set(fn, cacheFn(fn, f))
  }
  return f
}
// A key of several arguments: their pairing, left-nested, ((a, b), c)..., each pair (s)² + b with s = a + b.
export const pairE = (a: E, b: E): E => { const s = plus(a, b); return plus(prod(s, s), b) }
export const argsKey = (args: E[]): E => args.slice(1).reduce(pairE, args[0]!)
// The n arguments a key pairs (argsKey's), if it is their pairing.
const paired = new WeakMap<E, Map<number, E[] | undefined>>()
export function pairedArgs(key: E, n: number): E[] | undefined {
  let byN = paired.get(key)
  if (!byN) paired.set(key, (byN = new Map()))
  if (byN.has(n)) return byN.get(n)
  let out: E[] | undefined
  if (n === 1) out = [key]
  else if (key.op === 'add' && key.a.op === 'prod' && key.a.a.op === 'add' && alike(key.a.a, key.a.b) && alike(key.a.a.b, key.b)) {
    const first = pairedArgs(key.a.a.a, n - 1)
    out = first && [...first, key.b]
  }
  byN.set(n, out)
  return out
}
const alike = (a: E, b: E): boolean => a === b || JSON.stringify(a) === JSON.stringify(b)
export function evalC(c: C, env: Env, st: State, m: Machine): boolean {
  observeEval()
  switch (c.op) {
    case '<': return evalE(c.a, env, st, m) < evalE(c.b, env, st, m)
    case '<=': return evalE(c.a, env, st, m) <= evalE(c.b, env, st, m)
    case '=': return evalE(c.a, env, st, m) === evalE(c.b, env, st, m)
    case 'and': return c.xs.every(y => evalC(y, env, st, m))
    case 'or': return c.xs.some(y => evalC(y, env, st, m))
    case 'not': return !evalC(c.x, env, st, m)
    case 'flag': return env[`?${c.name}`] === 1
    case 'all': {
      const finite = finiteBound(c)
      if (finite) {
        runtimeWall.check?.('finite quantifier')
        const size = naturalIn(evalE(finite, env, st, m), `size of ${c.finite}`)
        for (let key = 0; key < size; key++) {
          if ((key & 255) === 0) runtimeWall.check?.('finite quantifier')
          if (!evalC(c.c, {...env, [c.key]: key}, st, m)) return false
        }
        return true
      }
      const names = boundOf(c), keys = tupleKeys(c, env, st, m)
      const go = (i: number, at: Env): boolean => (i === names.length ? evalC(c.c, at, st, m) : keys.every(key => go(i + 1, {...at, [names[i]!]: key})))
      return go(0, env)
    }
  }
}
// evalE and evalC compiled once to closures over (env, state): the same values and the same errors, in the same order
// (a read reads the machine's functions as they are when it runs, which a table swap changes; a quantified condition and
// a function of several arguments go through evalC and evalE). For a term read at many rows (the engine's views).
export function compileE(e: E, m: Machine): (env: Env, st: State) => number {
  const run = compileENode(e, m)
  // A get either charges its own node or delegates it to evalE, never both.
  return e.op === 'get' ? run : (env, st) => { observeEval(); return run(env, st) }
}
function compileENode(e: E, m: Machine): (env: Env, st: State) => number {
  switch (e.op) {
    case 'var': { const name = e.name; return (env, st) => { const v = num(env[name]) ?? num(st.scalars[name]); if (v === undefined) throw new Error(`no value for ${name}`); return v } }
    case 'const': { const v = e.value; return () => v }
    case 'add': { const a = compileE(e.a, m), b = compileE(e.b, m); return (env, st) => exact(a(env, st) + b(env, st)) }
    case 'sub': { const a = compileE(e.a, m), b = compileE(e.b, m); return (env, st) => Math.max(0, a(env, st) - b(env, st)) }
    case 'mul': { const k = e.k, a = compileE(e.a, m); return (env, st) => exact(k * a(env, st)) }
    case 'prod': { const a = compileE(e.a, m), b = compileE(e.b, m); return (env, st) => exact(a(env, st) * b(env, st)) }
    case 'min': { const a = compileE(e.a, m), b = compileE(e.b, m); return (env, st) => Math.min(a(env, st), b(env, st)) }
    case 'max': { const a = compileE(e.a, m), b = compileE(e.b, m); return (env, st) => Math.max(a(env, st), b(env, st)) }
    case 'if': { const c = compileC(e.c, m), t = compileE(e.then, m), f = compileE(e.else, m); return (env, st) => (c(env, st) ? t(env, st) : f(env, st)) }
    case 'tup': { const a = compileE(e.a, m), b = compileE(e.b, m); return (env, st) => cpair(a(env, st), b(env, st)) }
    case 'proj': { const a = compileE(e.a, m), k = e.k; return (env, st) => cunpair(a(env, st))[k] }
    case 'get': {
      if (parseWordDivisionName(e.map)) return (env, st) => evalE(e, env, st, m)
      const map = e.map, key = compileE(e.key, m)
      return (env, st) => {
        const fn = m.fns?.[map]
        if (fn?.call && pairedArgs(e.key, fn.arity!)) return evalE(e, env, st, m)
        observeEval()
        const k = key(env, st)
        return fn ? naturalIn(fnOf(fn)(k), `${map}(${k})`) : st.maps[map]!.get(k) ?? st.defaults?.[map] ?? m.maps![map]!
      }
    }
  }
}
export function compileC(c: C, m: Machine): (env: Env, st: State) => boolean {
  const run = compileCNode(c, m)
  // Quantified conditions delegate the whole evaluation to the interpreter.
  return c.op === 'all' ? run : (env, st) => { observeEval(); return run(env, st) }
}
function compileCNode(c: C, m: Machine): (env: Env, st: State) => boolean {
  switch (c.op) {
    case '<': { const a = compileE(c.a, m), b = compileE(c.b, m); return (env, st) => a(env, st) < b(env, st) }
    case '<=': { const a = compileE(c.a, m), b = compileE(c.b, m); return (env, st) => a(env, st) <= b(env, st) }
    case '=': { const a = compileE(c.a, m), b = compileE(c.b, m); return (env, st) => a(env, st) === b(env, st) }
    case 'and': { const xs = c.xs.map(y => compileC(y, m)); return (env, st) => xs.every(x => x(env, st)) }
    case 'or': { const xs = c.xs.map(y => compileC(y, m)); return (env, st) => xs.some(x => x(env, st)) }
    case 'not': { const x = compileC(c.x, m); return (env, st) => !x(env, st) }
    case 'flag': { const name = `?${c.name}`; return env => env[name] === 1 }
    case 'all': return (env, st) => evalC(c, env, st, m)
  }
}
// A write at every key: its value at each key the maps it reads hold a cell at, and its new default past them.
// With the key in key terms, every key up to the last breakpoint is computed (the stretches between breakpoints hold the
// same value, which need not be the default), and past it the value is the new default.
function writeEvery(w: {each: string, value: E}, env: Env, st: State, m: Machine, parts = 1, map?: string): {cells: Map<number, number>, default: number} {
  if (parts > 1) {
    const t = tupleOf(w, parts), same = map !== undefined && unchanged(t, map, env, st, m)
    return same ? {cells: new Map(st.maps[map]!), default: st.defaults && Object.hasOwn(st.defaults, map) ? st.defaults[map]! : m.maps![map]!} : writeEveryTuple(t, env, st, m)
  }
  if (!plainKey(w.value, w.each)) {
    const ks = breakKeys(breaksOf(w.value, w.each), env, st, m), top = ks.at(-1)!
    // (each breakpoint on its own, and each stretch between two at one key of it: no read moves and no comparison turns
    // inside one, so it holds one value; most stretches hold the default, and a stretch that doesn't is filled)
    // (one environment for every key, the key written into it: evalE reads its environment and never keeps it)
    const env1: Env = {...env}, at = (key: number) => { env1[w.each] = key; return evalE(w.value, env1, st, m) }
    const fallback = at(top), cells = new Map<number, number>()
    for (let i = 0; i + 1 < ks.length; i++) {
      const key = ks[i]!, v = at(key)
      if (v !== fallback) cells.set(key, v)
      if (ks[i + 1]! > key + 1) { const u = at(key + 1); if (u !== fallback) { if (ks[i + 1]! - key > 1_000_000) throw new RangeError(`a write at every key fills a stretch of more than a million keys (${key + 1} to ${ks[i + 1]! - 1})`); for (let k2 = key + 1; k2 < ks[i + 1]!; k2++) cells.set(k2, u) } }
    }
    return {cells, default: fallback}
  }
  const keys = keysAt(st, mapsIn(w.value)), past = keys.at(-1)!, env1: Env = {...env, [w.each]: past}
  const fallback = evalE(w.value, env1, st, m), cells = new Map<number, number>()
  for (const key of keys.slice(0, -1)) { env1[w.each] = key; const v = evalE(w.value, env1, st, m); if (v !== fallback) cells.set(key, v) }
  return {cells, default: fallback}
}
// A write at every tuple, read once per write: its parts (kernel.ts's eachParts), the value with the comparisons between
// parts freed (crossFree), each part's breakpoints and whether any comparison crossed parts. None of it reads the state.
type TupleWrite = {names: string[], value: E, bs: Breaks[], crossed: boolean, reads: WeakMap<object, boolean>}
const tupleWrites = new WeakMap<object, Map<number, TupleWrite>>()
function tupleOf(w: {each: string, value: E}, parts: number): TupleWrite {
  let byParts = tupleWrites.get(w)
  if (!byParts) tupleWrites.set(w, (byParts = new Map()))
  let t = byParts.get(parts)
  if (!t) {
    const e = eachParts(w, parts), body: C = observeAst(()=>({op: '=', a: e.value, b: observeAst(()=>({op: 'const', value: 0}))})), free = crossFree(body, e.names)
    t = {...e, bs: e.names.map(name => breaksOf(free, name)), crossed: JSON.stringify(free) !== JSON.stringify(body), reads: new WeakMap()}
    byParts.set(parts, t)
  }
  return t
}

// A write at every tuple of a map of n parts, read at its parts (kernel.ts's eachParts): each part's breakpoints together
// (as a condition at every tuple of keys reads them), every tuple of them, and each stretch between two breakpoints at
// one key of it. Past the last breakpoint in any part the value must be the new default (a value other than it along an
// unbounded stretch is cells without end), and a stretch filled in two parts or more at once must read no comparison
// between the parts (the value along it then depends on more than the stretch).
function writeEveryTuple(t: TupleWrite, env: Env, st: State, m: Machine): {cells: Map<number, number>, default: number} {
  const n = t.names.length, {bs, crossed} = t
  // (parts compared with no other part: each on its own breakpoints; else all of them together, n keys after each)
  const merged = crossed ? spread(breakKeys({reads: bs.flatMap(b => b.reads), cmps: bs.flatMap(b => b.cmps)}, env, st, m), n) : undefined
  const kss = bs.map(b => merged ?? breakKeys(b, env, st, m))
  // (one environment for every tuple, the parts written into it: evalE reads its environment and never keeps it)
  const env1: Env = {...env}, at = (xs: number[]) => { for (let i = 0; i < n; i++) env1[t.names[i]!] = xs[i]!; return evalE(t.value, env1, st, m) }
  const fallback = at(kss.map(ks => ks.at(-1)!)), cells = new Map<number, number>()
  // (each key of a part's keys, and after each the stretch up to the next, at its first key: [key, end) with end the
  // next; the last key stands for every key past it)
  const segss = kss.map(ks => {
    const segs: [number, number][] = []
    for (let i = 0; i < ks.length; i++) { segs.push([ks[i]!, i + 1 < ks.length ? ks[i]! + 1 : Infinity]); if (i + 1 < ks.length && ks[i + 1]! > ks[i]! + 1) segs.push([ks[i]! + 1, ks[i + 1]!]) }
    return segs
  })
  const go = (i: number, picked: [number, number][]): void => {
    if (i < n) { for (const g of segss[i]!) go(i + 1, [...picked, g]); return }
    const v = at(picked.map(g => g[0]))
    if (v === fallback) return
    if (picked.some(g => g[1] === Infinity)) throw new RangeError('a write at every tuple holds other than its default at tuples without end')
    const wide = picked.filter(g => g[1] - g[0] > 1).length
    if (wide > 1 && crossed) throw new RangeError('a write at every tuple compares its parts along stretches of keys: its cells there are not one value')
    let size = 1
    for (const g of picked) size *= g[1] - g[0]
    if (size > 1_000_000) throw new RangeError('a write at every tuple fills more than a million tuples at once')
    const fill = (j: number, xs: number[]): void => {
      if (j === n) { cells.set(tupleKey(xs), v); return }
      for (let x = picked[j]![0]; x < picked[j]![1]; x++) fill(j + 1, [...xs, x])
    }
    fill(0, [])
  }
  go(0, [])
  return {cells, default: fallback}
}
const tupleKey = (xs: number[]): number => xs.slice(0, -1).reduceRight((b, a) => cpair(a, b), xs.at(-1)!)

// Whether a write at every tuple leaves the map as it is at this step: its value, with every condition that reads no part
// decided at the request (the flags, the inputs, the state), is the map's own cell at the tuple of the parts, as read
// (M[k]) or as a member (if(1 <= M[k], 1, 0) where every cell is 0 or 1 already). Then no tuple need be visited.
function unchanged(t: TupleWrite, map: string, env: Env, st: State, m: Machine): boolean {
  // (whether a condition reads a part is a fact of the term within its write, read once per term)
  const names = new Set(t.names), reads = (u: E | C) => { let r = t.reads.get(u); if (r === undefined) t.reads.set(u, (r = JSON.stringify(u).match(/"name":"([^"]+)"/g)?.some(x => names.has(x.slice(8, -1))) ?? false)); return r }
  const cond = (c: C): boolean | C => {
    if (!reads(c)) { try { return evalC(c, env, st, m) } catch { return c } }
    if (c.op === 'and' || c.op === 'or') {
      const xs: C[] = []
      for (const y of c.xs) { const v = cond(y); if (v === (c.op === 'or')) return v; if (typeof v !== 'boolean') xs.push(v) }
      return xs.length === 0 ? c.op === 'and' : xs.length === 1 ? xs[0]! : observeAst(()=>({op: c.op, xs}))
    }
    return c
  }
  const term = (e: E): E => { if (e.op !== 'if') return e; const c = cond(e.c); return c === true ? term(e.then) : c === false ? term(e.else) : observeAst(()=>({...e, c: c as C})) }
  const v = term(t.value), own = (e: E) => e.op === 'get' && e.map === map && JSON.stringify(e.key) === JSON.stringify(tuple(t.names.map((name): E => (observeAst(()=>({op: 'var', name}))))))
  if (own(v)) return true
  const zeroOne = () => [...(st.maps[map]?.values() ?? [])].every(x => x === 0 || x === 1) && (st.defaults?.[map] ?? m.maps![map]!) <= 1
  return v.op === 'if' && v.then.op === 'const' && v.then.value === 1 && v.else.op === 'const' && v.else.value === 0 && v.c.op === '<=' && v.c.a.op === 'const' && v.c.a.value === 1 && own(v.c.b) && zeroOne()
}

// Exact value of a declared map sum directly from a state's maps and defaults (independent of sumRuntime's finite-cover
// delta). Throws RangeError when the sum's term is non-zero past the stored cells (an infinite sum over all naturals).
export function exactMapSum(m: Machine, name: string, sum: {key: string, term: E}, st: State): number {
  const read = mapsIn(sum.term)
  for (const mp of read) if (st.defaults?.[mp] === undefined && m.maps?.[mp] === undefined) throw new RangeError(`${m.name}: map ${mp} is not declared on the machine`)
  const dfltState: State = {scalars: {}, maps: Object.fromEntries(read.map(mp => [mp, new Map<number, number>()])), ...(st.defaults ? {defaults: st.defaults} : {})}
  const d = evalE(sum.term, {[sum.key]: 0}, dfltState, m)
  if (d !== 0) throw new RangeError(`${m.name}: the sum ${name} is infinite (its term is ${d} past the stored cells)`)
  if (!read.length) return 0
  let total = 0
  const env: Env = {[sum.key]: 0}
  if (read.length === 1) {
    const cells = st.maps[read[0]!]
    if (cells) for (const key of cells.keys()) { env[sum.key] = key; total = exact(total + evalE(sum.term, env, st, m)) }
    return total
  }
  const keys = new Set<number>()
  for (const mp of read) for (const key of st.maps[mp]?.keys() ?? []) keys.add(key)
  for (const key of keys) { env[sum.key] = key; total = exact(total + evalE(sum.term, env, st, m)) }
  return total
}
// Sums whose term reads at least one map written at every key (`each`): sumRuntime's finite-cover delta is only valid
// when the write's cover goal holds, so the runtimes recompute these sums directly from the post-step maps instead.
export function recomputedSums(m: Machine): Set<string> {
  const out = new Set<string>()
  for (const [name, sum] of Object.entries(m.sums ?? {})) {
    if (mapsIn(sum.term).some(mp => { const w = m.step.maps?.[mp]; return !!w && 'each' in w })) out.add(name)
  }
  return out
}

// The machine a runtime steps (with a history, kernel.ts's plain machine), its queries, and the inputs a request carries.
function runnable(m: Machine) {
  const h = m.history
  const plain = h ? historyMachine(m).machine : sumRuntime(m)
  if (!h) scope(plain)
  const queries = h ? Object.keys(h.queries) : [], found = Object.entries(m.leasts ?? {}).flatMap(([n, l]) => [n, l.some])
  return {h, plain, queries, carried: m.inputs.filter(i => !queries.includes(i) && !found.includes(i))}
}
// The least keys (Machine.leasts) in a state: the candidates are the keys the maps `where` and `by` read hold a cell at;
// where `where` holds past them all too (at every key no map holds), there is no least, and the request is refused.
export function leastsIn(m: Machine, env: Env, st: State): Env {
  const out: Env = {}
  for (const [name, l] of Object.entries(m.leasts ?? {})) {
    const keys = keysAt(st, mapsIn(observeAst(()=>({op: 'and', xs: [l.where, ...l.by.flatMap(b => [b.e, ...(b.neg ? [b.neg] : [])].map(e => (observeAst(()=>({op: '=', a: e, b: e}))) as C))]}))).filter(mp => !m.fns?.[mp])), past = keys.pop()!
    const at = (key: number): Env => ({...env, ...out, [l.key]: key})
    if (evalC(l.where, at(past), st, m)) throw new RangeError(`${m.name}: ${name} has no least (its condition holds at every key past the cells)`)
    let best: {key: number, by: number[]} | undefined
    for (const key of keys.sort((a, b) => a - b)) {
      if (!evalC(l.where, at(key), st, m)) continue
      const by = l.by.map(b => evalE(b.e, at(key), st, m) - (b.neg ? evalE(b.neg, at(key), st, m) : 0))
      const first = best && by.findIndex((x, i) => x !== best!.by[i])
      if (!best || (first !== -1 && (l.by[first!]!.desc ? by[first!]! > best.by[first!]! : by[first!]! < best.by[first!]!))) best = {key, by}
    }
    out[name] = best?.key ?? 0
    out[l.some] = best ? 1 : 0
  }
  return out
}
const empty: State = {scalars: {}, maps: {}}

// The state as a step reads it: with the maps the request carries (cells past them read 0), each checked natural.
// A request's counts (Machine.counts) are read at this view too: each count map's cell at x, computed when read, the sum
// of its body over the keys below its bound, j at x (CountMachine.lean's cntOf at CReach's view: the params, the request's
// numbers, the state, the maps it carries).
class CountCells extends Map<number, number> {
  constructor(private readonly at: (x: number) => number) { super() }
  override get(x: number): number { let v = super.get(x); if (v === undefined) { v = this.at(x); super.set(x, v) } return v }
}
export function carriedView(m: Machine, st: State, input: Request, rename: (map: string) => string = map => map, params?: Env, checkpoint?: () => void): State {
  const counts = Object.entries(m.counts ?? {})
  if (!m.inputMaps?.length && !counts.length) return st
  const maps = {...st.maps}, defaults = {...st.defaults}
  for (const map of m.inputMaps ?? []) {
    const cells = input[map]
    if (!(cells instanceof Map)) throw new RangeError(`input ${map} must be a Map of naturals`)
    for (const [key, v] of cells) { naturalIn(key, `a key of ${map}`); naturalIn(v, `a cell of ${map}`) }
    maps[rename(map)] = cells as Map<number, number>
    defaults[rename(map)] = 0
  }
  if (counts.length) {
    if (!params) throw new Error(`${m.name}: a request's counts read the params`)
    const view: State = {...st, maps, defaults}, env0: Env = {...params, ...numbersOf(input)}
    for (const [c, d] of counts) {
      maps[rename(c)] = new CountCells(x => {
        const e1 = d.base ? {...env0, [d.j]: Math.floor(x / d.base), [d.lo!]: x % d.base} : {...env0, [d.j]: x}, n = evalE(d.below, e1, view, m)
        let sum = 0
        for (let k = 0; k < n; k++) {
          if ((k & 255) === 0) { runtimeWall.check?.('derived count'); checkpoint?.() }
          sum = exact(sum + evalE(d.body, {...e1, [d.key]: k}, view, m))
        }
        return sum
      })
      defaults[rename(c)] = 0
    }
  }
  return {...st, maps, defaults}
}
// A request's numbers (its inputs), without the maps it carries.
export const numbersOf = (input: Request): Record<string, number> => Object.fromEntries(Object.entries(input).filter((e): e is [string, number] => typeof e[1] === 'number'))

// A request the rule's assumption refuses: the proofs say nothing about the step it would take, so neither runtime takes
// it (a caller that may send one checks first, as gdp-wired/gdp's gate does).
const refused = (m: Machine) => `${m.name}: the request fails the rule's assumption, so no proof covers the step it would take`
// The interpreter: persistent (a step leaves the state it was given as it was), so searches can branch from any state.
export function interpret(m: Machine, checkpoint?: () => void) {
  const {h, plain, carried} = runnable(m), arity = mapArities(plain), recompute = recomputedSums(m)
  const args = (params: Env, input?: Request): Env => {
    const env: Env = {}
    for (const p of m.params) env[p] = naturalIn(params[p], `param ${p}`)
    if (input) for (const i of carried) env[i] = naturalIn(input[i], `input ${i}`)
    return env
  }
  const viewed = (st: State, input: Request, params?: Env): State => carriedView(m, st, input, undefined, params, checkpoint)
  // The records a request's queries read: with pruning, those not yet spent at its order.
  const live = (env: Env, st: State): Env[] => {
    const records = st.history!
    if (!h!.prune) return records
    const {order, after} = h!.prune, by = evalE(after, env, empty, m)
    let first = 0
    while (first < records.length && exact(records[first]![order]! + by) <= env[order]!) first++
    return first ? records.slice(first) : records
  }
  const queriesOf = (env: Env, records: Env[]): Env => {
    const out: Env = {}
    for (const [q, g] of Object.entries(h!.queries)) {
      let total = 0
      for (const r of records) { for (const f of h!.record) env[`r.${f}`] = r[f]!; total = exact(total + evalE(g, env, empty, m)) }
      out[q] = total
    }
    return out
  }
  const ordered = (env: Env, st: State) => {
    if (h?.prune && st.last !== undefined && env[h.prune.order]! < st.last) throw new RangeError(`${m.name}: requests come in nondecreasing ${h.prune.order} (${env[h.prune.order]} after ${st.last})`)
  }
  return {
    init: (params: Env): State => {
      const env = args(params)
      return {
        scalars: Object.fromEntries(Object.entries(plain.state).map(([name, e]) => [name, evalE(e, env, empty, plain)])),
        maps: Object.fromEntries(Object.keys(plain.maps ?? {}).map(name => [name, new Map()])),
        ...(h ? {history: []} : {}),
      }
    },
    // The queries a request would read (none without a history).
    queries: (params: Env, st: State, input: Request): Env => {
      const env = args(params, input)
      if (!h) return m.leasts ? leastsIn(m, env, viewed(st, input)) : {}
      ordered(env, st)
      const qs = queriesOf(env, live(env, st))
      return m.leasts ? {...qs, ...leastsIn(m, {...env, ...qs}, viewed(st, input))} : qs
    },
    step: (params: Env, given: State, input: Request): State => {
      const env = args(params, input), st = viewed(given, input, params)
      let records: Env[] = []
      if (h) { ordered(env, st); records = live(env, st); Object.assign(env, queriesOf(env, records)) }
      if (m.leasts) Object.assign(env, leastsIn(m, env, st))
      for (const [name, c] of Object.entries(plain.step.flags ?? {})) env[`?${name}`] = evalC(c, env, st, plain) ? 1 : 0
      if (m.assume && !evalC(m.assume, env, st, plain)) throw new RangeError(refused(m))
      if (plain.primitiveFailure && evalC(plain.primitiveFailure, env, st, plain)) {
        const error = new RangeError(`${m.name}: fixed-width primitive failed`); error.name = 'PrimitiveFailure'; throw error
      }
      const scalars = {...st.scalars}
      for (const [name, e] of Object.entries(plain.step.state ?? {})) if (!recompute.has(name)) scalars[name] = evalE(e, env, st, plain)
      const writes = Object.entries(plain.step.maps ?? {}).map(([name, w]) => [name, 'each' in w ? writeEvery(w, env, st, plain, arity[name] ?? 1, name) : {key: evalE(w.key, env, st, plain), value: evalE(w.value, env, st, plain)}] as const)
      const maps = Object.fromEntries(Object.entries(given.maps).map(([name, cells]) => [name, new Map(cells)]))
      const defaults = {...given.defaults}
      for (const [name, w] of writes) if ('cells' in w) { maps[name] = w.cells; defaults[name] = w.default } else maps[name]!.set(w.key, w.value)
      const withDefaults = Object.keys(defaults).length ? {defaults} : {}
      if (recompute.size) {
        const post: State = {scalars, maps, ...withDefaults}
        for (const name of recompute) scalars[name] = exactMapSum(m, name, m.sums![name]!, post)
      }
      if (!h) return {scalars, maps, ...withDefaults}
      const kept = evalC(h.keep, env, st, plain)
      return {scalars, maps, history: kept ? [...records, Object.fromEntries(h.record.map(f => [f, env[f]!]))] : records, ...(h.prune ? {last: env[h.prune.order]} : {})}
    },
  }
}

// The same machine as JavaScript source: what an app ships. A step reads the state it was given (every query, flag,
// scalar, key and value first), then writes the maps and the records in place, so it costs the same however large they
// grow; the state passed in is consumed. fork copies a state to branch from. (Runtime helpers live in core/codegen.ts.)

// A condition over two keys, k and k1, that holds wherever a term of k alone differs from a term of k1 alone: an
// implication (a not-and, or an or with one) whose premises include x(k) = y(k1). The runtime then reads only the pairs
// whose values match ($join), the rest holding by the premise: rows plus matches, not rows squared.
export function joinOf(c: C, k: string, k1: string): {x: E, y: E} | undefined {
  const reads = (t: E | C, key: string) => JSON.stringify(t).includes(`"op":"var","name":${JSON.stringify(key)}`)
  const premises = c.op === 'not' && c.x.op === 'and' ? c.x.xs : c.op === 'or' ? c.xs.flatMap(x => (x.op === 'not' ? (x.x.op === 'and' ? x.x.xs : [x.x]) : [])) : []
  for (const p of premises) {
    if (p.op !== '=') continue
    if (reads(p.a, k) && !reads(p.a, k1) && reads(p.b, k1) && !reads(p.b, k)) return {x: p.a, y: p.b}
    if (reads(p.b, k) && !reads(p.b, k1) && reads(p.a, k1) && !reads(p.a, k)) return {x: p.b, y: p.a}
  }
  return undefined
}

export function compileJs(m: Machine): string { return compileJsMode(m, false) }

// fastStep keeps the input state persistent. Its fork can wait until every
// precondition and right-hand side has been evaluated, just before the writes.
function compileJsMode(m: Machine, persistent: boolean, cells?: CompiledCells): string {
  const {h, plain, queries, carried} = runnable(m), recompute = recomputedSums(m)
  // (a condition or a write at every key over a tuple key: the interpreter decides those, part by part)
  const atEvery = [...Object.values(plain.step.flags ?? {}).filter(c => c.op === 'all' && c.finite === undefined), ...Object.values(plain.step.maps ?? {}).filter(w => 'each' in w)]
  const arity = mapArities(plain)
  if (JSON.stringify(atEvery).includes('"op":"tup"') || Object.entries(plain.step.maps ?? {}).some(([map, w]) => 'each' in w && (arity[map] ?? 1) > 1))
    throw new Error(`${m.name}: compileJs takes no tuple key at every key (interpret runs it)`)
  const id = (name: string) => JSON.stringify(name)
  const flags = Object.keys(plain.step.flags ?? {}), carriedMaps = m.inputMaps ?? [], fns = Object.keys(m.fns ?? {})
  // A key bound by a quantified flag or a write at every key is the JS parameter k (k1, k2 for a flag's further keys).
  let bound: Record<string, string> = {}
  const {printE: ex, printC: cx} = createPrinter({
    wrapArith: s => `$x(${s})`,
    onVar: name => bound[name] ?? (name.startsWith('r.') ? `r[${id(name.slice(2))}]` : plain.params.includes(name) || plain.inputs.includes(name) ? `env[${id(name)}]` : `s[${id(name)}]`),
    onGet: (map, key, printE) => {
      const intrinsic = parseWordDivisionName(map)
      if (intrinsic) {
        const args = wordDivisionArgs(key, intrinsic.width)
        if (!args) throw new Error(`${map} needs a right-nested word division tuple key`)
        return `$wordDivisionValue(${intrinsic.width}, ${id(intrinsic.part)}, ${intrinsic.index}, [${args.map(printE).join(', ')}])`
      }
      const fn = m.fns && Object.hasOwn(m.fns, map) ? m.fns[map] : undefined, args = fn?.call ? pairedArgs(key, fn.arity!) : undefined
      if (args) return `$n(fnc${fns.indexOf(map)}(${args.map(printE).join(', ')}), ${id(`${map}()`)})`
      return fns.includes(map) ? `$n(fn${fns.indexOf(map)}(${printE(key)}), ${id(`${map}()`)})` : `(maps[${id(map)}].get(${printE(key)}) ?? ${carriedMaps.includes(map) ? '0' : `dft[${id(map)}] ?? ${plain.maps![map]}`})`
    },
    onFlag: name => `flag${flags.indexOf(name)}`,
    onAll: (c, printE, printC) => {
      const finite = finiteBound(c)
      if (finite) {
        const size = printE(finite), outer = bound
        bound = {...bound, [c.key]: 'fk'}
        const body = printC(c.c)
        bound = outer
        return `(fn => { $finite(); for (let fk = 0; fk < fn; fk++) { if ((fk & 255) === 0) $finite(); if (!${body}) return false; } return true; })($n(${size}, ${id(`size of ${c.finite}`)}))`
      }
      const names = boundOf(c), ks = names.map((_, i) => (i ? `k${i}` : 'k')), keys = names.length === 1 ? keysJs(c.c, c.key) : tupleJs(c), outer = bound
      bound = {...bound, ...Object.fromEntries(names.map((n, i) => [n, ks[i]!]))}
      const body = printC(c.c)
      bound = outer
      if (names.length === 2) {
        const j = joinOf(c.c, names[0]!, names[1]!)
        if (j) {
          bound = {...bound, [names[0]!]: 'k', [names[1]!]: 'k1'}
          const x = printE(j.x), y = printE(j.y)
          bound = outer
          return `$join(${keys}, k => ${x}, k1 => ${y}, (k, k1) => ${body})`
        }
      }
      return names.length === 1 ? `${keys}.every(k => ${body})` : `(ks => ${ks.map(k => `ks.every(${k} => `).join('')}${body}${')'.repeat(ks.length)})(${keys})`
    },
  })
  // The keys a quantifier or a write at every key is decided on (the interpreter's keysAt, or its breakKeys).
  const keysJs = (t: E | C, key: string): string => {
    if (plainKey(t, key)) return `$keys(maps, ${JSON.stringify(mapsIn(t).filter(mp => !fns.includes(mp)))})`
    return breaksJs(breaksOf(t, key))
  }
  const breaksJs = (b: Breaks): string => {
    const off = (o?: E) => (o ? ex(o) : '0')
    return `$breaks(maps, [${b.reads.map(r => `[${id(r.map)}, ${off(r.off)}, ${r.minus}]`).join(', ')}], [${b.cmps.map(c => `[${ex(c.value)}, ${off(c.off)}, ${c.minus}]`).join(', ')}])`
  }
  // The interpreter's tupleKeys.
  const tupleJs = (c: Extract<C, {op: 'all'}>): string => {
    const names = boundOf(c)
    if (names.every(n => plainKey(c.c, n))) return `$keys(maps, ${JSON.stringify(mapsIn(c.c).filter(mp => !fns.includes(mp)))})`
    const body = crossFree(c.c, names)
    if (names.every(n => plainKey(body, n))) return `$spread([0, ...$keys(maps, ${JSON.stringify(mapsIn(c.c).filter(mp => !fns.includes(mp)))})], ${names.length + 1})`
    const parts = names.map(n => breaksOf(body, n))
    return `$spread(${breaksJs({reads: parts.flatMap(b => b.reads), cmps: parts.flatMap(b => b.cmps)})}, ${names.length})`
  }
  const every = (w: {each: string, value: E}, shared?: string) => { const dense = !plainKey(w.value, w.each), keys = shared ?? keysJs(w.value, w.each), outer = bound; bound = {[w.each]: 'k'}; const body = ex(w.value); bound = outer; return `${dense ? '$dense' : '$every'}(${keys}, k => ${body})` }
  // Writes at every key with the same breakpoints (the same reads and comparisons) share one list per step, computed once
  // instead of once per write; a write with breakpoints of its own keeps its own list, since $dense evaluates a write's
  // value at every key of the list it is given, and a list holding another write's breakpoints would cost it those.
  const denseWrites = Object.entries(plain.step.maps ?? {}).filter((e): e is [string, {each: string, value: E}] => 'each' in e[1] && !plainKey(e[1].value, e[1].each))
  const breaksText = new Map(denseWrites.map(([name, w]) => [name, JSON.stringify(breaksOf(w.value, w.each))]))
  const sharedBreaks = new Map<string, string>()
  for (const [text, count] of [...breaksText.values()].reduce((acc, text) => acc.set(text, (acc.get(text) ?? 0) + 1), new Map<string, number>())) if (count > 1) sharedBreaks.set(text, `bk${sharedBreaks.size}`)
  const sharedOf = (name: string) => sharedBreaks.get(breaksText.get(name) ?? '')
  const writes = Object.entries(plain.step.maps ?? {})
  const env = (input: boolean) => `{${[...m.params.map(p => `${id(p)}: $n(params[${id(p)}], ${id(`param ${p}`)})`), ...(input ? carried.map(i => `${id(i)}: $n(input[${id(i)}], ${id(`input ${i}`)})`) : [])].join(', ')}}`
  // Reads go through `maps` (with the maps the request carries); writes go to the state's own.
  const lines = [`const env = ${env(true)}, s = state.scalars, dft = {...state.defaults}, maps = ${carriedMaps.length ? `{...state.maps, ${carriedMaps.map(mp => `${id(mp)}: $m(input[${id(mp)}], ${id(`input ${mp}`)})`).join(', ')}}` : 'state.maps'};`]
  if (h) {
    lines.push('const records = state.history;', 'let head = state.head;')
    if (h.prune) {
      const order = id(h.prune.order)
      lines.push(`const order = env[${order}];`,
        `if (state.last !== undefined && order < state.last) throw new RangeError(${id(`${m.name}: requests come in nondecreasing ${h.prune.order}`)} + \` (\${order} after \${state.last})\`);`,
        `const after = ${ex(h.prune.after)};`,
        `while (head < records.length && $x(records[head][${order}] + after) <= order) head++;`)
    }
    lines.push(`let ${queries.map((_, i) => `q${i} = 0`).join(', ')};`,
      `for (let i = head; i < records.length; i++) { const r = records[i]; ${queries.map((q, i) => `q${i} = $x(q${i} + ${ex(h.queries[q]!)});`).join(' ')} }`,
      ...queries.map((q, i) => `env[${id(q)}] = q${i};`))
  }
  // The least keys (leastsIn): a scan of the keys the maps read hold, smaller keys first.
  for (const [name, l] of Object.entries(m.leasts ?? {})) {
    const outer = bound
    bound = {...bound, [l.key]: 'lk'}
    const where = cx(l.where), by = l.by.map(b => (b.neg ? `(${ex(b.e)} - ${ex(b.neg)})` : ex(b.e)))
    bound = outer
    const ms = mapsIn(observeAst(()=>({op: 'and', xs: [l.where, ...l.by.flatMap(b => [b.e, ...(b.neg ? [b.neg] : [])].map(e => (observeAst(()=>({op: '=', a: e, b: e}))) as C))]}))).filter(mp => !fns.includes(mp))
    const better = l.by.map((b, i) => `by[${i}] !== bb[${i}] ? by[${i}] ${b.desc ? '>' : '<'} bb[${i}] : `).join('') + 'false'
    lines.push(`{ const ks = $keys(maps, ${JSON.stringify(ms)}), past = ks.pop(); let lk = past; if (${where}) throw new RangeError(${id(`${m.name}: ${name} has no least (its condition holds at every key past the cells)`)}); let bk, bb; for (lk of ks.sort((a, b) => a - b)) { if (!(${where})) continue; const by = [${by.join(', ')}]; if (bk === undefined || (${better})) { bk = lk; bb = by; } } env[${id(name)}] = bk ?? 0; env[${id(l.some)}] = bk === undefined ? 0 : 1; }`)
  }
  const sumEx = (e: E, keyVar?: string): string => createPrinter({
    wrapArith: s => `$x(${s})`,
    onVar: () => { throw new Error(`${m.name}: unexpected expression var in sum term`) },
    onPair: () => { throw new Error(`${m.name}: unexpected expression tup in sum term`) },
    onProj: () => { throw new Error(`${m.name}: unexpected expression proj in sum term`) },
    onGet: map => (keyVar ? `(state.maps[${id(map)}].get(${keyVar}) ?? dft[${id(map)}] ?? ${plain.maps![map]!})` : `(dft[${id(map)}] ?? ${plain.maps![map]!})`),
    onFlag: () => { throw new Error(`${m.name}: unexpected condition flag in sum term`) },
    onAll: () => { throw new Error(`${m.name}: unexpected condition all in sum term`) },
  }).printE(e)
  const stepScalars = Object.entries(plain.step.state ?? {}).filter(([name]) => !recompute.has(name))
  lines.push(...flags.map((name, i) => `const flag${i} = ${cx(plain.step.flags![name]!)};`),
    // The rule's own assumption, as `allowed` (core/watch.ts) reads it (a history's machine assumes more: its relations).
    ...(m.assume ? [`if (!${cx(m.assume)}) throw new RangeError(${id(refused(m))});`] : []),
    ...(plain.primitiveFailure ? [`if (${cx(plain.primitiveFailure)}) { const e = new RangeError(${id(`${m.name}: fixed-width primitive failed`)}); e.name = "PrimitiveFailure"; throw e; }`] : []),
    `const scalars = {${['...s', ...stepScalars.map(([name, e]) => `${id(name)}: ${ex(e)}`)].join(', ')}};`,
    ...[...sharedBreaks].map(([text, bk]) => `const ${bk} = ${breaksJs(JSON.parse(text) as Breaks)};`),
    ...writes.map(([name, w], i) => ('each' in w ? `const write${i} = ${every(w, sharedOf(name))};` : `const key${i} = ${ex(w.key)}, value${i} = ${ex(w.value)};`)))
  if (h) lines.push(`const keep = ${cx(h.keep)};`)
  if (persistent) lines.push('state = fork(state);')
  lines.push(...writes.map(([name, w], i) => ('each' in w ? `state.maps[${id(name)}] = write${i}.cells; dft[${id(name)}] = write${i}.d;` : `state.maps[${id(name)}].set(key${i}, value${i});`)))
  for (const name of recompute) {
    const sum = m.sums![name]!, read = mapsIn(sum.term), dfltExpr = sumEx(sum.term), atKeyExpr = sumEx(sum.term, '$k')
    const errMsg = id(`${m.name}: the sum ${name} is infinite (its term is `)
    if (!read.length) {
      lines.push(`{ const $d = ${dfltExpr}; if ($d !== 0) throw new RangeError(${errMsg} + $d + " past the stored cells)"); scalars[${id(name)}] = 0; }`)
    } else if (read.length === 1) {
      lines.push(`{ const $d = ${dfltExpr}; if ($d !== 0) throw new RangeError(${errMsg} + $d + " past the stored cells)"); let $sum = 0; for (const $k of state.maps[${id(read[0]!)}].keys()) $sum = $x($sum + ${atKeyExpr}); scalars[${id(name)}] = $sum; }`)
    } else {
      lines.push(`{ const $d = ${dfltExpr}; if ($d !== 0) throw new RangeError(${errMsg} + $d + " past the stored cells)"); const $ks = new Set(); ${read.map(mp => `for (const $k of state.maps[${id(mp)}].keys()) $ks.add($k);`).join(' ')} let $sum = 0; for (const $k of $ks) $sum = $x($sum + ${atKeyExpr}); scalars[${id(name)}] = $sum; }`)
    }
  }
  if (h) lines.push(`if (keep) records.push({${h.record.map(f => `${id(f)}: env[${id(f)}]`).join(', ')}});`,
    // Drop the spent prefix now and then, not every step: amortized, each record is moved a bounded number of times.
    'if (head > 1024 && 2 * head > records.length) { records.splice(0, head); head = 0; }',
    `return {scalars, maps: state.maps, history: records, head${h.prune ? ', last: order' : ''}};`)
  else lines.push('return Object.keys(dft).length ? {scalars, maps: state.maps, defaults: dft} : {scalars, maps: state.maps};')
  const fnDefs = fns.map((name, i) => `const fn${i} = (${m.fns![name]!.js});\n${m.fns![name]!.call ? `const fnc${i} = (${m.fns![name]!.call});\n` : ''}`).join('')
  // The request's counts (carriedView's CountCells, compiled): the view's maps (the state's, the maps the request carries as
  // given — the step validates them before any write, so a bad one still ends in its RangeError —,
  // then each count as a $cells whose cell at x is the sum of its body over the keys below its bound, read through the same
  // view, so a count's body may read another count), as the step reads them through `input`.
  const cellsCode = cells ? `export function cells(params, state, input, tick) {
  const env = ${env(true)}, s = state.scalars, dft = {...state.defaults}, maps = {...state.maps${cells.inputMaps.map(mp => `, ${id(mp)}: input[${id(mp)}]`).join('')}};
  ${Object.entries(cells.decls).map(([c, d]) => {
    const outer = bound
    bound = {...bound, [d.j]: 'cj', ...(d.base ? {[d.lo!]: 'clo'} : {})}
    const below = ex(d.below)
    bound = {...bound, [d.key]: 'ck'}
    const body = ex(d.body)
    bound = outer
    return `maps[${id(c)}] = new $cells(x => { const cj = ${d.base ? `Math.floor(x / ${d.base}), clo = x % ${d.base}` : 'x'}; const n = ${below}; let sum = 0; for (let ck = 0; ck < n; ck++) { if ((ck & 255) === 0) tick(); sum = $x(sum + ${body}); } return sum; });`
  }).join('\n  ')}
  return maps;
}
` : ''
  const code = `${cellsCode}export function init(params) {
  const env = ${env(false)}, s = {};
  return {scalars: {${Object.entries(plain.state).map(([name, e]) => `${id(name)}: ${ex(e)}`).join(', ')}}, maps: {${Object.keys(plain.maps ?? {}).map(name => `${id(name)}: new Map()`).join(', ')}}${h ? ', history: [], head: 0' : ''}};
}
export function fork(state) {
  return {scalars: {...state.scalars}, maps: Object.fromEntries(Object.entries(state.maps).map(([name, cells]) => [name, new Map(cells)])), ...(state.defaults ? {defaults: {...state.defaults}} : {})${h ? ', history: state.history.slice(state.head), head: 0, last: state.last' : ''}};
}
export function step(params, state, input${hasFinite(plain) ? ', $finite = () => { throw new Error("finite sort step requires a cancellation callback"); }' : ''}) {
  ${lines.join('\n  ')}
}
`
  return `// Generated from the machine ${m.name}. step consumes its state: keep the one it returns (fork to branch).
${runtimeFor(fnDefs + code)}const $wordDivisionValue = ${wordDivisionValue.toString()};
${fnDefs}${code}`
}

// Generated code as a function. Every caller passes source this library generated from its own terms, or a function's
// `js` the rule's author wrote (code, as the rule itself is), never data; the lint's implied-eval rule is waived here
// and nowhere else.
export function compileFunction<F>(params: string[], body: string): F {
  // oxlint-disable-next-line typescript/no-implied-eval
  return new Function(...params, body) as F
}
// compileJs's module, loaded: init, fork and step.
export type Compiled = {init: (params: object) => State & {head?: number}, fork: (st: State) => State, step: (params: object, st: State, input: object, finiteCheck?: () => void) => State & {head?: number}, cells?: (params: object, st: State, input: object, tick: () => void) => Record<string, Map<number, number>>}
// The counts the generated `cells` computes (their declarations) and the maps the request carries besides them.
type CompiledCells = {decls: NonNullable<Machine['counts']>, inputMaps: string[]}
export const loadJs = (m: Machine): Compiled => loadJsMode(m, false)
const loadJsMode = (m: Machine, persistent: boolean, cells?: CompiledCells): Compiled => {
  const js = compileFunction<() => Compiled>([], `${compileJsMode(m, persistent, cells).replace(/^export function/gm, 'function')}\nreturn {init, fork, step${cells ? ', cells' : ''}}`)()
  if (hasFinite(m)) {
    // Standalone generated modules require an explicit cooperative callback.
    // The loaded runtime uses the same cancellation bridge as the interpreter.
    const step = js.step
    js.step = (params, st, input, check = () => runtimeWall.check?.('finite quantifier')) => step(params, st, input, check)
  }
  return js
}
// The interpreter's step (persistent: a copy of the state each) through loadJs's, several times faster, a request's counts
// given to it as maps the request carries (carriedView's, each cell its sum when read); none with a history, or where the
// generator refuses the machine.
export function fastStep(m: Machine): ((params: Env, st: State, input: Request) => State) | undefined {
  // Its static per-step charge cannot account for a parameter-sized loop.
  // Proof-time callers must use the interruptible, per-node interpreter instead.
  if (hasFinite(m)) return undefined
  // (the counts the step itself reads, in its guards, flags, writes or assumption: a count only a law reads is never
  // computed for a step; a count's body may read another count, so the closure is taken)
  const all = m.counts ?? {}, read = new Set<string>()
  walk([m.step, m.assume ?? null, m.pre ?? null], o => { if (o.op === 'get' && (o.map as string) in all) read.add(o.map as string) })
  for (let grew = true; grew;) { grew = false; for (const c of [...read]) walk([all[c]!.below, all[c]!.body], o => { if (o.op === 'get' && (o.map as string) in all && !read.has(o.map as string)) { read.add(o.map as string); grew = true } }) }
  const cs = Object.keys(all).filter(c => read.has(c))
  let js: Compiled
  const decls = Object.fromEntries(cs.map(c => [c, all[c]!]))
  // (the counts compiled with the step, unless the machine has least keys, whose names the step alone computes)
  const compiledCells = cs.length && !Object.keys(m.leasts ?? {}).length
  try { if (m.history) return undefined; js = loadJsMode({...m, counts: undefined, inputMaps: [...m.inputMaps ?? [], ...cs]}, true, compiledCells ? {decls, inputMaps: m.inputMaps ?? []} : undefined) } catch { return undefined }
  let stepEvals = 0
  walk([m.step, m.assume ?? null, m.leasts ?? null], o => { if (typeof o.op === 'string') stepEvals++ })
  const only = cs.length ? {...m, counts: decls} : m, tick = () => { if (completeWorkProfile.enabled) startWork('ticks', 1, 'derived count'); else coreMeter.ticks += 1; runtimeWall.check?.('derived count') }
  return (params, st, input) => {
    // Section 18's static expression-node charge per compiled step invocation.
    observeEval(stepEvals, true)
    if (!cs.length) return js.step(params, st, input)
    const view = compiledCells ? js.cells!(params, st, input, tick) : carriedView(only, st, input, undefined, params).maps, carried: Request = {...input}
    for (const c of cs) carried[c] = view[c]!
    return js.step(params, st, carried)
  }
}

// --- symbolic: from expressions to cases of linear constraints -------------------------------------------------------

type Cases<T> = {path: Constraint[], value: T}[]
// How map reads resolve. A focus cell is a map cell the law under proof talks about, at a key expression; a read at a
// key equal to a focus key is that cell. Any other read is a cell named by its map and key (the same cell for the same
// key within one case), about which the laws that hold at every key are assumed.
type Focus = {map: string, key: Lin, cell: string}
type Reads = {focus: Focus[], other: (map: string, key: Lin) => {cell: string, assume: Constraint[][]}}
// decided: how a step's key compares with each focus key, chosen once per case ('eq' or 'apart'), so reads don't re-split.
type Sym = {names: Record<string, Lin>, reads: Reads, flags?: Record<string, boolean>, decided?: Record<string, 'eq' | 'apart'>}

const cross = <A, B>(as: Cases<A>, f: (a: A) => Cases<B>): Cases<B> => as.flatMap(a => f(a.value).map(b => ({path: [...a.path, ...b.path], value: b.value})))
// Every way a key can differ from each of some focus keys.
const apartFrom = (key: Lin, keys: Lin[]): Constraint[][] => keys.reduce<Constraint[][]>((acc, f) => acc.flatMap(p => [[...p, ...lt(key, f)], [...p, ...lt(f, key)]]), [[]])

function symE(e: E, s: Sym): Cases<Lin> {
  switch (e.op) {
    case 'var': return [{path: [], value: s.names[e.name] ?? v(e.name)}]
    case 'const': return [{path: [], value: k(e.value)}]
    case 'add': return cross(symE(e.a, s), a => symE(e.b, s).map(b => ({path: b.path, value: add(a, b.value)})))
    case 'mul': return symE(e.a, s).map(a => ({path: a.path, value: scale(a.value, e.k)}))
    case 'prod': throw new Error('a product of two terms: kernel/prove.ts proves with products, this prover does not')
    case 'tup': case 'proj': throw new Error('a tuple key: kernel/prove.ts proves with tuples, this prover does not')
    case 'sub': // truncated at 0, as on naturals
      return cross(symE(e.a, s), a => symE(e.b, s).flatMap(b => [
        {path: [...b.path, ...le(b.value, a)], value: sub(a, b.value)},
        {path: [...b.path, ...lt(a, b.value)], value: k(0)},
      ]))
    case 'min': case 'max':
      return cross(symE(e.a, s), a => symE(e.b, s).flatMap(b => {
        const aFirst = e.op === 'min' ? le(a, b.value) : le(b.value, a)
        const bFirst = e.op === 'min' ? lt(b.value, a) : lt(a, b.value)
        return [{path: [...b.path, ...aFirst], value: a}, {path: [...b.path, ...bFirst], value: b.value}]
      }))
    case 'if':
      return [...cross(symC(e.c, s, true), () => symE(e.then, s)), ...cross(symC(e.c, s, false), () => symE(e.else, s))]
    case 'get':
      return symE(e.key, s).flatMap(key => {
        const focus = s.reads.focus.filter(f => f.map === e.map)
        const ids = focus.map(f => `${show(key.value)}|${show(f.key)}`)
        if (s.decided && ids.every(id => id in s.decided!)) {
          const hit = focus.find((_, i) => s.decided![ids[i]!] === 'eq')
          if (hit) return [{path: key.path, value: v(hit.cell)}]
          const other = s.reads.other(e.map, key.value)
          return (other.assume.length ? other.assume : [[]]).map(a => ({path: [...key.path, ...a], value: v(other.cell)}))
        }
        const at = focus.map(f => ({path: [...key.path, ...eq(key.value, f.key)], value: v(f.cell)}))
        const other = s.reads.other(e.map, key.value)
        const assumes = other.assume.length ? other.assume : [[]]
        const elsewhere = apartFrom(key.value, focus.map(f => f.key)).flatMap(apart => assumes.map(a => ({path: [...key.path, ...apart, ...a], value: v(other.cell)})))
        return [...at, ...elsewhere]
      })
  }
}
// The cases in which c has the given truth value.
function symC(c: C, s: Sym, truth: boolean): Cases<null> {
  switch (c.op) {
    case 'all': throw new Error('the symbolic prover takes no quantified flag (the kernel does)')
    case '<': case '<=': case '=':
      return cross(symE(c.a, s), a => symE(c.b, s).flatMap(b => {
        const [p, q] = [a, b.value]
        const holds = c.op === '<' ? (truth ? [lt(p, q)] : [le(q, p)])
          : c.op === '<=' ? (truth ? [le(p, q)] : [lt(q, p)])
          : truth ? [eq(p, q)] : [lt(p, q), lt(q, p)]
        return holds.map(constraints => ({path: [...b.path, ...constraints], value: null}))
      }))
    case 'not': return symC(c.x, s, !truth)
    case 'flag': {
      if (s.flags === undefined || !(c.name in s.flags)) throw new Error(`the flag ${c.name} is read outside its step`)
      return s.flags[c.name] === truth ? [{path: [], value: null}] : []
    }
    case 'and': case 'or': {
      if ((c.op === 'and') === truth) return c.xs.reduce<Cases<null>>((acc, y) => cross(acc, () => symC(y, s, truth)), [{path: [], value: null}])
      return c.xs.flatMap(y => symC(y, s, truth))
    }
  }
}


// PROVE_DEBUG=1 logs the case counts to stderr; read through globalThis so the module also loads where there is no process.
const proveDebug = !!env.PROVE_DEBUG
const debug = (label: string, n: number) => { if (proveDebug) console.error(`[prove] ${label}: ${n} (${Math.round(traceNow())} ms)`) }
// Drops the cases whose path is already impossible, so impossible branches don't multiply.
function feasible<T>(cases: Cases<T>): Cases<T> {
  return cases.filter(c => {
    const names = [...new Set(c.path.flatMap(x => Object.keys(x.lin).filter(key => key !== '1')))]
    return solve([...nat(...names), ...c.path]).kind !== 'refuted'
  })
}

// --- proofs ----------------------------------------------------------------------------------------------------------

export type Obligation = {phase: 'start' | 'step', law: string, constraints: Constraint[], verdict: Verdict}
export type Proof = {law: Law, proven: boolean, obligations: Obligation[]}

// The map reads a condition makes, as (map, key expression).
function readsOf(c: C): {map: string, key: E}[] {
  const inE = (e: E): {map: string, key: E}[] => e.op === 'get' ? [{map: e.map, key: e.key}, ...inE(e.key)]
    : e.op === 'if' ? [...readsOfC(e.c), ...inE(e.then), ...inE(e.else)] : 'a' in e ? [...inE(e.a), ...('b' in e ? inE(e.b) : [])] : []
  const readsOfC = (y: C): {map: string, key: E}[] => y.op === 'flag' || y.op === 'all' ? [] : y.op === 'not' ? readsOfC(y.x) : y.op === 'and' || y.op === 'or' ? y.xs.flatMap(readsOfC) : [...inE(y.a), ...inE(y.b)]
  return readsOfC(c)
}
const keyLin = (e: E, names: Record<string, Lin>): Lin => symE(e, {names, reads: noReads})[0]!.value
const cellName = (map: string, key: Lin, when: string) => `${map}[${show(key)}]${when}`

// Proves `goal` by induction, assuming `invariants` (which include goal) hold before the step. A law with `forall`
// holds at every key; it is proven at a fresh key, and assumed at every key the step reads.
export function prove(m: Machine, goal: Law, invariants: Law[] = [goal]): Proof {
  const obligations: Obligation[] = []
  const naturals = [...m.params, ...m.inputs, ...Object.keys(m.state)]
  const preCases = m.pre ? symC(m.pre, {names: {}, reads: noReads}, true) : [{path: [], value: null}]
  const stepAssume = m.pre && m.assume ? all(m.pre, m.assume) : m.pre ?? m.assume
  const assumeCases = stepAssume ? symC(stepAssume, {names: {}, reads: noReads}, true) : [{path: [], value: null}]
  const goalNames: Record<string, Lin> = goal.forall ? {[goal.forall]: v(`${goal.forall}*`)} : {}
  const forallLaws = invariants.filter(law => law.forall !== undefined)
  const scalarLaws = invariants.filter(law => law.forall === undefined)

  // At the start: every scalar and every map cell is its initial value.
  const startNames: Record<string, Lin> = {...goalNames}
  const startPath: Constraint[] = []
  for (const [name, e] of Object.entries(m.state)) {
    const [only] = symE(e, {names: {}, reads: noReads})
    startPath.push(...only!.path, ...eq(v(`${name}@0`), only!.value))
    startNames[name] = v(`${name}@0`)
  }
  const startReads: Reads = {focus: [], other: map => ({cell: `${map}@0`, assume: []})}
  for (const map of Object.keys(m.maps ?? {})) startPath.push(...eq(v(`${map}@0`), k(m.maps![map]!)))
  for (const a of preCases) for (const g of symC(goal.holds, {names: startNames, reads: startReads}, false)) {
    const constraints = [...nat(...m.params, ...Object.values(goalNames).flatMap(l => Object.keys(l))), ...a.path, ...startPath, ...g.path]
    obligations.push({phase: 'start', law: goal.name, constraints, verdict: solve(constraints)})
  }

  // The focus cells: every map read of the goal and of the scalar invariants, before and after the step.
  const focusReads = [...readsOf(goal.holds).map(r => ({...r, names: goalNames})), ...scalarLaws.flatMap(l => readsOf(l.holds).map(r => ({...r, names: {}})))]
  const focus: Focus[] = []
  for (const r of focusReads) {
    const key = keyLin(r.key, r.names)
    if (!focus.some(f => f.map === r.map && show(f.key) === show(key))) focus.push({map: r.map, key, cell: cellName(r.map, key, '')})
  }
  // The laws that hold at every key, at one key: the cells there are resolved by `cellAt`.
  const lawsAt = (key: Lin, cellAt: (map: string) => string): Constraint[][] => forallLaws.reduce<Constraint[][]>((acc, law) => {
    const cases = symC(law.holds, {names: {[law.forall!]: key}, reads: {focus: [], other: map => ({cell: cellAt(map), assume: []})}}, true)
    return acc.flatMap(p => cases.map(c => [...p, ...c.path]))
  }, [[]])
  const otherCell = (map: string, key: Lin) => cellName(map, key, '')
  const preReads: Reads = {focus, other: (map, key) => ({cell: otherCell(map, key), assume: lawsAt(key, mp => otherCell(mp, key))})}
  const preSym: Sym = {names: {...goalNames}, reads: preReads}

  // Assumptions before the step: the scalar invariants, the every-key laws at each focus key, and focus cells of one
  // map at equal keys being equal.
  let assumptions: Cases<null> = [{path: [], value: null}]
  for (const law of scalarLaws) assumptions = feasible(cross(assumptions, () => symC(law.holds, preSym, true)))
  for (const f of focus) {
    const cases = lawsAt(f.key, mp => focus.find(g => g.map === mp && show(g.key) === show(f.key))?.cell ?? otherCell(mp, f.key))
    assumptions = feasible(cross(assumptions, () => cases.map(path => ({path, value: null}))))
  }
  for (const [i, f] of focus.entries()) for (const g of focus.slice(i + 1).filter(g => g.map === f.map)) {
    assumptions = feasible(cross(assumptions, () => [
      {path: [...eq(f.key, g.key), ...eq(v(f.cell), v(g.cell))], value: null},
      ...apartFrom(f.key, [g.key]).map(path => ({path, value: null})),
    ]))
  }

  // The step: each new scalar, and each focus cell after the step's write to its map.
  debug('assume cases', assumeCases.length)
  debug('assumptions', assumptions.length)
  // Keys first: how each key the step reads or writes compares with each focus key of the same map, decided once.
  const stepReads = [
    ...Object.values(m.step.flags ?? {}).flatMap(readsOf),
    ...Object.values(m.step.state ?? {}).flatMap(e => readsOf(observeAst(()=>({op: '=', a: e, b: e})))),
    ...Object.entries(m.step.maps ?? {}).flatMap(([map, w]) => [...('each' in w ? [] : [{map, key: w.key}]), ...readsOf(observeAst(()=>({op: '=', a: w.value, b: w.value})))]),
  ]
  const pairs = new Map<string, {key: Lin, fkey: Lin}>()
  for (const r of stepReads) {
    const key = keyLin(r.key, {})
    for (const f of focus.filter(f => f.map === r.map)) pairs.set(`${show(key)}|${show(f.key)}`, {key, fkey: f.key})
  }
  // The request's assumptions and the invariants start every case, so contradictory choices are pruned early.
  let decisions: Cases<Record<string, 'eq' | 'apart'>> = feasible(cross(assumeCases, () => assumptions)).map(c => ({path: c.path, value: {}}))
  for (const [id, {key, fkey}] of pairs) {
    decisions = feasible(cross(decisions, acc => show(key) === show(fkey) ? [{path: [], value: {...acc, [id]: 'eq' as const}}] : [
      {path: eq(key, fkey), value: {...acc, [id]: 'eq' as const}},
      {path: lt(key, fkey), value: {...acc, [id]: 'apart' as const}},
      {path: lt(fkey, key), value: {...acc, [id]: 'apart' as const}},
    ]))
  }
  debug('key decisions', decisions.length)
  // Flags next: each named condition true or false, once, then the rest of the step under that choice.
  let flagCases: Cases<{decided: Record<string, 'eq' | 'apart'>, flags: Record<string, boolean>}> = decisions.map(d => ({path: d.path, value: {decided: d.value, flags: {}}}))
  for (const [name, c] of Object.entries(m.step.flags ?? {})) {
    flagCases = feasible(cross(flagCases, acc => [true, false].flatMap(truth => symC(c, {...preSym, decided: acc.decided, flags: acc.flags}, truth).map(r => ({path: r.path, value: {decided: acc.decided, flags: {...acc.flags, [name]: truth}}})))))
  }
  debug('flag cases', flagCases.length)
  const stepCases: Cases<Record<string, Lin>> = []
  for (const fc of flagCases) {
    const preSymF: Sym = {...preSym, flags: fc.value.flags, decided: fc.value.decided}
    let cases: Cases<Record<string, Lin>> = [{path: fc.path, value: {}}]
    for (const [name, e] of Object.entries(m.step.state ?? {})) cases = feasible(cross(cases, acc => symE(e, preSymF).map(r => ({path: r.path, value: {...acc, [name]: r.value}}))))
    for (const f of focus) {
      const write = m.step.maps?.[f.map]
      cases = feasible(cross(cases, acc => {
        if (write === undefined) return [{path: [], value: {...acc, [`${f.cell}'`]: v(f.cell)}}]
        if ('each' in write) throw new Error('the symbolic prover takes no write at every key (the kernel does)')
        return cross(symE(write.key, preSymF), key => {
          const decided = preSymF.decided?.[`${show(key)}|${show(f.key)}`]
          const written = () => symE(write.value, preSymF).map(val => ({path: [...val.path, ...(decided ? [] : eq(key, f.key))], value: {...acc, [`${f.cell}'`]: val.value}}))
          const kept = (paths: Constraint[][]) => paths.map(apart => ({path: apart, value: {...acc, [`${f.cell}'`]: v(f.cell)}}))
          return decided === 'eq' ? written() : decided === 'apart' ? kept([[]]) : [...written(), ...kept(apartFrom(key, [f.key]))]
        })
      }))
    }
    stepCases.push(...cases)
  }

  debug('step cases', stepCases.length)
  for (const st of stepCases) {
    const postNames: Record<string, Lin> = {...goalNames, ...Object.fromEntries(Object.keys(m.state).map(name => [name, st.value[name] ?? v(name)]))}
    const postFocus = focus.map(f => ({...f, cell: `${f.cell}'`}))
    const negated = symC(goal.holds, {names: postNames, reads: {focus: postFocus, other: noReads.other}}, false)
    for (const g of negated) {
      // The goal reads the focus cells after the step; replace each by its value.
      const path = g.path.map(c => ({...c, lin: postFocus.reduce((lin, f) => renameKey(lin, f.cell, st.value[f.cell]), c.lin)}))
      const all = [...st.path, ...path]
      const vars = [...new Set(all.flatMap(c => Object.keys(c.lin).filter(key => key !== '1')))]
      const constraints = [...nat(...new Set([...naturals, ...vars])), ...all]
      obligations.push({phase: 'step', law: goal.name, constraints, verdict: solve(constraints)})
    }
  }
  return {law: goal, proven: obligations.every(o => o.verdict.kind === 'refuted'), obligations}
}

const noReads: Reads = {focus: [], other: map => ({cell: `${map}[?]`, assume: []})}
function renameKey(lin: Lin, from: string, to: Lin | undefined): Lin {
  if (!(from in lin) || to === undefined) return lin
  const {[from]: c, ...rest} = lin
  return add(rest, scale(to, c!))
}

// --- real counterexamples ----------------------------------------------------------------------------------------------

function searchBounds(m: Machine) {
  const tops = new Map<string, number>()
  const conj = (c: C | undefined): C[] => (c === undefined ? [] : c.op === 'and' ? c.xs.flatMap(conj) : [c])
  for (const c of [...conj(m.pre), ...conj(m.assume)]) if ((c.op === '<' || c.op === '<=') && c.a.op === 'var' && c.b.op === 'const') {
    const top = c.op === '<' ? c.b.value - 1 : c.b.value
    if (top >= 0 && top <= 15) tops.set(c.a.name, Math.min(top, tops.get(c.a.name) ?? top))
  }
  return tops
}

export type SearchOptions = {depth?: number, bound?: number, backend?: 'auto' | 'cpu'}
export type SearchResult = {backend: 'gpu' | 'cpu', run: ReturnType<typeof search>, fallbackReason?: string}

/** Bounded counterexample search. GPU hits are replayed and a miss is never a proof. */
export async function searchAsync(m: Machine, law: Law, options: SearchOptions = {}): Promise<SearchResult> {
  const {depth = 3, bound = 2, backend = 'auto'} = options
  if (!Number.isSafeInteger(depth) || depth < 0 || !Number.isSafeInteger(bound) || bound < 0) {
    throw new RangeError('depth and bound must be nonnegative safe integers')
  }
  let fallbackReason: string | undefined
  if (backend !== 'cpu') {
    try {
      const tops = searchBounds(m)
      const bounds = new Set([...m.params, ...m.inputs].map(name => tops.get(name) ?? bound))
      if (bounds.size > 1) throw new Error('mixed variable bounds')
      const {gpuSearch} = await import('./gpu-search.ts')
      return {backend: 'gpu', run: await gpuSearch(m, law, {depth, bound: [...bounds][0] ?? bound})}
    } catch (error) {
      fallbackReason = error instanceof Error ? error.message : String(error)
    }
  }
  return {backend: 'cpu', run: search(m, law, depth, bound), ...(fallbackReason ? {fallbackReason} : {})}
}

// Every sequence of up to `depth` requests, with params and inputs within 0..bound, from the start: the first that breaks
// the law, checked with the interpreter. A variable `pre` or `assume` bounds by a constant of at most 15 (a choice, a
// yes/no, a small upTo) takes every value it may instead. A law that fails here is false; one that only fails `prove` may
// just need a stronger invariant.
export function search(m: Machine, law: Law, depth = 3, bound = 2): {params: Env, trace: Env[]} | undefined {
  const run = interpret(m)
  finiteLawBound(law) // Preserve validation of explicit finite-domain metadata.
  const condition: C = law.forall ? {op: 'all', key: law.forall, keys: law.keys, c: law.holds, finite: law.finite} : law.holds
  const holds = (params: Env, st: State) => evalC(condition, params, st, m)
  const tops = searchBounds(m)
  const tuples = (names: string[]): Env[] => names.reduce<Env[]>((acc, name) => acc.flatMap(t => Array.from({length: (tops.get(name) ?? bound) + 1}, (_, i) => ({...t, [name]: i}))), [{}])
  const assumed = (env: Env, st: State) => m.assume === undefined || evalC(m.assume, env, st, m)
  const meetsPre = (params: Env) => m.pre === undefined || evalC(m.pre, params, {scalars: {}, maps: {}}, m)
  for (const params of tuples(m.params)) {
    const go = (st: State, trace: Env[]): Env[] | undefined => {
      if (!holds(params, st)) return trace
      if (trace.length === depth) return undefined
      for (const input of tuples(m.inputs)) {
        if (!assumed({...params, ...input}, st)) continue
        const found = go(run.step(params, st, input), [...trace, input])
        if (found) return found
      }
      return undefined
    }
    void go
  }
  // Shortest first: every depth for every params before the next depth.
  for (let limit = 0; limit <= depth; limit++) for (const params of tuples(m.params).filter(meetsPre)) {
    const go = (st: State, trace: Env[]): Env[] | undefined => {
      if (!holds(params, st)) return trace
      if (trace.length === limit) return undefined
      for (const input of tuples(m.inputs)) {
        if (!assumed({...params, ...input}, st)) continue
        const found = go(run.step(params, st, input), [...trace, input])
        if (found) return found
      }
      return undefined
    }
    const trace = go(run.init(params), [])
    if (trace) return {params, trace}
  }
  return undefined
}

// The cases of linear constraints in which a condition over plain variables has the given truth value.
export function conditionCases(c: C, truth: boolean): Constraint[][] {
  return symC(c, {names: {}, reads: noReads}, truth).map(cs => cs.path)
}

// --- Arbitrary-precision bigint runtime twin (interpretBig / compileBigJs / loadBigJs) -------------------------------

export type BigEnv = Record<string, bigint>
export type BigState = {scalars: Record<string, bigint>, maps: Record<string, Map<number, bigint>>, defaults?: Record<string, bigint>, history?: BigEnv[], last?: bigint}
export type BigRequest = Record<string, bigint | ReadonlyMap<number, bigint>>
export type CompiledBig = {
  init: (params: object) => BigState & {head?: number}
  fork: (st: BigState) => BigState
  step: (params: object, st: BigState, input: object, finiteCheck?: () => void) => BigState & {head?: number}
}

export const naturalInBig = (v: unknown, what: string): bigint => {
  if (typeof v === 'bigint') {
    if (v < 0n) throw new RangeError(`${what} must be a natural, not ${String(v)}`)
    return v
  }
  if (typeof v === 'number' && Number.isSafeInteger(v) && v >= 0) return BigInt(v)
  throw new RangeError(`${what} must be a natural, not ${String(v)}`)
}
const keyInBig = (v: bigint, what: string): number => {
  if (v < 0n || v > 9007199254740991n) throw new RangeError(`${what} passed 2^53 - 1, not ${String(v)}`)
  return Number(v)
}
const bigVal = (x: unknown): bigint | undefined => (typeof x === 'bigint' ? x : typeof x === 'number' && Number.isSafeInteger(x) ? BigInt(x) : undefined)
const emptyBig: BigState = {scalars: {}, maps: {}}

function keysAtBig(st: BigState, maps: string[]): number[] {
  const keys = new Set<number>()
  let past = 0
  for (const cells of Object.values(st.maps)) for (const key of cells.keys()) past = Math.max(past, key + 1)
  for (const map of maps) for (const key of st.maps[map]?.keys() ?? []) keys.add(key)
  return [...keys, past]
}
function breakKeysBig(b: Breaks, env: BigEnv, st: BigState, m: Machine): number[] {
  const points = new Set<number>([0])
  for (const r of b.reads) {
    const d = r.off ? keyInBig(evalEBig(r.off, env, st, m), 'a breakpoint offset') : 0
    for (const s0 of st.maps[r.map]?.keys() ?? []) { const s = r.part ? partsOf(s0, r.part[1])[r.part[0]]! : s0; if (r.minus) points.add(s + d); else if (s >= d) points.add(s - d) }
    if (r.minus) points.add(d)
  }
  for (const c of b.cmps) {
    const v = keyInBig(evalEBig(c.value, env, st, m), 'a breakpoint value'), d = c.off ? keyInBig(evalEBig(c.off, env, st, m), 'a breakpoint offset') : 0
    if (c.minus) { points.add(v + d); points.add(d) } else if (v >= d) points.add(v - d)
  }
  const keys = new Set<number>()
  for (const p of points) for (let i = -1; i <= 2; i++) if (p + i >= 0) keys.add(p + i)
  const sorted = [...keys].sort((a, b) => a - b)
  return [...sorted, sorted.at(-1)! + 1]
}
function tupleKeysBig(c: Extract<C, {op: 'all'}>, env: BigEnv, st: BigState, m: Machine): number[] {
  const names = boundOf(c)
  if (names.every(n => plainKey(c.c, n))) return keysAtBig(st, mapsIn(c.c))
  if (names.length === 1) return breakKeysBig(breaksOf(c.c, c.key), env, st, m)
  const body = crossFree(c.c, names)
  if (names.every(n => plainKey(body, n))) return spread([0, ...keysAtBig(st, mapsIn(c.c))], names.length + 1)
  const parts = names.map(n => breaksOf(body, n))
  return spread(breakKeysBig({reads: parts.flatMap(b => b.reads), cmps: parts.flatMap(b => b.cmps)}, env, st, m), names.length)
}

const compiledBigFns = new WeakMap<Fn, (key: bigint) => unknown>()
function callBigFn(map: string, fn: Fn, rawKey: bigint): bigint {
  const d = directOf(fn)
  if (d?.kind === 'div') return rawKey / BigInt(d.divisor)
  if (d?.kind === 'mod') return rawKey % BigInt(d.divisor)
  if (d?.kind === 'const') return BigInt(d.value)
  const m = arithRe.exec(map)
  if (m) {
    const k = BigInt(m[2]!)
    return m[1] === 'div' ? rawKey / k : rawKey % k
  }
  let f = compiledBigFns.get(fn)
  if (!f) {
    f = compileFunction<(key: bigint) => unknown>(['k'], `return (${fn.js})(k)`)
    compiledBigFns.set(fn, f)
  }
  return naturalInBig(f(rawKey), `${map}(${rawKey})`)
}

export function evalEBig(e: E, env: BigEnv, st: BigState, m: Machine): bigint {
  observeEval()
  switch (e.op) {
    case 'var': { const v = bigVal(env[e.name]) ?? bigVal(st.scalars[e.name]); if (v === undefined) throw new Error(`no value for ${e.name}`); return v }
    case 'const': return BigInt(e.value)
    case 'add': return evalEBig(e.a, env, st, m) + evalEBig(e.b, env, st, m)
    case 'sub': { const a = evalEBig(e.a, env, st, m), b = evalEBig(e.b, env, st, m); return a > b ? a - b : 0n }
    case 'mul': return BigInt(e.k) * evalEBig(e.a, env, st, m)
    case 'prod': return evalEBig(e.a, env, st, m) * evalEBig(e.b, env, st, m)
    case 'min': { const a = evalEBig(e.a, env, st, m), b = evalEBig(e.b, env, st, m); return a < b ? a : b }
    case 'max': { const a = evalEBig(e.a, env, st, m), b = evalEBig(e.b, env, st, m); return a > b ? a : b }
    case 'if': return evalCBig(e.c, env, st, m) ? evalEBig(e.then, env, st, m) : evalEBig(e.else, env, st, m)
    case 'tup': return BigInt(cpair(keyInBig(evalEBig(e.a, env, st, m), 'a tuple key'), keyInBig(evalEBig(e.b, env, st, m), 'a tuple key')))
    case 'proj': return BigInt(cunpair(keyInBig(evalEBig(e.a, env, st, m), 'a tuple key'))[e.k])
    case 'get': {
      const intrinsic = parseWordDivisionName(e.map)
      if (intrinsic) {
        const args = wordDivisionArgs(e.key, intrinsic.width)
        if (!args) throw new Error(`${e.map} needs a right-nested word division tuple key`)
        return BigInt(wordDivisionValue(intrinsic.width, intrinsic.part, intrinsic.index, args.map(a => keyInBig(evalEBig(a, env, st, m), e.map))))
      }
      const fn = m.fns && Object.hasOwn(m.fns, e.map) ? m.fns[e.map] : undefined
      const args = fn?.call ? pairedArgs(e.key, fn.arity!) : undefined
      if (args) { const xs = args.map(a => keyInBig(evalEBig(a, env, st, m), e.map)); return naturalInBig(callOf(fn!)(...xs), `${e.map}(${xs.join(', ')})`) }
      const rawKey = evalEBig(e.key, env, st, m)
      if (fn) return callBigFn(e.map, fn, rawKey)
      const key = keyInBig(rawKey, `a key of ${e.map}`)
      return st.maps[e.map]!.get(key) ?? (st.defaults && Object.hasOwn(st.defaults, e.map) ? st.defaults[e.map]! : BigInt(m.maps![e.map]!))
    }
  }
}

export function evalCBig(c: C, env: BigEnv, st: BigState, m: Machine): boolean {
  observeEval()
  switch (c.op) {
    case '<': return evalEBig(c.a, env, st, m) < evalEBig(c.b, env, st, m)
    case '<=': return evalEBig(c.a, env, st, m) <= evalEBig(c.b, env, st, m)
    case '=': return evalEBig(c.a, env, st, m) === evalEBig(c.b, env, st, m)
    case 'and': return c.xs.every(y => evalCBig(y, env, st, m))
    case 'or': return c.xs.some(y => evalCBig(y, env, st, m))
    case 'not': return !evalCBig(c.x, env, st, m)
    case 'flag': return env[`?${c.name}`] === 1n
    case 'all': {
      const finite = finiteBound(c)
      if (finite) {
        runtimeWall.check?.('finite quantifier')
        const size = keyInBig(evalEBig(finite, env, st, m), `size of ${c.finite}`)
        for (let key = 0; key < size; key++) {
          if ((key & 255) === 0) runtimeWall.check?.('finite quantifier')
          if (!evalCBig(c.c, {...env, [c.key]: BigInt(key)}, st, m)) return false
        }
        return true
      }
      const names = boundOf(c), keys = tupleKeysBig(c, env, st, m)
      const go = (i: number, at: BigEnv): boolean => (i === names.length ? evalCBig(c.c, at, st, m) : keys.every(key => go(i + 1, {...at, [names[i]!]: BigInt(key)})))
      return go(0, env)
    }
  }
}

function writeEveryBig(w: {each: string, value: E}, env: BigEnv, st: BigState, m: Machine): {cells: Map<number, bigint>, default: bigint} {
  if (!plainKey(w.value, w.each)) {
    const ks = breakKeysBig(breaksOf(w.value, w.each), env, st, m), top = ks.at(-1)!
    const env1: BigEnv = {...env}, at = (key: number) => { env1[w.each] = BigInt(key); return evalEBig(w.value, env1, st, m) }
    const fallback = at(top), cells = new Map<number, bigint>()
    for (let i = 0; i + 1 < ks.length; i++) {
      const key = ks[i]!, v = at(key)
      if (v !== fallback) cells.set(key, v)
      if (ks[i + 1]! > key + 1) { const u = at(key + 1); if (u !== fallback) { if (ks[i + 1]! - key > 1_000_000) throw new RangeError(`a write at every key fills a stretch of more than a million keys (${key + 1} to ${ks[i + 1]! - 1})`); for (let k2 = key + 1; k2 < ks[i + 1]!; k2++) cells.set(k2, u) } }
    }
    return {cells, default: fallback}
  }
  const keys = keysAtBig(st, mapsIn(w.value)), past = keys.at(-1)!, env1: BigEnv = {...env, [w.each]: BigInt(past)}
  const fallback = evalEBig(w.value, env1, st, m), cells = new Map<number, bigint>()
  for (const key of keys.slice(0, -1)) { env1[w.each] = BigInt(key); const v = evalEBig(w.value, env1, st, m); if (v !== fallback) cells.set(key, v) }
  return {cells, default: fallback}
}

function exactMapSumBig(m: Machine, name: string, sum: {key: string, term: E}, st: BigState): bigint {
  const read = mapsIn(sum.term)
  for (const mp of read) if (st.defaults?.[mp] === undefined && m.maps?.[mp] === undefined) throw new RangeError(`${m.name}: map ${mp} is not declared on the machine`)
  const dfltState: BigState = {scalars: {}, maps: Object.fromEntries(read.map(mp => [mp, new Map<number, bigint>()])), ...(st.defaults ? {defaults: st.defaults} : {})}
  const d = evalEBig(sum.term, {[sum.key]: 0n}, dfltState, m)
  if (d !== 0n) throw new RangeError(`${m.name}: the sum ${name} is infinite (its term is ${d} past the stored cells)`)
  if (!read.length) return 0n
  let total = 0n
  const env: BigEnv = {[sum.key]: 0n}
  const keys = read.length === 1 ? [...(st.maps[read[0]!]?.keys() ?? [])] : [...new Set(read.flatMap(mp => [...(st.maps[mp]?.keys() ?? [])]))]
  for (const key of keys) { env[sum.key] = BigInt(key); total += evalEBig(sum.term, env, st, m) }
  return total
}

function leastsInBig(m: Machine, env: BigEnv, st: BigState): BigEnv {
  const out: BigEnv = {}
  for (const [name, l] of Object.entries(m.leasts ?? {})) {
    const keys = keysAtBig(st, mapsIn(observeAst(()=>({op: 'and', xs: [l.where, ...l.by.flatMap(b => [b.e, ...(b.neg ? [b.neg] : [])].map(e => (observeAst(()=>({op: '=', a: e, b: e}))) as C))]}))).filter(mp => !m.fns?.[mp])), past = keys.pop()!
    const at = (key: number): BigEnv => ({...env, ...out, [l.key]: BigInt(key)})
    if (evalCBig(l.where, at(past), st, m)) throw new RangeError(`${m.name}: ${name} has no least (its condition holds at every key past the cells)`)
    let best: {key: number, by: bigint[]} | undefined
    for (const key of keys.sort((a, b) => a - b)) {
      if (!evalCBig(l.where, at(key), st, m)) continue
      const by = l.by.map(b => evalEBig(b.e, at(key), st, m) - (b.neg ? evalEBig(b.neg, at(key), st, m) : 0n))
      const first = best && by.findIndex((x, i) => x !== best!.by[i])
      if (!best || (first !== -1 && (l.by[first!]!.desc ? by[first!]! > best.by[first!]! : by[first!]! < best.by[first!]!))) best = {key, by}
    }
    out[name] = BigInt(best?.key ?? 0)
    out[l.some] = best ? 1n : 0n
  }
  return out
}

export function interpretBig(m: Machine, checkpoint?: () => void) {
  const {h, plain, carried} = runnable(m), recompute = recomputedSums(m)
  const args = (params: Record<string, unknown>, input?: Record<string, unknown>): BigEnv => {
    const env: BigEnv = {}
    for (const p of m.params) env[p] = naturalInBig(params[p], `param ${p}`)
    if (input) for (const i of carried) env[i] = naturalInBig(input[i], `input ${i}`)
    return env
  }
  const viewed = (st: BigState, input: Record<string, unknown>, params?: BigEnv): BigState => {
    const counts = Object.entries(m.counts ?? {})
    if (!m.inputMaps?.length && !counts.length) return st
    const maps = {...st.maps}, defaults = {...st.defaults}
    for (const map of m.inputMaps ?? []) {
      const cells = input[map]
      if (!(cells instanceof Map)) throw new RangeError(`input ${map} must be a Map of naturals`)
      const out = new Map<number, bigint>()
      for (const [key, v] of cells) out.set(keyInBig(naturalInBig(key, `a key of ${map}`), `a key of ${map}`), naturalInBig(v, `a cell of ${map}`))
      maps[map] = out
      defaults[map] = 0n
    }
    if (counts.length) {
      if (!params) throw new Error(`${m.name}: a request's counts read the params`)
      const view: BigState = {...st, maps, defaults}
      const env0: BigEnv = {...params}
      for (const [k, v] of Object.entries(input)) if (typeof v === 'bigint' || typeof v === 'number') env0[k] = naturalInBig(v, `input ${k}`)
      for (const [c, d] of counts) {
        const cache = new Map<number, bigint>()
        maps[c] = new Proxy(cache, {
          get(target, prop) {
            if (prop === 'get') return (x: number) => {
              let v = target.get(x)
              if (v === undefined) {
                const e1 = d.base ? {...env0, [d.j]: BigInt(Math.floor(x / d.base)), [d.lo!]: BigInt(x % d.base)} : {...env0, [d.j]: BigInt(x)}
                const n = keyInBig(evalEBig(d.below, e1, view, m), `count ${c} bound`)
                let sum = 0n
                for (let k = 0; k < n; k++) {
                  if ((k & 255) === 0) { runtimeWall.check?.('derived count'); checkpoint?.() }
                  sum += evalEBig(d.body, {...e1, [d.key]: BigInt(k)}, view, m)
                }
                target.set(x, (v = sum))
              }
              return v
            }
            return Reflect.get(target, prop)
          },
        })
        defaults[c] = 0n
      }
    }
    return {...st, maps, defaults}
  }
  const live = (env: BigEnv, st: BigState): BigEnv[] => {
    const records = st.history!
    if (!h!.prune) return records
    const {order, after} = h!.prune, by = evalEBig(after, env, emptyBig, m)
    let first = 0
    while (first < records.length && records[first]![order]! + by <= env[order]!) first++
    return first ? records.slice(first) : records
  }
  const queriesOf = (env: BigEnv, records: BigEnv[]): BigEnv => {
    const out: BigEnv = {}
    for (const [q, g] of Object.entries(h!.queries)) {
      let total = 0n
      for (const r of records) { for (const f of h!.record) env[`r.${f}`] = r[f]!; total += evalEBig(g, env, emptyBig, m) }
      out[q] = total
    }
    return out
  }
  const ordered = (env: BigEnv, st: BigState) => {
    if (h?.prune && st.last !== undefined && env[h.prune.order]! < st.last) throw new RangeError(`${m.name}: requests come in nondecreasing ${h.prune.order} (${env[h.prune.order]} after ${st.last})`)
  }
  return {
    init: (params: Record<string, unknown>): BigState => {
      const env = args(params)
      return {
        scalars: Object.fromEntries(Object.entries(plain.state).map(([name, e]) => [name, evalEBig(e, env, emptyBig, plain)])),
        maps: Object.fromEntries(Object.keys(plain.maps ?? {}).map(name => [name, new Map<number, bigint>()])),
        ...(h ? {history: []} : {}),
      }
    },
    queries: (params: Record<string, unknown>, st: BigState, input: Record<string, unknown>): BigEnv => {
      const env = args(params, input)
      if (!h) return m.leasts ? leastsInBig(m, env, viewed(st, input, env)) : {}
      ordered(env, st)
      const qs = queriesOf(env, live(env, st))
      return m.leasts ? {...qs, ...leastsInBig(m, {...env, ...qs}, viewed(st, input, env))} : qs
    },
    step: (params: Record<string, unknown>, given: BigState, input: Record<string, unknown>): BigState => {
      const env = args(params, input), st = viewed(given, input, env)
      let records: BigEnv[] = []
      if (h) { ordered(env, st); records = live(env, st); Object.assign(env, queriesOf(env, records)) }
      if (m.leasts) Object.assign(env, leastsInBig(m, env, st))
      for (const [name, c] of Object.entries(plain.step.flags ?? {})) env[`?${name}`] = evalCBig(c, env, st, plain) ? 1n : 0n
      if (m.assume && !evalCBig(m.assume, env, st, plain)) throw new RangeError(refused(m))
      if (plain.primitiveFailure && evalCBig(plain.primitiveFailure, env, st, plain)) {
        const error = new RangeError(`${m.name}: fixed-width primitive failed`); error.name = 'PrimitiveFailure'; throw error
      }
      const scalars = {...st.scalars}
      for (const [name, e] of Object.entries(plain.step.state ?? {})) if (!recompute.has(name)) scalars[name] = evalEBig(e, env, st, plain)
      const writes = Object.entries(plain.step.maps ?? {}).map(([name, w]) => [name, 'each' in w ? writeEveryBig(w, env, st, plain) : {key: keyInBig(evalEBig(w.key, env, st, plain), `a key of ${name}`), value: evalEBig(w.value, env, st, plain)}] as const)
      const maps = Object.fromEntries(Object.entries(given.maps).map(([name, cells]) => [name, new Map(cells)]))
      const defaults = {...given.defaults}
      for (const [name, w] of writes) if ('cells' in w) { maps[name] = w.cells; defaults[name] = w.default } else maps[name]!.set(w.key, w.value)
      const withDefaults = Object.keys(defaults).length ? {defaults} : {}
      if (recompute.size) {
        const post: BigState = {scalars, maps, ...withDefaults}
        for (const name of recompute) scalars[name] = exactMapSumBig(m, name, m.sums![name]!, post)
      }
      if (!h) return {scalars, maps, ...withDefaults}
      const kept = evalCBig(h.keep, env, st, plain)
      return {scalars, maps, history: kept ? [...records, Object.fromEntries(h.record.map(f => [f, env[f]!]))] : records, ...(h.prune ? {last: env[h.prune.order]} : {})}
    },
  }
}

export function compileBigJs(m: Machine): string {
  const {h, plain, queries, carried} = runnable(m), recompute = recomputedSums(m)
  const atEvery = [...Object.values(plain.step.flags ?? {}).filter(c => c.op === 'all' && c.finite === undefined), ...Object.values(plain.step.maps ?? {}).filter(w => 'each' in w)]
  const arity = mapArities(plain)
  if (JSON.stringify(atEvery).includes('"op":"tup"') || Object.entries(plain.step.maps ?? {}).some(([map, w]) => 'each' in w && (arity[map] ?? 1) > 1))
    throw new Error(`${m.name}: compileBigJs takes no tuple key at every key (interpretBig runs it)`)
  const id = (name: string) => JSON.stringify(name)
  const flags = Object.keys(plain.step.flags ?? {}), carriedMaps = m.inputMaps ?? [], fns = Object.keys(m.fns ?? {})
  let bound: Record<string, string> = {}
  const {printE: ex, printC: cx} = createPrinter({
    bigint: true,
    preExpr: e => { const c = exactBigConst(e); return c !== undefined ? `${c}n` : undefined },
    wrapArith: s => `(${s})`,
    onVar: name => bound[name] ?? (name.startsWith('r.') ? `r[${id(name.slice(2))}]` : plain.params.includes(name) || plain.inputs.includes(name) ? `env[${id(name)}]` : `s[${id(name)}]`),
    onPair: (a, b) => `BigInt($p($bk(${a}, 'a tuple key'), $bk(${b}, 'a tuple key')))`,
    onProj: (a, k) => `BigInt($u($bk(${a}, 'a tuple key'))[${k}])`,
    onGet: (map, key, printE) => {
      const intrinsic = parseWordDivisionName(map)
      if (intrinsic) {
        const args = wordDivisionArgs(key, intrinsic.width)
        if (!args) throw new Error(`${map} needs a right-nested word division tuple key`)
        return `BigInt($wordDivisionValue(${intrinsic.width}, ${id(intrinsic.part)}, ${intrinsic.index}, [${args.map(a => `$bk(${printE(a)}, ${id(map)})`).join(', ')}]))`
      }
      const fn = m.fns && Object.hasOwn(m.fns, map) ? m.fns[map] : undefined, args = fn?.call ? pairedArgs(key, fn.arity!) : undefined
      if (args) return `$bn(fnc${fns.indexOf(map)}(${args.map(a => `$bk(${printE(a)}, ${id(map)})`).join(', ')}), ${id(`${map}()`)})`
      if (fns.includes(map)) return `$bn(fn${fns.indexOf(map)}(${printE(key)}), ${id(`${map}()`)})`
      return `(maps[${id(map)}].get($bk(${printE(key)}, ${id(`a key of ${map}`)})) ?? ${carriedMaps.includes(map) ? '0n' : `dft[${id(map)}] ?? ${plain.maps![map]}n`})`
    },
    onFlag: name => `flag${flags.indexOf(name)}`,
    onAll: (c, printE, printC) => {
      const finite = finiteBound(c)
      if (finite) {
        const size = printE(finite), outer = bound
        bound = {...bound, [c.key]: 'BigInt(fk)'}
        const body = printC(c.c)
        bound = outer
        return `(fn => { $finite(); for (let fk = 0; fk < fn; fk++) { if ((fk & 255) === 0) $finite(); if (!${body}) return false; } return true; })($bk(${size}, ${id(`size of ${c.finite}`)}))`
      }
      const names = boundOf(c), ks = names.map((_, i) => (i ? `k${i}` : 'k')), keys = names.length === 1 ? keysJs(c.c, c.key) : tupleJs(c), outer = bound
      bound = {...bound, ...Object.fromEntries(names.map((n, i) => [n, `BigInt(${ks[i]!})`]))}
      const body = printC(c.c)
      bound = outer
      return names.length === 1 ? `${keys}.every(k => ${body})` : `(ks => ${ks.map(k => `ks.every(${k} => `).join('')}${body}${')'.repeat(ks.length)})(${keys})`
    },
  })
  const keysJs = (t: E | C, key: string): string => (plainKey(t, key) ? `$keys(maps, ${JSON.stringify(mapsIn(t).filter(mp => !fns.includes(mp)))})` : breaksJs(breaksOf(t, key)))
  const breaksJs = (b: Breaks): string => {
    const off = (o?: E) => (o ? `$bk(${ex(o)}, 'a breakpoint')` : '0')
    return `$breaks(maps, [${b.reads.map(r => `[${id(r.map)}, ${off(r.off)}, ${r.minus}]`).join(', ')}], [${b.cmps.map(c => `[$bk(${ex(c.value)}, 'a breakpoint'), ${off(c.off)}, ${c.minus}]`).join(', ')}])`
  }
  const tupleJs = (c: Extract<C, {op: 'all'}>): string => {
    const names = boundOf(c)
    if (names.every(n => plainKey(c.c, n))) return `$keys(maps, ${JSON.stringify(mapsIn(c.c).filter(mp => !fns.includes(mp)))})`
    const body = crossFree(c.c, names)
    if (names.every(n => plainKey(body, n))) return `$spread([0, ...$keys(maps, ${JSON.stringify(mapsIn(c.c).filter(mp => !fns.includes(mp)))})], ${names.length + 1})`
    const parts = names.map(n => breaksOf(body, n))
    return `$spread(${breaksJs({reads: parts.flatMap(b => b.reads), cmps: parts.flatMap(b => b.cmps)})}, ${names.length})`
  }
  const every = (w: {each: string, value: E}) => { const dense = !plainKey(w.value, w.each), keys = keysJs(w.value, w.each), outer = bound; bound = {[w.each]: 'BigInt(k)'}; const body = ex(w.value); bound = outer; return `${dense ? '$dense' : '$every'}(${keys}, k => ${body})` }
  const writes = Object.entries(plain.step.maps ?? {})
  const env = (input: boolean) => `{${[...m.params.map(p => `${id(p)}: $bn(params[${id(p)}], ${id(`param ${p}`)})`), ...(input ? carried.map(i => `${id(i)}: $bn(input[${id(i)}], ${id(`input ${i}`)})`) : [])].join(', ')}}`
  const lines = [`const env = ${env(true)}, s = state.scalars, dft = {...state.defaults}, maps = ${carriedMaps.length ? `{...state.maps, ${carriedMaps.map(mp => `${id(mp)}: $bm(input[${id(mp)}], ${id(`input ${mp}`)})`).join(', ')}}` : 'state.maps'};`]
  if (h) {
    lines.push('const records = state.history;', 'let head = state.head;')
    if (h.prune) {
      const order = id(h.prune.order)
      lines.push(`const order = env[${order}];`,
        `if (state.last !== undefined && order < state.last) throw new RangeError(${id(`${m.name}: requests come in nondecreasing ${h.prune.order}`)} + \` (\${order} after \${state.last})\`);`,
        `const after = ${ex(h.prune.after)};`,
        `while (head < records.length && records[head][${order}] + after <= order) head++;`)
    }
    lines.push(`let ${queries.map((_, i) => `q${i} = 0n`).join(', ')};`,
      `for (let i = head; i < records.length; i++) { const r = records[i]; ${queries.map((q, i) => `q${i} = q${i} + ${ex(h.queries[q]!)};`).join(' ')} }`,
      ...queries.map((q, i) => `env[${id(q)}] = q${i};`))
  }
  for (const [name, l] of Object.entries(m.leasts ?? {})) {
    const outer = bound
    bound = {...bound, [l.key]: 'BigInt(lk)'}
    const where = cx(l.where), by = l.by.map(b => (b.neg ? `(${ex(b.e)} - ${ex(b.neg)})` : ex(b.e)))
    bound = outer
    const ms = mapsIn(observeAst(()=>({op: 'and', xs: [l.where, ...l.by.flatMap(b => [b.e, ...(b.neg ? [b.neg] : [])].map(e => (observeAst(()=>({op: '=', a: e, b: e}))) as C))]}))).filter(mp => !fns.includes(mp))
    const better = l.by.map((b, i) => `by[${i}] !== bb[${i}] ? by[${i}] ${b.desc ? '>' : '<'} bb[${i}] : `).join('') + 'false'
    lines.push(`{ const ks = $keys(maps, ${JSON.stringify(ms)}), past = ks.pop(); let lk = past; if (${where}) throw new RangeError(${id(`${m.name}: ${name} has no least (its condition holds at every key past the cells)`)}); let bk, bb; for (lk of ks.sort((a, b) => a - b)) { if (!(${where})) continue; const by = [${by.join(', ')}]; if (bk === undefined || (${better})) { bk = lk; bb = by; } } env[${id(name)}] = BigInt(bk ?? 0); env[${id(l.some)}] = bk === undefined ? 0n : 1n; }`)
  }
  const sumEx = (e: E, keyVar?: string): string => createPrinter({
    bigint: true,
    preExpr: t => { const c = exactBigConst(t); return c !== undefined ? `${c}n` : undefined },
    wrapArith: s => `(${s})`,
    onVar: () => { throw new Error(`${m.name}: unexpected expression var in sum term`) },
    onPair: () => { throw new Error(`${m.name}: unexpected expression tup in sum term`) },
    onProj: () => { throw new Error(`${m.name}: unexpected expression proj in sum term`) },
    onGet: map => (keyVar ? `(state.maps[${id(map)}].get(${keyVar}) ?? dft[${id(map)}] ?? ${plain.maps![map]!}n)` : `(dft[${id(map)}] ?? ${plain.maps![map]!}n)`),
    onFlag: () => { throw new Error(`${m.name}: unexpected condition flag in sum term`) },
    onAll: () => { throw new Error(`${m.name}: unexpected condition all in sum term`) },
  }).printE(e)
  const stepScalars = Object.entries(plain.step.state ?? {}).filter(([name]) => !recompute.has(name))
  lines.push(...flags.map((name, i) => `const flag${i} = ${cx(plain.step.flags![name]!)};`),
    ...(m.assume ? [`if (!${cx(m.assume)}) throw new RangeError(${id(refused(m))});`] : []),
    ...(plain.primitiveFailure ? [`if (${cx(plain.primitiveFailure)}) { const e = new RangeError(${id(`${m.name}: fixed-width primitive failed`)}); e.name = "PrimitiveFailure"; throw e; }`] : []),
    `const scalars = {${['...s', ...stepScalars.map(([name, e]) => `${id(name)}: ${ex(e)}`)].join(', ')}};`,
    ...writes.map(([name, w], i) => ('each' in w ? `const write${i} = ${every(w)};` : `const key${i} = $bk(${ex(w.key)}, ${id(`a key of ${name}`)}), value${i} = ${ex(w.value)};`)))
  if (h) lines.push(`const keep = ${cx(h.keep)};`)
  lines.push(...writes.map(([name, w], i) => ('each' in w ? `state.maps[${id(name)}] = write${i}.cells; dft[${id(name)}] = write${i}.d;` : `state.maps[${id(name)}].set(key${i}, value${i});`)))
  for (const name of recompute) {
    const sum = m.sums![name]!, read = mapsIn(sum.term), dfltExpr = sumEx(sum.term), atKeyExpr = sumEx(sum.term, '$k')
    const errMsg = id(`${m.name}: the sum ${name} is infinite (its term is `)
    if (!read.length) lines.push(`{ const $d = ${dfltExpr}; if ($d !== 0n) throw new RangeError(${errMsg} + $d + " past the stored cells)"); scalars[${id(name)}] = 0n; }`)
    else if (read.length === 1) lines.push(`{ const $d = ${dfltExpr}; if ($d !== 0n) throw new RangeError(${errMsg} + $d + " past the stored cells)"); let $sum = 0n; for (const $k of state.maps[${id(read[0]!)}].keys()) $sum = $sum + ${atKeyExpr}; scalars[${id(name)}] = $sum; }`)
    else lines.push(`{ const $d = ${dfltExpr}; if ($d !== 0n) throw new RangeError(${errMsg} + $d + " past the stored cells)"); const $ks = new Set(); ${read.map(mp => `for (const $k of state.maps[${id(mp)}].keys()) $ks.add($k);`).join(' ')} let $sum = 0n; for (const $k of $ks) $sum = $sum + ${atKeyExpr}; scalars[${id(name)}] = $sum; }`)
  }
  if (h) lines.push(`if (keep) records.push({${h.record.map(f => `${id(f)}: env[${id(f)}]`).join(', ')}});`,
    'if (head > 1024 && 2 * head > records.length) { records.splice(0, head); head = 0; }',
    `return {scalars, maps: state.maps, history: records, head${h.prune ? ', last: order' : ''}};`)
  else lines.push('return Object.keys(dft).length ? {scalars, maps: state.maps, defaults: dft} : {scalars, maps: state.maps};')
  const fnDefs = fns.map((name, i) => {
    const fn = m.fns![name]!, d = directOf(fn), am = arithRe.exec(name)
    const js = d?.kind === 'div' ? `x => BigInt(x) / ${d.divisor}n`
      : d?.kind === 'mod' ? `x => BigInt(x) % ${d.divisor}n`
      : d?.kind === 'const' ? `() => ${d.value}n`
      : am ? (am[1] === 'div' ? `x => BigInt(x) / ${am[2]!}n` : `x => BigInt(x) % ${am[2]!}n`)
      : fn.js
    return `const fn${i} = (${js});\n${fn.call ? `const fnc${i} = (${fn.call});\n` : ''}`
  }).join('')
  const code = `export function init(params) {
  const env = ${env(false)}, s = {};
  return {scalars: {${Object.entries(plain.state).map(([name, e]) => `${id(name)}: ${ex(e)}`).join(', ')}}, maps: {${Object.keys(plain.maps ?? {}).map(name => `${id(name)}: new Map()`).join(', ')}}${h ? ', history: [], head: 0' : ''}};
}
export function fork(state) {
  return {scalars: {...state.scalars}, maps: Object.fromEntries(Object.entries(state.maps).map(([name, cells]) => [name, new Map(cells)])), ...(state.defaults ? {defaults: {...state.defaults}} : {})${h ? ', history: state.history.slice(state.head), head: 0, last: state.last' : ''}};
}
export function step(params, state, input${hasFinite(plain) ? ', $finite = () => { throw new Error("finite sort step requires a cancellation callback"); }' : ''}) {
  ${lines.join('\n  ')}
}
`
  return `// Generated from the machine ${m.name} (bigint mode). step consumes its state: keep the one it returns (fork to branch).
${runtimeFor(fnDefs + code)}const $wordDivisionValue = ${wordDivisionValue.toString()};
${fnDefs}${code}`
}

export const loadBigJs = (m: Machine): CompiledBig => {
  const js = compileFunction<() => CompiledBig>([], `${compileBigJs(m).replace(/^export function/gm, 'function')}\nreturn {init, fork, step}`)()
  if (hasFinite(m)) {
    const step = js.step
    js.step = (params, st, input, check = () => runtimeWall.check?.('finite quantifier')) => step(params, st, input, check)
  }
  return js
}
