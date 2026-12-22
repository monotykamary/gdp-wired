import {retainFrom, retainCounted, retainAggregate, publishProof, withPublicRule, retainStepProof, publishStepProof, retainLiveProof, publishLiveProof} from './proof-output.ts'
import {searchAggregate} from './aggregate-search.ts'
import {type DeclareSum, cellSeeds, coveringSeeds} from './covering.ts'
import {extractSumReset} from './sum-reset.ts'
import {searchNow as countedSearchNow} from './wall.ts'
// Typed builders for machines, decisions and loops: names are declared once and come back as typed values, so a
// misspelled name, a law that reads a request, or a step that sets an undeclared variable is a TypeScript error, and
// the input kinds the kernel would otherwise see as hand encodings (a flag, an optional fact, a choice among values)
// are declared as kinds. Everything here compiles to the plain values kernel.ts and the runtimes take (Machine, Law,
// Goal, Loop), so nothing in this file is trusted: the kernel checks what it is given, and its scope check refuses
// whatever the types here let through.
//
//   const budget = rule('budget')
//     .params({b: nat, m: nat})
//     .inputs({c: nat})
//     .state({s: 0})
//     .step(({b, m, c, s}) => ({s: when(s.lt(b), s.plus(min(c, m)), s)}))
//   const bounded = budget.law('spend stays within b + m', ({s, b, m}) => s.atMost(b.plus(m)))
//   proveRule(budget, [bounded])
//
// A step returns its updates as one object: every right-hand side reads the state before the step, as the kernel and
// both runtimes do.
import {FixedWord, fixedFailure, fixedSelect} from './fixed-integers.ts'
import {captureFixed} from './fixed-division.ts'
import {formatDecimalBig, scaleDecimalBig, scaleDecimalHalfEven, scaleDecimalHalfEvenBig} from './decimal-round.ts'
export {formatDecimalBig, scaleDecimalBig, scaleDecimalHalfEvenBig} from './decimal-round.ts'
export {fixedInt, FixedWord, fixedFailure, fixedSelect} from './fixed-integers.ts'
import {binder, copyVariable, encodeBinders, generatedVariable, guardReserved, internalName, plainDeclaration, variable} from './dsl-binders.ts'
import {type Tried, candidates, cone, searchCounted} from './counts.ts'
import {proveCandidateSeeds} from './candidate-seeds.ts'
import {orderedPairSeed} from './ordered-pair-seeds.ts'
import {filterUnguardedSeeds, proposeUnguardedSeeds} from './unguard-seeds.ts'
import {tryLockstepScalars} from './lockstep.ts'
import {proveCountedCandidateSeeds} from './counted-candidate-seeds.ts'
import {stepSeedFamilies, tryStepSeed} from './step-seeds.ts'
import {type TranslationFields, bindSourceMachine, inheritSource, isSourceBound, translationVerdict} from './source-check.ts'
import {env as knobs} from './solver.ts'
import {type BigRequest, type BigState, type C, type E, type Fn, argsKey, bigConstE, bigDivisor, bigDivisorsIn, bigMulE, bindDirect, directOf, type Law, type Least, type Recurrence, type Machine, type MapUpdate, type Rand, type Request, type State, type Sum, machineTerms, part, tuple, carriedView, compileFunction, divName, divisor, divisorsIn, evalC, evalCBig, evalE, exactMapSum, fnCall, hasFinite, interpret, interpretBig, isArithmetic, loadBigJs, loadJs, modName, numbersOf, pairedArgs, seeded, sourceFreeFn, walk, withArithmetic} from './machine.ts'
import {WatchUndecided, allowed, keysOf, requestEnv, watch, watchWork} from './watch.ts'
import {ghostOf, proveSome, skolemOf, smallOfChecked, someHolds, substVars, substVarsE, witnessSupport} from './exists.ts'
import {type BigTree, type Fold, type Ghosted, type Goal, type Liveness, type Loop, type Recur, type StepLaw, type Tree, check, checkBig, mapArities, checkRecur, foldObligations, ghostedMachine, loopObligations, sideGoals, someOfGhostsOk, substC, sumMachine} from '../kernel/kernel.ts'
import {type Report, certLoop, clock, counted, factsFor, fullRate, goalNeedsBig, grow, growBig, machineNeedsBig, pastWall, proveLaw, proveLaws, proveLiveness, proveSetFast, proveStepLaws, usualProof, withModelRounds, type ModelRoundPolicy, withWall} from '../kernel/prove.ts'
import {WallExpired, checkWall, checkBudget, checkWorkEndpoint, searchWall, withBudget, inBudget, BudgetExpired} from './wall.ts'
import {completeWorkProfile} from './work-profile.ts'
import {stepWorkProfile} from './step-work.ts'
import {workLedger} from './work-admission.ts'
import {withStageAllowance, withStageDeadline, withStageWall, withStageWork, remainingStageWork} from './dsl-deadline.ts'
import {type SearchTermination, completedSearch, searchContext, stoppedSearch} from './search-termination.ts'
import {WatchdogExpired, checkWatchdog, withSearchWatchdog} from './search-watchdog.ts'
import {withPublicSearchPolicy} from './search-policy.ts'
import {captureWorkContext, workContext, workRefusalWhy} from './work-refusal.ts'
import {type WorkAmount, workDivide, workFromNumber, workToNumber} from './work-amount.ts'
import {type Translated, type UsualProof, certCyclic, certOn, crossCyclic, cyclicOn, foldNodes, proveCyclic, quietly, recurNodes, translatedProof, uncovered} from './cyclic.ts'
import {discover} from './discover.ts'
import {inferLaws, inferRates} from './infer.ts'
import {bmcFits, findBoundedRun} from './bmc.ts'
import {type EverystateHook, falsifyMachineWithEverystate} from './tla.ts'
import {type AcceleratedRun, type AcceleratedSegment, checkAcceleratedRun, findAcceleratedRefutation, formatAcceleratedSummary} from './accel-refute.ts'
export type {AcceleratedRun, AcceleratedSegment}
export {checkAcceleratedRun, findAcceleratedRefutation, formatAcceleratedSummary}
import {conjunction, proveKInduction} from './kind.ts'
import {cycleLemmas, findLeadsTo, findRank} from './cycles.ts'
import {findNeverEnds} from './nonterm.ts'
import {findRing, leadsByTerms, type Ring} from './live.ts'
import {leadsByWriteSupports} from './live-support.ts'
import {type FreshLaw, freshLaws} from './fresh.ts'
import {type EmitFunOptions, type EmitResult, type EmitRuleOptions, emitFold, emitFun, emitLoop, emitRule} from './emit.ts'
import {type SynthesizeGuardOptions, type SynthesizeGuardResult, repairRule, synthesizeGuard} from './synth.ts'
import {type PolicyShieldFor, type ShieldOptionsFor, createShield} from './shield.ts'
import {type DiffRulesOptionsFor, type DiffRulesResult, diffRules} from './evolve.ts'
import type {ContractCertificate, ContractReadEnv, ContractSpec} from './contracts.ts'
import {type ForAllLiveness, type KeyedLivenessSpec, leadsToForAll} from './keyed-live.ts'
import {type AuditOptions, type AuditReport, type BoundsOptions, type BoundsReport, auditRule, boundsOf} from './inspect.ts'

// --- terms and conditions -------------------------------------------------------------------------------------------

const SAFE_BIG = BigInt(Number.MAX_SAFE_INTEGER)
const naturalConst = (v: number): number => {
  if (!Number.isSafeInteger(v) || v < 0) throw new RangeError(`${v} is not a natural`)
  return v
}
const naturalConstBig = (v: bigint): bigint => {
  if (v < 0n) throw new RangeError(`${v} is not a natural`)
  return v
}
export type TermLike = Term | number | bigint
export const termOf = (t: TermLike): E => {
  if (typeof t === 'number') return {op: 'const', value: naturalConst(t)}
  if (typeof t === 'bigint') return bigConstE(naturalConstBig(t))
  if (!(t instanceof Term)) throw new TypeError('a natural is expected here; an integer or a decimal compares from its own side (x.atMost(n))')
  return t.e
}

// A natural-valued term. `minus` is truncated (a ∸ b), `times` multiplies by a constant, `mul` by another term (a
// product: the kernel proves with it, the GPU searches don't take it).
//
// Each term and condition may also carry its value (`val`, `ok`), computed beside its expression by plain JavaScript
// when every value it reads is known: what `crossCheck` compares with the expression the interpreter evaluates, so a
// builder that writes a different expression than it means is caught on concrete runs.
// How a value on no tick rounds to the nearest one where it is a half: to the even multiple (Python's round, banker's
// rounding), up (toward +∞: JavaScript's and Java's Math.round), down (toward −∞), or away from 0 (Go's and Rust's round).
export type Rounding = 'halfEven' | 'halfUp' | 'halfDown' | 'halfAway'
export class Term {
  constructor(readonly e: E, readonly val?: number) {}
  plus(b: TermLike): Term { return new Term({op: 'add', a: this.e, b: termOf(b)}, both(this.val, valOf(b), (x, y) => x + y)) }
  minus(b: TermLike): Term { return new Term({op: 'sub', a: this.e, b: termOf(b)}, both(this.val, valOf(b), (x, y) => Math.max(0, x - y))) }
  times(k: number | bigint): Term {
    if (typeof k === 'bigint') {
      naturalConstBig(k)
      if (k <= SAFE_BIG) return new Term({op: 'mul', k: Number(k), a: this.e}, both(this.val, Number(k), (x, y) => x * y))
      return new Term(bigMulE(k, this.e))
    }
    return new Term({op: 'mul', k: naturalConst(k), a: this.e}, both(this.val, k, (x, y) => x * y))
  }
  mul(b: TermLike): Term { return new Term({op: 'prod', a: this.e, b: termOf(b)}, both(this.val, valOf(b), (x, y) => x * y)) }
  // x div k and x mod k, rounded down, for a constant k >= 1: the rule's functions div$k and mod$k at x, which the
  // kernel knows by x = k·(x div k) + x mod k and x mod k < k (machine.ts's arithmetic). Division by a term that isn't a
  // constant has no such fact in linear arithmetic (x = y·q + r is a product of two unknowns), so it isn't offered.
  modBy(k: number | bigint): Term {
    if (typeof k === 'bigint') { bigDivisor(k, 'modBy'); return new Term({op: 'get', map: modName(k), key: this.e}, this.val !== undefined && k <= SAFE_BIG ? this.val % Number(k) : undefined) }
    divisor(k, 'modBy'); return new Term({op: 'get', map: modName(k), key: this.e}, this.val === undefined ? undefined : this.val % k)
  }
  divBy(k: number | bigint): Term {
    if (typeof k === 'bigint') { bigDivisor(k, 'divBy'); return new Term({op: 'get', map: divName(k), key: this.e}, this.val !== undefined && k <= SAFE_BIG ? Math.floor(this.val / Number(k)) : undefined) }
    divisor(k, 'divBy'); return new Term({op: 'get', map: divName(k), key: this.e}, this.val === undefined ? undefined : Math.floor(this.val / k))
  }
  // On a tick of k (a constant k >= 1, a price's tick, a lot size): the multiple of k below (floorTo), above (ceilTo) or
  // nearest (roundTo, a half by the mode: 'halfEven' Python's round, 'halfUp' JavaScript's and Java's Math.round,
  // 'halfDown', 'halfAway' Go's and Rust's round; a natural's halfAway is its halfUp), each from divBy and modBy, so the
  // kernel knows them by the same facts; and whether it is on one (onTick).
  floorTo(k: number | bigint): Term { return this.divBy(k).times(k) }
  ceilTo(k: number | bigint): Term {
    if (typeof k === 'bigint') { bigDivisor(k, 'ceilTo'); return this.plus(k - 1n).divBy(k).times(k) }
    divisor(k, 'ceilTo'); return this.plus(k - 1).divBy(k).times(k)
  }
  roundTo(k: number | bigint, mode: Rounding = 'halfEven'): Term {
    if (typeof k === 'bigint') {
      bigDivisor(k, 'roundTo')
      if (mode === 'halfUp' || mode === 'halfAway') return this.times(2).plus(k).divBy(2n * k).times(k)
      if (mode === 'halfDown') return this.times(2).plus(k - 1n).divBy(2n * k).times(k)
      const q = this.divBy(k), r2 = this.modBy(k).times(2)
      return when(r2.lt(k), q, when(lit(k).lt(r2), q.plus(1), q.plus(q.modBy(2)))).times(k)
    }
    divisor(k, 'roundTo')
    if (mode === 'halfUp' || mode === 'halfAway') return this.times(2).plus(k).divBy(2 * k).times(k)
    if (mode === 'halfDown') return this.times(2).plus(k - 1).divBy(2 * k).times(k)
    const q = this.divBy(k), r2 = this.modBy(k).times(2)
    return when(r2.lt(k), q, when(lit(k).lt(r2), q.plus(1), q.plus(q.modBy(2)))).times(k)
  }
  onTick(k: number | bigint): Cond { return this.modBy(k).eq(0) }
  lt(b: TermLike): Cond { return new Cond({op: '<', a: this.e, b: termOf(b)}, both(this.val, valOf(b), (x, y) => x < y)) }
  atMost(b: TermLike): Cond { return new Cond({op: '<=', a: this.e, b: termOf(b)}, both(this.val, valOf(b), (x, y) => x <= y)) }
  gt(b: TermLike): Cond { return new Cond({op: '<', a: termOf(b), b: this.e}, both(this.val, valOf(b), (x, y) => x > y)) }
  atLeast(b: TermLike): Cond { return new Cond({op: '<=', a: termOf(b), b: this.e}, both(this.val, valOf(b), (x, y) => x >= y)) }
  eq(b: TermLike): Cond { return new Cond({op: '=', a: this.e, b: termOf(b)}, both(this.val, valOf(b), (x, y) => x === y)) }
  ne(b: TermLike): Cond { return this.eq(b).not() }
}
const valOf = (t: TermLike): number | undefined => (typeof t === 'number' ? t : typeof t === 'bigint' ? (t <= SAFE_BIG ? Number(t) : undefined) : t instanceof Term ? t.val : undefined)
const both = <T>(a: number | undefined, b: number | undefined, f: (a: number, b: number) => T): T | undefined => (a === undefined || b === undefined ? undefined : f(a, b))
// Every value known, or undefined.
const known = <T>(xs: (T | undefined)[]): T[] | undefined => (xs.every(x => x !== undefined) ? xs as T[] : undefined)

export class Cond {
  // `ex`: the existentials (exists) inside, each with whether it reads as "there exists" where it sits (under no not, or
  // an even number of them): a law, the assumption or a precondition pulls each such one out as ∃ before the whole.
  constructor(readonly c: C, readonly ok?: boolean, readonly ex?: readonly Bound[]) {}
  and(...xs: Cond[]): Cond { return all(this, ...xs) }
  or(...xs: Cond[]): Cond { return any(this, ...xs) }
  not(): Cond { return new Cond({op: 'not', x: this.c}, this.ok === undefined ? undefined : !this.ok, this.ex?.map(b => ({...b, pos: !b.pos}))) }
  implies(b: Cond): Cond { return any(this.not(), b) }
  iff(b: Cond): Cond { return all(this.implies(b), b.implies(this)) }
}

export const lit = (v: number | bigint): Term => typeof v === 'bigint' ? new Term(bigConstE(naturalConstBig(v)), v <= SAFE_BIG ? Number(v) : undefined) : new Term(termOf(v), v)
export const yes = new Cond({op: '<=', a: {op: 'const', value: 0}, b: {op: 'const', value: 0}}, true)
export const no = new Cond({op: '<', a: {op: 'const', value: 0}, b: {op: 'const', value: 0}}, false)
const exOf = (cs: Cond[]): readonly Bound[] | undefined => (cs.some(c => c.ex?.length) ? cs.flatMap(c => c.ex ?? []) : undefined)
export const all = (...cs: Cond[]): Cond => (cs.length === 0 ? yes : cs.length === 1 ? cs[0]! : new Cond({op: 'and', xs: cs.map(c => c.c)}, known(cs.map(c => c.ok))?.every(x => x), exOf(cs)))
export const any = (...cs: Cond[]): Cond => (cs.length === 0 ? no : cs.length === 1 ? cs[0]! : new Cond({op: 'or', xs: cs.map(c => c.c)}, known(cs.map(c => c.ok))?.some(x => x), exOf(cs)))
export const not = (c: Cond): Cond => c.not()
export const min = (a: TermLike, b: TermLike): Term => new Term({op: 'min', a: termOf(a), b: termOf(b)}, both(valOf(a), valOf(b), Math.min))
export const max = (a: TermLike, b: TermLike): Term => new Term({op: 'max', a: termOf(a), b: termOf(b)}, both(valOf(a), valOf(b), Math.max))
// By cases. For a value made of several (an integer, a decimal, a choice, a string, an optional value, a condition)
// each part goes by the same case.
export function when(c: Cond, then: TermLike, otherwise: TermLike): Term
export function when(c: Cond, then: IntLike, otherwise: IntLike): Int
export function when<K extends string>(c: Cond, then: Choice<K> | NoInfer<K>, otherwise: Choice<K>): Choice<K>
export function when<K extends string>(c: Cond, then: Choice<K>, otherwise: Choice<K> | NoInfer<K>): Choice<K>
export function when(c: Cond, then: Str, otherwise: Str | string): Str
export function when(c: Cond, then: string, otherwise: Str): Str
export function when<V>(c: Cond, then: Maybe<V>, otherwise: Maybe<V>): Maybe<V>
export function when(c: Cond, then: FixedWord, otherwise: FixedWord): FixedWord
export function when(c: Cond, then: Cond, otherwise: Cond): Cond
export function when<R extends DecimalRepr>(c: Cond, then: Decimal<R>, otherwise: DecimalLike): Decimal<R>
export function when<R extends DecimalRepr>(c: Cond, then: DecimalLike, otherwise: Decimal<R>): Decimal<R>
export function when<C extends Cases, T extends string>(c: Cond, then: Variant<C, T>, otherwise: Variant<C, T>): Variant<C, T>
export function when<T extends Record<string, unknown>>(c: Cond, then: T, otherwise: T): T
export function when(c: Cond, then: unknown, otherwise: unknown): unknown {
  if (then instanceof FixedWord && otherwise instanceof FixedWord) return fixedSelect(c, then, otherwise)
  if (then instanceof Cond && otherwise instanceof Cond) return choose(c, then, otherwise)
  if (then instanceof Variant && otherwise instanceof Variant) {
    if (then.kind.names.join() !== otherwise.kind.names.join()) throw new Error('when: variants of other cases')
    return new Variant(when(c, then.tag, otherwise.tag), Object.fromEntries(then.kind.names.map(k => [k, when(c, then.cases[k] as never, otherwise.cases[k] as never)])) as never, then.kind)
  }
  if (isRecord(then) && isRecord(otherwise)) {
    if (Object.keys(then).sort().join() !== Object.keys(otherwise).sort().join()) throw new Error('when: records of other fields')
    return Object.fromEntries(Object.keys(then).map(f => [f, when(c, then[f] as never, otherwise[f] as never)]))
  }
  // A choice's name beside a choice is that choice's value: when(closing, 'closed', status).
  if (then instanceof Choice && typeof otherwise === 'string') return when(c, then, then.of(otherwise))
  if (typeof then === 'string' && otherwise instanceof Choice) return when(c, otherwise.of(then), otherwise)
  if (then instanceof Choice && otherwise instanceof Choice) return new Choice(when(c, then.n, otherwise.n), then.values)
  if (then instanceof Str && otherwise instanceof Str) return then.choose(c, otherwise)
  // A string beside a string value is that string: when(claimed, who, '').
  if (then instanceof Str && typeof otherwise === 'string') return then.choose(c, then.literal(otherwise))
  if (typeof then === 'string' && otherwise instanceof Str) return otherwise.literal(then).choose(c, otherwise)
  if (then instanceof Maybe && otherwise instanceof Maybe) return new Maybe(when(c, then.present, otherwise.present), when(c, then.inner as never, otherwise.inner as never))
  return pickNumbers(c, then as DecimalLike, otherwise as DecimalLike)
}
function pickNumbers(c: Cond, then: DecimalLike, otherwise: DecimalLike): Term | Int | Decimal {
  if (then instanceof Decimal || otherwise instanceof Decimal) {
    const ref = (then instanceof Decimal ? then : otherwise as Decimal), d = new Decimal(Int.of(0), ref.places, ref.repr)
    return new Decimal(when(c, d.lift(then), d.lift(otherwise)), ref.places, ref.repr)
  }
  if (then instanceof Int || otherwise instanceof Int || (typeof then === 'number' && then < 0) || (typeof otherwise === 'number' && otherwise < 0) || (typeof then === 'bigint' && then < 0n) || (typeof otherwise === 'bigint' && otherwise < 0n)) {
    const a = Int.of(then as IntLike), b = Int.of(otherwise as IntLike)
    return new Int(when(c, a.pos, b.pos), when(c, a.neg, b.neg))
  }
  return new Term({op: 'if', c: c.c, then: termOf(then as TermLike), else: termOf(otherwise as TermLike)}, c.ok === undefined ? undefined : valOf((c.ok ? then : otherwise) as TermLike))
}
// A condition by cases: `then` where c holds, `otherwise` elsewhere.
export const choose = (c: Cond, then: Cond, otherwise: Cond): Cond => any(all(c, then), all(c.not(), otherwise))
// A record's value: a plain object of its fields' values (not a term, a condition or another value of a kind).
const isRecord = (x: unknown): x is Record<string, unknown> => typeof x === 'object' && x !== null && Object.getPrototypeOf(x) === Object.prototype
// The same value, part by part: numbers equal, conditions both or neither, choices and strings alike, an optional value
// missing in both or present in both and the same, a variant in the same case with the same fields, a record field by
// field.
export function same(a: unknown, b: unknown): Cond {
  if (a instanceof FixedWord && b instanceof FixedWord) return a.eq(b)
  if (a instanceof Cond && b instanceof Cond) return a.iff(b)
  if (a instanceof Choice && b instanceof Choice) return a.n.eq(b.n)
  if (a instanceof Str && b instanceof Str) return a.eq(b)
  if (a instanceof Decimal) return a.eq(b as DecimalLike)
  if (b instanceof Decimal) return b.eq(a as DecimalLike)
  if (a instanceof Int) return a.eq(b as IntLike)
  if (b instanceof Int) return b.eq(a as IntLike)
  if (a instanceof Maybe && b instanceof Maybe) return all(a.present.eq(b.present), a.isNone.or(same(a.inner, b.inner)))
  if (a instanceof Variant && b instanceof Variant) {
    if (a.kind.names.join() !== b.kind.names.join()) throw new Error('same: variants of other cases')
    return all(a.tag.eq(b.tag), ...a.kind.names.filter(k => Object.keys(a.cases[k]!).length).map(k => a.is(k).implies(same(a.cases[k], b.cases[k]))))
  }
  if (isRecord(a) && isRecord(b)) {
    if (Object.keys(a).sort().join() !== Object.keys(b).sort().join()) throw new Error('same: records of other fields')
    return all(...Object.keys(a).map(f => same(a[f], b[f])))
  }
  if ((a instanceof Term || typeof a === 'number' || typeof a === 'bigint') && (b instanceof Term || typeof b === 'number' || typeof b === 'bigint')) return (typeof a === 'number' || typeof a === 'bigint' ? lit(a) : a).eq(b)
  throw new Error('same: two values of one kind')
}
// 1 where c holds, else 0: what a sum over a history adds per record.
export const count = (c: Cond): Term => when(c, 1, 0)
export const sum = (first: TermLike, ...rest: TermLike[]): Term => rest.reduce<Term>((acc, t) => acc.plus(t), typeof first === 'number' || typeof first === 'bigint' ? lit(first) : first)

// --- kinds: what a param or input may be ------------------------------------------------------------------------------

// A runtime value: a number, a bigint, a boolean, a string, null for a missing value, or an object (a record, a variant's case).
export type Raw = number | bigint | boolean | string | null | undefined | RawObject | readonly Raw[]
export type RawObject = {readonly [field: string]: Raw}

// A kind names the variables a value is encoded in, what is assumed of them, the value the builders hand out, and how
// a runtime value is encoded and drawn at random (the examples' harness draws inputs this way). A kind is what a param,
// an input and a state variable are declared by alike: `store` writes a value back as its variables' terms (a step's
// update), `decode` reads a state's variables back as the runtime value, `from` gives a state variable its start.
// `at` renames the variables a value is read at: a prefix (a second request's `b.x`, a record's `r.x`) or any renaming
// (the state after a step, `x'`).
export type At = string | ((name: string) => string)
const named = (at: At, n: string) => (typeof at === 'string' ? at + n : at(n))
const primed = (n: string) => `${n}'`
export type Init<V> = {readonly kind: Kind<V>, readonly init: Raw | ((p: never) => unknown)}
export abstract class Kind<V> {
  declare readonly _value: V
  abstract vars(name: string): string[]
  abstract assume(name: string): Cond[]
  // The value over its variables' terms, each part's from `get` (the variable named so, or a term written for it).
  abstract build(name: string, get: (part: string) => Term): V
  value(name: string, at: At = ''): V { return this.build(name, part => v(named(at, part))) }
  // What every value a step writes keeps true of its variables (a flag is 0 or 1, a choice or a case in range, a
  // presence bit 0 or 1), unlike a bound such as upTo's, which a step may pass: the laws a rule's state and cells of the
  // kind are proven to keep (Rule.kindLaws).
  invariant(_value: V): Cond[] { return [] }
  abstract encode(name: string, raw: Raw): Record<string, number>
  abstract random(name: string, rand: Rand, bound: number): Record<string, number>
  abstract store(name: string, value: unknown): Record<string, TermLike>
  abstract decode(name: string, vars: Record<string, number>): Raw
  // Whether this kind requires arbitrary-precision bigint encoding/runtime (e.g. decimal(9..38) or repr: 'bigint').
  usesBigInt(): boolean { return false }
  encodeBig(name: string, raw: Raw): Record<string, bigint> {
    return Object.fromEntries(Object.entries(this.encode(name, raw)).map(([k, val]) => [k, BigInt(val)]))
  }
  decodeBig(name: string, vars: Record<string, bigint>): Raw {
    return this.decode(name, Object.fromEntries(this.vars(name).map(k => [k, Number(vars[k]!)])))
  }
  // The value a fresh state variable of the kind holds (0, false, the first choice, "", none).
  abstract empty(): Raw
  // A runtime value of the kind (what encode takes), for comparing a rule with the code it describes (compare).
  sample(_rand: Rand, _bound: number): Raw { throw new Error('this kind draws no runtime values') }
  // A state variable of this kind starting at a runtime value, or at a value over the params: `.state({open: bool.from(true)})`.
  // (a start over the params: the params' kinds aren't known here, so its argument is any, a printed rule's
  // `int.from(({n}) => n.times(2))` typechecking as it runs)
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  from(init: Raw | ((p: any) => unknown)): Init<V> { return {kind: this, init} }
  inspect?(): KindInfo
}
const v = (name: string) => new Term(variable(name), scope?.vars[name])
// Concrete values for the builders to carry (crossCheck): variables by name, maps' cells, the keys a condition at every
// key is decided over (undefined: not decided), flags by name.
type Scope = {vars: Record<string, number>, maps: Record<string, {cells: ReadonlyMap<number, number>, dflt: number}>, keys?: number[], flags: Record<string, boolean>}
let scope: Scope | undefined
const inScope = <T>(s: Scope, f: () => T): T => { const outer = scope; scope = s; try { return f() } finally { scope = outer } }
const keyTerm = (k: number) => new Term({op: 'const', value: k}, k)
// Keys enough to decide a condition at every key as the interpreter does: these, the key past every map's cells, and
// every key up to the values in play (where a key compared with them changes).
const exactKeys = (keys: number[], values: Record<string, number>, ...states: State[]): number[] => {
  let past = 0
  for (const st of states) for (const cells of Object.values(st.maps)) for (const k of cells.keys()) past = Math.max(past, k + 1)
  const top = Math.min(64, Math.max(0, ...Object.values(values).filter(x => x <= 64)) + 2)
  return [...new Set([...keys, past, ...Array.from({length: top + 1}, (_, i) => i)])].sort((a, b) => a - b)
}
const everyOk = (ks: number[] | undefined, f: (k: number) => boolean | undefined): boolean | undefined => {
  if (!ks) return undefined
  let out = true
  for (const k of ks) { const o = f(k); if (o === undefined) return undefined; if (!o) out = false }
  return out
}

// --- integers and decimals ------------------------------------------------------------------------------------------

// An integer, kept as two naturals: its value is pos − neg. Sums and differences add the parts, a comparison compares
// pos + b.neg with b.pos + neg, so the kernel sees only naturals and nothing new is trusted. Every operation reads only
// the value, whichever two naturals hold it; one written to the state is normalized (pos ∸ neg, neg ∸ pos).
export type IntLike = Int | Term | number | bigint
const isZero = (t: Term) => t.e.op === 'const' && t.e.value === 0
const add = (a: Term, b: Term) => (isZero(b) ? a : isZero(a) ? b : a.plus(b))
export class Int {
  constructor(readonly pos: Term, readonly neg: Term) {}
  static of(x: IntLike): Int {
    if (x instanceof Int) return x
    if (typeof x === 'bigint') return x >= 0n ? new Int(lit(x), lit(0)) : new Int(lit(0), lit(-x))
    if (typeof x !== 'number') return new Int(x, lit(0))
    if (!Number.isSafeInteger(x)) throw new RangeError(`${x} is not an integer`)
    return x >= 0 ? new Int(lit(x), lit(0)) : new Int(lit(0), lit(-x))
  }
  plus(b: IntLike): Int { const o = Int.of(b); return new Int(add(this.pos, o.pos), add(this.neg, o.neg)) }
  minus(b: IntLike): Int { const o = Int.of(b); return new Int(add(this.pos, o.neg), add(this.neg, o.pos)) }
  negate(): Int { return new Int(this.neg, this.pos) }
  times(k: number | bigint): Int {
    if (typeof k === 'bigint') return k >= 0n ? new Int(this.pos.times(k), this.neg.times(k)) : new Int(this.neg.times(-k), this.pos.times(-k))
    if (!Number.isSafeInteger(k)) throw new RangeError(`${k} is not an integer`)
    return k >= 0 ? new Int(this.pos.times(k), this.neg.times(k)) : new Int(this.neg.times(-k), this.pos.times(-k))
  }
  lt(b: IntLike): Cond { const o = Int.of(b); return add(this.pos, o.neg).lt(add(o.pos, this.neg)) }
  atMost(b: IntLike): Cond { const o = Int.of(b); return add(this.pos, o.neg).atMost(add(o.pos, this.neg)) }
  gt(b: IntLike): Cond { return Int.of(b).lt(this) }
  atLeast(b: IntLike): Cond { return Int.of(b).atMost(this) }
  eq(b: IntLike): Cond { const o = Int.of(b); return add(this.pos, o.neg).eq(add(o.pos, this.neg)) }
  ne(b: IntLike): Cond { return this.eq(b).not() }
  min(b: IntLike): Int { return when(this.atMost(b), this, b) }
  max(b: IntLike): Int { return when(this.atLeast(b), this, b) }
  get isNegative(): Cond { return this.neg.gt(this.pos) }
  // x mod k and x div k for a constant k >= 1, as SMT-LIB and Lean's Int read them for k > 0: x = k·(x div k) + x mod k
  // with 0 <= x mod k < k (so -7 div 2 is -4 and -7 mod 2 is 1). Over the naturals: pos + (k − 1)·neg is x + k·neg,
  // the same remainder, and its quotient is x div k + neg, so both are the natural division of that one natural.
  modBy(k: number | bigint): Term {
    if (typeof k === 'bigint') { bigDivisor(k, 'modBy'); return add(this.pos, this.neg.times(k - 1n)).modBy(k) }
    divisor(k, 'modBy'); return add(this.pos, this.neg.times(k - 1)).modBy(k)
  }
  divBy(k: number | bigint): Int {
    if (typeof k === 'bigint') { bigDivisor(k, 'divBy'); return new Int(add(this.pos, this.neg.times(k - 1n)).divBy(k), this.neg) }
    divisor(k, 'divBy'); return new Int(add(this.pos, this.neg.times(k - 1)).divBy(k), this.neg)
  }
  // On a tick of k, as a natural's (Term.floorTo, ceilTo, roundTo, onTick), below 0 too: halfAway rounds a half away
  // from 0 (up above it, down below it), halfUp toward +∞, halfDown toward −∞.
  floorTo(k: number | bigint): Int { return this.divBy(k).times(k) }
  ceilTo(k: number | bigint): Int { return this.negate().floorTo(k).negate() }
  roundTo(k: number | bigint, mode: Rounding = 'halfEven'): Int {
    if (typeof k === 'bigint') {
      bigDivisor(k, 'roundTo')
      const up = (): Int => this.times(2).plus(k).divBy(2n * k).times(k)
      const down = (): Int => Int.of(k).minus(this.times(2)).divBy(2n * k).times(k).negate()
      if (mode === 'halfUp') return up()
      if (mode === 'halfDown') return down()
      if (mode === 'halfAway') return when(this.isNegative, down(), up())
      const q = this.divBy(k), r2 = this.modBy(k).times(2)
      return when(r2.lt(k), q, when(lit(k).lt(r2), q.plus(1), q.plus(q.modBy(2)))).times(k)
    }
    divisor(k, 'roundTo')
    // (a half up: ⌊(2x + k) / 2k⌋·k; a half down: ⌈(2x − k) / 2k⌉·k, that is −⌊(k − 2x) / 2k⌋·k)
    const up = (): Int => this.times(2).plus(k).divBy(2 * k).times(k), down = (): Int => Int.of(k).minus(this.times(2)).divBy(2 * k).times(k).negate()
    if (mode === 'halfUp') return up()
    if (mode === 'halfDown') return down()
    if (mode === 'halfAway') return when(this.isNegative, down(), up())
    const q = this.divBy(k), r2 = this.modBy(k).times(2)
    return when(r2.lt(k), q, when(lit(k).lt(r2), q.plus(1), q.plus(q.modBy(2)))).times(k)
  }
  onTick(k: number | bigint): Cond { return this.modBy(k).eq(0) }
  // |value|, and the value where it is not negative (0 below).
  get abs(): Term { return this.pos.minus(this.neg).plus(this.neg.minus(this.pos)) }
  get clamped(): Term { return this.pos.minus(this.neg) }
}

// A decimal with a fixed number of places: an integer counting 10^-places (cents, at 2; wei, at 18). Numbers or decimal
// strings written in it are scaled (12.5 at 2 places is 1250; one that needs more places is refused), and whole values
// are scaled up.
export type DecimalRepr = 'number' | 'string' | 'bigint'
export type DecimalLike = Decimal | IntLike | string
// The same value with at most one part nonzero (what a state variable holds).
const normal = (i: Int): Int => (isZero(i.neg) || isZero(i.pos) ? i : new Int(i.pos.minus(i.neg), i.neg.minus(i.pos)))
const scaledOf = (x: number | string, places: number, what = 'a decimal'): number => {
  const text = typeof x === 'number' ? x.toFixed(places + 3) : x.trim()
  const m = /^(-?)(\d+)(?:\.(\d+))?$/.exec(text)
  if (!m) throw new RangeError(`${String(x)} is not ${what}`)
  const frac = (m[3] ?? '').replace(/0+$/, '')
  if (frac.length > places) throw new RangeError(`${String(x)} needs more than ${places} decimal places`)
  const n = Number(m[2]) * 10 ** places + Number(frac.padEnd(places, '0') || '0')
  if (!Number.isSafeInteger(n)) throw new RangeError(`${String(x)} is too large`)
  return m[1] && n !== 0 ? -n : n
}
export class Decimal<R extends DecimalRepr = DecimalRepr> {
  readonly repr: R
  constructor(readonly int: Int, readonly places: number, repr?: R) {
    this.repr = (repr ?? (places <= 8 ? 'number' : 'string')) as R
  }
  lift(b: DecimalLike): Int {
    if (b instanceof Decimal) {
      if (b.places !== this.places) throw new Error(`decimals with ${this.places} and ${b.places} places don't mix`)
      return b.int
    }
    if (typeof b === 'string') return Int.of(scaleDecimalBig(b, this.places, 'a decimal'))
    if (typeof b === 'number') return Int.of(this.places <= 8 ? scaledOf(b, this.places) : scaleDecimalBig(b, this.places, 'a decimal'))
    if (typeof b === 'bigint') return this.repr === 'bigint' ? Int.of(b) : Int.of(b * (10n ** BigInt(this.places)))
    return Int.of(b).times(this.places <= 8 ? 10 ** this.places : 10n ** BigInt(this.places))
  }
  private with(i: Int): Decimal<R> { return new Decimal(i, this.places, this.repr) }
  plus(b: DecimalLike): Decimal<R> { return this.with(this.int.plus(this.lift(b))) }
  minus(b: DecimalLike): Decimal<R> { return this.with(this.int.minus(this.lift(b))) }
  negate(): Decimal<R> { return this.with(this.int.negate()) }
  times(k: number | bigint): Decimal<R> { return this.with(this.int.times(k)) }
  lt(b: DecimalLike): Cond { return this.int.lt(this.lift(b)) }
  atMost(b: DecimalLike): Cond { return this.int.atMost(this.lift(b)) }
  gt(b: DecimalLike): Cond { return this.int.gt(this.lift(b)) }
  atLeast(b: DecimalLike): Cond { return this.int.atLeast(this.lift(b)) }
  eq(b: DecimalLike): Cond { return this.int.eq(this.lift(b)) }
  ne(b: DecimalLike): Cond { return this.int.ne(this.lift(b)) }
  min(b: DecimalLike): Decimal<R> { return this.with(this.int.min(this.lift(b))) }
  max(b: DecimalLike): Decimal<R> { return this.with(this.int.max(this.lift(b))) }
  get isNegative(): Cond { return this.int.isNegative }
  // On a tick written in the decimal's own units (0.05 at 2 places is 5 cents): Int's floorTo, ceilTo, roundTo, onTick.
  private tick(t: number | string | bigint): number | bigint {
    if (this.repr === 'bigint' && typeof t === 'bigint') {
      if (t < 1n) throw new RangeError(`a tick is positive, not ${t}`)
      return t
    }
    if (typeof t === 'number' && this.places <= 8) {
      const n = scaledOf(t, this.places, 'a tick')
      if (n < 1) throw new RangeError(`a tick is positive, not ${t}`)
      return n
    }
    const n = typeof t === 'bigint' ? t * (10n ** BigInt(this.places)) : scaleDecimalBig(t, this.places, 'a tick')
    if (n < 1n) throw new RangeError(`a tick is positive, not ${t}`)
    return n <= SAFE_BIG ? Number(n) : n
  }
  floorTo(t: number | string | bigint): Decimal<R> { return this.with(this.int.floorTo(this.tick(t))) }
  ceilTo(t: number | string | bigint): Decimal<R> { return this.with(this.int.ceilTo(this.tick(t))) }
  roundTo(t: number | string | bigint, mode: Rounding = 'halfEven'): Decimal<R> { return this.with(this.int.roundTo(this.tick(t), mode)) }
  onTick(t: number | string | bigint): Cond { return this.int.onTick(this.tick(t)) }
}
const asNat = (name: string, raw: Raw): number => {
  if (typeof raw !== 'number' || !Number.isSafeInteger(raw) || raw < 0) throw new RangeError(`${name} must be a natural, not ${shown(raw)}`)
  return raw
}

class NatKind extends Kind<Term> {
  constructor(readonly maxValue?: number) { super() }
  vars(name: string) { return [name] }
  assume(name: string) { return this.maxValue === undefined ? [] : [v(name).atMost(this.maxValue)] }
  build(name: string, get: (part: string) => Term) { return get(name) }
  store(name: string, value: unknown) { return {[name]: value as TermLike} }
  decode(name: string, vars: Record<string, number>) { return vars[name]! }
  empty() { return 0 }
  encode(name: string, raw: Raw) {
    const n = asNat(name, raw)
    if (this.maxValue !== undefined && n > this.maxValue) throw new RangeError(`${name} is at most ${this.maxValue}, not ${n}`)
    return {[name]: n}
  }
  random(name: string, rand: Rand, bound: number) { return {[name]: rand((this.maxValue ?? bound) + 1)} }
  sample(rand: Rand, bound: number) { return this.maxValue !== undefined && rand(8) === 0 ? this.maxValue : rand((this.maxValue ?? bound) + 1) }
}
export const nat: Kind<Term> = new NatKind()
// A natural known to be at most `maxValue` (a percentage, a floor number, a weekday).
export const upTo = (maxValue: number): Kind<Term> => new NatKind(naturalConst(maxValue))

// A yes/no value, encoded as 0 or 1. It is a condition; `.n` is its 0/1 term (to add or count it).
export class Bool extends Cond {
  constructor(readonly n: Term) { super({op: '=', a: n.e, b: {op: 'const', value: 1}}, n.val === undefined ? undefined : n.val === 1) }
}
class BoolKind extends Kind<Bool> {
  vars(name: string) { return [name] }
  assume(name: string) { return [v(name).atMost(1)] }
  build(name: string, get: (part: string) => Term) { return new Bool(get(name)) }
  override invariant(b: Bool) { return [b.n.atMost(1)] }
  store(name: string, value: unknown) { return {[name]: typeof value === 'boolean' ? (value ? 1 : 0) : count(value as Cond)} }
  decode(name: string, vars: Record<string, number>) { return vars[name] === 1 }
  empty() { return false }
  encode(name: string, raw: Raw) {
    if (typeof raw === 'boolean') return {[name]: raw ? 1 : 0}
    if (raw === 0 || raw === 1) return {[name]: raw}
    throw new RangeError(`${name} must be a boolean, not ${shown(raw)}`)
  }
  random(name: string, rand: Rand) { return {[name]: rand(2)} }
  sample(rand: Rand) { return rand(2) === 1 }
}
export const bool: Kind<Bool> = new BoolKind()

// One of a few named values, encoded as its index. `match` takes every case (TypeScript checks none is missing).
export class Choice<K extends string> {
  constructor(readonly n: Term, readonly values: readonly K[]) {}
  is(k: K): Cond { return this.n.eq(this.indexOf(k)) }
  // The value named k, of this choice's kind (to write: when(c, status.of('closed'), status)).
  of(k: K): Choice<K> { return new Choice(lit(this.indexOf(k)), this.values) }
  // Its index among the values, in the order declared (oneOf('new', 'paid'): new is 0), as a term.
  get index(): Term { return this.n }
  // The same value as a name, another choice of the kind, or an index (a number or a natural term): status.eq('paid'),
  // a.phase.eq(b.phase), phase.eq(3), phase.eq(when(c, 2, phase.index)).
  eq(o: K | Choice<K> | number | Term): Cond { return typeof o === 'string' ? this.is(o) : o instanceof Choice ? this.n.eq(o.n) : this.n.eq(o) }
  ne(o: K | Choice<K> | number | Term): Cond { return this.eq(o).not() }
  private indexOf(k: K): number {
    const i = this.values.indexOf(k)
    if (i < 0) throw new Error(`${k} is not one of ${this.values.join(', ')}`)
    return i
  }
  match(cases: {[k in K]: () => Cond}): Cond
  match(cases: {[k in K]: () => TermLike}): Term
  match(cases: {[k in K]: () => Cond | TermLike}): Cond | Term {
    const results = this.values.map(k => [k, cases[k]()] as const)
    if (results.every(([, r]) => r instanceof Cond)) return any(...results.map(([k, r]) => all(this.is(k), r as Cond)))
    if (results.some(([, r]) => r instanceof Cond)) throw new Error('every case of a match is a condition, or every case is a term')
    // The last case is what's left: the kind's assumption says the index is below the number of values.
    return results.slice(0, -1).reduceRight<Term>((acc, [k, r]) => when(this.is(k), r as TermLike, acc), typeof results.at(-1)![1] === 'number' || typeof results.at(-1)![1] === 'bigint' ? lit(results.at(-1)![1] as number | bigint) : results.at(-1)![1] as Term)
  }
}
class OneOfKind<K extends string> extends Kind<Choice<K>> {
  constructor(readonly values: readonly K[]) {
    super()
    if (values.length === 0 || new Set(values).size !== values.length) throw new Error('oneOf takes distinct values')
  }
  vars(name: string) { return [name] }
  assume(name: string) { return [v(name).lt(this.values.length)] }
  build(name: string, get: (part: string) => Term) { return new Choice(get(name), this.values) }
  override invariant(c: Choice<K>) { return [c.n.lt(this.values.length)] }
  store(name: string, value: unknown) { return {[name]: value instanceof Choice ? value.n : this.encode(name, value as Raw)[name]!} }
  decode(name: string, vars: Record<string, number>) { return this.values[vars[name]!]! }
  empty() { return this.values[0]! }
  encode(name: string, raw: Raw) {
    const i = this.values.indexOf(raw as K)
    if (i < 0) throw new RangeError(`${name} is one of ${this.values.join(', ')}, not ${shown(raw)}`)
    return {[name]: i}
  }
  random(name: string, rand: Rand) { return {[name]: rand(this.values.length)} }
  sample(rand: Rand) { return this.values[rand(this.values.length)]! }
}
export const oneOf = <const K extends string>(...values: K[]): Kind<Choice<K>> => new OneOfKind(values)

// A value that may be missing, encoded as a presence bit and the value. The value can only be read in `some`, so no
// law or step can read a missing value; the encoding leaves it unconstrained when missing, so nothing proven depends
// on it.
export class Maybe<V> {
  constructor(readonly present: Term, readonly inner: V) {}
  get isSome(): Cond { return this.present.eq(1) }
  get isNone(): Cond { return this.present.eq(0) }
  match(cases: {none: () => Cond, some: (value: V) => Cond}): Cond
  match(cases: {none: () => TermLike, some: (value: V) => TermLike}): Term
  match(cases: {none: () => Cond | TermLike, some: (value: V) => Cond | TermLike}): Cond | Term {
    const none = cases.none(), some = cases.some(this.inner)
    if (none instanceof Cond && some instanceof Cond) return choose(this.isSome, some, none)
    if (none instanceof Cond || some instanceof Cond) throw new Error('both cases of a match are conditions, or both are terms')
    return when(this.isSome, some, none)
  }
}
class MaybeKind<V> extends Kind<Maybe<V>> {
  constructor(readonly of: Kind<V>) { super() }
  private has(name: string) { return `${name}$some` }
  vars(name: string) { return [this.has(name), ...this.of.vars(name)] }
  assume(name: string) { return [v(this.has(name)).atMost(1), ...this.of.assume(name)] }
  build(name: string, get: (part: string) => Term) { return new Maybe(get(this.has(name)), this.of.build(name, get)) }
  override invariant(m: Maybe<V>) { return [m.present.atMost(1), ...this.of.invariant(m.inner)] }
  // null for none, a Maybe as it is, any other value as some.
  store(name: string, value: unknown) {
    if (value === null || value === undefined) return {[this.has(name)]: 0, ...this.of.store(name, this.of.empty())}
    if (value instanceof Maybe) return {[this.has(name)]: value.present, ...this.of.store(name, value.inner)}
    return {[this.has(name)]: 1, ...this.of.store(name, value)}
  }
  decode(name: string, vars: Record<string, number>) { return vars[this.has(name)] === 1 ? this.of.decode(name, vars) : null }
  override usesBigInt() { return this.of.usesBigInt() }
  override encodeBig(name: string, raw: Raw): Record<string, bigint> {
    if (raw === null || raw === undefined) return {[this.has(name)]: 0n, ...Object.fromEntries(this.of.vars(name).map(n => [n, 0n]))}
    return {[this.has(name)]: 1n, ...this.of.encodeBig(name, raw)}
  }
  override decodeBig(name: string, vars: Record<string, bigint>) { return vars[this.has(name)] === 1n ? this.of.decodeBig(name, vars) : null }
  empty() { return null }
  encode(name: string, raw: Raw) {
    if (raw === null || raw === undefined) return {[this.has(name)]: 0, ...Object.fromEntries(this.of.vars(name).map(n => [n, 0]))}
    return {[this.has(name)]: 1, ...this.of.encode(name, raw)}
  }
  random(name: string, rand: Rand, bound: number) {
    return rand(4) === 0 ? {[this.has(name)]: 0, ...Object.fromEntries(this.of.vars(name).map(n => [n, rand(bound + 1)]))} : {[this.has(name)]: 1, ...this.of.random(name, rand, bound)}
  }
  sample(rand: Rand, bound: number) { return rand(4) === 0 ? null : this.of.sample(rand, bound) }
}
export const maybe = <V>(of: Kind<V>): Kind<Maybe<V>> => new MaybeKind(of)
// A value present where c holds and missing elsewhere (a function's result that may be missing, say).
export const optional = <V>(c: Cond, value: V): Maybe<V> => new Maybe(count(c), value)

// A record: named fields, each of its own kind, its variables each field's (<name>.<field>). Its value is a plain object
// of the fields' values, so a callback destructures it (`({pay}) => pay.amount.atMost(limit)`), and `when` and `same`
// go field by field. A runtime value is an object with exactly these fields.
type Fields = Record<string, Kind<unknown>>
const fieldName = (name: string, f: string) => `${name}.${f}`
const plainFields = (what: string, names: string[]) => { for (const f of names) if (!/^[A-Za-z_][A-Za-z0-9_]*$/.test(f)) throw new Error(`${what}: ${f} is not a plain field name`) }
const rawObject = (name: string, raw: Raw, what: string): RawObject => {
  if (raw === null || typeof raw !== 'object' || Array.isArray(raw)) throw new RangeError(`${name} must be ${what}, not ${String(raw)}`)
  return raw as RawObject
}
// Runtime values alike: objects field by field.
const sameRaw = (a: unknown, b: unknown): boolean => {
  if (a === b) return true
  if (typeof a !== 'object' || typeof b !== 'object' || a === null || b === null) return false
  const ka = Object.keys(a), kb = Object.keys(b)
  return ka.length === kb.length && ka.every(k => sameRaw((a as Record<string, unknown>)[k], (b as Record<string, unknown>)[k]))
}
const shown = (x: unknown): string => (typeof x === 'object' && x !== null ? JSON.stringify(x, (_k, val) => (typeof val === 'bigint' ? `${val}n` : val)) : String(x))
// r.<field> is a history record's field to the runtimes.
const composite = (name: string) => { if (name === 'r') throw new Error('r names a history record; give the record or variant another name') }
const merged = (parts: Record<string, number>[]): Record<string, number> => Object.assign({}, ...parts)
class RecordKind<K extends Fields> extends Kind<ValuesOf<K>> {
  readonly names: string[]
  constructor(readonly fields: K) {
    super()
    this.names = Object.keys(fields)
    if (this.names.length === 0) throw new Error('a record has a field')
    plainFields('record', this.names)
  }
  private each<T>(f: (field: string, kind: Kind<unknown>) => T): T[] { return this.names.map(n => f(n, this.fields[n]!)) }
  vars(name: string) { composite(name); return this.each((f, k) => k.vars(fieldName(name, f))).flat() }
  assume(name: string) { return this.each((f, k) => k.assume(fieldName(name, f))).flat() }
  build(name: string, get: (part: string) => Term) { return Object.fromEntries(this.each((f, k) => [f, k.build(fieldName(name, f), get)])) as ValuesOf<K> }
  override invariant(r: ValuesOf<K>) { return this.each((f, k) => k.invariant((r as Record<string, unknown>)[f])).flat() }
  store(name: string, value: unknown) {
    const o = value as Record<string, unknown>
    if (o === null || typeof o !== 'object') throw new Error(`${name}: a record is written as an object of its fields`)
    for (const f of Object.keys(o)) if (!(f in this.fields)) throw new Error(`${name}: the record has no field ${f}`)
    return Object.assign({}, ...this.each((f, k) => { if (!(f in o)) throw new Error(`${name}: the write leaves out the field ${f}`); return k.store(fieldName(name, f), o[f]) })) as Record<string, TermLike>
  }
  decode(name: string, vars: Record<string, number>) { return Object.fromEntries(this.each((f, k) => [f, k.decode(fieldName(name, f), vars)])) }
  override usesBigInt() { return this.each((_f, k) => k.usesBigInt()).some(Boolean) }
  override encodeBig(name: string, raw: Raw): Record<string, bigint> {
    const o = rawObject(name, raw, `an object with the fields ${this.names.join(', ')}`)
    for (const f of Object.keys(o)) if (!(f in this.fields)) throw new RangeError(`${name} has no field ${f}`)
    return Object.assign({}, ...this.each((f, k) => k.encodeBig(fieldName(name, f), o[f])))
  }
  override decodeBig(name: string, vars: Record<string, bigint>) { return Object.fromEntries(this.each((f, k) => [f, k.decodeBig(fieldName(name, f), vars)])) }
  empty() { return Object.fromEntries(this.each((f, k) => [f, k.empty()])) }
  encode(name: string, raw: Raw) {
    const o = rawObject(name, raw, `an object with the fields ${this.names.join(', ')}`)
    for (const f of Object.keys(o)) if (!(f in this.fields)) throw new RangeError(`${name} has no field ${f}`)
    return merged(this.each((f, k) => k.encode(fieldName(name, f), o[f])))
  }
  random(name: string, rand: Rand, bound: number) { return merged(this.each((f, k) => k.random(fieldName(name, f), rand, bound))) }
  sample(rand: Rand, bound: number) { return Object.fromEntries(this.each((f, k) => [f, k.sample(rand, bound)])) }
}
export const record = <const K extends Fields>(fields: K): Kind<ValuesOf<K>> => new RecordKind(fields)

// A tagged union: one of a few cases, each with fields of its own (a payment by card with its last four digits, or in
// cash), encoded as the case's index and every case's fields (<name>.<case>.<field>). A case's fields can only be read in
// `match`, so no law or step reads the fields of a case the value isn't in; there they are left unconstrained, so nothing
// proven depends on them. A runtime value is an object whose `tag` names the case, beside that case's fields:
// {tag: 'card', last4: 4242}.
type Cases = Record<string, Fields>
type CaseValues<C extends Cases> = {[k in keyof C]: ValuesOf<C[k]>}
type MatchCases<C extends Cases, T> = {[k in keyof C]: (fields: ValuesOf<C[k]>) => T}
export class Variant<C extends Cases = Cases, T extends string = 'tag'> {
  constructor(readonly tag: Term, readonly cases: CaseValues<C>, readonly kind: VariantKind<C, T>) {}
  is(k: keyof C & string): Cond { return this.tag.eq(this.kind.index(k)) }
  // One function per case, each given its fields: every case returns a condition, or every case a value of one kind.
  match(cases: MatchCases<C, Cond>): Cond
  match(cases: MatchCases<C, TermLike>): Term
  match<T>(cases: MatchCases<C, T>): T
  match(cases: MatchCases<C, unknown>): unknown {
    const results = this.kind.names.map(k => [k, cases[k]!(this.cases[k]!)] as const)
    if (results.every(([, r]) => r instanceof Cond)) return any(...results.map(([k, r]) => all(this.is(k), r as Cond)))
    // The last case is what's left: the kind's assumption says the index is below the number of cases.
    return results.slice(0, -1).reduceRight<unknown>((acc, [k, r]) => when(this.is(k), r as never, acc as never), results.at(-1)![1])
  }
}
export type VariantWrite<C extends Cases, T extends string = 'tag'> = {[k in keyof C]: {[f in T | keyof C[k]]: f extends T ? k : C[k][f] extends Kind<infer V> ? Writes<V> : never}}[keyof C]
export class VariantKind<C extends Cases, T extends string = 'tag'> extends Kind<Variant<C, T>> {
  readonly names: (keyof C & string)[]
  constructor(readonly cases: C, readonly tagKey: T) {
    super()
    this.names = Object.keys(cases)
    if (this.names.length === 0) throw new Error('a variant has a case')
    plainFields('variant', this.names)
    for (const k of this.names) { plainFields(`variant case ${k}`, Object.keys(cases[k]!)); if (tagKey in cases[k]!) throw new Error(`variant case ${k}: ${tagKey} names the case, not a field`) }
  }
  index(k: string): number {
    const i = this.names.indexOf(k)
    if (i < 0) throw new Error(`${k} is not a case of ${this.names.join(', ')}`)
    return i
  }
  private payload(k: string) { return new RecordKind(this.cases[k]!) }
  private filled(k: string) { return Object.keys(this.cases[k]!).length > 0 }
  private at(name: string, k: string) { return fieldName(name, k) }
  vars(name: string) { composite(name); return [name, ...this.names.filter(k => this.filled(k)).flatMap(k => this.payload(k).vars(this.at(name, k)))] }
  assume(name: string) { return [v(name).lt(this.names.length), ...this.names.filter(k => this.filled(k)).flatMap(k => this.payload(k).assume(this.at(name, k)))] }
  build(name: string, get: (part: string) => Term) {
    return new Variant(get(name), Object.fromEntries(this.names.map(k => [k, this.filled(k) ? this.payload(k).build(this.at(name, k), get) : {}])) as CaseValues<C>, this)
  }
  // The value of a case with these fields (terms, values or runtime values), to compare, match or pass to `when`:
  //   when(held, At.make({tag: 'holding', amount, since: now}), at)
  override invariant(x: Variant<C, T>) { return [x.tag.lt(this.names.length), ...this.names.filter(k => this.filled(k)).flatMap(k => this.payload(k).invariant(x.cases[k] as never))] }
  make(write: VariantWrite<C, T>): Variant<C, T> {
    const parts = this.store('$', write)
    return this.build('$', part => { const t = parts[part]!; return typeof t === 'number' || typeof t === 'bigint' ? lit(t) : t })
  }
  // A Variant of this kind as it is, or {tag: case, ...fields} (fields as values or runtime values): the other cases'
  // fields are written empty.
  store(name: string, value: unknown) {
    if (value instanceof Variant) {
      if (value.kind.names.join() !== this.names.join()) throw new Error(`${name}: a variant of other cases is written`)
      return {[name]: value.tag, ...Object.assign({}, ...this.names.filter(k => this.filled(k)).map(k => this.payload(k).store(this.at(name, k), value.cases[k])))} as Record<string, TermLike>
    }
    const o = value as Record<string, unknown>, k = o?.[this.tagKey]
    if (typeof k !== 'string') throw new Error(`${name}: a variant is written as {${this.tagKey}: case, ...fields}`)
    const {[this.tagKey]: _, ...fields} = o
    return {[name]: this.index(k), ...Object.assign({}, ...this.names.filter(c => this.filled(c)).map(c => this.payload(c).store(this.at(name, c), c === k ? fields : this.payload(c).empty())))} as Record<string, TermLike>
  }
  decode(name: string, vars: Record<string, number>) {
    const k = this.names[vars[name]!]!
    return {[this.tagKey]: k, ...(this.filled(k) ? this.payload(k).decode(this.at(name, k), vars) : {})}
  }
  override usesBigInt() { return this.names.some(k => this.filled(k) && this.payload(k).usesBigInt()) }
  override encodeBig(name: string, raw: Raw): Record<string, bigint> {
    const o = rawObject(name, raw, `an object whose ${this.tagKey} is one of ${this.names.join(', ')}`), k = o[this.tagKey]
    if (typeof k !== 'string' || !this.names.includes(k)) throw new RangeError(`${name}.${this.tagKey} is one of ${this.names.join(', ')}, not ${shown(k)}`)
    const {[this.tagKey]: _, ...fields} = o
    if (!this.filled(k) && Object.keys(fields).length) throw new RangeError(`${name}: the case ${k} has no fields`)
    const zeros = (c: string) => Object.fromEntries(this.payload(c).vars(this.at(name, c)).map(n => [n, 0n]))
    return {[name]: BigInt(this.index(k)), ...Object.assign({}, ...this.names.filter(c => this.filled(c)).map(c => (c === k ? this.payload(c).encodeBig(this.at(name, c), fields) : zeros(c))))}
  }
  override decodeBig(name: string, vars: Record<string, bigint>) {
    const k = this.names[Number(vars[name]!)]!
    return {[this.tagKey]: k, ...(this.filled(k) ? this.payload(k).decodeBig(this.at(name, k), vars) : {})}
  }
  empty() { const k = this.names[0]!; return {[this.tagKey]: k, ...(this.filled(k) ? this.payload(k).empty() : {})} }
  encode(name: string, raw: Raw) {
    const o = rawObject(name, raw, `an object whose ${this.tagKey} is one of ${this.names.join(', ')}`), k = o[this.tagKey]
    if (typeof k !== 'string' || !this.names.includes(k)) throw new RangeError(`${name}.${this.tagKey} is one of ${this.names.join(', ')}, not ${shown(k)}`)
    const {[this.tagKey]: _, ...fields} = o
    if (!this.filled(k) && Object.keys(fields).length) throw new RangeError(`${name}: the case ${k} has no fields`)
    const zeros = (c: string) => Object.fromEntries(this.payload(c).vars(this.at(name, c)).map(n => [n, 0]))
    return {[name]: this.index(k), ...merged(this.names.filter(c => this.filled(c)).map(c => (c === k ? this.payload(c).encode(this.at(name, c), fields) : zeros(c))))}
  }
  random(name: string, rand: Rand, bound: number) {
    const i = rand(this.names.length)
    return {[name]: i, ...merged(this.names.filter(c => this.filled(c)).map(c => this.payload(c).random(this.at(name, c), rand, bound)))}
  }
  sample(rand: Rand, bound: number) { const k = this.names[rand(this.names.length)]!; return {[this.tagKey]: k, ...(this.filled(k) ? this.payload(k).sample(rand, bound) as RawObject : {})} }
}
// The key that names the case in a runtime value is `tag`, or the one given: variant({...}, {tag: 'kind'}).
export function variant<const C extends Cases>(cases: C): VariantKind<C>
export function variant<const C extends Cases, const T extends string>(cases: C, opts: {tag: T}): VariantKind<C, T>
// eslint-disable-next-line @typescript-eslint/no-explicit-any
export function variant(cases: Cases, opts: {tag?: string} = {}): VariantKind<any, any> {
  if (opts.tag !== undefined && !/^[A-Za-z_][A-Za-z0-9_]*$/.test(opts.tag)) throw new Error(`variant: ${opts.tag} is not a plain key`)
  return new VariantKind(cases, opts.tag ?? 'tag')
}

// A string, encoded as its interned name, its length and one bit per pattern the kind declares (`like`, Cedar's glob:
// `*` any run of characters, `\*` a star): all computed from the string itself when the input is encoded, so the bits
// are the string's, not an answer someone supplies. Names come from one table per process, the empty string 0; a law
// compares strings by name. Equal strings have equal lengths and pattern bits, and `eq` says so, with a literal or with
// another string, so a law may reason from either. (Names are this process's: state that keeps them across processes
// keeps `interned()` with them, and `intern.load` restores it before any rule is built.)
const internTable = new Map<string, number>([['', 0]])
// The strings rules and laws name as literals (what random draws favor).
const literals = new Set<string>([''])
const literal = (text: string): number => (literals.add(text), intern(text))
export const intern = Object.assign((text: string): number => {
  let id = internTable.get(text)
  if (id === undefined) internTable.set(text, (id = internTable.size))
  return id
}, {load(entries: [string, number][]) { for (const [text, id] of entries) { if (internTable.has(text) && internTable.get(text) !== id) throw new Error(`"${text}" is interned as ${internTable.get(text)} already`); internTable.set(text, id) } }})
export const interned = (): [string, number][] => [...internTable]
export const globMatch = (pattern: string, text: string): boolean => {
  const parts: string[][] = [[]]
  for (let i = 0; i < pattern.length; i++) {
    if (pattern[i] === '\\' && pattern[i + 1] === '*') { parts.at(-1)!.push('*'); i++ } else if (pattern[i] === '*') parts.push([]); else parts.at(-1)!.push(pattern[i]!)
  }
  const lits = parts.map(p => p.join(''))
  if (lits.length === 1) return text === lits[0]
  if (!text.startsWith(lits[0]!) || !text.endsWith(lits.at(-1)!) || text.length < lits[0]!.length + lits.at(-1)!.length) return false
  let at = lits[0]!.length
  const end = text.length - lits.at(-1)!.length
  for (const lit of lits.slice(1, -1)) { const i = text.indexOf(lit, at); if (i < 0 || i + lit.length > end) return false; at = i + lit.length }
  return true
}
export class Str {
  constructor(readonly id: Term, readonly length: Term, private readonly bits: ReadonlyMap<string, Term>) {}
  get patterns(): string[] { return [...this.bits.keys()] }
  // This string where c holds, else `other` (the patterns both declare).
  choose(c: Cond, other: Str): Str { return new Str(when(c, this.id, other.id), when(c, this.length, other.length), new Map([...this.bits].filter(([p]) => other.bits.has(p)).map(([p, b]) => [p, when(c, b, other.bits.get(p)!)]))) }
  // A literal as a string value with this one's patterns (each bit as the literal matches it).
  literal(text: string): Str { return new Str(lit(literal(text)), lit(text.length), new Map([...this.bits.keys()].map(p => [p, lit(globMatch(p, text) ? 1 : 0)]))) }
  // The string matches `pattern`, one the kind declared.
  like(pattern: string): Cond {
    const b = this.bits.get(pattern)
    if (!b) throw new Error(`like("${pattern}"): declare the pattern on the kind (str({like: [...]})); declared: ${[...this.bits.keys()].join(', ') || 'none'}`)
    return b.eq(1)
  }
  get isEmpty(): Cond { return this.id.eq(0) }
  // A declared pattern's bit (0 or 1).
  bit(pattern: string): Term { const b = this.bits.get(pattern); if (!b) throw new Error(`no pattern "${pattern}" on this string`); return b }
  eq(b: Str | string): Cond {
    if (typeof b === 'string') return all(this.id.eq(literal(b)), this.length.eq(b.length), ...[...this.bits].map(([p, bit]) => bit.eq(globMatch(p, b) ? 1 : 0)))
    return all(this.id.eq(b.id), this.length.eq(b.length), ...[...this.bits].filter(([p]) => b.bits.has(p)).map(([p, bit]) => bit.eq(b.bits.get(p)!)))
  }
  ne(b: Str | string): Cond { return typeof b === 'string' ? this.id.ne(literal(b)) : this.id.ne(b.id) }
}
class StrKind extends Kind<Str> {
  constructor(readonly patterns: readonly string[], readonly maxLength?: number) { super() }
  private bit(name: string, i: number) { return `${name}$like${i}` }
  vars(name: string) { return [name, `${name}$len`, ...this.patterns.map((_, i) => this.bit(name, i))] }
  assume(name: string) {
    return [v(name).eq(0).iff(v(`${name}$len`).eq(0)), ...(this.maxLength === undefined ? [] : [v(`${name}$len`).atMost(this.maxLength)]),
      ...this.patterns.map((p, i) => (p.replaceAll('\\*', '').includes('*') ? v(this.bit(name, i)).atMost(1) : v(this.bit(name, i)).eq(1).iff(v(name).eq(literal(p.replaceAll('\\*', '*'))))))]
  }
  build(name: string, get: (part: string) => Term) { return new Str(get(name), get(`${name}$len`), new Map(this.patterns.map((p, i) => [p, get(this.bit(name, i))]))) }
  store(name: string, value: unknown) {
    if (typeof value === 'string') return {[name]: literal(value), [`${name}$len`]: value.length, ...Object.fromEntries(this.patterns.map((p, i) => [this.bit(name, i), globMatch(p, value) ? 1 : 0]))}
    const t = value as Str
    return {[name]: t.id, [`${name}$len`]: t.length, ...Object.fromEntries(this.patterns.map((p, i) => [this.bit(name, i), t.bit(p)]))}
  }
  decode(name: string, vars: Record<string, number>) { const id = vars[name]!; for (const [text, n] of internTable) if (n === id) return text; throw new Error(`${name}: no string is interned as ${id}`) }
  empty() { return '' }
  encode(name: string, raw: Raw) {
    if (typeof raw !== 'string') throw new RangeError(`${name} must be a string, not ${shown(raw)}`)
    if (this.maxLength !== undefined && raw.length > this.maxLength) throw new RangeError(`${name} is at most ${this.maxLength} characters`)
    return {[name]: intern(raw), [`${name}$len`]: raw.length, ...Object.fromEntries(this.patterns.map((p, i) => [this.bit(name, i), globMatch(p, raw) ? 1 : 0]))}
  }
  // Strings drawn so each pattern matches some of them (the patterns with their stars filled), every string named
  // as a literal (what the rule and its laws compare with), and short strings over their characters.
  random(name: string, rand: Rand, bound: number) { return this.encode(name, this.sample(rand, bound)) }
  sample(rand: Rand, bound: number) {
    const chars = [...new Set(['a', 'b', ...Array.from(this.patterns.join('').replaceAll('*', ''))])]
    const pool = [...this.patterns.flatMap(p => [p.replaceAll('*', ''), p.replaceAll('*', chars[rand(chars.length)]!)]), ...literals]
    const text = rand(2) === 0 ? pool[rand(pool.length)]! : Array.from({length: rand(Math.min(bound, 4) + 1)}, () => chars[rand(chars.length)]!).join('')
    return this.maxLength === undefined ? text : text.slice(0, this.maxLength)
  }
}
export const str = (opts: {like?: readonly string[], maxLength?: number} = {}): Kind<Str> => new StrKind(opts.like ?? [], opts.maxLength)

// A signed integer, encoded as two naturals (the value and `<name>$neg`): at most one nonzero when encoded.
class IntKind extends Kind<Int> {
  vars(name: string) { return [name, `${name}$neg`] }
  assume() { return [] }
  build(name: string, get: (part: string) => Term) { return new Int(get(name), get(`${name}$neg`)) }
  store(name: string, value: unknown) { const i = normal(Int.of(value as IntLike)); return {[name]: i.pos, [`${name}$neg`]: i.neg} }
  decode(name: string, vars: Record<string, number>) { return vars[name]! - vars[`${name}$neg`]! }
  empty() { return 0 }
  encode(name: string, raw: Raw) {
    if (typeof raw !== 'number' || !Number.isSafeInteger(raw)) throw new RangeError(`${name} must be an integer, not ${shown(raw)}`)
    return {[name]: Math.max(raw, 0), [`${name}$neg`]: Math.max(-raw, 0)}
  }
  random(name: string, rand: Rand, bound: number) { const x = rand(2 * bound + 1) - bound; return {[name]: Math.max(x, 0), [`${name}$neg`]: Math.max(-x, 0)} }
  sample(rand: Rand, bound: number) { return rand(2 * bound + 1) - bound }
}
export const int: Kind<Int> = new IntKind()
// A decimal with `places` places (0 to 38), encoded as its integer count of 10^-places: given as a number or a string
// ("12.50"), or as exact scaled minor units when `{repr: 'bigint'}`. For 0..8 places the default runtime representation
// is JS `number` (backwards-compatible); for 9..38 places the default is exact canonical decimal `string` backed by
// `bigint` arithmetic. By default inputs needing more than `places` decimal places throw RangeError; `{round: 'half-even'}`
// rounds from the shortest round-trip decimal string using exact digit-level half-even rounding.
export type DecimalRound = 'half-even'
export type DecimalOptions<R extends DecimalRepr = DecimalRepr> = {readonly round?: DecimalRound, readonly repr?: R}
type SmallPlaces = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8
type BigPlaces = 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38
class DecimalKind<R extends DecimalRepr = DecimalRepr> extends Kind<Decimal<R>> {
  constructor(readonly places: number, readonly round?: DecimalRound, readonly repr: R = (places <= 8 ? 'number' : 'string') as R) { super() }
  vars(name: string) { return [name, `${name}$neg`] }
  assume() { return [] }
  build(name: string, get: (part: string) => Term) { return new Decimal<R>(new Int(get(name), get(`${name}$neg`)), this.places, this.repr) }
  override usesBigInt(): boolean { return this.places > 8 || this.repr !== 'number' }
  store(name: string, value: unknown) {
    if (this.repr === 'bigint' && typeof value === 'bigint') {
      const i = normal(Int.of(value))
      return {[name]: i.pos, [`${name}$neg`]: i.neg}
    }
    const i = normal(typeof value === 'string'
      ? Int.of(this.round === 'half-even' ? scaleDecimalHalfEvenBig(value, this.places, name) : scaleDecimalBig(value, this.places, `a decimal (${name})`))
      : new Decimal(Int.of(0), this.places, this.repr).lift(value as DecimalLike))
    return {[name]: i.pos, [`${name}$neg`]: i.neg}
  }
  decode(name: string, vars: Record<string, number>): Raw {
    if (this.repr === 'bigint') return BigInt(vars[name]!) - BigInt(vars[`${name}$neg`]!)
    if (this.repr === 'string') return formatDecimalBig(BigInt(vars[name]!) - BigInt(vars[`${name}$neg`]!), this.places)
    return (vars[name]! - vars[`${name}$neg`]!) / 10 ** this.places
  }
  override decodeBig(name: string, vars: Record<string, bigint>): Raw {
    const diff = vars[name]! - vars[`${name}$neg`]!
    if (this.repr === 'bigint') return diff
    if (this.repr === 'string') return formatDecimalBig(diff, this.places)
    return Number(diff) / 10 ** this.places
  }
  empty(): Raw { return this.repr === 'bigint' ? 0n : this.repr === 'string' ? '0' : 0 }
  override encodeBig(name: string, raw: Raw): Record<string, bigint> {
    if (this.repr === 'bigint') {
      if (typeof raw !== 'bigint') throw new RangeError(`${name} must be a bigint, not ${shown(raw)}`)
      return {[name]: raw >= 0n ? raw : 0n, [`${name}$neg`]: raw < 0n ? -raw : 0n}
    }
    if (typeof raw !== 'number' && typeof raw !== 'string') throw new RangeError(`${name} must be a decimal, not ${shown(raw)}`)
    const x = this.round === 'half-even' ? scaleDecimalHalfEvenBig(raw, this.places, name) : scaleDecimalBig(raw, this.places, `a decimal (${name})`)
    return {[name]: x >= 0n ? x : 0n, [`${name}$neg`]: x < 0n ? -x : 0n}
  }
  encode(name: string, raw: Raw) {
    if (this.repr === 'number') {
      if (typeof raw !== 'number' && typeof raw !== 'string') throw new RangeError(`${name} must be a decimal, not ${shown(raw)}`)
      const x = this.round === 'half-even' ? scaleDecimalHalfEven(raw, this.places, name) : scaledOf(raw, this.places, `a decimal (${name})`)
      return {[name]: Math.max(x, 0), [`${name}$neg`]: Math.max(-x, 0)}
    }
    const big = this.encodeBig(name, raw)
    const p = big[name]!, n = big[`${name}$neg`]!
    if (p > SAFE_BIG || n > SAFE_BIG) throw new RangeError(`${shown(raw)} exceeds safe integer range; use encodeBig`)
    return {[name]: Number(p), [`${name}$neg`]: Number(n)}
  }
  random(name: string, rand: Rand, bound: number) { return new IntKind().random(name, rand, bound) }
  sample(rand: Rand, bound: number): Raw {
    if (this.repr === 'bigint' || this.repr === 'string') {
      const unit = 10n ** BigInt(this.places)
      const whole = BigInt(rand(2 * bound + 1) - bound)
      const frac = this.places === 0 ? 0n : BigInt(rand(10 ** Math.min(this.places, 6)))
      const val = whole * unit + (whole < 0n ? -frac : frac)
      return this.repr === 'bigint' ? val : formatDecimalBig(val, this.places)
    }
    const scale = 10 ** this.places
    const span = 2 * bound * scale + 1
    if (span <= 0x7fffffff) return (rand(span) - bound * scale) / scale
    const whole = rand(2 * bound + 1) - bound
    const frac = rand(scale)
    return (whole * scale + (whole < 0 ? -frac : frac)) / scale
  }
}
export function decimal<R extends DecimalRepr>(places: number, opts: {readonly round?: DecimalRound, readonly repr: R}): Kind<Decimal<R>>
export function decimal(places: SmallPlaces, opts?: {readonly round?: DecimalRound}): Kind<Decimal<'number'>>
export function decimal(places: BigPlaces, opts?: {readonly round?: DecimalRound}): Kind<Decimal<'string'>>
export function decimal(places: number, opts?: DecimalOptions): Kind<Decimal>
export function decimal(places: number, opts?: DecimalOptions): Kind<Decimal> {
  if (!Number.isInteger(places) || places < 0 || places > 38) throw new RangeError('a decimal has 0 to 38 places')
  if (opts?.round !== undefined && opts.round !== 'half-even') throw new RangeError(`unknown decimal rounding mode: ${String(opts.round)}`)
  if (opts?.repr !== undefined && opts.repr !== 'number' && opts.repr !== 'string' && opts.repr !== 'bigint') throw new RangeError(`unknown decimal representation: ${String(opts.repr)}`)
  const repr: DecimalRepr = opts?.repr ?? (places <= 8 ? 'number' : 'string')
  if (repr === 'number' && places > 8) throw new RangeError(`decimal(${places}) exceeds safe JS number precision; use repr: 'string' (default) or repr: 'bigint'`)
  return new DecimalKind(places, opts?.round, repr)
}

// --- maps, laws, relations ------------------------------------------------------------------------------------------

// (`concrete`: the write's values as crossCheck reads them, beside the expressions.)
export type MapWrite = {readonly map: string, readonly key: E, readonly value: E, readonly concrete?: {key?: number, value?: number}}
  | {readonly map: string, readonly each: string, readonly value: E, readonly concrete?: {at: (key: Term) => TermLike}}
let boundCounter = 0
// A condition at every key: only as a whole flag (`flags: ({...}) => ({covered: everyKey(k => ...)})`), the key read
// only as a map's key. The kernel closes it (instances where it holds, a witness where it fails). With two parameters
// or more, at every two keys or more (`everyKey((i, j) => i.lt(j).implies(At.at(i).atMost(At.at(j))))`): each key read
// on its own, and compared with another only plainly (i < j, i <= j, i = j); the runtimes decide it on every tuple of
// a few keys per breakpoint, so it costs the square of the cells (the cube, over three keys).
export const everyKey = (f: (key: Term, key2: Term, key3: Term) => Cond): Cond => {
  const names = Array.from({length: Math.max(1, f.length)}, () => binder('k', ++boundCounter)), g = f as (...ks: Term[]) => Cond
  const ok = (picked: Term[]): boolean | undefined => (picked.length === names.length ? g(...picked).ok : everyOk(scope?.keys, k => ok([...picked, keyTerm(k)])))
  return new Cond({op: 'all', key: names[0]!, ...(names.length > 1 ? {keys: names.slice(1)} : {}), c: g(...names.map(v)).c}, ok([]))
}
// A least key's definition (Rule.least): the keys it ranges over, and what it is least by, part by part.
export type LeastDef = {where: (key: Term) => Cond, by: (key: Term) => (IntLike | {desc: IntLike})[]}
// A part of a least key's order compared the other way (the greatest first).
export const desc = (t: IntLike): {desc: IntLike} => ({desc: t})
// Some key where f holds, in a law or a step law's conclusion (¬∀k. ¬f(k)): proven through a witness, a term naming the
// key, given here or found by the prover among a few candidates (kernel/prove.ts).
export const someKey = (f: (key: Term) => Cond, witness?: TermLike): Cond => {
  const key = binder('s', ++boundCounter)
  const none = everyOk(scope?.keys, k => f(keyTerm(k)).not().ok)
  return new Cond({op: 'not', x: {op: 'all', key, c: f(v(key)).not().c, ...(witness === undefined ? {} : {witness: termOf(witness)})}}, none === undefined ? undefined : !none)
}
// There exists a value of `kind` (nat by default; int, bool, upTo(k)...) where f holds (core/exists.ts): in a law,
// "∃ x. f(x)" wherever it reads so (under no not), proven through a witness the prover finds (a term of the state, or
// a ghost: a value carried along the run, from the start and through each step) or the one given: a value of the kind
// over the state (a term witness), or {start, step}, a ghost (start over the params, step over the witness before and
// the step's own values: the request, the state before, the flags). In the assumption (over the request and the
// params) or a precondition (over the params), a value the request or the params bring along: the runtimes find it
// (encodeInput, encodeParams) where it is one natural or integer f reads linearly.
export type ExistsWitness<V> = V | number | {start: V | number, step: (before: V, env: never) => V | number}
// An existential a condition carries: its naturals, its body over them, whether it reads as "there exists", the
// witness given.
type Bound = {vars: string[], body: C, pos: boolean, terms?: Record<string, E>, start?: Record<string, E>, step?: (env: Record<string, unknown>) => Record<string, E>}
export function exists(f: (x: Term) => Cond, witness?: ExistsWitness<Term>): Cond
export function exists<V>(kind: Kind<V>, f: (x: V) => Cond, witness?: ExistsWitness<V>): Cond
export function exists(a: unknown, b?: unknown, c?: unknown): Cond {
  const [kind, f, w] = (a instanceof Kind ? [a, b, c] : [nat, a, b]) as [Kind<unknown>, (x: unknown) => Cond, unknown]
  const name = binder('some', ++boundCounter), value = kind.value(name), body = all(...kind.assume(name), f(value))
  const store = (x: unknown): Record<string, E> => Object.fromEntries(Object.entries(kind.store(name, x)).map(([n, t]) => [n, termOf(t)]))
  const ghost = typeof w === 'object' && w !== null && 'step' in w && 'start' in w && typeof (w as {step: unknown}).step === 'function'
  const given = w === undefined ? {} : ghost
    ? {start: store((w as {start: unknown}).start), step: (env: Record<string, unknown>) => store((w as {step: (b: unknown, e: never) => unknown}).step(value, env as never))}
    : {terms: store(w)}
  return new Cond(body.c, undefined, [...(body.ex ?? []), {vars: kind.vars(name), body: body.c, pos: true, ...given}])
}
// A condition's existentials pulled out before it (each reading as "there exists"), their naturals renamed `${prefix}0`,
// `${prefix}1`, ... (an integer's second part keeping $neg), so a machine built again names them alike.
function pulledOut(cs: Cond[], what: string, prefix?: string): {cs: C[], vars: string[], bodies: {vars: string[], body: C}[]} {
  const bs = cs.flatMap(c => c.ex ?? [])
  if (bs.some(b => !b.pos)) throw new Error(`${what}: exists(...) under a not (or on the left of implies) says "for every value"; state it as a law about every value of a param instead`)
  const ren: Record<string, E> = {}
  if (prefix !== undefined) bs.forEach((b, i) => b.vars.forEach(n => { ren[n] = {op: 'var', name: n.endsWith('$neg') ? `${prefix}${i}$neg` : `${prefix}${i}`} }))
  const r = (c: C) => (prefix === undefined ? c : substVars(c, ren))
  const vars = bs.flatMap(b => b.vars.map(n => (prefix === undefined ? n : (ren[n] as {name: string}).name)))
  const out = cs.map(c => r(c.c)), stray = out.flatMap(c => namesIn(c)).filter(n => n.startsWith('?some') && !vars.includes(n) && !/^some\$[ap]\d/.test(n))
  if (stray.length) throw new Error(`${what}: ${stray[0]} is bound by an exists(...) whose condition was taken apart; keep it whole (and, or, not, implies)`)
  return {cs: out, vars, bodies: bs.map(b => ({vars: b.vars.map(n => (prefix === undefined ? n : (ren[n] as {name: string}).name)), body: r(b.body)}))}
}
// --- sums over a map's keys ------------------------------------------------------------------------------------------
// M.sum() is the sum of M's cells over every key; M.sum(cell => ...) the sum of a term of the cell (a count where a
// condition holds: when(c, 1, 0); a record map's field where another field says so). It reads as a state variable
// (sum$M, or sum$M$<id> for a term) that the kernel keeps exact (kernel.ts's sumMachine, Sums.lean): every map the term
// reads starts where the term is 0, so the sum starts at 0 and each step moves it by the term's change at the keys it
// writes. The name is the sum's: the same term over the same map is the same variable in every rule.
const sumDecls = new Map<string, Sum>()
export const declaredSum = (name: string): Sum | undefined => sumDecls.get(name)
const fnv = (text: string): string => { let h = 0x811c9dc5; for (let i = 0; i < text.length; i++) h = Math.imul(h ^ text.charCodeAt(i), 0x01000193) >>> 0; return h.toString(36) }
function sumOver(map: string, at: (key: Term) => TermLike, plain: boolean): Term {
  const placeholder = internalName('?sumKey', 'k$sum$')
  const probe = termOf(at(v(placeholder)))
  // Hash the old spelling, never the private token; the actual substitution
  // still distinguishes a same-spelled free user parameter.
  const legacyProbe = substVarsE(probe, {[placeholder]: {op: 'var', name: 'k$sum$'}})
  const id = plain ? `sum$${map}` : `sum$${map}$${fnv(JSON.stringify(legacyProbe))}`, key = `${id}$k`
  const term = substVarsE(probe, {[placeholder]: generatedVariable(key)}), had = sumDecls.get(id)
  if (had && JSON.stringify(had.term) !== JSON.stringify(term)) throw new Error(`${id}: two sums by one name`)
  sumDecls.set(id, {key, term})
  return new Term(generatedVariable(id), scope?.vars[id])
}
// A sum over every key of a term given at a key (core/covering.ts's candidates), under sumOver's names: its variable.
const sumOfTerm = (map: string, at: (key: E) => E, plain: boolean): string => (sumOver(map, key => new Term(at(key.e)), plain).e as {name: string}).name
// The sums a set of terms reads (by name), declared.
export const sumsIn = (ts: unknown[], more: Iterable<string> = []): Record<string, Sum> | undefined => {
  if (!sumDecls.size) return undefined
  // (a sum read after the step, primed, is the sum's too)
  const names = new Set([...more, ...[...JSON.stringify(ts).matchAll(/"op":"var","name":"(sum\$[^"]+)"/g)].map(x2 => x2[1]!.replace(/'$/, ''))].filter(n => sumDecls.has(n)))
  return names.size ? Object.fromEntries([...names].sort().map(n => [n, sumDecls.get(n)!])) : undefined
}
function withSumResets(m: Machine, sums: Record<string, Sum> | undefined): Record<string, Sum> | undefined {
  if (!sums) return undefined
  return Object.fromEntries(Object.entries(sums).map(([name, sum]) => {
    if (sum.reset !== undefined) return [name, sum]
    const reset = extractSumReset(m, sum, name)
    return [name, reset ? {...sum, reset} : sum]
  }))
}

// A map from naturals to naturals, every cell starting at `init`. One write per map per step.
export class MapRef {
  private readonly cells: Scope['maps'][string] | undefined
  constructor(readonly name: string, readonly init: number) { this.cells = scope?.maps[name] }
  // (a string key is its interned id, as a map keyed by strings holds it)
  at(key0: TermLike | Str): Term { const key = key0 instanceof Str ? key0.id : key0, k = valOf(key); return new Term({op: 'get', map: this.name, key: termOf(key)}, this.cells && k !== undefined ? this.cells.cells.get(k) ?? this.cells.dflt : undefined) }
  set(key: TermLike, value: TermLike): MapWrite { return {map: this.name, key: termOf(key), value: termOf(value), concrete: {key: valOf(key), value: valOf(value)}} }
  // key's cell plus `by` where `c` holds (the counter every cap keeps).
  bump(key: TermLike, c: Cond = yes, by: TermLike = 1): MapWrite { return this.set(key, when(c, this.at(key).plus(by), this.at(key))) }
  // Every key at once: the value at each key, the key read only as a map's key (Other.at(k)).
  each(f: (key: Term) => TermLike): MapWrite { const each = binder('k', ++boundCounter); return {map: this.name, each, value: termOf(f(v(each))), concrete: {at: f}} }
  // As a set (cells 0 or 1): a member, and, as whole flags, every member of this one in another, none shared, the same.
  has(key: TermLike): Cond { return this.at(key).atLeast(1) }
  subsetOf(other: MapRef): Cond { return everyKey(k => this.at(k).atMost(other.at(k))) }
  disjointFrom(other: MapRef): Cond { return everyKey(k => this.at(k).plus(other.at(k)).atMost(1)) }
  sameAs(other: MapRef): Cond { return everyKey(k => this.at(k).eq(other.at(k))) }
  // Over a universe of n names (keys 0 .. n − 1): every key past it holds 0 (a law, or a whole flag for a set a request
  // carries), and the set's size, the sum of its cells there (exact, given `within`).
  within(n: number): Cond { naturalConst(n); return everyKey(k => k.atLeast(n).implies(this.at(k).eq(0))) }
  sizeBelow(n: number): Term { naturalConst(n); return sum(0, ...Array.from({length: n}, (_, key) => this.at(key))) }
  // The sum over every key of the cells, or of a term of the cell (the map starts where it is 0): exact, unbounded.
  sum(of?: (cell: Term) => TermLike): Term { return sumOver(this.name, key => (of ? of(this.at(key)) : this.at(key)), !of) }
}

// A relation over sorts (`.relations({route: ['Node', 'Node', 'Node']})`): a set of tuples, a map keyed by tuples
// (core/machine.ts's tup), each cell 0 or 1. The kernel compares two tuples part by part, never by arithmetic, so the
// laws over relations are EPR's (the protocols' laws, as Ivy and mypyvy state them). One write per relation per step:
// a tuple added or removed, or the relation after the step as a set comprehension (`each`, or `union`), which writes
// many tuples at once.
export class RelRef {
  constructor(readonly name: string, readonly sorts: readonly string[]) {}
  private key(xs: TermLike[]): E {
    if (xs.length !== this.sorts.length) throw new Error(`${this.name} relates ${this.sorts.length} (${this.sorts.join(', ')}), not ${xs.length}`)
    return xs.length === 1 ? termOf(xs[0]!) : tuple(xs.map(termOf))
  }
  // The cell at a tuple (0 or 1), and whether the tuple is in the relation.
  at(...xs: TermLike[]): Term { return new Term({op: 'get', map: this.name, key: this.key(xs)}) }
  has(...xs: TermLike[]): Cond { return this.at(...xs).atLeast(1) }
  // The relation after the step: each tuple in it where f holds (its parts as f reads them).
  each(f: (...xs: Term[]) => Cond): MapWrite {
    const each = binder('k', ++boundCounter), n = this.sorts.length, k = v(each)
    const parts = n === 1 ? [k] : Array.from({length: n}, (_, i) => new Term(part(k.e, i, n)))
    return {map: this.name, each, value: when(f(...parts), 1, 0).e}
  }
  // The relation with the tuples where f holds added; with one tuple added or removed where c holds.
  union(f: (...xs: Term[]) => Cond): MapWrite { return this.each((...xs) => this.has(...xs).or(f(...xs))) }
  add(xs: TermLike[], c: Cond = yes): MapWrite { const key = this.key(xs); return {map: this.name, key, value: when(c, 1, new Term({op: 'get', map: this.name, key})).e} }
  remove(xs: TermLike[], c: Cond = yes): MapWrite { const key = this.key(xs); return {map: this.name, key, value: when(c, 0, new Term({op: 'get', map: this.name, key})).e} }
}

// A list: a map's positions 0 .. len − 1 and its length (the state variable <name>_len), every cell past the end 0
// (`within`, a law). An operation is a write at every key (positions shift: the key read at k ∸ 1 or k + 1, which the
// runtimes decide on breakpoints) and a new length; `apply` takes several, the first whose condition holds.
export type ListOp = {readonly when: Cond, readonly at: (k: Term) => TermLike, readonly len: TermLike}
export class ListRef {
  private readonly cells: Scope['maps'][string] | undefined
  constructor(readonly name: string, readonly len: Term) { this.cells = scope?.maps[name] }
  at(i: TermLike): Term { const k = valOf(i); return new Term({op: 'get', map: this.name, key: termOf(i)}, this.cells && k !== undefined ? this.cells.cells.get(k) ?? this.cells.dflt : undefined) }
  // Conditions: x at some position; each position below the next.
  has(x: TermLike): Cond { return everyKey(k => k.lt(this.len).implies(this.at(k).ne(x))).not() }
  sorted(): Cond { return everyKey(k => k.plus(1).lt(this.len).implies(this.at(k).lt(this.at(k.plus(1))))) }
  // Operations.
  push(x: TermLike, when: Cond = yes): ListOp { return {when, at: k => when_(k.eq(this.len), x, this.at(k)), len: this.len.plus(1)} }
  pop(when: Cond = yes): ListOp { return {when, at: k => when_(k.plus(1).eq(this.len), 0, this.at(k)), len: this.len.minus(1)} }
  set(i: TermLike, x: TermLike, when: Cond = yes): ListOp { return {when, at: k => when_(k.eq(i), x, this.at(k)), len: this.len} }
  insertAt(i: TermLike, x: TermLike, when: Cond = yes): ListOp { return {when, at: k => when_(k.lt(i), this.at(k), when_(k.eq(i), x, this.at(k.minus(1)))), len: this.len.plus(1)} }
  removeAt(i: TermLike, when: Cond = yes): ListOp { return {when, at: k => when_(k.lt(i), this.at(k), this.at(k.plus(1))), len: this.len.minus(1)} }
  // The updates for the step: the first operation whose condition holds, else the list as it was.
  apply(...ops: ListOp[]): Record<string, TermLike | MapWrite> {
    const each = binder('k', ++boundCounter)
    const at = (k: Term) => ops.reduceRight<Term>((acc, op) => when_(op.when, op.at(k), acc), this.at(k))
    const len = ops.reduceRight<Term>((acc, op) => when_(op.when, op.len, acc), this.len)
    return {[this.name]: {map: this.name, each, value: at(v(each)).e, concrete: {at}}, [`${this.name}_len`]: len}
  }
  // Laws: nothing past the end; positions strictly increasing (so no name twice), as one law about every two keys.
  within(): Forall { return forall(k => this.len.atMost(k).implies(this.at(k).eq(0))) }
  increasing(): Forall { return forall((i, j) => i.lt(j).and(j.lt(this.len)).implies(this.at(i).lt(this.at(j)))) }
}
// A sequence of naturals as positions and a length (a path's segments, as interned names): `at(i)` its value at i,
// `len` its length. Comparing two is a condition about every position below a length (the array property fragment,
// decidable), so a law about prefixes needs no induction. One a request carries (`carriesSeq`), or a row of a table of
// them (`carriesSeqs`), its positions read from its row's offset in the table's one map.
export class SeqRef {
  constructor(private readonly map: MapRef, readonly len: Term, private readonly base?: Term) {}
  at(i: TermLike): Term { return this.map.at(!this.base ? i : typeof i === 'number' || typeof i === 'bigint' ? this.base.plus(i) : i.plus(this.base)) }
  // The same values at every position below `upTo` (both have them).
  private agree(o: SeqRef, upTo: Term): Cond { return everyKey(k => k.lt(upTo).implies(this.at(k).eq(o.at(k)))) }
  // This one is where o starts; o is where this one starts; the same; o followed by `by` more; x at some position.
  prefixOf(o: SeqRef): Cond { return this.len.atMost(o.len).and(this.agree(o, this.len)) }
  startsWith(o: SeqRef): Cond { return o.prefixOf(this) }
  equals(o: SeqRef): Cond { return this.len.eq(o.len).and(this.agree(o, this.len)) }
  extends(o: SeqRef, by: TermLike): Cond { return o.prefixOf(this).and(this.len.eq(o.len.plus(by))) }
  has(x: TermLike): Cond { return everyKey(k => k.lt(this.len).implies(this.at(k).ne(x))).not() }
}
// A table of sequences a request carries (each grant's path, say): `row(r)` is row r's sequence, `rows` how many. Rows
// are read by their number as a map's key, so a condition about every row reads a row only there (`everyBelow(T.rows,
// r => ...)`).
export class SeqTable {
  constructor(readonly name: string, readonly rows: Term) {}
  row(r: TermLike): SeqRef { return new SeqRef(new MapRef(this.name, 0), new MapRef(`${this.name}_len`, 0).at(r), new MapRef(`${this.name}_base`, 0).at(r)) }
}
// f at every key below n: what bookkeeping a request carries meets, row by row (where each grant went, say).
export const everyBelow = (n: TermLike, f: (key: Term) => Cond): Cond => everyKey(k => k.lt(n).implies(f(k)))

// Explicit finite-domain opt-in. The guard, not the label, carries its semantics.
// A size is over immutable params; the kernel validates that when it scopes the rule.
// Unlike everyBelow's legacy breakpoint route, every/some enumerate every element.
export function sizedSort(name: string, size: TermLike) {
  if (!name) throw new Error('a sized sort needs a name')
  const below = termOf(size)
  const every = (f: (key: Term) => Cond): Cond => {
    const key = binder('k', ++boundCounter)
    const body = f(v(key))
    if (body.ex?.length || hasAll(body.c)) throw new Error('a finite sort body must be unquantified in this slice')
    const c: C = {op: 'all', key, finite: name, c: {op: 'or', xs: [{op: 'not', x: {op: '<', a: v(key).e, b: below}}, body.c]}}
    const n = valOf(size)
    if (n !== undefined) naturalConst(n)
    checkWall('finite sort enumeration')
    let ok: boolean | undefined = n === undefined ? undefined : true
    if (n !== undefined) for (let k = 0; k < n; k++) {
      if ((k & 255) === 0) checkWall('finite sort enumeration')
      const holds = f(keyTerm(k)).ok
      if (holds === false) { ok = false; break }
      if (holds === undefined) ok = undefined
    }
    return new Cond(c, ok)
  }
  return {name, size: new Term(below, valOf(size)), has: (key: TermLike) => new Term(termOf(key), valOf(key)).lt(size),
    every, some: (f: (key: Term) => Cond) => every(k => f(k).not()).not()}
}
const when_ = (c: Cond, then: TermLike, otherwise: TermLike): Term => new Term({op: 'if', c: c.c, then: termOf(then), else: termOf(otherwise)}, c.ok === undefined ? undefined : valOf(c.ok ? then : otherwise))

// Writes to the maps a map or a list of a kind is kept in (one per variable of the kind), as the step returns them under
// the map's own name.
export type PartsWrite = {readonly parts: Record<string, MapWrite>}
const isPartsWrite = (u: unknown): u is PartsWrite => typeof u === 'object' && u !== null && 'parts' in u
// The parts of a value written at a cell, by the names of the maps they go to.
const partsOf = (kind: Kind<unknown>, name: string, value: unknown): Record<string, TermLike> => kind.store(name, value)

// A map whose cells hold values of a kind (a record, a variant, a choice...): one map per variable of the kind
// (<name>.<field>, and the case's index as <name> for a variant), every cell starting at the kind's value given by
// `from`. `at(k)` is the value at k, read as the kind's value is; `set` and `each` write whole values.
//   .maps({Acct: record({limit: nat, blocked: bool}).from({limit: 0, blocked: false})})
//   .step(({who, Acct}) => ({Acct: Acct.set(who, {limit: 10, blocked: false})}))
export class CellsRef<V> {
  constructor(readonly name: string, readonly kind: Kind<V>, private readonly map: (part: string) => MapRef) {}
  at(key: TermLike | Str): V { return this.kind.build(this.name, part => this.map(part).at(key)) }
  set(key: TermLike, value: Writes<V>): PartsWrite {
    const parts = partsOf(this.kind, this.name, value)
    return {parts: Object.fromEntries(this.kind.vars(this.name).map(part => [part, this.map(part).set(key, parts[part]!)]))}
  }
  // Every key at once (the key read only as a map's key).
  each(f: (key: Term) => Writes<V>): PartsWrite {
    return {parts: Object.fromEntries(this.kind.vars(this.name).map(part => [part, this.map(part).each(k => partsOf(this.kind, this.name, f(k))[part]!)]))}
  }
  // The sum over every key of a term of the value there (the start value's term is 0): Refunds.sum(r => when(r.ok, r.amount, 0)).
  sum(of: (value: V) => TermLike): Term { return sumOver(this.name, key => of(this.at(key)), false) }
}

// A list whose items are values of a kind: one list per variable of the kind, all of one length <name>_len, each cell
// past the end 0 (the kind's empty value, for every kind). The same operations as a list of names, each taking a whole
// value; `apply` takes several, the first whose condition holds.
export type ItemsOp = {readonly when: Cond, readonly parts: Record<string, ListOp>, readonly len: TermLike}
// A list of values of a kind a request carries (an invoice's lines, a batch of transfers): its items one carried map per
// variable of the kind (<name>.<field>), every cell past the length 0, its length the input <name>_len, and each fold a
// carried map of the fold's running values (<name>$<fold>: the start at 0, and at i + 1 the step from the value at i and
// the i-th item). The encoding computes the folds from the items, and every request is assumed to meet their equations
// (a request that doesn't is not allowed), so `fold.<name>`, the value at the length, is what the fold computes.
// A lemma about the folds is a law of their running values at every prefix (and its length i): proven by induction when
// the rule is built (the folds run as a machine over items that are any functions), then assumed of every request at
// every prefix, which the runtimes check as they check the equations.
// A fold's start and step may read the rule's params (`p`, those declared before the list), as its lemmas may.
// eslint-disable-next-line @typescript-eslint/no-explicit-any
export type ListFold<V, P = any> = {from: number | ((p: P) => TermLike), step: (acc: Term, item: V, p: P) => TermLike}
// eslint-disable-next-line @typescript-eslint/no-explicit-any
export type ListLemma<P = any> = (acc: Record<string, Term>, i: Term, p: P) => Cond
const fromOf = <V>(d: ListFold<V>, p: Record<string, unknown>): TermLike => (typeof d.from === 'number' ? d.from : d.from(p))
// The keys a condition reads any of these maps at, as terms.
function keysRead(cs: C[], maps: string[]): Term[] {
  const out: Term[] = []
  const e = (t: E): void => {
    if (t.op === 'get') { if (maps.includes(t.map)) out.push(new Term(t.key)); e(t.key) }
    else if (t.op === 'if') { c(t.c); e(t.then); e(t.else) }
    else if (t.op === 'mul') e(t.a)
    else if (t.op === 'add' || t.op === 'sub' || t.op === 'min' || t.op === 'max' || t.op === 'prod') { e(t.a); e(t.b) }
  }
  const c = (x: C): void => {
    if (x.op === 'not') c(x.x)
    else if (x.op === 'and' || x.op === 'or') x.xs.forEach(c)
    else if (x.op === 'all') c(x.c)
    else if (x.op !== 'flag') { e(x.a); e(x.b) }
  }
  cs.forEach(c)
  return out
}
const uniqueTerms = (ts: Term[]): Term[] => [...new Map(ts.map(t => [JSON.stringify(t.e), t])).values()]
export class CarriedList<V, Fd extends string = never> {
  readonly fold: Record<Fd, Term>
  // `params`: the params' values the folds read (by their kinds: terms for the kernel, constants to encode a request),
  // undefined where none are given; `paramKinds`, the params themselves, for the lemmas' induction.
  constructor(readonly name: string, readonly kind: Kind<V>, readonly len: Term, readonly folds: Record<Fd, ListFold<V>>, private readonly map: (part: string) => MapRef,
    readonly lemmas: Record<string, ListLemma> = {}, private readonly params?: Record<string, unknown>, private readonly paramKinds: [string, Kind<unknown>][] = []) {
    this.fold = Object.fromEntries(Object.keys(folds).map(f => [f, map(`${name}$${f}`).at(len)])) as Record<Fd, Term>
  }
  at(i: TermLike): V { return this.kind.build(this.name, part => this.map(part).at(i)) }
  // The running value of a fold after the first i items.
  after(fold: Fd, i: TermLike): Term { return this.map(`${this.name}$${fold}`).at(i) }
  every(f: (item: V, i: Term) => Cond): Cond { return everyKey(k => k.lt(this.len).implies(f(this.at(k), k))) }
  some(f: (item: V, i: Term) => Cond): Cond { return this.every((x, i) => f(x, i).not()).not() }
  has(x: V): Cond { return this.some(y => same(y, x)) }
  // Each item's `by` below the next one's (so no two alike).
  increasing(by: (item: V) => Term): Cond { return everyKey(k => k.plus(1).lt(this.len).implies(by(this.at(k)).lt(by(this.at(k.plus(1)))))) }
  // What every request is assumed to meet: each fold's start, and at every key one condition (the item's own laws and
  // each fold's step below the length, each lemma up to it), so the prover closes one quantifier, not one per part.
  equations(): Cond[] { return [...this.starts(), ...(this.keyed ? [everyKey(k => this.atKey(k))] : [])] }
  // The same at the keys given, without the quantifier: what a decision assumes of the list (Rule.decide).
  equationsAt(keys: Term[]): Cond[] { return [...this.starts(), ...(this.keyed ? keys.map(k => this.atKey(k)) : [])] }
  private starts(): Cond[] { return (Object.entries(this.folds) as [string, ListFold<V>][]).map(([f, d]) => this.map(`${this.name}$${f}`).at(0).eq(fromOf(d, this.p()))) }
  private get keyed(): boolean { return this.kind.invariant(this.kind.value(this.name)).length + Object.keys(this.folds).length + Object.keys(this.lemmas).length > 0 }
  private atKey(k: Term): Cond {
    const folds = Object.entries(this.folds) as [string, ListFold<V>][], lemmas = Object.values(this.lemmas)
    const x = this.at(k), steps = folds.map(([f, d]) => this.map(`${this.name}$${f}`).at(k.plus(1)).eq(d.step(this.map(`${this.name}$${f}`).at(k), x, this.p())))
    const below = [...this.kind.invariant(x), ...steps]
    return all(...(below.length ? [k.lt(this.len).implies(all(...below))] : []), ...(lemmas.length ? [k.atMost(this.len).implies(all(...lemmas.map(l => l(this.running(k), k, this.p()))))] : []))
  }
  // Whether a fold reads the params (its start a function, or its step taking them).
  private get readsParams(): boolean { return (Object.values(this.folds) as ListFold<V>[]).some(d => typeof d.from === 'function' || d.step.length > 2) }
  private p(): Record<string, unknown> {
    if (this.params) return this.params
    if (this.readsParams) throw new RangeError(`${this.name}'s folds read the params: give them (encodeInput(values, params))`)
    return {}
  }
  private running(k: Term): Record<string, Term> { return Object.fromEntries(Object.keys(this.folds).map(f => [f, this.after(f as Fd, k)])) }
  // The lemmas, proven: the folds as a machine counting i up from 0 over items that are functions of i known only by
  // the kind's own laws, each lemma a law of it (so it holds after every prefix of every list).
  prove(): Verdict {
    if (!Object.keys(this.lemmas).length) return {proven: true, checked: true}
    const parts = this.kind.vars(this.name), fname = (p: string) => `item$${p.replaceAll('.', '$')}`
    const item = (i: Term) => this.kind.build(this.name, p => new Term({op: 'get', map: fname(p), key: i.e}))
    // Every item is a value of the kind (its own laws, as a fact of the first part's function).
    const kindFact: Record<string, Cond | Forall> = this.kind.invariant(this.kind.value(this.name)).length ? {'every item is a value of its kind': forall(k => all(...this.kind.invariant(item(k))))} : {}
    const fns = Object.fromEntries(parts.map((p, j) => [fname(p), {...fn(1, 'x => 0', j === 0 ? {facts: () => kindFact} : {}), direct: bindDirect({js: 'x => 0'}, {kind: 'const', value: 0})}]))
    const folds = Object.entries(this.folds) as [string, ListFold<V>][]
    const r: LooseRule = (rule(`${this.name}'s folds, by induction`) as LooseRule).params(Object.fromEntries(this.paramKinds)).fns(fns).inputs({})
      .state({i: 0, ...Object.fromEntries(folds.map(([f, d]) => [`acc$${f}`, typeof d.from === 'number' ? d.from : (p: never) => (d.from as (p: never) => TermLike)(p)]))})
      .step((env: Record<string, Term>) => ({i: env.i!.plus(1), ...Object.fromEntries(folds.map(([f, d]) => [`acc$${f}`, d.step(env[`acc$${f}`]!, item(env.i!), env)]))}))
    const accs = (env: Record<string, Term>) => Object.fromEntries(folds.map(([f]) => [f, env[`acc$${f}`]!]))
    return proveRule(r as never, Object.entries(this.lemmas).map(([n, l]) => r.law(n, (env: Record<string, Term>) => l(accs(env), env.i!, env))), {search: false})
  }
  // Every carried map it is kept in: the items' parts, then each fold's.
  get maps(): string[] { return [...this.kind.vars(this.name), ...Object.keys(this.folds).map(f => `${this.name}$${f}`)] }
  // A request's list as those maps and its length: each fold computed by its step, as the builders compute it.
  encode(raw: Raw): {maps: Record<string, Map<number, number>>, len: number} {
    if (!Array.isArray(raw)) throw new RangeError(`${this.name} must be a list, not ${shown(raw)}`)
    const items = (raw as readonly Raw[]).map(x => this.kind.encode(this.name, x))
    const maps: Record<string, Map<number, number>> = Object.fromEntries(this.maps.map(m => [m, new Map<number, number>()]))
    items.forEach((enc, i) => { for (const [part, x] of Object.entries(enc)) if (x !== 0) maps[part]!.set(i, x) })
    for (const [f, d] of Object.entries(this.folds) as [string, ListFold<V>][]) {
      const acc = maps[`${this.name}$${f}`]!, p = this.p()
      let value = valOf(fromOf(d, p))!
      if (value !== 0) acc.set(0, value)
      items.forEach((enc, i) => {
        const item = this.kind.build(this.name, part => new Term({op: 'const', value: enc[part]!}, enc[part]!))
        const next = valOf(d.step(new Term({op: 'const', value}, value), item, p))
        if (next === undefined || !Number.isSafeInteger(next) || next < 0) throw new RangeError(`${this.name}'s fold ${f} reads more than its items`)
        value = next
        if (value !== 0) acc.set(i + 1, value)
      })
    }
    return {maps, len: items.length}
  }
}

export class ItemsRef<V> {
  constructor(readonly name: string, readonly kind: Kind<V>, readonly len: Term, private readonly list: (part: string) => ListRef) {}
  private get names() { return this.kind.vars(this.name) }
  at(i: TermLike): V { return this.kind.build(this.name, part => this.list(part).at(i)) }
  // x at some position.
  has(x: V): Cond { return everyKey(k => k.lt(this.len).implies(same(this.at(k), x).not())).not() }
  private op(when: Cond, len: TermLike, f: (l: ListRef, part: string) => ListOp): ItemsOp { return {when, len, parts: Object.fromEntries(this.names.map(part => [part, f(this.list(part), part)]))} }
  push(x: Writes<V>, when: Cond = yes): ItemsOp { const p = partsOf(this.kind, this.name, x); return this.op(when, this.len.plus(1), (l, part) => l.push(p[part]!, when)) }
  pop(when: Cond = yes): ItemsOp { return this.op(when, this.len.minus(1), l => l.pop(when)) }
  set(i: TermLike, x: Writes<V>, when: Cond = yes): ItemsOp { const p = partsOf(this.kind, this.name, x); return this.op(when, this.len, (l, part) => l.set(i, p[part]!, when)) }
  insertAt(i: TermLike, x: Writes<V>, when: Cond = yes): ItemsOp { const p = partsOf(this.kind, this.name, x); return this.op(when, this.len.plus(1), (l, part) => l.insertAt(i, p[part]!, when)) }
  removeAt(i: TermLike, when: Cond = yes): ItemsOp { return this.op(when, this.len.minus(1), l => l.removeAt(i, when)) }
  apply(...ops: ItemsOp[]): Record<string, TermLike | PartsWrite> {
    const parts: Record<string, MapWrite> = {}
    for (const part of this.names) parts[part] = this.list(part).apply(...ops.map(op => op.parts[part]!))[part] as MapWrite
    return {[this.name]: {parts}, [`${this.name}_len`]: ops.reduceRight<Term>((acc, op) => when_(op.when, op.len, acc), this.len)}
  }
  // Laws: nothing past the end; the items in strictly increasing order of `by`.
  within(): Forall { return forall(k => this.len.atMost(k).implies(all(...this.names.map(part => this.list(part).at(k).eq(0))))) }
  increasing(by: (x: V) => Term): Forall { return forall((i, j) => i.lt(j).and(j.lt(this.len)).implies(by(this.at(i)).lt(by(this.at(j))))) }
}

// A tree (or a forest, or a list of lists) in a rule's state, as a table of nodes that only grows: node 0 the empty
// tree, nodes 1 .. <name>_size each a value of a kind and its children (named; each an earlier node, or 0), made one a
// step from nodes already there, never changed after. Each fold is a value of every node from its own value and its
// children's (a child 0 has the fold's `empty`), kept with the node when it is made, so a law about a whole subtree is a
// law about its root's folds: one node at a time, no induction over the tree. Maps: <name>.<part> for the values,
// <name>^<child> for the children, <name>$<fold> for the folds; laws that every node's children are earlier, its folds
// are its children's, and nothing is past the end are the table's own (Rule.kindLaws), proven beside the rule's.
//   .nodes('Tree', record({key: nat}), ['left', 'right'], {lo: {empty: 0, node: (x, kids) => when(kids.left.empty, x.key, kids.left.fold.lo)}})
export type NodeRef<V, C extends string, Fd extends string> = {readonly index: Term, readonly empty: Cond, readonly value: V, readonly fold: Record<Fd, Term>, readonly kids: Record<C, Term>}
// A fold's node may read the tables declared before its own (`tables`, by name): a row's total over the cells its value
// names, say. Their nodes never change, so a fold read from them stays theirs; a node made before the one it reads is
// refused by the table's laws, which the kernel proves only if the step makes it after.
// eslint-disable-next-line @typescript-eslint/no-explicit-any
export type NodeFold<V, C extends string, Fd extends string = string, T = Record<string, NodeTable<any, any, any>>> = {empty: number, node: (value: V, kids: Record<C, NodeRef<V, C, Fd>>, tables: T) => TermLike}
// The tables among a rule's maps.
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type TablesOf<M> = {[k in keyof M as M[k] extends NodeTable<any, any, any> ? k : never]: M[k]}
export class NodeTable<V, C extends string = string, Fd extends string = string> {
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  constructor(readonly name: string, readonly kind: Kind<V>, readonly children: C[], readonly folds: Record<Fd, NodeFold<V, C, Fd>>, readonly size: Term, private readonly map: (part: string) => MapRef, private readonly tables: Record<string, NodeTable<any, any, any>> = {}) {}
  // The node at n (0, or past the end: the empty tree).
  node(n: TermLike): NodeRef<V, C, Fd> {
    const index = termAt(n)
    return {index, empty: index.eq(0), value: this.kind.build(this.name, part => this.map(part).at(index)),
      fold: Object.fromEntries(Object.keys(this.folds).map(f => [f, this.map(`${this.name}$${f}`).at(index)])) as Record<Fd, Term>,
      kids: Object.fromEntries(this.children.map(c => [c, this.map(`${this.name}^${c}`).at(index)])) as Record<C, Term>}
  }
  at(n: TermLike): V { return this.node(n).value }
  // Whether nodes can be made from these children (each 0 or a node already there).
  fits(kids: Record<C, TermLike>): Cond { return all(...this.children.map(c => termAt(kids[c]).atMost(this.size))) }
  // Node size + 1, from a value and children already there, when `when` holds (and they fit): its value, children and
  // folds written, the size grown.
  make(value: Writes<V>, kids: Record<C, TermLike>, when: Cond = yes): Record<string, TermLike | PartsWrite> {
    const n = this.size.plus(1), go = when.and(this.fits(kids)), parts = partsOf(this.kind, this.name, value)
    const val = this.kind.build(this.name, part => termAt(parts[part]!))
    const kidRefs = Object.fromEntries(this.children.map(c => [c, this.node(termAt(kids[c]))])) as Record<C, NodeRef<V, C, Fd>>
    const writes: Record<string, MapWrite> = {}
    const put = (part: string, x: TermLike) => { writes[part] = this.map(part).set(n, when_(go, x, this.map(part).at(n))) }
    for (const part of this.kind.vars(this.name)) put(part, parts[part]!)
    for (const c of this.children) put(`${this.name}^${c}`, kids[c])
    for (const [f, d] of Object.entries(this.folds) as [string, NodeFold<V, C, Fd>][]) put(`${this.name}$${f}`, d.node(val, kidRefs, this.tables))
    return {[this.name]: {parts: writes}, [`${this.name}_size`]: when_(go, n, this.size)}
  }
  // The table's own laws: every node's children are earlier nodes and its folds are its children's, and node 0 and every
  // key past the end hold nothing (each fold's empty).
  laws(): [string, Forall][] {
    const inside = (k: Term) => k.atLeast(1).and(k.atMost(this.size))
    const folds = Object.entries(this.folds) as [string, NodeFold<V, C, Fd>][]
    return [
      ...(this.children.length ? [[`every ${this.name} node's children are earlier nodes`, forall(k => inside(k).implies(all(...this.children.map(c => this.node(k).kids[c].lt(k)))))] as [string, Forall]] : []),
      ...(folds.length ? [[`every ${this.name} node's folds are its children's`, forall(k => inside(k).implies(all(...folds.map(([f, d]) => {
        const x = this.node(k)
        return x.fold[f as Fd].eq(d.node(x.value, Object.fromEntries(this.children.map(c => [c, this.node(x.kids[c])])) as Record<C, NodeRef<V, C, Fd>>, this.tables))
      }))))] as [string, Forall]] : []),
      [`nothing in ${this.name} past its end`, forall(k => k.eq(0).or(this.size.lt(k)).implies(all(...this.kind.vars(this.name).map(part => this.map(part).at(k).eq(0)),
        ...this.children.map(c => this.node(k).kids[c].eq(0)), ...folds.map(([f, d]) => this.node(k).fold[f as Fd].eq(d.empty)))))],
    ]
  }
}
const termAt = (t: TermLike): Term => (t instanceof Term ? t : lit(t))

export type Forall = {readonly forall: (key: Term, ...more: Term[]) => Cond}
// A law about every key of a map: proven at a fresh key, assumed at the keys a step reads.
// With two parameters or more, about every two keys or more: forall((i, j) => i.lt(j).implies(...)).
export function forall(f: (key: Term, key2: Term, key3: Term, key4: Term, key5: Term, key6: Term) => Cond): Forall { return {forall: f as Forall['forall']} }
// The keys a law's callback names: one, or two when it takes two.
const keysFor = (out: Forall): [string, string[]] => [binder('key', ++keyCounter), Array.from({length: Math.max(0, out.forall.length - 1)}, () => binder('key', ++keyCounter))]
export type Relation = {readonly when: Cond, readonly holds: Cond}
// For histories: `holds` (a <= b, homogeneous over sums and queries) wherever `when` (params and plain inputs) holds.
export const relation = (holds: Cond, whenever: Cond = yes): Relation => ({when: whenever, holds})

// --- quantifiers anywhere ---------------------------------------------------------------------------------------------

// The kernel takes a condition at every key as a whole flag only (decided once per step, closed both ways). Written
// anywhere else in a step (inside another flag, a term's if, a write, the assumption), it is named here as a flag of its
// own, so every part downstream sees only whole flags. A per-step truth inside such a condition (another quantifier,
// or a flag) is split out by cases: ∀k. φ(k, q) is (q ∧ ∀k. φ(k, yes)) ∨ (¬q ∧ ∀k. φ(k, no)). A quantifier that reads a
// key bound outside it is two keys at once, which no flag is.
const namesIn = (t: E | C): string[] => [...JSON.stringify(t).matchAll(/"op":"var","name":"([^"]+)"/g)].map(m => m[1]!)
function swapC(c: C, from: C, to: C): C {
  if (c === from) return to
  switch (c.op) {
    case 'not': return {op: 'not', x: swapC(c.x, from, to)}
    case 'and': case 'or': return {op: c.op, xs: c.xs.map(y => swapC(y, from, to))}
    case 'all': return {...c, c: swapC(c.c, from, to)}
    case 'flag': return c
    case '<': case '<=': case '=': return {...c, a: swapE(c.a, from, to), b: swapE(c.b, from, to)}
  }
}
function swapE(e: E, from: C, to: C): E {
  switch (e.op) {
    case 'var': case 'const': return e
    case 'mul': return {...e, a: swapE(e.a, from, to)}
    case 'if': return {op: 'if', c: swapC(e.c, from, to), then: swapE(e.then, from, to), else: swapE(e.else, from, to)}
    case 'get': return {...e, key: swapE(e.key, from, to)}
    case 'add': case 'sub': case 'min': case 'max': case 'prod': case 'tup': return {...e, a: swapE(e.a, from, to), b: swapE(e.b, from, to)}
    case 'proj': return {...e, a: swapE(e.a, from, to)}
  }
}
// The first per-step truth inside c not under a quantifier of its own: a flag, or a quantifier.
type PerStep = Extract<C, {op: 'flag' | 'all'}>
function perStep(c: C): PerStep | undefined {
  switch (c.op) {
    case 'flag': case 'all': return c
    case 'not': return perStep(c.x)
    case 'and': case 'or': for (const y of c.xs) { const p = perStep(y); if (p) return p } return undefined
    case '<': case '<=': case '=': return perStepE(c.a) ?? perStepE(c.b)
  }
}
function perStepE(e: E): PerStep | undefined {
  switch (e.op) {
    case 'var': case 'const': return undefined
    case 'mul': return perStepE(e.a)
    case 'if': return perStep(e.c) ?? perStepE(e.then) ?? perStepE(e.else)
    case 'get': return perStepE(e.key)
    case 'add': case 'sub': case 'min': case 'max': case 'prod': case 'tup': return perStepE(e.a) ?? perStepE(e.b)
    case 'proj': return perStepE(e.a)
  }
}
class Hoister {
  readonly flags: Record<string, C> = {}
  constructor(private readonly prefix: string) {}
  private n = 0
  // c with every quantifier inside it named as a flag; `bound` the keys bound outside c.
  cond(c: C, bound: string[] = []): C {
    switch (c.op) {
      case 'all': return this.quantifier(c, bound)
      case 'flag': return c
      case 'not': return {op: 'not', x: this.cond(c.x, bound)}
      case 'and': case 'or': return {op: c.op, xs: c.xs.map(y => this.cond(y, bound))}
      case '<': case '<=': case '=': return {...c, a: this.term(c.a, bound), b: this.term(c.b, bound)}
    }
  }
  term(e: E, bound: string[] = []): E {
    switch (e.op) {
      case 'var': case 'const': return e
      case 'mul': return {...e, a: this.term(e.a, bound)}
      case 'if': return {op: 'if', c: this.cond(e.c, bound), then: this.term(e.then, bound), else: this.term(e.else, bound)}
      case 'get': return {...e, key: this.term(e.key, bound)}
      case 'add': case 'sub': case 'min': case 'max': case 'prod': case 'tup': return {...e, a: this.term(e.a, bound), b: this.term(e.b, bound)}
      case 'proj': return {...e, a: this.term(e.a, bound)}
    }
  }
  // A quantifier as a flag (or, with per-step truths inside, a condition over flags).
  quantifier(q: Extract<C, {op: 'all'}>, bound: string[], name?: string): C {
    const outer = bound.filter(key => namesIn(q).includes(key))
    if (outer.length) throw new Error(`a condition at every key reads ${outer[0]}, a key bound outside it: two keys at once are named together (everyKey((i, j) => ...))`)
    const inner = perStep(q.c), keys = {...(q.keys?.length ? {keys: q.keys} : {}), ...(q.finite === undefined ? {} : {finite: q.finite})}
    if (!inner) { const f = name ?? `${this.prefix}${++this.n}`; this.flags[f] = {op: 'all', key: q.key, ...keys, c: q.c}; return {op: 'flag', name: f} }
    const truth = inner.op === 'flag' ? inner : this.quantifier(inner, [...bound, q.key, ...(q.keys ?? [])])
    const split = (by: C) => this.quantifier({op: 'all', key: q.key, ...keys, c: swapC(q.c, inner, by)}, bound)
    return {op: 'or', xs: [{op: 'and', xs: [truth, split(yes.c)]}, {op: 'and', xs: [{op: 'not', x: truth}, split(no.c)]}]}
  }
}

// A machine built by hand (or by a combinator) with quantifiers inside its conditions, terms or writes: each named as a
// flag of its own, as the builders do.
export function nameQuantifiers(m: Machine): Machine {
  const hoist = new Hoister('all$'), flags: Record<string, C> = {}
  const placed = () => { for (const [n, c] of Object.entries(hoist.flags)) if (!(n in flags)) flags[n] = c }
  for (const [n, c] of Object.entries(m.step.flags ?? {})) {
    const out = c.op === 'all' ? hoist.quantifier(c, [], n) : hoist.cond(c)
    placed()
    if (!(n in flags)) flags[n] = out
  }
  const state = Object.fromEntries(Object.entries(m.step.state ?? {}).map(([n, e]) => [n, hoist.term(e)]))
  const maps = Object.fromEntries(Object.entries(m.step.maps ?? {}).map(([n, w]) => [n, 'each' in w ? {each: w.each, value: hoist.term(w.value, [w.each])} : {key: hoist.term(w.key), value: hoist.term(w.value)}]))
  const assume = m.assume ? hoist.cond(m.assume) : undefined
  placed()
  return {...m, step: {...(Object.keys(flags).length ? {flags} : {}), ...(m.step.state ? {state} : {}), ...(m.step.maps ? {maps} : {})}, ...(assume ? {assume} : {})}
}

// A law or a step law's conclusion with quantifiers inside, each pulled out as the law's one key: ∀k. A ∧ ∀k. B is
// ∀k. A ∧ B, and p ∨ ∀k. A is ∀k. p ∨ A when p doesn't read the key. One under an or beside a part that reads the key
// is two keys at once. A quantifier under a not is some key (someKey), left for the prover's witness.
const hasForall = (c: C, positive = true): boolean => c.op === 'all' ? positive || hasForall(c.c, positive) : c.op === 'not' ? hasForall(c.x, !positive) : c.op === 'and' || c.op === 'or' ? c.xs.some(y => hasForall(y, positive)) : false
const hasAll = (c: C | E) => JSON.stringify(c).includes('"op":"all"')
export class QuantifierAdmissionError extends Error {
  readonly kind = 'quantifier-admission' as const
  constructor(readonly code: 'nested-universal' | 'binder-capture', reason: string) {
    super(reason); this.name = 'QuantifierAdmissionError'
  }
}
function freeKey(value: unknown, name: string): boolean {
  if (!value || typeof value !== 'object') return false
  if (Array.isArray(value)) return value.some(v => freeKey(v, name))
  const node = value as Record<string, unknown>
  if (node.op === 'var') return node.name === name
  if (node.op === 'all' && [node.key, ...(Array.isArray(node.keys) ? node.keys : [])].includes(name)) return false
  return Object.values(node).some(v => freeKey(v, name))
}
function prenex(c: C, what: string, key: string, alreadyBound = false): C | undefined {
  if (hasFinite(c) && (what.startsWith('step law') || (c.op !== 'all' && hasForall(c))))
    throw new Error(`${what}: a finite universal is one whole law in this slice (not nested or a step law)`)
  if (!alreadyBound && hasForall(c) && freeKey(c, key))
    throw new QuantifierAdmissionError('binder-capture', `${what}: generated law key ${key} would capture a free variable; rename it`)
  let found = false
  const walk = (d: C, positive: boolean, insideUniversal: boolean): C => {
    switch (d.op) {
      case 'all':
        if (d.keys?.length) throw new Error(`${what}: a condition at every two keys in a law is the law's own keys (forall((i, j) => ...))`)
        if (!positive) return d
        if (insideUniversal) throw new QuantifierAdmissionError('nested-universal', `${what}: nested universal keys are two keys at once; name them together with forall((i, j) => ...), not nested everyKey calls`)
        found = true
        return walk(substKey(d.c, d.key, key), positive, true)
      case 'not': return {op: 'not', x: walk(d.x, !positive, insideUniversal)}
      case 'and': case 'or': {
        if ((d.op === 'or') === positive && d.xs.some(y => hasForall(y, positive)) && d.xs.filter(y => hasForall(y, positive) || namesIn(y).includes(key)).length > 1) throw new Error(`${what}: a condition at every key in an or beside another part that reads a key is two keys at once`)
        return {op: d.op, xs: d.xs.map(y => walk(y, positive, insideUniversal))}
      }
      case 'flag': return d
      case '<': case '<=': case '=':
        if (hasAll(d)) throw new Error(`${what}: a condition at every key inside a term is a flag of the rule`)
        return d
    }
  }
  const out = walk(c, true, alreadyBound)
  return found ? out : undefined
}
const substKey = (c: C, from: string, to: string): C => {
  const walk = (value: unknown): unknown => {
    if (!value || typeof value !== 'object') return value
    if (Array.isArray(value)) return value.map(walk)
    const node = value as Record<string, unknown>
    if (node.op === 'all') {
      const bound = [node.key, ...(Array.isArray(node.keys) ? node.keys : [])]
      if (bound.includes(from)) return value // An inner binder shadows this occurrence.
      if (bound.includes(to) && freeKey(node.c, from))
        throw new QuantifierAdmissionError('binder-capture', `renaming ${from} to ${to} would capture an inner binder; use forall((i, j) => ...)`)
    }
    if (node.op === 'var') {
      if (node.name !== from) return node
      guardReserved(node) // A user-written reserved name must not be laundered by substitution.
      return variable(to)
    }
    return Object.fromEntries(Object.entries(node).map(([k, v]) => [k, walk(v)]))
  }
  return walk(c) as C
}

// --- functions from outside ------------------------------------------------------------------------------------------

// A function the rule reads and never writes, defined outside it: naturals in, a natural out. The kernel knows it only by
// its facts (laws about it at every argument, assumed and never proven here: the Lean export states them as the
// hypothesis they are, and proves them where the function's Lean definition is given). `js` computes it for the
// runtimes: its source (a function of the arguments, reading nothing else). Arguments past the first are paired into one
// key ((a + b)² + b, in the kernel's arithmetic: one product, and no case to split, since s = a + b is the floor of its
// square root and b at most s).
// `uses`: the functions it reads (a recurrence's), each a function of the rule too, named <name>.<use>; its facts read
// them through `uses` (the second argument of `facts`).
export type FnDef = {arity: number, js: string | ((...args: number[]) => number), lean?: string, facts?: (f: (...args: TermLike[]) => Term, uses?: Record<string, (...args: TermLike[]) => Term>) => Record<string, Cond | Forall>, recur?: Recurrence, uses?: Record<string, FnDef>, direct?: Fn['direct']}
// The definitions actually flattened into a rule may have changed since recur captured its inlined helpers.
const sourceFreeDef = (d: FnDef): boolean => sourceFreeFn(d) && Object.values(d.uses ?? {}).every(sourceFreeDef)
export const fn = (arity: number, js: FnDef['js'], opts: {lean?: string, facts?: FnDef['facts']} = {}): FnDef => {
  if (!Number.isInteger(arity) || arity < 1) throw new Error('a function takes one argument or more')
  return {arity, js, ...opts}
}
// x / c and x mod c, rounded down, for a constant c >= 1: each with its two facts (c·q <= x < c·q + c), which Lean's omega
// proves of `x / c`.
export const divBy = (c: number): FnDef => {
  if (!Number.isSafeInteger(c) || c < 1) throw new RangeError('divBy takes a whole number at least 1')
  return {...fn(1, `x => Math.floor(x / ${c})`, {lean: `fun x => x / ${c}`, facts: f => ({
    [`${c}·q(x) <= x`]: forall(x => f(x).times(c).atMost(x)),
    [`x < ${c}·q(x) + ${c}`]: forall(x => x.lt(f(x).times(c).plus(c))),
  })}), direct: bindDirect({js: `x => Math.floor(x / ${c})`}, {kind: 'div', divisor: c})}
}
export const modBy = (c: number): FnDef => {
  if (!Number.isSafeInteger(c) || c < 1) throw new RangeError('modBy takes a whole number at least 1')
  // x mod c is below c, and x less it is a multiple of c: x ∸ r = c·q for the q that divBy(c) gives; as facts about r
  // alone, r <= x, r < c, and r(x + c) = r(x).
  return {...fn(1, `x => x % ${c}`, {lean: `fun x => x % ${c}`, facts: f => ({
    [`r(x) < ${c}`]: forall(x => f(x).lt(c)),
    [`r(x) <= x`]: forall(x => f(x).atMost(x)),
    [`r(x + ${c}) = r(x)`]: forall(x => f(x.plus(c)).eq(f(x))),
  })}), direct: bindDirect({js: `x => x % ${c}`}, {kind: 'mod', divisor: c})}
}

// A function defined by a recurrence on its first argument, and lemmas about it proven by induction: f(0, a..) = zero
// and f(x + 1, a..) = next(x, f(x, a..), a..), the further arguments `args` fixed along the recursion, each term the
// kernel's own (+, ∸, × by a constant, products, min, max, if) or a read of a function in `fns` (in `next`). Its facts are
// the two equations and the lemmas, all proven here when the function is made (a lemma that isn't proven throws
// Unproven, with the verdict: its witness an induction step, not necessarily a value of f, since a lemma that isn't
// inductive alone needs another beside it):
//   - `lemmas`: a law about every x and f(x), all together by induction on x (the recurrence run as a machine from
//     x = 0, each lemma a law of it, so one may lean on another, and on the facts of the functions `next` reads);
//   - `between`: a law about every x <= y and f(x), f(y) (monotone, say), by induction on y from x, with the lemmas.
// The runtimes compute f by the recurrence (x steps); the Lean export defines it by the same recurrence and proves its
// facts of that definition.
//   const delay = recur('delay', {zero: 1, next: (_, d) => min(d.times(2), 64)}, {
//     'at most 64': (_, d) => d.atMost(64),
//   }, {
//     'never shrinks': (_, d, __, e) => d.atMost(e),
//   })
type FnTerm = (...args: TermLike[]) => Term
type RecurEnv<A extends string, U> = {[a in A]: Term} & {[u in keyof U]: FnTerm}
export type RecurDef<A extends string, U extends Record<string, FnDef>> = {
  args?: readonly A[]
  fns?: U
  zero: TermLike | ((env: RecurEnv<A, U>) => TermLike)
  next: (x: Term, prev: Term, env: RecurEnv<A, U>) => TermLike
}
const reservedInRecur = ['x', 'fx', 'y', 'fy', 'prev', 'x0', 'fx0']
// No dynamic parser is needed for library-generated source. Reject reserved bindings and the globals used by
// recurJs (including by inlined helpers), which an argument would otherwise shadow only in compiled mode.
const unsafeJsName = new Set(('await break case catch class const continue debugger default delete do else enum export extends false finally for function if implements import in instanceof interface let new null package private protected public return static super switch this throw true try typeof var void while with yield eval arguments Math Number RangeError').split(' '))
// The machines a recurrence is proven by, built over plain environments.
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type LooseRule = any
export const recur = <const A extends string = never, U extends Record<string, FnDef> = {}>(name: string, def: RecurDef<A, U>,
  lemmas: Record<string, (x: Term, fx: Term, env: RecurEnv<A, U>) => Cond> = {},
  between: Record<string, (x: Term, fx: Term, y: Term, fy: Term, env: RecurEnv<A, U>) => Cond> = {}): FnDef & {verdict: Verdict} => {
  const plain = /^[A-Za-z][A-Za-z0-9_]*$/
  if (!plain.test(name)) throw new Error(`recur: ${name} is not a plain name (it names the Lean definition)`)
  const args: string[] = [...(def.args ?? [])], uses = Object.entries(def.fns ?? {}) as [string, FnDef][]
  for (const n of [...args, ...uses.map(([u]) => u)]) if (!plain.test(n) || reservedInRecur.includes(n) || n === name) throw new Error(`recur ${name}: ${n} can't name an argument or a function here (${reservedInRecur.join(', ')} and ${name} are taken)`)
  for (const n of args) if (unsafeJsName.has(n)) throw new Error(`recur ${name}: ${n} can't name an argument (it shadows JavaScript syntax or a runtime global)`)
  distinctNames(`recur ${name}`, [...args, ...uses.map(([u]) => u)])
  // A rule reads the function at its arguments paired, which the kernel multiplies out: with five further arguments that
  // is a polynomial of degree 32, past what it can hold.
  if (args.length > 4) throw new Error(`recur ${name}: at most four further arguments`)
  const named = (n: string) => new Term({op: 'var', name: n})
  const argsAt = (ts: Term[]) => Object.fromEntries(args.map((a, i) => [a, ts[i]!])) as {[a in A]: Term}
  const usesAt = (at: (u: string) => string) => Object.fromEntries(uses.map(([u, d]) => [u, fnTerm(at(u), d)])) as {[u in keyof U]: FnTerm}
  const envAt = (ts: Term[], at: (u: string) => string = u => u) => ({...argsAt(ts), ...usesAt(at)}) as RecurEnv<A, U>
  const zeroAt = (ts: Term[], at: (u: string) => string = u => u) => (typeof def.zero === 'function' ? def.zero(envAt(ts, at)) : def.zero)
  // The recurrence over named variables (x, prev, the arguments; lemmas over x and fx; laws between over x, fx, y, fy),
  // the functions it reads by their own names: what the runtimes and the Lean export are made from.
  const own = args.map(named)
  const zero = termOf(zeroAt(own)), next = termOf(def.next(named('x'), named('prev'), envAt(own)))
  const only = (what: string, t: E | C, names: string[], maps: string[]) => {
    if (JSON.stringify(t).includes('"op":"all"') || JSON.stringify(t).includes('"op":"flag"')) throw new Error(`recur ${name}: ${what} takes no quantifier`)
    for (const n of namesIn(t)) if (!names.includes(n)) throw new Error(`recur ${name}: ${what} reads ${n}`)
    for (const m of [...JSON.stringify(t).matchAll(/"op":"get","map":"([^"]+)"/g)].map(x => x[1]!)) if (!maps.includes(m)) throw new Error(`recur ${name}: ${what} reads a function or a map it isn't given (${m})`)
  }
  only('zero', zero, args, uses.map(([u]) => u)); only('next', next, ['x', 'prev', ...args], uses.map(([u]) => u))
  const stated = Object.entries(lemmas).map(([n, f]) => { const holds = f(named('x'), named('fx'), envAt(own)).c; only(`lemma "${n}"`, holds, ['x', 'fx', ...args], uses.map(([u]) => u)); return {name: n, holds} })
  const pairs = Object.entries(between).map(([n, f]) => { const holds = f(named('x'), named('fx'), named('y'), named('fy'), envAt(own)).c; only(`law between "${n}"`, holds, ['x', 'fx', 'y', 'fy', ...args], uses.map(([u]) => u)); return {name: n, holds} })
  const argKinds = Object.fromEntries(args.map(a => [a, nat])) as Kinds
  // The recurrence as a cyclic proof's instance (core/cyclic.ts, GDP_CYCLIC=1): the facts of the functions it reads, from
  // a rule that reads them.
  const recurCase = (between: {name: string, holds: C}[]) => ({name, args, zero, next, lemmas: stated, between,
    facts: uses.length ? ((rule(`${name}'s functions`) as LooseRule).fns(def.fns ?? {}).inputs({}).state({z: 0}).step((env: Record<string, Term>) => ({z: env.z!}) as never) as Rule).machine.facts ?? [] : []})
  const failed = (what: string, v: Verdict) => { if (!(v.proven && v.checked)) throw new Unproven(`${name}'s ${what}`, v) }
  // The lemmas: x counting up from 0 and fx its value, each lemma a law of that machine.
  let verdict: Verdict = {proven: true, checked: true}
  const proofs: NonNullable<Recurrence['proofs']> = {}
  // The usual proofs, to translate (core/cyclic.ts's recurNodes): the lemmas' machine's, the laws between's.
  let lemmaProof: UsualProof | undefined
  const translatedRecur = (u: {lemmas?: UsualProof, between?: UsualProof}): Translated | undefined => (u.lemmas || !stated.length)
    ? st => translatedProof(() => JSON.stringify(['recurrence', recurCase(u.between ? pairs : [])]), () => recurNodes(recurCase(u.between ? pairs : []), u, st), st) : undefined
  if (stated.length) {
    // A start that reads a function is a param given as that start by a fact (a start reads the params alone).
    const zeroReads = JSON.stringify(zero).includes('"op":"get"')
    let r0: LooseRule = (rule(`${name}, by induction`) as LooseRule).params({...argKinds, ...(zeroReads ? {fx0: nat} : {})}).fns(def.fns ?? {}).inputs({})
    if (zeroReads) r0 = r0.facts((p: Record<string, Term>) => ({[`fx0 is ${name}(0)`]: p.fx0!.eq(zeroAt(args.map(a => p[a]!)))}))
    const r: LooseRule = r0.state({x: 0, fx: ((p: Record<string, Term>) => (zeroReads ? p.fx0! : zeroAt(args.map(a => p[a]!)))) as never})
      .step((env: Record<string, Term>) => ({x: env.x!.plus(1), fx: def.next(env.x!, env.fx!, envAt(args.map(a => env[a]!)))}) as never)
    const laws: Law[] = Object.entries(lemmas).map(([n, f]) => r.law(n, (env: Record<string, Term>) => f(env.x!, env.fx!, envAt(args.map(a => env[a]!)))))
    // (Its machine's proof timed alone: the recurrence is compared below as its own instance.)
    const t0 = countedSearchNow()
    usualProof.last = undefined
    verdict = quietly(() => proveRule(r as never, laws, {search: false}))
    lemmaProof = usualProof.last
    if (cyclicOn()) crossCyclic('recurrence', name, verdict.proven && verdict.checked, () => { const {facts, specs} = recurNodes(recurCase([])); return proveCyclic(facts, specs) }, countedSearchNow() - t0, translatedRecur({lemmas: lemmaProof}))
    // (the usual trees checked already, inside quietly: where no cyclic proof is made they are the certificate)
    if (certOn() && verdict.proven && verdict.checked) { const c = certCyclic('recurrence', name, translatedRecur({lemmas: lemmaProof}), () => { const {facts, specs} = recurNodes(recurCase([])); return proveCyclic(facts, specs) }, countedSearchNow() - t0); if (!c.checked) uncovered('recurrence', name, c.why) }
    failed('lemmas', verdict)
    proofs.lemmas = {machine: (r as Rule).machine, laws}
  }
  const js = recurJs(name, args, zero, next, uses)
  const recurrence: Recurrence = {args, zero, next, lemmas: stated, between: pairs, uses: Object.fromEntries(uses.map(([u, d]) => [u, {arity: d.arity, ...(d.lean ? {lean: d.lean} : {})}])), proofs}
  // A law about every n keys (forall counts them by the callback's own parameters).
  const keysOf = (n: number) => (f: (...ks: Term[]) => Cond): Cond | Forall => {
    if (n === 0) return f()
    // A law's keys are counted by its callback's parameters: this one takes n.
    const by = (...ks: Term[]) => f(...ks)
    Object.defineProperty(by, 'length', {value: n})
    return forall(by as never)
  }
  const facts = (withBetween: boolean): FnDef['facts'] => (f, at = {}) => {
    const env = (ts: Term[]) => ({...argsAt(ts), ...Object.fromEntries(uses.map(([u, d]) => [u, at[u] ?? fnTerm(u, d)]))}) as RecurEnv<A, U>
    return {
      [`${name}(0)`]: keysOf(args.length)((...as) => f(0, ...as).eq(typeof def.zero === 'function' ? def.zero(env(as)) : def.zero)),
      [`${name}(x + 1)`]: keysOf(1 + args.length)((k, ...as) => f(k.plus(1), ...as).eq(def.next(k, f(k, ...as), env(as)))),
      ...Object.fromEntries(Object.entries(lemmas).map(([n, l]) => [n, keysOf(1 + args.length)((k, ...as) => l(k, f(k, ...as), env(as)))])),
      ...(withBetween ? Object.fromEntries(Object.entries(between).map(([n, l]) => [n, keysOf(2 + args.length)((k, j, ...as) => k.atMost(j).implies(l(k, f(k, ...as), j, f(j, ...as), env(as))))])) : {}),
    } as Record<string, Cond | Forall>
  }
  const direct = bindDirect({js, arity: 1 + args.length}, {kind: 'recur', name, args: [...args], zero, next, uses: Object.fromEntries(uses.map(([u, d]) => [u, runtimeFn(u, d, false)]))})
  const base = {arity: 1 + args.length, js, direct, lean: `Recur.${name}`, recur: recurrence, ...(uses.length ? {uses: def.fns as Record<string, FnDef>} : {})}
  // The laws between two points: y counting up from x and fy from fx, a value at x that meets the lemmas (as f(x)
  // does: they are given of it, as facts of the params), each law a law of that machine beside the lemmas at y. What
  // holds there for every such fx holds for f(x), and fy is f(y) by the recurrence; the machine reads no f at all.
  if (pairs.length) {
    const at = (env: Record<string, Term>) => args.map(a => env[a]!)
    let r0: LooseRule = (rule(`${name}, between`) as LooseRule).params({...argKinds, x: nat, fx: nat}).fns(def.fns ?? {}).inputs({})
    if (stated.length) r0 = r0.facts((p: Record<string, Term>) => Object.fromEntries(Object.entries(lemmas).map(([n, l]) => [`${n} at x`, l(p.x!, p.fx!, envAt(at(p)))])))
    const r: LooseRule = r0.state({y: ((p: Record<string, Term>) => p.x!) as never, fy: ((p: Record<string, Term>) => p.fx!) as never})
      .step((env: Record<string, Term>) => ({y: env.y!.plus(1), fy: def.next(env.y!, env.fy!, envAt(at(env)))}) as never)
    const laws = [...Object.entries(lemmas).map(([n, l]) => r.law(`${n} at y`, (env: Record<string, Term>) => l(env.y!, env.fy!, envAt(at(env))))),
      ...Object.entries(between).map(([n, l]) => r.law(n, (env: Record<string, Term>) => l(env.x!, env.fx!, env.y!, env.fy!, envAt(at(env)))))]
    usualProof.last = undefined
    const t0 = countedSearchNow(), v = quietly(() => proveRule(r as never, laws, {search: false})), usualMs = countedSearchNow() - t0, betweenProof = usualProof.last
    if (cyclicOn()) crossCyclic('recurrence, between', name, v.proven && v.checked, () => { const {facts, specs} = recurNodes(recurCase(pairs)); return proveCyclic(facts, specs) }, usualMs, betweenProof && translatedRecur({lemmas: lemmaProof, between: betweenProof}))
    if (certOn() && v.proven && v.checked) { const c = certCyclic('recurrence, between', name, betweenProof && translatedRecur({lemmas: lemmaProof, between: betweenProof}), () => { const {facts, specs} = recurNodes(recurCase(pairs)); return proveCyclic(facts, specs) }, usualMs); if (!c.checked) uncovered('recurrence, between', name, c.why) }
    failed('laws between two points', v)
    proofs.between = {machine: (r as Rule).machine, laws}
    verdict = {proven: true, checked: verdict.checked && v.checked}
  }
  const out = {...base, verdict, facts: facts(true)}
  recurDefs.set(out, {name, def: def as RecurDef<string, Record<string, FnDef>>, lemmas: lemmas as never, between: between as never})
  return out
}
// What each recurrence was made from, so core/discover.ts can make it again with lemmas it found.
type RecurLemma = (x: Term, fx: Term, env: Record<string, Term>) => Cond
type RecurBetween = (x: Term, fx: Term, y: Term, fy: Term, env: Record<string, Term>) => Cond
const recurDefs = new WeakMap<FnDef, {name: string, def: RecurDef<string, Record<string, FnDef>>, lemmas: Record<string, RecurLemma>, between: Record<string, RecurBetween>}>()
export const recurOf = (d: FnDef) => recurDefs.get(d)
const distinctNames = (what: string, names: string[]) => { if (new Set(names).size !== names.length) throw new Error(`${what}: a name given twice`) }
// A recurrence as JavaScript: a function of its arguments, the functions it reads inlined (each called on its arguments,
// as the runtimes call it).
const recurJs = (name: string, args: string[], zero: E, next: E, uses: [string, FnDef][]): string => {
  const fns = new Map(uses.map(([u], i) => [u, `$f${i}`]))
  const js = (e: E): string => {
    switch (e.op) {
      case 'var': return e.name
      case 'const': return String(e.value)
      case 'add': return `(${js(e.a)} + ${js(e.b)})`
      case 'sub': return `Math.max(0, ${js(e.a)} - ${js(e.b)})`
      case 'mul': return `(${e.k} * ${js(e.a)})`
      case 'prod': return `(${js(e.a)} * ${js(e.b)})`
      case 'min': return `Math.min(${js(e.a)}, ${js(e.b)})`
      case 'max': return `Math.max(${js(e.a)}, ${js(e.b)})`
      case 'if': return `(${jc(e.c)} ? ${js(e.then)} : ${js(e.else)})`
      case 'tup': case 'proj': throw new Error('a recurrence takes no tuple key')
      case 'get': {
        const i = uses.findIndex(([u]) => u === e.map), args = uses[i]![1].arity > 1 ? pairedArgs(e.key, uses[i]![1].arity) : undefined
        return args ? `$g${i}(${args.map(js).join(', ')})` : `${fns.get(e.map)!}(${js(e.key)})`
      }
    }
  }
  const jc = (c: C): string => {
    switch (c.op) {
      case '<': return `(${js(c.a)} < ${js(c.b)})`
      case '<=': return `(${js(c.a)} <= ${js(c.b)})`
      case '=': return `(${js(c.a)} === ${js(c.b)})`
      case 'and': return c.xs.length ? `(${c.xs.map(jc).join(' && ')})` : 'true'
      case 'or': return c.xs.length ? `(${c.xs.map(jc).join(' || ')})` : 'false'
      case 'not': return `(!${jc(c.x)})`
      case 'flag': case 'all': throw new Error('a recurrence takes no flag or quantifier')
    }
  }
  const inlined = uses.map(([u, d], i) => `const $f${i} = (${fnSource(u, d, false)}); ${d.arity > 1 ? `const $g${i} = (${jsOf(d)}); ` : ''}`).join('')
  // The last value computed at each tuple of further arguments is kept, so reading f at x after f at a smaller x takes
  // only the steps between (a rule that reads f at a count that grows costs one step a request).
  return `(() => { ${inlined}const $memo = new Map(); return (x, ${args.map(a => `${a}, `).join('')}) => { const $k = ${args.length ? `[${args.join(', ')}].join()` : "''"}; let $at = $memo.get($k); if (!$at || $at[0] > x) $at = [0, ${js(zero)}]; let x0 = $at[0], prev = $at[1]; for (; x0 < x; x0++) { prev = ((x, prev) => ${js(next)})(x0, prev); if (!Number.isSafeInteger(prev)) throw new RangeError(${JSON.stringify(`${name} passes the safe integers`)}); } if ($memo.size > 4096) $memo.clear(); $memo.set($k, [x, prev]); return prev; }; })()`
}
// Functions with the functions they read, those first (named <function>.<use>), each with the terms its facts read them by.
const flatFns = (defs: [string, FnDef][]): [string, FnDef, Record<string, FnTerm>][] => defs.flatMap(([n, d]) => {
  const uses = Object.entries(d.uses ?? {}).map(([u, ud]) => [`${n}.${u}`, ud] as [string, FnDef])
  return [...flatFns(uses), [n, d, Object.fromEntries(uses.map(([un, ud]) => [un.slice(n.length + 1), fnTerm(un, ud)]))] as [string, FnDef, Record<string, FnTerm>]]
})
// A function's JavaScript as one function of its key: its arguments unpaired (left-nested, as argsKey pairs them).
const jsOf = (d: FnDef): string => (typeof d.js === 'string' ? d.js : String(d.js))
const fnSource = (name: string, d: FnDef, validate = true): string => {
  const src = jsOf(d)
  if (validate && !sourceFreeDef(d)) {
    try {
      const f = compileFunction<() => (...args: number[]) => number>([], `return (${src})`)()
      f(...Array.from({length: d.arity}, () => 0))
      fnValues.set(d, {js: d.js, arity: d.arity, direct: directOf(d), value: f})
    } catch (e) { throw new Error(`function ${name}: its js must be a function of its arguments that reads nothing else (${(e as Error).message})`) }
  }
  if (d.arity === 1) return src
  return `(() => { const $fn = (${src}); return k => { const u = z => { let s = Math.floor(Math.sqrt(z)); while (s * s > z) s--; while ((s + 1) * (s + 1) <= z) s++; return [s - (z - s * s), z - s * s]; }; const a = []; let z = k; for (let i = 1; i < ${d.arity}; i++) { const [p, q] = u(z); a.unshift(q); z = p; } a.unshift(z); return $fn(...a); }; })()`
}
// Materialize runtime metadata without evaluating generated source during helper construction.
const runtimeFn = (name: string, d: FnDef, validate = true): Fn => {
  const out: Fn = {js: fnSource(name, d, validate),
    ...(d.arity > 1 ? {arity: d.arity, call: jsOf(d)} : {}), ...(d.lean ? {lean: d.lean} : {}),
    ...(d.recur ? {recur: d.recur} : {})}
  const direct = directOf(d)
  if (direct) out.direct = bindDirect(out, direct)
  return out
}
const fnTerm = (name: string, d: FnDef) => (...args: TermLike[]): Term => {
  if (args.length !== d.arity) throw new Error(`function ${name} takes ${d.arity} argument${d.arity === 1 ? '' : 's'}`)
  const vals = known(args.map(valOf))
  return new Term({op: 'get', map: name, key: argsKey(args.map(termOf))}, vals && fnValueOf(d)?.(...vals))
}
// A function's JavaScript on its arguments themselves (not through the pairing the kernel reads them by).
const fnValues = new WeakMap<FnDef, {js: FnDef['js'], arity: number, direct?: Fn['direct'], value: (...args: number[]) => number}>()
const fnValueOf = (d: FnDef) => {
  const cached = fnValues.get(d)
  let f = cached?.js === d.js && cached.arity === d.arity && cached.direct === directOf(d) && (!cached.direct || sourceFreeDef(d)) ? cached.value : undefined
  if (!f) {
    if (sourceFreeDef(d)) { const fn = runtimeFn('constant', d, false); f = (...args) => fnCall(fn, args) }
    // User source (including callbacks) may be folded only after materialization validated it, never invoked just
    // to build a term before the runtime's explicit compilation guard.
    if (f) fnValues.set(d, {js: d.js, arity: d.arity, direct: directOf(d), value: f})
  }
  return f
}

// --- rules: machines -----------------------------------------------------------------------------------------------

type Kinds = Record<string, Kind<unknown>>
type ValuesOf<K extends Kinds> = {[n in keyof K]: K[n] extends Kind<infer V> ? V : never}
type Obj = object
// What a step may write to a state variable of each kind.
type Writes<V> = V extends FixedWord ? FixedWord : V extends Decimal ? DecimalLike | string : V extends Int ? IntLike : V extends Cond ? Cond | boolean : V extends Choice<infer K> ? Choice<K> | K : V extends Maybe<infer W> ? Maybe<W> | Writes<W> | null : V extends Str ? Str | string : V extends Variant<infer C, infer T> ? Variant<C, T> | VariantWrite<C, T> : V extends Term ? TermLike : V extends Record<string, unknown> ? {[k in keyof V]: Writes<V[k]>} : TermLike
type Update<S extends Obj, M extends Obj> = Partial<{[k in keyof S]: Writes<S[k]>} & {[k in keyof M]: M[k] extends CellsRef<unknown> | ItemsRef<unknown> ? PartsWrite : MapWrite}>
let keyCounter = 0
// The callbacks each law, step law and decision was built from, for crossCheck to run again on concrete values.
type Sources = {law?: (env: never) => Cond | Forall, step?: {then: (before: never, after: never) => Cond | Forall, when?: (before: never) => Cond}, decision?: {given: (env: never) => Cond | Cond[], then: (env: never) => Cond, own: number}}
const sources = new WeakMap<object, Sources>()
// A rule's existentials in its precondition and assumption (core/exists.ts): what encodeParams and encodeInput find.
const skolemsOf = new WeakMap<object, {params: {vars: string[], body: C}[], inputs: {vars: string[], body: C}[]}>()
const withSource = <T extends object>(x: T, src: Sources): T => (sources.set(x, src), x)
// A k-step law's later requests are built over marked names (j:name, which no rule can declare: ':' is reserved); the
// kernel reads them as name@j.
const markedName = (name: string) => { const m = /^\?step(\d+):(.*)$/.exec(name); return m ? `${m[2]}@${m[1]}` : name }
const markedE = (e: E): E => {
  switch (e.op) {
    case 'var': return copyVariable(e, {op: 'var', name: markedName(e.name)})
    case 'const': return e
    case 'mul': return {...e, a: markedE(e.a)}
    case 'if': return {op: 'if', c: marked(e.c), then: markedE(e.then), else: markedE(e.else)}
    case 'get': return {op: 'get', map: e.map, key: markedE(e.key)}
    case 'add': case 'sub': case 'min': case 'max': case 'prod': case 'tup': return {...e, a: markedE(e.a), b: markedE(e.b)}
    case 'proj': return {...e, a: markedE(e.a)}
  }
}
const marked = (c: C): C => c.op === 'flag' ? c : c.op === 'all' ? {...c, c: marked(c.c), ...(c.witness ? {witness: markedE(c.witness)} : {})} : c.op === 'not' ? {op: 'not', x: marked(c.x)} : c.op === 'and' || c.op === 'or' ? {op: c.op, xs: c.xs.map(marked)} : {...c, a: markedE(c.a), b: markedE(c.b)}

type Spec = {
  name: string
  // (the ∀ search's ghosts, exists.ts's skolemOf: added to the machine the rule builds)
  ghost?: (m: Machine) => Machine
  params: [string, Kind<unknown>][]
  inputs: [string, Kind<unknown>][]
  state: [string, number | bigint | ((p: never) => TermLike)][]
  maps: [string, number][]
  // Relations over sorts (in `maps`, each starting empty): each with the sort of each of its places.
  rels?: [string, string[]][]
  sorts?: string[]
  lists?: string[]
  // Maps and lists of a kind: their parts are in `maps` (and the length in `state`).
  cells?: [string, Kind<unknown>][]
  items?: [string, Kind<unknown>][]
  nodes?: [string, Kind<unknown>, string[], Record<string, NodeFold<unknown, string>>][]
  // State variables declared by a kind: each a value over the kind's variables (in `state`, one entry each).
  kinded?: [string, Kind<unknown>][]
  carried?: string[]
  counts?: [string, (env: never) => {below: TermLike, body: (x: Term, k: Term, y: Term) => Cond | TermLike, base?: number}][]
  // Sequences a request carries (in `carried`, each length an input <name>_len), and tables of them (in `carried` with
  // <name>_base and <name>_len, the number of rows an input <name>_rows).
  seqs?: string[]
  seqTables?: string[]
  // Lists of a kind a request carries, each with its folds (their maps are carried too).
  lists2?: [string, Kind<unknown>, Record<string, ListFold<unknown>>, Record<string, ListLemma>][]
  fns?: [string, FnDef][]
  facts?: ((env: never) => Record<string, Cond | Forall>)[]
  // The divisors the rule's laws, step laws, liveness and decisions divide by (modBy, divBy): the machine declares
  // div$k and mod$k for each, beside those its own terms read. Shared by every rule made from this one.
  arith?: Set<number>
  bigArith?: Set<bigint>
  // Sums over a map's keys the machine declares beside those its own terms read: the ones a prover entry's laws, step
  // laws, liveness or decision read (withSumsOf), and those the search adds (withMapSums). Defining a law adds none: a
  // law that reads M.sum() leaves its rule, and every rule made from it, as they were (up to 0.30.0 it added the sum to
  // all of them, which changed what they decode and compile to, and broke crossCheck).
  sumsRead?: Set<string>
  flags: ((env: never) => Record<string, Cond>)[]
  step?: (env: never) => Record<string, TermLike | MapWrite | undefined>
  pre: ((p: never) => Cond)[]
  assume: ((env: never) => Cond)[]
  record?: string[]
  sums: [string, (r: never, p: never) => TermLike][]
  queries: [string, (r: never, v: never) => TermLike][]
  // Least keys the runtimes find in the state (Rule.least): each an input of kind maybe(nat).
  leasts?: [string, (env: never) => LeastDef][]
  keep?: (env: never) => Cond
  relations?: (env: never) => Relation[]
  prune?: {order: string, after: (p: never) => TermLike}
}

// P params, I inputs, S state, M maps, F flags, R a history's record, Su its sums, Q its queries: each a record of the
// values the builders hand out, grown by each call.
export class Rule<P extends Obj = {}, I extends Obj = {}, S extends Obj = {}, M extends Obj = {}, F extends Obj = {}, R extends Obj = {}, Su extends Obj = {}, Q extends Obj = {}> {
  constructor(private readonly spec: Spec) { inheritSource(spec, this) }
  private with(more: Partial<Spec>): never { const next = new Rule({...this.spec, ...more}); inheritSource(this, next, Object.keys(more).every(k => k === 'arith' || k === 'bigArith' || k === 'sumsRead')); return next as never }
  get name() { return this.spec.name }
  // For core/discover.ts: the functions and carried lists the rule reads, and the same rule with functions made again
  // and lemmas added to its lists' folds (each proven here, as carriesList proves its own).
  get parts(): {params: [string, Kind<unknown>][], inputs: [string, Kind<unknown>][], fns: [string, FnDef][], lists: [string, Kind<unknown>, Record<string, ListFold<unknown>>, Record<string, ListLemma>][]} {
    return {params: this.spec.params, inputs: this.spec.inputs, fns: this.spec.fns ?? [], lists: this.spec.lists2 ?? []}
  }
  withParts(fns: Record<string, FnDef>, listLemmas: Record<string, Record<string, ListLemma>> = {}): this {
    const lists = (this.spec.lists2 ?? []).map(([n, k, fs, ls]) => [n, k, fs, {...ls, ...(listLemmas[n] ?? {})}] as [string, Kind<unknown>, Record<string, ListFold<unknown>>, Record<string, ListLemma>])
    for (const [n, k, fs, ls] of lists) if (listLemmas[n]) {
      const v2 = new CarriedList(n, k, v(`${n}_len`), fs, part => new MapRef(part, 0), ls, undefined, this.spec.params).prove()
      if (!(v2.proven && v2.checked)) throw new Unproven(`${n}'s fold lemmas`, v2)
    }
    return this.with({fns: (this.spec.fns ?? []).map(([n, d]) => [n, fns[n] ?? d] as [string, FnDef]), lists2: lists})
  }

  // The same rule with the sum of every map its step writes (each a map of the state starting at 0 everywhere, whose sum
  // the kernel keeps exact: kernel.ts's sumMachine), beside the sums it reads: what the search proposes laws over where
  // a law is about the cells of a map against a total (a balance at most the supply). Undefined where there is none.
  withMapSums(checkCovers = true): this | undefined {
    const m = this.machine
    if (m.history) return undefined
    const have = new Set(Object.keys(m.sums ?? {})), more = new Set(this.spec.sumsRead ?? []), arity = mapArities(m), kinds = checkCovers ? this.kindLaws() : []
    for (const [map, init] of Object.entries(m.maps ?? {})) {
      // (a map keyed by tuples has no sum read at one key: a sum's term reads its maps at the key alone)
      if (init !== 0 || !m.step.maps?.[map] || (m.inputMaps ?? []).includes(map) || (arity[map] ?? 1) > 1) continue
      const name = (new MapRef(map, 0).sum().e as {name: string}).name
      if (have.has(name)) continue
      try {
        const cand: Machine = {...m, sums: {...m.sums, ...withSumResets(m, sumsIn([], [name]))}}
        const {goals} = sumMachine(cand, undefined, kinds)
        if (checkCovers && goals.length && refusedSumCover(cand, kinds)) continue
        more.add(name)
      } catch { /* a sum the kernel takes no cover of */ }
    }
    return more.size > (this.spec.sumsRead?.size ?? 0) ? this.with({sumsRead: more}) : undefined
  }

  params<K extends Kinds>(kinds: K): Rule<P & ValuesOf<K>, I, S, M, F, R, Su, Q> { return this.with({params: [...this.spec.params, ...Object.entries(kinds)]}) }
  inputs<K extends Kinds>(kinds: K): Rule<P, I & ValuesOf<K>, S, M, F, R, Su, Q> { return this.with({inputs: [...this.spec.inputs, ...Object.entries(kinds)]}) }
  // Each variable starts at a natural or at a term over the params, or is declared by a kind and starts where `from`
  // says: `.state({balance: int.from(-5), status: oneOf('open', 'closed').from('open'), note: maybe(nat).from(null)})`.
  state<T extends Record<string, number | bigint | ((p: P) => TermLike) | Init<unknown>>>(init: T): Rule<P, I, S & {[k in keyof T]: T[k] extends Init<infer V> ? V : Term}, M, F, R, Su, Q> {
    const entries: [string, number | bigint | ((p: never) => TermLike)][] = [], kinded: [string, Kind<unknown>][] = []
    for (const [n, x] of Object.entries(init)) {
      if (typeof x === 'number' || typeof x === 'bigint' || typeof x === 'function') { entries.push([n, x as number | bigint | ((p: never) => TermLike)]); continue }
      const {kind, init: start} = x as Init<unknown>
      kinded.push([n, kind])
      if (typeof start === 'function') { const parts = (p: never) => { const value = (start as (p: never) => unknown)(p); const stored = kind.store(n, value); if (Object.values(stored).some(t => { const f = fixedFailure(t); return f && f.ok !== false })) throw new Error(`primitive traps in initializer ${n} are not supported`); return stored }; for (const part of kind.vars(n)) entries.push([part, p => parts(p)[part]!]) }
      else if (kind.usesBigInt()) { const enc = kind.encodeBig(n, start); for (const part of kind.vars(n)) entries.push([part, enc[part]!]) }
      else { const enc = kind.encode(n, start); for (const part of kind.vars(n)) entries.push([part, enc[part]!]) }
    }
    return this.with({state: [...this.spec.state, ...entries], kinded: [...(this.spec.kinded ?? []), ...kinded]})
  }
  // A map of naturals starts every cell at a natural; a map of a kind at the kind's value: `record({...}).from({...})`.
  maps<T extends Record<string, number | Init<unknown>>>(init: T): Rule<P, I, S, M & {[k in keyof T]: T[k] extends Init<infer V> ? CellsRef<V> : MapRef}, F, R, Su, Q> {
    const maps: [string, number][] = [], cells: [string, Kind<unknown>][] = []
    for (const [n, x] of Object.entries(init)) {
      if (typeof x === 'number') { maps.push([n, x]); continue }
      const {kind, init: start} = x as Init<unknown>
      if (typeof start === 'function') throw new Error(`map ${n}: every cell starts at one value (not a term over the params)`)
      cells.push([n, kind])
      if (kind.usesBigInt()) {
        const enc = kind.encodeBig(n, start)
        for (const part of kind.vars(n)) {
          const val = enc[part]!
          if (val > SAFE_BIG) throw new RangeError(`map ${n}: default cell value ${val} exceeds safe integer range; start maps at 0`)
          maps.push([part, Number(val)])
        }
      } else {
        const enc = kind.encode(n, start)
        for (const part of kind.vars(n)) maps.push([part, enc[part]!])
      }
    }
    return this.with({maps: [...this.spec.maps, ...maps], cells: [...(this.spec.cells ?? []), ...cells]})
  }
  // Sorts: names for sets of identities (nodes, packets, values), unbounded, read only by equality; a relation's places
  // and a law's keys name theirs. Relations over them, each starting empty: `.relations({route: ['Node', 'Node']})`.
  sorts(...names: string[]): Rule<P, I, S, M, F, R, Su, Q> { return this.with({sorts: [...(this.spec.sorts ?? []), ...names]}) }
  // (`.relations(env => [...])`, a function, is a history's relations, below)
  relations<T extends Record<string, readonly string[]>>(rels: T): Rule<P, I, S, M & {[k in keyof T]: RelRef}, F, R, Su, Q>
  relations(f: (env: P & I & Su & Q) => Relation[]): Rule<P, I, S, M, F, R, Su, Q>
  relations(x: Record<string, readonly string[]> | ((env: never) => Relation[])): never {
    if (typeof x === 'function') return this.with({relations: x})
    for (const [n, sorts] of Object.entries(x)) for (const so of sorts) if (!(this.spec.sorts ?? []).includes(so)) throw new Error(`relation ${n}: ${so} is no sort of ${this.spec.name} (.sorts(...) first)`)
    return this.with({maps: [...this.spec.maps, ...Object.keys(x).map(n => [n, 0] as [string, number])], rels: [...(this.spec.rels ?? []), ...Object.entries(x).map(([n, so]) => [n, [...so]] as [string, string[]])]})
  }
  // Integers (Int), each starting at an integer or at one over the params; kept as two naturals, <name> and <name>$neg.
  ints<T extends Record<string, number | ((p: P) => IntLike)>>(init: T): Rule<P, I, S & {[k in keyof T]: Int}, M, F, R, Su, Q> {
    return this.state(Object.fromEntries(Object.entries(init).map(([n, x]) => [n, int.from(x as Raw)]))) as never
  }
  // Decimals with `places` places (Decimal), each starting at a number, a string ("12.50"), a bigint (for repr: 'bigint'), or one over the params.
  decimals<T extends Record<string, number | string | bigint | ((p: P) => DecimalLike)>>(places: number, init: T, opts?: DecimalOptions): Rule<P, I, S & {[k in keyof T]: Decimal}, M, F, R, Su, Q> {
    const kind = decimal(places, opts)
    return this.state(Object.fromEntries(Object.entries(init).map(([n, x]) => [n, kind.from(x as Raw)]))) as never
  }
  // Lists, each empty at the start: a map of positions and its length <name>_len (ListRef).
  lists<const N extends string>(...names: N[]): Rule<P, I, S & {[k in N as `${k}_len`]: Term}, M & {[k in N]: ListRef}, F, R, Su, Q> {
    return this.with({maps: [...this.spec.maps, ...names.map(n => [n, 0] as [string, number])], state: [...this.spec.state, ...names.map(n => [`${n}_len`, 0] as [string, number])], lists: [...(this.spec.lists ?? []), ...names]})
  }
  // Lists whose items are values of a kind, each empty at the start (or `lens[name]` items of 0: a C array's): one list
  // per variable of the kind, of one length <name>_len (ItemsRef).
  items<T extends Record<string, Kind<unknown>>>(kinds: T, lens: Partial<Record<keyof T & string, number>> = {}): Rule<P, I, S & {[k in keyof T & string as `${k}_len`]: Term}, M & {[k in keyof T]: ItemsRef<T[k] extends Kind<infer V> ? V : never>}, F, R, Su, Q> {
    const entries = Object.entries(kinds)
    return this.with({maps: [...this.spec.maps, ...entries.flatMap(([n, k]) => k.vars(n).map(part => [part, 0] as [string, number]))],
      state: [...this.spec.state, ...entries.map(([n]) => [`${n}_len`, (lens as Record<string, number>)[n] ?? 0] as [string, number])], items: [...(this.spec.items ?? []), ...entries]})
  }
  // A table of nodes, empty at the start (NodeTable): a tree in the state, made one node a step.
  nodes<const N extends string, V, const C extends string, Fd extends string = never>(name: N, of: Kind<V>, children: readonly C[], folds: {[f in Fd]: NodeFold<V, C, Fd, TablesOf<M>>} = {} as {[f in Fd]: NodeFold<V, C, Fd, TablesOf<M>>}):
    Rule<P, I, S & {[k in N as `${k}_size`]: Term}, M & {[k in N]: NodeTable<V, C, Fd>}, F, R, Su, Q> {
    for (const c of children) if (!/^[A-Za-z_][A-Za-z0-9_]*$/.test(c) || c === 'value') throw new Error(`${name}: ${c} can't name a child`)
    for (const f of Object.keys(folds)) if (!/^[A-Za-z_][A-Za-z0-9_]*$/.test(f)) throw new Error(`${name}: ${f} is not a plain fold name`)
    distinctNames(name, [...children])
    const maps: [string, number][] = [...of.vars(name).map(part => [part, 0] as [string, number]), ...children.map(c => [`${name}^${c}`, 0] as [string, number]),
      ...Object.entries(folds).map(([f, d]) => [`${name}$${f}`, (d as NodeFold<V, C, Fd>).empty] as [string, number])]
    return this.with({maps: [...this.spec.maps, ...maps], state: [...this.spec.state, [`${name}_size`, 0]], nodes: [...(this.spec.nodes ?? []), [name, of, [...children], folds as never]]})
  }
  // Functions defined outside the rule (fn, divBy, modBy), read like params that take arguments: f(x).
  fns<T extends Record<string, FnDef>>(defs: T): Rule<P & {[k in keyof T]: (...args: TermLike[]) => Term}, I, S, M, F, R, Su, Q> {
    return this.with({fns: [...(this.spec.fns ?? []), ...Object.entries(defs)]})
  }
  // What is given about the functions (with their own facts): laws over the params and functions, each by name.
  facts(f: (p: P) => Record<string, Cond | Forall>): Rule<P, I, S, M, F, R, Su, Q> { return this.with({facts: [...(this.spec.facts ?? []), f as (env: never) => Record<string, Cond | Forall>]}) }
  // Maps each request carries whole (a set of names, say: cells 0 or 1), every cell past them 0; read like any map.
  carries<const N extends string>(...names: N[]): Rule<P, I & {[k in N]: MapRef}, S, M, F, R, Su, Q> { return this.with({carried: [...(this.spec.carried ?? []), ...names]}) }
  // Counts (Machine.counts): `.counts({votes: env => ({below: env.size, body: (x, k) => env.Vote.at(k).eq(x.plus(1))})})`;
  // each a map no step writes, at x the number of keys k below the bound where the body holds (or its sum), read by the
  // flags, the assumption and the step at the request's view, and by a law at the state. With `base`, a count over two
  // parameters, read at the key base·a + b (b < base): `body: (a, k, b) => …`.
  counts<T extends Record<string, (env: P & I & S & M) => {below: TermLike, body: (x: Term, k: Term, y: Term) => Cond | TermLike, base?: number}>>(cs: T): Rule<P, I & {[k in keyof T]: MapRef}, S, M, F, R, Su, Q> {
    return this.with({counts: [...(this.spec.counts ?? []), ...Object.entries(cs)] as never})
  }
  // Sequences each request carries (SeqRef): `.carriesSeq('Path')`, then `Path.at(i)`, `Path.len`, `A.prefixOf(B)`; the
  // request gives each as an array of naturals.
  carriesSeq<const N extends string>(...names: N[]): Rule<P, I & {[k in N]: SeqRef}, S, M, F, R, Su, Q> {
    return this.with({carried: [...(this.spec.carried ?? []), ...names], inputs: [...this.spec.inputs, ...names.map(n => [`${n}_len`, nat] as [string, Kind<unknown>])], seqs: [...(this.spec.seqs ?? []), ...names]})
  }
  // Tables of sequences each request carries (SeqTable): `.carriesSeqs('Paths')`, then `Paths.row(r)`, `Paths.rows`; the
  // request gives each as an array of arrays of naturals.
  carriesSeqs<const N extends string>(...names: N[]): Rule<P, I & {[k in N]: SeqTable}, S, M, F, R, Su, Q> {
    return this.with({carried: [...(this.spec.carried ?? []), ...names.flatMap(n => [n, `${n}_base`, `${n}_len`])], inputs: [...this.spec.inputs, ...names.map(n => [`${n}_rows`, nat] as [string, Kind<unknown>])], seqTables: [...(this.spec.seqTables ?? []), ...names]})
  }
  // A list of values of a kind each request carries, with folds over it and lemmas about the folds (CarriedList):
  //   .carriesList('Lines', record({amount: nat}), {total: {from: 0, step: (acc, line) => acc.plus(line.amount)}})
  // Each fold's start and step, and each lemma, may read the params declared before it.
  carriesList<const N extends string, V, Fd extends string = never>(name: N, of: Kind<V>, folds: Record<Fd, ListFold<V, P>> = {} as Record<Fd, ListFold<V, P>>,
    lemmas: Record<string, (acc: Record<Fd, Term>, i: Term, p: P) => Cond> = {}): Rule<P, I & {[k in N]: CarriedList<V, Fd>}, S, M, F, R, Su, Q> {
    const entries = [[name, of, folds, lemmas]] as unknown as [string, Kind<unknown>, Record<string, ListFold<unknown>>, Record<string, ListLemma>][]
    for (const [n, , fs] of entries) for (const f of Object.keys(fs)) if (!/^[A-Za-z_][A-Za-z0-9_]*$/.test(f)) throw new Error(`${n}: ${f} is not a plain fold name`)
    // The folds' lemmas, proven now (a lemma that isn't throws, with the verdict).
    for (const [n, k, fs, ls] of entries) {
      const v2 = new CarriedList(n, k, v(`${n}_len`), fs, part => new MapRef(part, 0), ls, undefined, this.spec.params).prove()
      if (!(v2.proven && v2.checked)) throw new Unproven(`${n}'s fold lemmas`, v2)
    }
    for (const [n, , fs] of entries) for (const f of Object.keys(fs)) if (!/^[A-Za-z_][A-Za-z0-9_]*$/.test(f)) throw new Error(`${n}: ${f} is not a plain fold name`)
    const maps = entries.flatMap(([n, k, fs]) => [...k.vars(n), ...Object.keys(fs).map(f => `${n}$${f}`)])
    return this.with({carried: [...(this.spec.carried ?? []), ...maps], inputs: [...this.spec.inputs, ...entries.map(([n]) => [`${n}_len`, nat] as [string, Kind<unknown>])], lists2: [...(this.spec.lists2 ?? []), ...entries]})
  }
  // Named conditions of the step, decided once per step before it; each call's flags may read the earlier calls'. A flag
  // named again replaces the earlier definition in place (what a variant needs: one call, the step unchanged); the new
  // definition may read only the flags defined before the original's place, as the kernel checks.
  flags<T extends Record<string, Cond>>(f: (env: P & I & S & M & F & Su & Q) => T): Rule<P, I, S, M, F & {[k in keyof T]: Cond}, R, Su, Q> {
    return this.with({flags: [...this.spec.flags, f as (env: never) => Record<string, Cond>]})
  }
  // The step (replaces an earlier one, so a variant is one call away): its updates read the state before it.
  step(f: (env: P & I & S & M & F & Su & Q) => Update<S, M>): Rule<P, I, S, M, F, R, Su, Q> {
    return this.with({step: f as (env: never) => Record<string, TermLike | MapWrite | undefined>})
  }
  // A precondition on the params: the laws are claimed only for params that meet it.
  pre(f: (p: P) => Cond): Rule<P, I, S, M, F, R, Su, Q> { return this.with({pre: [...this.spec.pre, f as (p: never) => Cond]}) }
  // What every request satisfies (with the input kinds' own assumptions): it holds at each step, not at the start.
  assume(f: (env: P & I & S & M & F & Su & Q) => Cond): Rule<P, I, S, M, F, R, Su, Q> { return this.with({assume: [...this.spec.assume, f as (env: never) => Cond]}) }

  // A history: the requests the step keeps, each recorded with these inputs.
  log<const N extends keyof I & string>(...record: N[]): Rule<P, I, S, M, F, Pick<I, N>, Su, Q> { return this.with({record}) }
  // State equal to the sum over the history of a term of the record and the params.
  sums<T extends Record<string, (r: R, p: P) => TermLike>>(sums: T): Rule<P, I, S, M, F, R, Su & {[k in keyof T]: Term}, Q> {
    return this.with({sums: [...this.spec.sums, ...Object.entries(sums) as [string, (r: never, p: never) => TermLike][]]})
  }
  // An input the runtime computes: the sum over the history before the request of a term of the record, the params and
  // the request's other inputs.
  queries<T extends Record<string, (r: R, v: P & I) => TermLike>>(queries: T): Rule<P, I, S, M, F, R, Su, Q & {[k in keyof T]: Term}> {
    return this.with({queries: [...this.spec.queries, ...Object.entries(queries) as [string, (r: never, v: never) => TermLike][]]})
  }
  // Ordered collections, as a keyed map and the least key the step reads: `name`, a Maybe (none where no key meets
  // `where`), the key where `where` holds that is least by `by`, compared part by part (`desc(t)`: the greatest first).
  // The runtimes find it in the state before the step (the smaller key where all tie); the kernel knows it only by the
  // assumption it adds: where some, `where` holds there and it is at most every key `where` holds at, by `by`; where
  // none, `where` holds nowhere. A priority queue, a sorted map's first entry, a list's first item by insertion:
  //   .least({best: ({Asks}) => ({where: k => Asks.at(k).has, by: k => [Asks.at(k).price, Asks.at(k).seq]})})
  //   .step(({best, Asks}) => ({Asks: Asks.set(best.inner, ...)}))     (best.isSome, best.inner)
  least<T extends Record<string, (env: P & I & S & M & Su & Q) => LeastDef>>(defs: T): Rule<P, I, S, M, F, R, Su, Q & {[k in keyof T]: Maybe<Term>}> {
    return this.with({leasts: [...(this.spec.leasts ?? []), ...Object.entries(defs) as [string, (env: never) => LeastDef][]]})
  }
  keep(f: (env: P & I & S & M & F & Su & Q) => Cond): Rule<P, I, S, M, F, R, Su, Q> { return this.with({keep: f as (env: never) => Cond}) }
  // Requests come in nondecreasing `order`; a record whose order plus `after` is at most the request's is dropped
  // (the kernel proves it adds nothing to any query).
  prune(order: keyof R & string, after: (p: P) => TermLike): Rule<P, I, S, M, F, R, Su, Q> { return this.with({prune: {order, after: after as (p: never) => TermLike}}) }

  // A law about the params, the state, the maps and the sums (not a request): `forall` for every key of a map.
  law(name: string, f: (env: P & S & M & Su) => Cond | Forall): Law {
    const out = withSource(this.lawOf(name, f(this.env({flags: false, inputs: false, queries: false}) as never)), {law: f as never})
    if (!inKindLaws) { const list = ownedRuleLaws.get(this as never) ?? []; list.push(out); ownedRuleLaws.set(this as never, list) }
    return out
  }
  private lawOf(name: string, out: Cond | Forall): Law {
    const key = binder('key', ++keyCounter)
    if (out instanceof Cond) { const p = prenex(out.c, `law ${name}`, key); return this.divides(this.someOf(name, out, p ? {name, forall: key, holds: p, ...(out.c.op === 'all' && out.c.finite !== undefined ? {finite: out.c.finite} : {})} : {name, holds: out.c})) }
    const [k1, more] = keysFor(out), inner = out.forall(v(k1), ...more.map(v)), holds = inner.c
    if (hasFinite(holds)) throw new Error(`law ${name}: a finite universal is one whole law, not inside forall`)
    return this.divides(this.someOf(name, inner, more.length ? {name, forall: k1, keys: more, holds} : {name, forall: k1, holds: prenex(holds, `law ${name}`, k1, true) ?? holds}))
  }
  // A law's existentials (exists), pulled out before it: `some` its naturals, `witness` the ones given (a ghost's step
  // read with the step's own values).
  private someOf(name: string, out: Cond, law: Law): Law {
    if (!out.ex?.length) return law
    const {vars} = pulledOut([out], `law ${name}`), bs = out.ex
    const terms = Object.assign({}, ...bs.map(b => b.terms ?? {})) as Record<string, E>
    const ghost: Record<string, {start: E, step: E}> = {}
    const env = bs.some(b => b.step) ? this.env({}) : {}
    for (const b of bs) if (b.start && b.step) { const st = b.step(env); for (const n of b.vars) ghost[n] = {start: b.start[n] ?? {op: 'const', value: 0}, step: st[n] ?? variable(n)} }
    const witness = {...(Object.keys(terms).length ? {terms} : {}), ...(Object.keys(ghost).length ? {ghost} : {})}
    return {...law, some: vars, ...(Object.keys(witness).length ? {witness} : {})}
  }
  // What a law, a step law or a decision divides by, noted so the machine declares it (Spec.arith / Spec.bigArith).
  private divides<T extends object>(x: T): T {
    if (this.spec.arith) divisorsIn([x as never], this.spec.arith)
    if (this.spec.bigArith) bigDivisorsIn([x as never], this.spec.bigArith)
    const names = this.names().map(([n]) => n)
    return encodeBinders(x, names, 'then' in x ? names.map(n => `${n}'`) : [])
  }
  // The same rule declaring every sum over a map's keys these read (laws, step laws, a liveness, a decision's goal), as
  // each prover entry takes it; this rule itself unchanged. The rule where they read none it doesn't already declare.
  withSumsOf(...xs: unknown[]): this {
    const had = this.spec.sumsRead ?? new Set<string>(), names = Object.keys(sumsIn(xs) ?? {}).filter(n => !had.has(n))
    return names.length ? this.with({sumsRead: new Set([...had, ...names])}) : this
  }
  // Divide by these too (inferLaws' candidates): the machine declares div$k and mod$k for each.
  dividesBy(...ks: (number | bigint)[]): this {
    for (const k of ks) {
      if (typeof k === 'bigint') (this.spec.bigArith ??= new Set()).add(bigDivisor(k, 'dividesBy'))
      else (this.spec.arith ??= new Set()).add(divisor(k, 'dividesBy'))
    }
    this.carriedBounds = undefined
    return this
  }
  // The same rule dividing by these too, its own divisors left as they are.
  withDivisors(...ks: number[]): this { return this.with({arith: new Set([...(this.spec.arith ?? []), ...ks.map(k => divisor(k, 'withDivisors'))])}) }

  // What the kinds keep true of the state and of the maps and lists of a kind (Kind.invariant: a flag 0 or 1, a choice or
  // a case in range, a presence bit 0 or 1), as laws: proveRule, proveSteps and proveLeadsTo prove them beside the laws
  // they are given, so a law may lean on "the hold is idle, holding or released" without stating it; give them to
  // toLean (or the kernel) with the rest.
  // (the same laws each time, their keys' names too: a goal built from them again is the same goal, whose tree
  // kernel/prove.ts's withTrees keeps)
  private kinds?: Law[]
  kindLaws(): Law[] { return [...(this.kinds ??= this.kindLawsOf())] }
  private kindLawsOf(): Law[] {
    const prev = inKindLaws
    inKindLaws = true
    try {
      const out: Law[] = []
      const of = (env: unknown, n: string) => (env as Record<string, unknown>)[n]
      for (const [n, k] of this.spec.kinded ?? []) if (k.invariant(k.value(n)).length) out.push(this.law(`${n} is a value of its kind`, env => all(...k.invariant(of(env, n)))))
      for (const [n, k] of [...this.spec.cells ?? [], ...this.spec.items ?? []]) if (k.invariant(k.value(n)).length) {
        out.push(this.law(`every ${n} cell is a value of its kind`, env => forall(key => all(...k.invariant((of(env, n) as CellsRef<unknown>).at(key))))))
      }
      for (const [n, k] of this.spec.nodes ?? []) {
        if (k.invariant(k.value(n)).length) out.push(this.law(`every ${n} node is a value of its kind`, env => forall(key => all(...k.invariant((of(env, n) as NodeTable<unknown>).at(key))))))
        for (const [name] of (this.env({flags: false, inputs: false, queries: false})[n] as NodeTable<unknown>).laws()) out.push(this.law(name, env => (of(env, n) as NodeTable<unknown>).laws().find(([m]) => m === name)![1]))
      }
      return out
    } finally { inKindLaws = prev }
  }

  // A law about one step, for every request the rule allows: `then(before, after)` relates what the step reads (params,
  // the request, state, maps, flags, sums, queries) to the state, maps and sums after it. `when` narrows the requests.
  //   counter.stepLaw('never goes back', ({used}, after) => used.atMost(after.used))
  stepLaw(name: string, then: (before: P & I & S & M & F & Su & Q, after: S & M & Su) => Cond | Forall, when?: (before: P & I & S & M & F & Su & Q) => Cond): StepLaw {
    const env = this.env() as never
    const after = this.afterEnv()
    const out = then(env, after as never), w = when ? {when: when(env).c} : {}
    const key = binder('key', ++keyCounter), src: Sources = {step: {then: then as never, ...(when ? {when: when as never} : {})}}
    const res = (() => {
      if (out instanceof Cond) { const p = prenex(out.c, `step law ${name}`, key); return withSource(this.divides(p ? {name, forall: key, then: p, ...w} : {name, then: out.c, ...w}), src) }
      const [k1, more] = keysFor(out), c = out.forall(v(k1), ...more.map(v)).c
      return withSource(this.divides(more.length ? {name, forall: k1, keys: more, then: c, ...w} : {name, forall: k1, then: prenex(c, `step law ${name}`, k1, true) ?? c, ...w}), src)
    })()
    const list = ownedRuleStepLaws.get(this as never) ?? []
    list.push(res)
    ownedRuleStepLaws.set(this as never, list)
    return res
  }

  // A law about k steps in a row (k from 2 to 64): `then(first, last, requests)` relates what the first step reads to the
  // state, maps and sums after the last, with each step's request and queries (requests[0] is the first's); `when(before,
  // j)` narrows the j-th step's request (j from 0), read at the state that step starts from.
  //   meter.stepsLaw('two requests spend at most 2m', 2, ({spent, m}, after) => after.spent.atMost(spent.plus(m).plus(m)))
  stepsLaw(name: string, k: number, then: (first: P & I & S & M & F & Su & Q, last: S & M & Su, requests: (I & Q)[]) => Cond | Forall, when?: (before: P & I & S & M & F & Su & Q, j: number) => Cond | undefined): StepLaw {
    const env = this.env() as never
    const after = this.afterEnv()
    // The j-th request's values over marked names, renamed to the kernel's input@j once built.
    const mark = (j: number) => `?step${j}:`
    const requests = Array.from({length: k}, (_, j) => {
      if (j === 0) return Object.fromEntries([...this.spec.inputs.map(([n]) => n), ...this.spec.queries.map(([n]) => n)].map(n => [n, (env as Record<string, unknown>)[n]]))
      return Object.fromEntries([...this.spec.inputs.map(([n, kind]) => [n, kind.value(n, mark(j + 1))]), ...this.spec.queries.map(([n]) => [n, v(`${mark(j + 1)}${n}`)])])
    })
    const out = then(env, after as never, requests as never)
    const whens = when ? Array.from({length: k}, (_, j) => when(env, j)) : []
    while (whens.length && whens.at(-1) === undefined) whens.pop()
    const w = whens.length ? {when: whens.map(c => (c ?? lit(0).atMost(0)).c)} : {}
    const key = binder('key', ++keyCounter)
    const allowedMarks = [...this.names().map(([n]) => `${n}'`), ...namesIn(requests as unknown as C)]
    const markLaw = (c: C, keys: string[] = []) => {
      guardReserved({...(keys.length ? {forall: keys[0], keys: keys.slice(1)} : {}), then: c}, allowedMarks)
      return marked(c)
    }
    if (out instanceof Cond) { const p = prenex(out.c, `step law ${name}`, key); return this.divides(p ? {name, steps: k, forall: key, then: markLaw(p, [key]), ...w} : {name, steps: k, then: markLaw(out.c), ...w}) }
    const [k1, more] = keysFor(out), c = out.forall(v(k1), ...more.map(v)).c
    return this.divides(more.length ? {name, steps: k, forall: k1, keys: more, then: markLaw(c, [k1, ...more]), ...w} : {name, steps: k, forall: k1, then: markLaw(prenex(c, `step law ${name}`, k1, true) ?? c, [k1]), ...w})
  }

  // "Whenever `from` holds, `to` holds later", in every run that takes each helpful request infinitely often: proven by
  // a rank (a natural over the state and params, or several compared in order) that no step raises while `from` holds
  // and `to` doesn't, except by reaching `to`, and that each helpful request lowers (or it reaches `to`). A helpful
  // request names some inputs by terms over the state and params, the rest left free; with several, each comes with the
  // region where it helps (`when`), some region always holds, and a step that keeps the rank keeps its region.
  //   queue.leadsTo('every ticket is served', {from: ({t, next, served}) => t.lt(next).and(served.atMost(t)), to: ({t, served}) => served.gt(t),
  //     rank: ({t, served}) => t.plus(1).minus(served), helpful: () => ({op: 1})})
  //   batches.leadsTo('every batch is done', {from: () => yes, to: ({waiting, items}) => waiting.eq(0).and(items.eq(0)),
  //     rank: ({waiting, items}) => [waiting, items], helpful: [{when: ({items}) => items.gt(0), request: () => ({op: 1})}, {when: ({items}) => items.eq(0), request: () => ({op: 0})}]})
  // With no rank, proveLeadsTo finds one from the rule's runs (core/cycles.ts's findLeadsTo).
  // `fairness: 'strong'`: each helpful request taken in its region infinitely often wherever it is allowed there
  // infinitely often (an event that keeps coming back is taken). Its regions need not stay; a helpful request may move to
  // the region of one of a higher `levels` (found where left out) instead of reaching `to` or lowering the rank:
  //   job.leadsTo('every job ends', {..., fairness: 'strong', helpful: [{when: waiting, request: fetch}, {when: active, request: fail}]})
  // About every key: callbacks that take a second parameter, the key (one for every key, the same in every callback):
  //   outbox.leadsTo('every row is published', {from: ({Rows}, k) => Rows.at(k).eq(1), to: ({Pub}, k) => Pub.at(k).eq(1), helpful: (_, k) => ({act: 1, row: k})})
  // The key is a fresh param no step reads (`forall`), which proveLeadsTo adds to the rule (`keyed`): a run of the rule
  // with it is a run of the rule without it, at every value of the key, so the one-machine argument at that param is
  // the law at every key, each key's helpful requests fair on their own (fairness per key).
  leadsTo(name: string, spec: {from: (env: P & S & M & Su, key: Term) => Cond, to: (env: P & S & M & Su, key: Term) => Cond, rank?: (env: P & S & M & Su, key: Term) => TermLike | TermLike[],
    helpful: ((env: P & S & M & Su, key: Term) => Record<string, TermLike>) | {when?: (env: P & S & M & Su, key: Term) => Cond, request: (env: P & S & M & Su, key: Term) => Record<string, TermLike>}[],
    fairness?: 'weak' | 'strong', levels?: number[]}): KeyedLiveness {
    const env = this.env({flags: false, inputs: false, queries: false}) as never
    const fs = [spec.from, spec.to, spec.rank, ...(typeof spec.helpful === 'function' ? [spec.helpful] : spec.helpful.flatMap(h => [h.when, h.request]))]
    const forall = fs.some(f => f && f.length > 1) ? binder('key', ++keyCounter) : undefined, key = (forall ? v(forall) : undefined) as Term
    const req = (f: (env: never, key: Term) => Record<string, TermLike>) => Object.fromEntries(Object.entries(f(env, key)).map(([n, t]) => [n, termOf(t)]))
    const r = spec.rank ? spec.rank(env, key) : [], rank = Array.isArray(r) ? r.map(termOf) : termOf(r)
    const base = {name, from: spec.from(env, key).c, to: spec.to(env, key).c, rank, ...(spec.fairness === 'strong' ? {fairness: 'strong' as const} : {}), ...(spec.levels ? {levels: spec.levels} : {}), ...(forall ? {forall} : {})}
    return this.divides(typeof spec.helpful === 'function' ? {...base, request: req(spec.helpful)} : {...base, helpful: spec.helpful.map(h => ({...(h.when ? {when: h.when(env, key).c} : {}), request: req(h.request)}))})
  }

  // A decision: whenever the params and the request meet `given`, `then` holds. Decisions don't read the state; the
  // functions' facts are assumed at the arguments the decision reads them at, and a carried list's equations (each
  // fold's start, its step and its lemmas) at the list's end, the key before it and every key the decision reads it at.
  // A condition about every key (`everyKey`, `subsetOf`, ...) in `given` or `then` makes the decision a step law of
  // this rule (its conditions as flags, the step left as it is): the flags' quantifiers are what the kernel closes.
  decide(name: string, given: (env: P & I) => Cond | Cond[], then: (env: P & I) => Cond): Decision {
    const env = this.env({flags: false, state: false, queries: false}) as never
    const g = given(env), hyps = [...this.kindAssumptions(), ...this.spec.pre.map(f => f(env as never).c), ...this.spec.assume.map(f => f(env as never).c), ...(Array.isArray(g) ? g : [g]).map(c => c.c)]
    const t = then(env).c
    const lists = (this.spec.lists2 ?? []).map(([n]) => (env as Record<string, unknown>)[n] as CarriedList<unknown>)
    const listed = lists.flatMap(l => l.equationsAt(uniqueTerms([l.len, l.len.minus(1), ...keysRead([...hyps, t], l.maps)])).map(c => c.c))
    const goal: Goal = this.divides({name, hyps: [...listed, ...hyps, {op: 'not', x: t}]})
    const facts = this.spec.fns?.length || this.spec.facts?.length || this.spec.arith?.size || this.spec.bigArith?.size ? factsFor(this.machine, goal) : []
    const d: Decision = {name, rule: this.withSumsOf(goal) as Rule<Obj>, given: hyps, then: t, goal: {name, hyps: [...facts, ...goal.hyps]}}
    if ([...(Array.isArray(g) ? g : [g]).map(c => c.c), t].some(quantifiedIn)) {
      const conds = (e: never) => { const own = given(e); return {given$: all(...(Array.isArray(own) ? own : [own])), then$: then(e)} }
      const r = (this.spec.step ? this : this.step(() => ({}) as never)).flags(conds as never) as unknown as Rule<Obj>
      const flag = (f: string) => (env: object) => (env as Record<string, Cond>)[f]!
      d.steps = {rule: r, law: r.stepLaw(name, flag('then$'), flag('given$'))}
    }
    return withSource(d, {decision: {given: given as never, then: then as never, own: Array.isArray(g) ? g.length : 1}})
  }
  // A decision about two requests under the same params (noninterference, say: requests that differ only in a secret
  // are decided alike). `given` and `then` read both; the second request's inputs are named b.<input> in a witness.
  //   r.relate('the secret is irrelevant', (a, b) => a.user.eq(b.user), (a, b) => a.allowed.iff(b.allowed))
  relate(name: string, given: (a: P & I, b: P & I) => Cond | Cond[], then: (a: P & I, b: P & I) => Cond): Decision {
    const s = this.spec, b = (n: string) => `b.${n}`, own = [...s.inputs.map(([n]) => n), ...(s.carried ?? [])]
    if (s.lists2?.length) throw new Error(`${s.name}: a decision about two requests takes no carried list`)
    const second = (env: Record<string, unknown>) => ({...env, ...Object.fromEntries(own.map(n => [n, env[b(n)]]))}) as never
    const pair = new Rule({...s, inputs: [...s.inputs, ...s.inputs.map(([n, k]) => [b(n), k] as [string, Kind<unknown>])], carried: [...(s.carried ?? []), ...(s.carried ?? []).map(b)],
      assume: [...s.assume, ...s.assume.map(f => (env: never) => f(second(env)))], flags: [], step: undefined, record: undefined, sums: [], queries: [], keep: undefined, relations: undefined, prune: undefined})
    return pair.decide(name, env => given(env as never, second(env)), env => then(env as never, second(env)))
  }

  // Bring a provider contract's exported scalars and maps into this consumer rule's environment as read-only values,
  // so `.flags()`, `.step()`, and `.law()` can read them with full types while mutating them in `.step()` is a TS error.
  assumesContract<Scalars extends string = never, Maps extends string = never>(
    specOrCert: ContractSpec<Scalars, Maps> | ContractCertificate<Scalars, Maps>,
  ): Rule<P & ContractReadEnv<Scalars, Maps>, I, S, M, F, R, Su, Q> {
    const c = 'contract' in specOrCert ? specOrCert.contract : specOrCert
    const haveState = new Set(this.spec.state.map(([n]) => n))
    const haveMaps = new Set(this.spec.maps.map(([n]) => n))
    const extraState: [string, number][] = []
    const extraMaps: [string, number][] = []
    for (const s of c.exports.scalars) if (!haveState.has(s)) extraState.push([s, 0])
    for (const mp of c.exports.maps) if (!haveMaps.has(mp)) extraMaps.push([mp, 0])
    return this.with({
      state: [...this.spec.state, ...extraState],
      maps: [...this.spec.maps, ...extraMaps],
    })
  }

  // Synthesize the weakest kernel-verified guard for `flagName` so all `laws` (and optional `stepLaws`) hold.
  synthesizeGuard(flagName: keyof F & string, laws: Law[], opts?: SynthesizeGuardOptions): SynthesizeGuardResult<Rule<P, I, S, M, F, R, Su, Q>> {
    return synthesizeGuard(this, flagName, laws, opts)
  }

  // Synthesize a guard for `flagName` and return the repaired rule directly (throwing if unproven).
  repairGuard(flagName: keyof F & string, laws: Law[], opts?: SynthesizeGuardOptions): this {
    return repairRule(this, flagName, laws, opts)
  }

  // Prove the given laws and return a fail-closed runtime PolicyShield for this rule.
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  shield(opts: ShieldOptionsFor<{[k in keyof P]: Raw}, {[k in keyof I]: I[k] extends MapRef ? ReadonlySet<number> | readonly number[] | ReadonlyMap<number, number> : I[k] extends SeqRef ? readonly number[] : I[k] extends SeqTable ? readonly (readonly number[])[] : I[k] extends CarriedList<any, any> ? readonly Raw[] : Raw}>): PolicyShieldFor<{[k in keyof P]: Raw}, {[k in keyof I]: I[k] extends MapRef ? ReadonlySet<number> | readonly number[] | ReadonlyMap<number, number> : I[k] extends SeqRef ? readonly number[] : I[k] extends SeqTable ? readonly (readonly number[])[] : I[k] extends CarriedList<any, any> ? readonly Raw[] : Raw}, keyof F & string, Rule<P, I, S, M, F, R, Su, Q>> {
    return createShield(this, opts as never) as never
  }

  // Semantically diff a decision flag between this rule and `other` (equivalent, tighter, looser, or incomparable).
  diff<P2 extends Obj, I2 extends Obj, S2 extends Obj, M2 extends Obj, F2 extends Obj, R2 extends Obj, Su2 extends Obj, Q2 extends Obj>(
    other: Rule<P2, I2, S2, M2, F2, R2, Su2, Q2>,
    opts: DiffRulesOptionsFor<P, S, keyof F & string, P2, keyof F2 & string>,
  ): DiffRulesResult {
    return diffRules(this, other, opts as never)
  }

  // Run rule hygiene checks (dead flags, always-true flags, vacuous step laws, shadowed arms, unsat pre/assume).
  audit(laws: Law[] = [], opts?: AuditOptions): AuditReport {
    return auditRule(this, laws, opts)
  }

  // Discover and prove tight upper/lower linear bounds on `expr` over this rule's reachable states.
  bounds(expr: (env: P & S) => TermLike, opts?: BoundsOptions<P>): BoundsReport {
    return boundsOf(this, expr as never, opts as never)
  }

  // State a universally-quantified per-key liveness property `forall k: from(k) ~> to(k)` on this rule.
  leadsToForAll(name: string, spec: KeyedLivenessSpec<P & S & M & Su>): ForAllLiveness<Rule<P, I, S, M, F, R, Su, Q>> {
    return leadsToForAll(this, name, spec as never)
  }

  // --- what it compiles to ------------------------------------------------------------------------------------------
  private kindAssumptions(which: 'params' | 'inputs' | 'both' = 'both'): C[] {
    const ps = which === 'inputs' ? [] : this.spec.params.flatMap(([n, k]) => k.assume(n))
    const is = which === 'params' ? [] : this.spec.inputs.flatMap(([n, k]) => k.assume(n))
    return [...ps, ...is].map(c => c.c)
  }
  // The state after a step, as a step law reads it: every state variable, sum, map and list, primed.
  private afterEnv(): Record<string, unknown> {
    const after: Record<string, unknown> = {}
    for (const [n] of this.spec.state) after[n] = v(`${n}'`)
    for (const [n] of this.spec.sums) after[n] = v(`${n}'`)
    for (const [n, init] of this.spec.maps) after[n] = new MapRef(`${n}'`, init)
    for (const n of this.spec.lists ?? []) after[n] = new ListRef(`${n}'`, v(`${n}_len'`))
    this.composites(after, part => `${part}'`, n => v(`${n}_len'`))
    for (const [n, k] of this.spec.kinded ?? []) { for (const part of k.vars(n)) delete after[part]; after[n] = k.value(n, primed) }
    return after
  }
  // The values handed to the builders' callbacks.
  private env(parts: {inputs?: boolean, state?: boolean, flags?: boolean, queries?: boolean} = {}): Record<string, unknown> {
    this.distinct()
    const out: Record<string, unknown> = {}
    for (const [n, k] of this.spec.params) out[n] = k.value(n)
    for (const [n, d] of this.spec.fns ?? []) out[n] = fnTerm(n, d)
    if (parts.inputs !== false) {
      for (const [n, k] of this.spec.inputs) out[n] = k.value(n)
      for (const n of this.spec.carried ?? []) out[n] = new MapRef(n, 0)
      for (const [n] of this.spec.counts ?? []) out[n] = new MapRef(n, 0)
      for (const n of this.spec.seqs ?? []) { delete out[`${n}_len`]; out[n] = new SeqRef(new MapRef(n, 0), v(`${n}_len`)) }
      for (const n of this.spec.seqTables ?? []) { for (const part of [`${n}_base`, `${n}_len`, `${n}_rows`]) delete out[part]; out[n] = new SeqTable(n, v(`${n}_rows`)) }
      const ps = Object.fromEntries(this.spec.params.map(([n]) => [n, out[n]]))
      for (const [n, k, fs, ls] of this.spec.lists2 ?? []) { const l = new CarriedList(n, k, v(`${n}_len`), fs, part => new MapRef(part, 0), ls, ps, this.spec.params); for (const part of l.maps) delete out[part]; out[n] = l }
      for (const [n] of this.spec.leasts ?? []) out[n] = maybe(nat).value(n)
    }
    if (parts.state !== false) {
      for (const [n] of this.spec.state) out[n] = v(n)
      for (const [n, init] of this.spec.maps) out[n] = new MapRef(n, init)
      for (const n of this.spec.lists ?? []) out[n] = new ListRef(n, v(`${n}_len`))
      this.composites(out, part => part, n => v(`${n}_len`))
      for (const [n] of this.spec.sums) out[n] = v(n)
      for (const [n, k] of this.spec.kinded ?? []) { for (const part of k.vars(n)) delete out[part]; out[n] = k.value(n) }
    }
    if (parts.queries !== false) for (const [n] of this.spec.queries) out[n] = v(n)
    if (parts.flags !== false) for (const f of this.spec.flags) for (const n of Object.keys(f(out as never))) {
      if (n in out && !(out[n] instanceof Cond && (out[n] as Cond).c.op === 'flag')) throw new Error(`${this.spec.name}: ${n} is a flag and ${this.whatIs(n)}`)
      out[n] = new Cond({op: 'flag', name: n}, scope?.flags[n])
    }
    return out
  }
  // Maps and lists of a kind in place of their parts' maps (and a list's length), each part's map named by `at`.
  private composites(out: Record<string, unknown>, at: (part: string) => string, len: (name: string) => Term): void {
    const init = new Map(this.spec.maps)
    for (const [n, sorts] of this.spec.rels ?? []) out[n] = new RelRef(at(n), sorts)
    for (const [n, k] of this.spec.cells ?? []) { for (const part of k.vars(n)) delete out[part]; out[n] = new CellsRef(n, k, part => new MapRef(at(part), init.get(part)!)) }
    for (const [n, k] of this.spec.items ?? []) { for (const part of k.vars(n)) delete out[part]; out[n] = new ItemsRef(n, k, len(n), part => new ListRef(at(part), len(n))) }
    // eslint-disable-next-line @typescript-eslint/no-explicit-any
    const tables: Record<string, NodeTable<any, any, any>> = {}
    for (const [n, k, cs, fs] of this.spec.nodes ?? []) {
      const t = new NodeTable(n, k, cs, fs, v(at(`${n}_size`)), part => new MapRef(at(part), init.get(part)!), {...tables})
      tables[n] = t
      for (const part of [...k.vars(n), ...cs.map(c => `${n}^${c}`), ...Object.keys(fs).map(f => `${n}$${f}`)]) delete out[part]
      out[n] = t
    }
  }
  // Every name the rule declares is declared once (a flag named again replaces the earlier one, so flags are checked as
  // they are defined): an input and a state variable sharing a name would hand the callbacks only one of them.
  private names(): [string, string][] {
    const s = this.spec
    return [...s.params.map(([n]) => [n, 'a param']), ...(s.fns ?? []).map(([n]) => [n, 'a function']), ...s.inputs.map(([n]) => [n, 'an input']), ...(s.carried ?? []).map(n => [n, 'a carried map']),
      ...s.state.map(([n]) => [n, 'a state variable']), ...s.maps.map(([n]) => [n, 'a map']), ...s.sums.map(([n]) => [n, 'a sum']), ...s.queries.map(([n]) => [n, 'a query']), ...(s.leasts ?? []).map(([n]) => [n, 'a least key']),
      ...[...(s.cells ?? []), ...(s.items ?? [])].filter(([n, k]) => !k.vars(n).includes(n)).map(([n]) => [n, 'a map of a kind']),
      ...(s.nodes ?? []).map(([n]) => [n, 'a table of nodes']),
    ] as [string, string][]
  }
  private whatIs(n: string): string { return this.names().find(([m]) => m === n)?.[1] ?? 'something else' }
  private distinct(): void {
    const seen = new Map<string, string>()
    for (const [n, what] of this.names()) {
      plainDeclaration(this.spec.name, n)
      const had = seen.get(n)
      if (had) throw new Error(`${this.spec.name}: ${n} is ${had} and ${had === what ? 'declared again' : what}; give each a name of its own`)
      seen.set(n, what)
    }
  }
  get machine(): Machine {
    const s = this.spec
    const params = s.params.flatMap(([n, k]) => k.vars(n)), queries = s.queries.map(([n]) => n)
    const inputs = [...s.inputs.flatMap(([n, k]) => k.vars(n)), ...queries]
    const pEnv = this.env({inputs: false, state: false, flags: false, queries: false})
    const env: Record<string, unknown> = this.env({flags: false})
    const declared: Record<string, C> = {}
    for (const f of s.flags) for (const [n, c] of Object.entries(f(env as never))) {
      if (n in env && !(n in declared)) throw new Error(`${s.name}: ${n} is a flag and ${this.whatIs(n)}`)
      declared[n] = c.c; env[n] = new Cond({op: 'flag', name: n}) // a name again: replaced in place
    }
    // Quantifiers anywhere, named as flags: each placed before the flag that reads it.
    const hoist = new Hoister('all$'), flags: Record<string, C> = {}
    const placed = () => { for (const [n, c] of Object.entries(hoist.flags)) if (!(n in flags)) flags[n] = c }
    for (const [n, c] of Object.entries(declared)) {
      const out = c.op === 'all' ? hoist.quantifier(c, [], n) : hoist.cond(c)
      placed()
      if (!(n in flags)) flags[n] = out
    }
    const capturedFixed = captureFixed(() => s.step?.(env as never))
    for (const [name, condition] of Object.entries(capturedFixed.flags)) {
      if (name in env || Object.hasOwn(flags, name)) throw new Error(`${s.name}: fixed division flag collision ${name}`)
      flags[name] = condition
    }
    const updates: Record<string, unknown> = {...capturedFixed.value}
    // Preserve primitive effects before a kind flattens its value into natural limbs.
    const primitiveFailures: C[] = [], seenPrimitive = new Set<object>(), seenFailure = new Set<C>()
    const inspectPrimitive = (value: unknown): void => {
      if (!value || typeof value !== 'object' || seenPrimitive.has(value)) return
      seenPrimitive.add(value)
      const failure = fixedFailure(value as FixedWord)
      if (failure && !seenFailure.has(failure.c)) { seenFailure.add(failure.c); primitiveFailures.push(failure.c) }
      if (Object.getPrototypeOf(value) === Object.prototype || Array.isArray(value)) Object.values(value).forEach(inspectPrimitive)
    }
    Object.values(updates).forEach(inspectPrimitive)
    const primitiveFailure: C | undefined = primitiveFailures.length ? {op: 'or', xs: primitiveFailures} : undefined
    if (primitiveFailure && (s.record || s.counts?.length || s.sums.length || s.ghost))
      throw new Error(`${s.name}: primitive traps with history, counts, sums or ghosts are not yet supported`)
    // A kinded variable's update, as its variables' terms.
    for (const [n, k] of s.kinded ?? []) {
      const u = updates[n]
      if (u === undefined) continue
      delete updates[n]
      Object.assign(updates, k.store(n, u))
    }
    expandParts(updates)
    const state: Record<string, E> = {}, maps: Record<string, MapUpdate> = {}
    for (const [n, u] of Object.entries(updates) as [string, TermLike | MapWrite | undefined][]) {
      if (u === undefined) continue
      if (typeof u === 'object' && 'map' in u) {
        if (u.map !== n) throw new Error(`${s.name}: the step writes map ${u.map} under the name ${n}`)
        maps[n] = 'each' in u ? {each: u.each, value: hoist.term(u.value, [u.each])} : {key: hoist.term(u.key), value: hoist.term(u.value)}
      } else state[n] = hoist.term(termOf(u))
    }
    // A failure is retained as a stuttering branch for kernel obligations, not
    // assumed away. Runtime evaluation throws before any scalar/map/history write.
    if (primitiveFailure) {
      for (const [name, value] of Object.entries(state)) state[name] = {op: 'if', c: primitiveFailure, then: variable(name), else: value}
      for (const [name, write] of Object.entries(maps)) {
        if ('each' in write) throw new Error(`${s.name}: primitive traps in per-key writes are not yet supported`)
        maps[name] = {...write, value: {op: 'if', c: primitiveFailure, then: {op: 'get', map: name, key: write.key}, else: write.value}}
      }
    }
    // An existential in a precondition or the assumption: a value the params or the request bring (a param or an input
    // the runtimes find, encodeParams and encodeInput), fresh for each existential and, for a request, each step.
    const pre0 = pulledOut(s.pre.map(f => f(pEnv as never)), `${s.name}: a precondition`, 'some$p'), as0 = pulledOut(s.assume.map(f => f(env as never)), `${s.name}: the assumption`, 'some$a')
    const known = new Set([...params, ...inputs])
    for (const b of as0.bodies) { const out = namesIn(b.body).filter(n => !known.has(n) && !as0.vars.includes(n)); if (out.length) throw new Error(`${s.name}: an exists(...) in the assumption reads ${out[0]}: it reads only the params and the request (its value comes with the request)`) }
    skolemsOf.set(this, {params: pre0.bodies, inputs: as0.bodies})
    params.push(...pre0.vars); inputs.push(...as0.vars)
    const pre = [...this.kindAssumptions('params'), ...pre0.cs]
    // The least keys: inputs the runtimes find, assumed least.
    const leasts: Record<string, Least> = {}, leastAssume: Cond[] = []
    for (const [n, f] of s.leasts ?? []) {
      const d = (f as (env: never) => LeastDef)(env as never), key = binder('k', ++boundCounter), best = (env[n] as Maybe<Term>)
      const parts = (k: Term) => d.by(k).map(b => (typeof b === 'object' && !(b instanceof Term) && !(b instanceof Int) && 'desc' in b ? {t: Int.of(b.desc), desc: true} : {t: Int.of(b as IntLike), desc: false}))
      const zero = (e: E) => e.op === 'const' && e.value === 0
      leasts[n] = {some: `${n}$some`, key, where: d.where(v(key)).c, by: parts(v(key)).map(b => ({e: b.t.pos.e, ...(zero(b.t.neg.e) ? {} : {neg: b.t.neg.e}), ...(b.desc ? {desc: true} : {})}))}
      inputs.push(`${n}$some`, n)
      const atMost = (a: {t: Int, desc: boolean}[], b: {t: Int, desc: boolean}[]): Cond => (a.length === 0 ? yes
        : ((x: Int, y: Int) => (a.length === 1 ? x.atMost(y) : x.lt(y).or(x.eq(y).and(atMost(a.slice(1), b.slice(1))))))(a[0]!.desc ? b[0]!.t : a[0]!.t, a[0]!.desc ? a[0]!.t : b[0]!.t))
      leastAssume.push(best.present.atMost(1), best.isSome.implies(d.where(best.inner)), best.isNone.implies(everyKey(k => d.where(k).not())),
        best.isSome.implies(everyKey(k => d.where(k).implies(atMost(parts(best.inner), parts(k))))))
    }
    const assume = [...this.kindAssumptions('inputs'), ...leastAssume.map(c => hoist.cond(c.c)), ...(s.lists2 ?? []).flatMap(([n]) => (env[n] as CarriedList<unknown>).equations().map(c => hoist.cond(c.c))), ...as0.cs.map(c => hoist.cond(c))]
    placed()
    // Functions, and their facts: each function's own (named after it), then the rule's.
    // The functions a function reads come first, each named <function>.<use>.
    const flat = flatFns(s.fns ?? [])
    const fns: Record<string, Fn> = Object.fromEntries(flat.map(([n, d]) => [n, runtimeFn(n, d)]))
    const facts: Law[] = [
      ...flat.flatMap(([n, d, uses]) => Object.entries(d.facts?.(fnTerm(n, d), uses) ?? {}).map(([name, f]) => this.lawOf(`${n}: ${name}`, f))),
      ...(s.facts ?? []).flatMap(f => Object.entries(f(pEnv as never)).map(([name, out]) => this.lawOf(name, out))),
    ]
    const m: Machine = {
      name: s.name, params, inputs,
      ...(primitiveFailure ? {primitiveFailure} : {}),
      state: Object.fromEntries(s.state.map(([n, init]) => [n, typeof init === 'function' ? termOf(init(pEnv as never)) : termOf(init)])),
      ...(s.maps.length ? {maps: Object.fromEntries(s.maps)} : {}),
      ...(s.carried?.length ? {inputMaps: s.carried} : {}),
      ...(s.counts?.length ? {counts: Object.fromEntries(s.counts.map(([n, f]) => {
        const c = f(env as never), j = `${n}$x`, key = `${n}$k`, lo = `${n}$y`, b = c.body(v(j), v(key), v(lo))
        return [n, {j, key, below: termOf(c.below), body: b instanceof Cond ? {op: 'if', c: b.c, then: {op: 'const', value: 1}, else: {op: 'const', value: 0}} as E : termOf(b), ...(c.base ? {lo, base: c.base} : {})}]
      }))} : {}),
      step: {...(Object.keys(flags).length ? {flags} : {}), ...(Object.keys(state).length ? {state} : {}), ...(Object.keys(maps).length ? {maps} : {})},
      ...(pre.length ? {pre: pre.length === 1 ? pre[0]! : {op: 'and', xs: pre}} : {}),
      ...(assume.length ? {assume: assume.length === 1 ? assume[0]! : {op: 'and', xs: assume}} : {}),
      ...(Object.keys(fns).length ? {fns} : {}),
      ...(facts.length ? {facts} : {}),
      ...(Object.keys(leasts).length ? {leasts} : {}),
      ...(s.rels?.length ? {relations: Object.fromEntries(s.rels)} : {}),
    }
    if (s.record) {
      const kinds = new Map(s.inputs)
      const record = Object.fromEntries(s.record.map(n => [n, kinds.get(n)!.value(n, 'r.')]))
      const plain = this.env({state: false, flags: false, queries: false})
      const rv = Object.fromEntries(Object.entries(env).filter(([n]) => queries.includes(n) || s.sums.some(([sn]) => sn === n) || n in plain))
      const pruneOrder = s.prune ? kinds.get(s.prune.order)!.vars(s.prune.order) : undefined
      if (pruneOrder && pruneOrder.length !== 1) throw new Error(`${s.name}: a history is pruned by a single-variable input`)
      m.history = {
        keep: (s.keep?.(env as never) ?? yes).c,
        record: s.record.flatMap(n => kinds.get(n)!.vars(n)),
        sums: Object.fromEntries(s.sums.map(([n, f]) => [n, termOf(f(record as never, pEnv as never))])),
        queries: Object.fromEntries(s.queries.map(([n, f]) => [n, termOf(f(record as never, plain as never))])),
        ...(s.relations ? {relations: s.relations(rv as never).map(r => ({when: r.when.c, holds: r.holds.c}))} : {}),
        ...(s.prune ? {prune: {order: pruneOrder![0]!, after: termOf(s.prune.after(pEnv as never))}} : {}),
      }
    }
    // (each sum a state variable from 0 the step never sets: sumMachine sets it, exact)
    const sums = withSumResets(m, sumsIn(machineTerms(m), s.sumsRead ?? []))
    const out = withArithmetic(sums ? {...m, state: {...m.state, ...Object.fromEntries(Object.keys(sums).map(n => [n, {op: 'const', value: 0} as E]))}, sums} : m, [], s.arith ?? [], s.bigArith ?? [])
    if (ruleUsesBigInt(s) || bigDivisorsIn(machineTerms(out)).size > 0 || machineNeedsBig(out, [])) out.bigint = true
    const encoded = encodeBinders(out, this.names().map(([n]) => n))
    const machine = s.ghost ? s.ghost(encoded) : encoded
    bindSourceMachine(this, machine)
    return machine
  }
  // The same rule with ghosts its machine gains (the search's, over a law with "there exists" made plain: skolemOf).
  withGhosts(ghost: (m: Machine) => Machine): this { return this.with({ghost}) }

  // --- the builders checked ------------------------------------------------------------------------------------------
  // The builders against what they built, on concrete runs: random params and requests by their kinds (`pre` and
  // `assume` met), and at every state each law's callback, each step law's, every flag and the step itself run again
  // with every value known, so each answer is the builders' own arithmetic (`val`, `ok`), against the expressions the
  // interpreter evaluates (core/watch.ts's verdicts, over the same keys). A law that says something other than its
  // callback, or a step that writes something other than it means, is reported with the state it shows at.
  crossCheck(laws: Law[], stepLaws: StepLaw[] = [], opts: {trials?: number, depth?: number, bound?: number, rand?: Rand} = {}): {checked: number, failure?: string} {
    const summed = this.withSumsOf(laws, stepLaws)
    if (summed !== this) return summed.crossCheck(laws, stepLaws, opts)
    const s = this.spec, m = this.machine, run = interpret(m), bound = opts.bound ?? 4, rand = opts.rand ?? seeded(7)
    let checked = 0
    const at = (what: string, params: object, st: State, input?: Request) => `${what}: params ${JSON.stringify(params)}, state ${JSON.stringify(this.decode(st))}${input ? `, request ${JSON.stringify(numbersOf(input))}` : ''}`
    const mapsOf = (st: State) => Object.fromEntries(Object.entries(st.maps).map(([n, cells]) => [n, {cells, dflt: st.defaults?.[n] ?? m.maps?.[n] ?? 0}]))
    for (let trial = 0; trial < (opts.trials ?? 100); trial++) {
      const params = this.randomParams(rand, bound)
      if (m.pre && !evalC(m.pre, params, {scalars: {}, maps: {}}, m)) continue
      let st = run.init(params)
      for (let d = 0, tries = 0; d <= (opts.depth ?? 8) && tries < 200; tries++) {
        // The laws at this state.
        const keys = keysOf(bound, st), lawScope: Scope = {vars: {...params, ...st.scalars}, maps: mapsOf(st), keys, flags: {}}
        for (const law of laws) {
          const f = sources.get(law)?.law
          if (!f) continue
          const ok = inScope(lawScope, () => this.verdict(f(this.env({flags: false, inputs: false, queries: false}) as never), keys))
          if (ok === undefined) continue
          checked++
          if (ok !== watch(m, run, law, params, bound).start(st)) return {checked, failure: at(`law "${law.name}": its callback says ${ok}, the law proven says ${!ok}`, params, st)}
        }
        if (d === (opts.depth ?? 8)) break
        const input = this.randomInput(rand, bound, params)
        if (s.prune || !allowed(m, run, params, st, input)) continue
        d++
        const next = run.step(params, st, input)
        if (!s.record) {
          const failure = this.crossStep(params, st, input, next, stepLaws, bound, () => checked++)
          if (failure) return {checked, failure: at(failure, params, st, input)}
        }
        st = next
      }
    }
    return {checked}
  }
  // A condition's value, or a law about every key's at every tuple of these keys (undefined when not every value is known).
  private verdict(out: Cond | Forall, keys: number[]): boolean | undefined {
    if (out instanceof Cond) return out.ok
    const go = (i: number, picked: Term[]): boolean | undefined => (i === out.forall.length ? out.forall(...(picked as [Term])).ok : everyOk(keys, k => go(i + 1, [...picked, keyTerm(k)])))
    return go(0, [])
  }
  // One step: the flags, the updates and the step laws, each against what the interpreter computed.
  private crossStep(params: Record<string, number>, st: State, input: Request, next: State, stepLaws: StepLaw[], bound: number, count: () => void): string | undefined {
    const s = this.spec, m = this.machine, run = interpret(m), seen = carriedView(m, st, input, undefined, params), req = requestEnv(m, run, params, st, input)
    const keys = keysOf(bound, seen, next), vars = {...params, ...st.scalars, ...req}
    const sc: Scope = {vars, maps: Object.fromEntries(Object.entries(seen.maps).map(([n, cells]) => [n, {cells, dflt: seen.defaults?.[n] ?? m.maps?.[n] ?? 0}])), keys: exactKeys(keys, vars, seen, next), flags: {}}
    // Flags: every callback in order, each name's last definition winning, until the values settle (a name defined
    // again replaces the first in place, so the flags between read the new one).
    const names = Object.keys(m.step.flags ?? {})
    for (let pass = 0; pass <= s.flags.length; pass++) {
      const values: Record<string, boolean> = {}
      inScope(sc, () => {
        const env = this.env({flags: false})
        for (const f of s.flags) for (const [n, c] of Object.entries(f(env as never))) { env[n] = new Cond({op: 'flag', name: n}, sc.flags[n]); if (c.ok !== undefined) values[n] = c.ok }
      })
      const settled = Object.keys(values).every(n => sc.flags[n] === values[n])
      sc.flags = values
      if (settled) break
    }
    for (const n of names) {
      if (sc.flags[n] === undefined || n.startsWith('all$')) continue
      count()
      if (sc.flags[n] !== (req[`?${n}`] === 1)) return `flag ${n}: its callback says ${sc.flags[n]}, the step decides ${req[`?${n}`] === 1}`
    }
    // The updates: every state variable as its value is written (a kinded one through its kind's `store`, as the
    // machine is built) or kept, and each map write.
    const updates = inScope(sc, () => expandParts(s.step?.(this.env() as never) ?? {})) as Record<string, unknown>
    const written: Record<string, unknown> = {...updates}
    inScope(sc, () => { for (const [n, k] of s.kinded ?? []) if (updates[n] !== undefined) { delete written[n]; Object.assign(written, k.store(n, updates[n])) } })
    for (const n of Object.keys(st.scalars)) {
      // (a sum over a map's keys: no callback writes it; verify the runtime kept it equal to the exact map sum)
      if (m.sums && n in m.sums) {
        count()
        const want = exactMapSum(m, n, m.sums[n]!, next), got = next.scalars[n]!
        if (want !== got) return `the step keeps sum ${n} = ${got}, but the exact map sum is ${want}`
        continue
      }
      const u = written[n], got = next.scalars[n]!, want = u === undefined ? st.scalars[n] : valOf(u as TermLike)
      if (want === undefined) continue
      count()
      if (want !== got) return `the step writes ${n} = ${want} by its callback, ${got} by the machine`
    }
    for (const [n] of s.maps) {
      const u = updates[n] as MapWrite | undefined, cell = (k: number) => next.maps[n]?.get(k) ?? next.defaults?.[n] ?? m.maps![n]!
      if (!u?.concrete) continue
      if ('at' in u.concrete) {
        const f = u.concrete.at
        for (const k of sc.keys!) { const want = inScope(sc, () => valOf(f(keyTerm(k)))); if (want === undefined) continue; count(); if (want !== cell(k)) return `the step writes ${n}[${k}] = ${want} by its callback, ${cell(k)} by the machine` }
      } else if (u.concrete.key !== undefined && u.concrete.value !== undefined) {
        count()
        if (u.concrete.value !== cell(u.concrete.key)) return `the step writes ${n}[${u.concrete.key}] = ${u.concrete.value} by its callback, ${cell(u.concrete.key)} by the machine`
      }
    }
    // Step laws (one step each): `when` and `then` on the state before and after.
    for (const sl of stepLaws) {
      const src = sources.get(sl)?.step
      if (!src || (sl.steps ?? 1) > 1) continue
      const after: Scope = {...sc, keys, vars: {...sc.vars, ...Object.fromEntries(Object.entries(next.scalars).map(([n, x]) => [`${n}'`, x]))},
        maps: {...sc.maps, ...Object.fromEntries(Object.entries(next.maps).map(([n, cells]) => [`${n}'`, {cells, dflt: next.defaults?.[n] ?? m.maps?.[n] ?? 0}]))}}
      const ok = inScope(after, () => {
        const env = this.env(), afterEnv = this.afterEnv()
        const w = src.when ? src.when(env as never).ok : true
        return w === undefined ? undefined : w ? this.verdict(src.then(env as never, afterEnv as never), keys) : true
      })
      if (ok === undefined) continue
      count()
      if (ok !== watch(m, run, sl, params, bound).step(st, input, next)) return `step law "${sl.name}": its callback says ${ok}, the law proven says ${!ok}`
    }
    return undefined
  }

  // Against the code it describes, step by step: `reference.init(params)` and `reference.step(params, state, request)`,
  // with requests drawn by their kinds (or `draw`), must hold the same values as the compiled rule (decoded: integers and
  // decimals as numbers) for every field the reference's state has, after every step of `trials` runs of `depth`.
  compare<St extends Record<string, Raw>>(reference: {init(params: Value<P>): St, step(params: Value<P>, st: St, request: RawInputs<I>): St},
    opts: Draws<RawInputs<I>> & {params?: (rand: Rand) => Value<P>, depth?: number} = {}): CompareAgreement {
    const s = this.spec, rand = opts.rand ?? seeded(5), bound = compareCount(opts.bound ?? 100, 'bound'), trials = compareCount(opts.trials ?? 200, 'trials')
    const depth = compareCount(opts.depth ?? 10, 'depth', 1), cap = compareCount(opts.maxCases ?? 100_000, 'maxCases', 1), m = this.machine, gen = this.compiled(), run = interpret(m)
    const paramsDomain = opts.params || opts.draw ? undefined : finiteFields(s.params, cap)
    const inputsDomain = paramsDomain && !s.carried?.length && !s.seqs?.length && !s.seqTables?.length && !s.lists2?.length ? finiteFields(s.inputs, Math.floor(cap / paramsDomain.size)) : undefined
    const exhaustive = !!(paramsDomain && inputsDomain)
    let checked = 0, skipped = 0, skippedParams = 0
    const sample = (kinds: [string, Kind<unknown>][]) => Object.fromEntries(kinds.map(([n, k]) => [n, k.sample(rand, bound)]))
    const checkRun = (params: Value<P>, requests: Iterable<RawInputs<I>>, chunks: boolean): string | undefined => {
      const ps = this.encodeParams(params as never)
      if (m.pre && !evalC(m.pre, ps, {scalars: {}, maps: {}}, m)) { skippedParams++; return undefined }
      let ours = gen.init(ps), theirs = reference.init(compareCopy(params)), at = 0, trace: RawInputs<I>[] = []
      const mismatch = (where: string): string | undefined => {
        const got = this.decode(ours)
        for (const [field, want] of Object.entries(compareFields(theirs))) if (!sameRaw(got[field], want)) return `${s.name}, params ${JSON.stringify(params)}, ${where}, trace ${JSON.stringify(trace)}: ${field} is ${shown(got[field])} here, ${shown(want)} in the code it describes`
        return undefined
      }
      let failure = mismatch('at init')
      if (failure) return failure
      for (const request0 of requests) {
        if (chunks && at === depth) {
          ours = gen.init(ps); theirs = reference.init(compareCopy(params)); at = 0; trace = []
          failure = mismatch('at init'); if (failure) return failure
        }
        const request = compareCopy(request0), encoded = this.encodeInput(request as never, params as never)
        at++
        if (!allowed(m, run, ps, ours, encoded)) { skipped++; continue }
        trace.push(compareCopy(request))
        ours = gen.step(ps, ours, encoded); theirs = reference.step(compareCopy(params), theirs, compareCopy(request))
        checked++
        failure = mismatch(`after ${JSON.stringify(request)}`)
        if (failure) return failure
      }
      return undefined
    }
    if (exhaustive) {
      const supplied = opts.edges ?? [], edges = supplied.filter((edge, i) => !supplied.slice(0, i).some(old => sameRaw(old, edge)))
      function* requests(): Generator<RawInputs<I>> {
        for (const edge of edges) yield compareCopy(edge)
        for (const value of inputsDomain!.values()) if (!edges.some(edge => sameRaw(edge, value))) yield value as RawInputs<I>
      }
      for (const value of paramsDomain!.values()) {
        const failure = checkRun(value as Value<P>, requests(), true)
        if (failure) return compareResult(checked, false, skipped, skippedParams, failure)
      }
    } else {
      for (let trial = 0; trial < trials; trial++) {
        const params = compareCopy((opts.params?.(rand) ?? sample(s.params)) as Value<P>), edges = trial === 0 ? opts.edges ?? [] : []
        function* requests(): Generator<RawInputs<I>> {
          yield* edges
          for (let i = 0; i < depth; i++) yield opts.draw?.(rand) ?? sample(s.inputs) as RawInputs<I>
        }
        const failure = checkRun(params, requests(), false)
        if (failure) return compareResult(checked, false, skipped, skippedParams, failure)
      }
    }
    return compareResult(checked, exhaustive, skipped, skippedParams)
  }

  // --- running it -----------------------------------------------------------------------------------------------------
  // Runtime values (numbers, booleans, choice names, null for a missing value) to the variables the machine reads.
  encodeParams(values: {[k in keyof P]: Raw}): Record<string, number> {
    if (ruleUsesBigInt(this.spec)) return encodeBig(this.spec.params, values as Record<string, Raw>) as unknown as Record<string, number>
    return this.withSkolems('params', encode(this.spec.params, values as Record<string, Raw>))
  }
  // The values the params or a request bring for the existentials of a precondition or the assumption: each a witness
  // found (exact for one natural or integer read linearly), or 0 where none is (the precondition or the assumption then
  // fails, so the params or the request are refused).
  private withSkolems<T extends Record<string, number | ReadonlyMap<number, number>>>(which: 'params' | 'inputs', out: T, params?: Record<string, number>): T {
    if (!skolemsOf.has(this)) void this.machine
    const sk = skolemsOf.get(this)?.[which] ?? []
    if (!sk.length) return out
    const m = this.machine, env: Record<string, number> = {...params, ...numbersOf(out as Request)}
    for (const b of sk) {
      const w = someHolds(b.body, b.vars, env, {scalars: {}, maps: {}}, m)?.witness ?? {}
      for (const n of b.vars) { (out as Record<string, number>)[n] = w[n] ?? 0; env[n] = w[n] ?? 0 }
    }
    return out
  }
  // A carried map is a Set of keys (each cell 1), an array of them, or a Map of key to natural; a sequence an array of
  // naturals, a table of them an array of such arrays.
  // A carried list is an array of its items' runtime values (its length and folds computed from them); `params`, what
  // folds that read the params are computed with.
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  encodeInput(values: {[k in keyof I]: I[k] extends MapRef ? ReadonlySet<number> | readonly number[] | ReadonlyMap<number, number> : I[k] extends SeqRef ? readonly number[] : I[k] extends SeqTable ? readonly (readonly number[])[] : I[k] extends CarriedList<any, any> ? readonly Raw[] : Raw}, params?: {[k in keyof P]: Raw}): Request {
    if (ruleUsesBigInt(this.spec)) return encodeInputBigSpec(this.spec, values as Record<string, unknown>) as unknown as Request
    const at = params && this.paramValues(this.encodeParams(params))
    const lists = Object.fromEntries((this.spec.lists2 ?? []).map(([n, k, fs]) => [n, new CarriedList(n, k, v(`${n}_len`), fs, part => new MapRef(part, 0), {}, at).encode((values as Record<string, Raw>)[n])]))
    // A sequence: its values at their positions (no 0 cell), its length; a table: the rows one after another in one map,
    // each row's offset and length.
    const seqMaps: Record<string, Map<number, number>> = {}, seqLens: Record<string, number> = {}
    const cells = (xs: readonly number[], from = 0) => xs.flatMap((x, i) => (x ? [[from + i, x] as [number, number]] : []))
    for (const n of this.spec.seqs ?? []) { const xs = (values as Record<string, readonly number[]>)[n] ?? []; seqMaps[n] = new Map(cells(xs)); seqLens[`${n}_len`] = xs.length }
    for (const n of this.spec.seqTables ?? []) {
      const rows = (values as Record<string, readonly (readonly number[])[]>)[n] ?? [], base: number[] = []
      rows.reduce((at, r) => (base.push(at), at + r.length), 0)
      seqMaps[n] = new Map(rows.flatMap((r, i) => cells(r, base[i])))
      seqMaps[`${n}_base`] = new Map(base.flatMap((b, i) => (b ? [[i, b] as [number, number]] : [])))
      seqMaps[`${n}_len`] = new Map(rows.flatMap((r, i) => (r.length ? [[i, r.length] as [number, number]] : [])))
      seqLens[`${n}_rows`] = rows.length
    }
    const out: Request = encode(this.spec.inputs, {...values as Record<string, Raw>, ...seqLens, ...Object.fromEntries(Object.entries(lists).map(([n, l]) => [`${n}_len`, l.len]))})
    for (const l of Object.values(lists)) Object.assign(out, l.maps)
    Object.assign(out, seqMaps)
    for (const n of this.spec.carried ?? []) {
      if (n in out) continue
      const given = (values as Record<string, unknown>)[n]
      out[n] = given instanceof Map ? new Map(given as Map<number, number>) : new Map([...(given as Iterable<number>)].map(key => [key, 1] as const))
    }
    return this.withSkolems('inputs', out, params && this.encodeParams(params))
  }
  // Each carried list's folds at its end (what `L.fold.<f>` reads), computed from its items as encodeInput computes
  // them, without running the rule: `foldsOf({Lines: [...]})` → {Lines: {total: 30}}. Only the lists given.
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  foldsOf(values: {[k in keyof I]?: I[k] extends CarriedList<any, any> ? readonly Raw[] : never}, params?: {[k in keyof P]: Raw}): Record<string, Record<string, number>> {
    const at = params && this.paramValues(this.encodeParams(params))
    return Object.fromEntries((this.spec.lists2 ?? []).filter(([n]) => n in values).map(([n, k, fs]) => {
      const {maps, len} = new CarriedList(n, k, v(`${n}_len`), fs, part => new MapRef(part, 0), {}, at).encode((values as Record<string, Raw>)[n])
      return [n, Object.fromEntries(Object.keys(fs).map(f => [f, maps[`${n}$${f}`]!.get(len) ?? 0]))]
    }))
  }
  // The state's variables declared with a kind (a yes/no, a choice, an integer...), with their kinds.
  kindsOfState(): [string, Kind<unknown>][] { return this.spec.kinded ?? [] }
  // (the maps of a kind, and the kind of their cells)
  kindsOfCells(): [string, Kind<unknown>][] { return this.spec.cells ?? [] }
  // Random params and inputs that meet their kinds (not the user's `pre` or `assume`, which a caller checks).
  randomParams(rand: Rand, bound: number): Record<string, number> { return this.withSkolems('params', Object.assign({}, ...this.spec.params.map(([n, k]) => k.random(n, rand, bound)))) }
  // The params' values by their kinds, as constants (what a fold that reads them is computed with).
  private paramValues(ps: Record<string, number>): Record<string, unknown> {
    return Object.fromEntries(this.spec.params.map(([n, k]) => [n, k.build(n, part => new Term({op: 'const', value: ps[part]!}, ps[part]!))]))
  }
  private carriedBounds?: {machine: Machine, limits: Map<string, E[]>}
  private carriedKeyLimit(name: string, bound: number, ps?: Record<string, number>): number {
    if (!ps) return bound + 1
    if (!this.carriedBounds) {
      const m = this.machine, limits = new Map<string, E[]>()
      const add = (mp: string, e: E) => { if (!limits.has(mp)) limits.set(mp, []); limits.get(mp)!.push(e) }
      const namesInE = (e: E): string[] => { const out: string[] = []; walk(e, o => { if (o.op === 'var') out.push(o.name as string) }); return out }
      const paramOnly = (e: E) => namesInE(e).every(v2 => m.params.includes(v2))
      const checkAll = (c: C) => {
        if (c.op !== 'all' || c.keys?.length) return
        const k = c.key
        for (const part of conjuncts(c.c)) {
          const ds = part.op === 'or' ? part.xs : []
          if (ds.length !== 2) continue
          for (const mp of this.spec.carried ?? []) {
            const hasGuard = ds.some(d => d.op === 'not' && ((d.x.op === '<=' && d.x.a.op === 'const' && d.x.a.value === 1 && d.x.b.op === 'get' && d.x.b.map === mp && d.x.b.key.op === 'var' && d.x.b.key.name === k)
              || (d.x.op === '<' && d.x.a.op === 'const' && d.x.a.value === 0 && d.x.b.op === 'get' && d.x.b.map === mp && d.x.b.key.op === 'var' && d.x.b.key.name === k)
              || (d.x.op === '=' && ((d.x.a.op === 'get' && d.x.a.map === mp && d.x.a.key.op === 'var' && d.x.a.key.name === k && d.x.b.op === 'const' && d.x.b.value === 1)
                || (d.x.b.op === 'get' && d.x.b.map === mp && d.x.b.key.op === 'var' && d.x.b.key.name === k && d.x.a.op === 'const' && d.x.a.value === 1)))))
            if (!hasGuard) continue
            for (const d of ds) if ((d.op === '<' || d.op === '<=') && d.a.op === 'var' && d.a.name === k && paramOnly(d.b))
              add(mp, d.op === '<' ? d.b : {op: 'add', a: d.b, b: {op: 'const', value: 1}})
          }
        }
      }
      for (const c of conjuncts(m.assume)) {
        checkAll(c)
        if (c.op === 'flag' && m.step.flags && Object.hasOwn(m.step.flags, c.name)) checkAll(m.step.flags[c.name]!)
      }
      this.carriedBounds = {machine: m, limits}
    }
    const bs = this.carriedBounds.limits.get(name)
    if (!bs?.length) return bound + 1
    let lim = bound + 1
    // Reuse the cached machine rather than re-materializing the `machine` getter on every randomInput draw.
    const m = this.carriedBounds.machine, emptyState: State = {scalars: {}, maps: {}}
    for (const e of bs) {
      try { const v2 = evalE(e, ps, emptyState, m); if (Number.isSafeInteger(v2) && v2 >= 0) lim = Math.min(lim, v2) } catch { /* ignore */ }
    }
    return lim
  }
  // `ps`: the params (encoded), for folds that read them.
  randomInput(rand: Rand, bound: number, ps?: Record<string, number>): Request {
    const out: Request = Object.assign({}, ...this.spec.inputs.map(([n, k]) => k.random(n, rand, bound)))
    for (const n of this.spec.carried ?? []) {
      const len = this.carriedKeyLimit(n, bound, ps)
      out[n] = new Map(Array.from({length: len}, (_, key) => [key, rand(2)] as const).filter(([, cell]) => cell === 1))
    }
    // A carried list: items drawn by their kind, its length and folds as the encoding computes them.
    for (const [n, k, fs] of this.spec.lists2 ?? []) {
      const l = new CarriedList(n, k, v(`${n}_len`), fs, part => new MapRef(part, 0), {}, ps && this.paramValues(ps)).encode(Array.from({length: rand(bound + 1)}, () => k.sample(rand, bound)))
      Object.assign(out, l.maps, {[`${n}_len`]: l.len})
    }
    return this.withSkolems('inputs', out, ps)
  }
  // The state's scalars as runtime values: each kinded variable as its kind decodes it (an integer as one signed
  // number, a decimal as its number/string/bigint, a choice by name, a string as itself, none as null).
  decode(st: State | BigState): Record<string, Raw> {
    const isBig = ruleUsesBigInt(this.spec) || Object.values(st.scalars).some(x => typeof x === 'bigint')
    if (isBig) {
      const bst = st as BigState
      const out: Record<string, Raw> = {...bst.scalars}
      for (const [n, k] of this.spec.kinded ?? []) { for (const part of k.vars(n)) delete out[part]; out[n] = k.decodeBig(n, bst.scalars) }
      const cell = (n: string, k: Kind<unknown>, key: number) => k.decodeBig(n, Object.fromEntries(k.vars(n).map(part => [part, bst.maps[part]?.get(key) ?? bst.defaults?.[part] ?? BigInt(new Map(this.spec.maps).get(part) ?? 0)])))
      for (const [n, k] of this.spec.cells ?? []) {
        const keys = [...new Set(k.vars(n).flatMap(part => [...(bst.maps[part]?.keys() ?? [])]))].sort((a, b) => a - b)
        out[n] = Object.fromEntries(keys.map(key => [String(key), cell(n, k, key)]))
      }
      for (const [n, k] of this.spec.items ?? []) out[n] = Array.from({length: Number(bst.scalars[`${n}_len`]!)}, (_, i) => cell(n, k, i)) as never
      for (const [n, k, cs] of this.spec.nodes ?? []) {
        const at = (part: string, key: number) => bst.maps[part]?.get(key) ?? 0n
        out[n] = Array.from({length: Number(bst.scalars[`${n}_size`]!)}, (_, i) => ({value: cell(n, k, i + 1), ...Object.fromEntries(cs.map(c => [c, Number(at(`${n}^${c}`, i + 1))]))})) as never
      }
      return out
    }
    const nst = st as State
    const out: Record<string, Raw> = {...nst.scalars}
    for (const [n, k] of this.spec.kinded ?? []) { for (const part of k.vars(n)) delete out[part]; out[n] = k.decode(n, nst.scalars) }
    // A map of a kind: the keys any of its parts holds a cell at, each with its value; a list of a kind: its items.
    const cell = (n: string, k: Kind<unknown>, key: number) => k.decode(n, Object.fromEntries(k.vars(n).map(part => [part, nst.maps[part]?.get(key) ?? nst.defaults?.[part] ?? new Map(this.spec.maps).get(part)!])))
    for (const [n, k] of this.spec.cells ?? []) {
      const keys = [...new Set(k.vars(n).flatMap(part => [...(nst.maps[part]?.keys() ?? [])]))].sort((a, b) => a - b)
      out[n] = Object.fromEntries(keys.map(key => [key, cell(n, k, key)]))
    }
    for (const [n, k] of this.spec.items ?? []) out[n] = Array.from({length: nst.scalars[`${n}_len`]!}, (_, i) => cell(n, k, i)) as never
    // A table of nodes: node 1 first, each its value and its children.
    for (const [n, k, cs] of this.spec.nodes ?? []) {
      const at = (part: string, key: number) => nst.maps[part]?.get(key) ?? 0
      out[n] = Array.from({length: nst.scalars[`${n}_size`]!}, (_, i) => ({value: cell(n, k, i + 1), ...Object.fromEntries(cs.map(c => [c, at(`${n}^${c}`, i + 1)]))})) as never
    }
    return out
  }
  // The prune order's variable, if the history is pruned (a runtime must send it nondecreasing).
  get orderedBy(): string | undefined { return this.spec.prune ? new Map(this.spec.inputs).get(this.spec.prune.order)!.vars(this.spec.prune.order)[0] : undefined }
  interpreter(options: {compileHelpers?: boolean} = {}) {
    if (this.spec.fns?.some(([, d]) => !sourceFreeDef(d)) && !options.compileHelpers) throw new Error(`${this.name}: interpreter() does not compile declared helper source; use compiled() or explicitly pass {compileHelpers: true}`)
    const m = this.machine
    if (m.bigint) return interpretBig(m) as unknown as ReturnType<typeof interpret>
    return interpret(m)
  }
  compiled(): {init: (params: object) => State & {head?: number}, fork: (st: State) => State, step: (params: object, st: State, input: object) => State & {head?: number}} {
    const m = this.machine
    if (m.bigint) return loadBigJs(m) as unknown as ReturnType<typeof loadJs>
    return loadJs(m)
  }
  emit(opts?: EmitRuleOptions): EmitResult { return emitRule(this as never, opts) }
}
function ruleUsesBigInt(s: Spec): boolean {
  return s.params.some(([, k]) => k.usesBigInt())
    || s.inputs.some(([, k]) => k.usesBigInt())
    || (s.kinded ?? []).some(([, k]) => k.usesBigInt())
    || (s.cells ?? []).some(([, k]) => k.usesBigInt())
    || (s.items ?? []).some(([, k]) => k.usesBigInt())
    || (s.nodes ?? []).some(([, k]) => k.usesBigInt())
    || (s.lists2 ?? []).some(([, k]) => k.usesBigInt())
    || (s.bigArith?.size ?? 0) > 0
    || s.state.some(([, init]) => typeof init === 'bigint' && init > SAFE_BIG)
}
function encodeInputBigSpec(s: Spec, values: Record<string, unknown>): BigRequest {
  const out: BigRequest = encodeBig(s.inputs, values as Record<string, Raw>)
  for (const n of s.carried ?? []) {
    if (n in out) continue
    const given = values[n]
    if (given instanceof Map) {
      const mp = new Map<number, bigint>()
      for (const [k, val] of given as Map<number | bigint, number | bigint>) mp.set(Number(k), BigInt(val))
      out[n] = mp
    } else {
      out[n] = new Map([...(given as Iterable<number | bigint>)].map(key => [Number(key), 1n] as const))
    }
  }
  return out
}
// A step's writes to maps and lists of a kind, as the writes to their parts' maps.
const expandParts = <T extends Record<string, unknown>>(updates: T): T => {
  for (const [n, u] of Object.entries(updates)) if (isPartsWrite(u)) { delete updates[n]; Object.assign(updates, u.parts) }
  return updates
}
const encode = (kinds: [string, Kind<unknown>][], values: Record<string, Raw>): Record<string, number> => Object.assign({}, ...kinds.map(([n, k]) => k.encode(n, values[n])))
const encodeBig = (kinds: [string, Kind<unknown>][], values: Record<string, Raw>): Record<string, bigint> => Object.assign({}, ...kinds.map(([n, k]) => k.encodeBig(n, values[n])))

export const rule = (name: string): Rule => new Rule({name, params: [], inputs: [], state: [], maps: [], flags: [], pre: [], assume: [], sums: [], queries: [], arith: new Set(), bigArith: new Set(), sumsRead: new Set()})

// The values a rule's callbacks receive, for helpers written outside the chain (a decision's condition, a shared law):
// `(env: DecisionEnv<typeof r>) => ...`.
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type AnyOf<R, K extends 'decide' | 'step' | 'law'> = R extends Rule<infer P, infer I, infer S, infer M, infer F, any, infer Su, infer Q> ? K extends 'decide' ? P & I : K extends 'law' ? P & S & M & Su : P & I & S & M & F & Su & Q : never
export type DecisionEnv<R> = AnyOf<R, 'decide'>
export type StepEnv<R> = AnyOf<R, 'step'>
export type LawEnv<R> = AnyOf<R, 'law'>

// --- decisions and loops ------------------------------------------------------------------------------------------

// `steps`: the decision as a step law of its rule, where it reads a condition about every key (`decide`).
export type Decision = {name: string, rule: Rule<Obj>, given: C[], then: C, goal: Goal, steps?: {rule: Rule<Obj>, law: StepLaw}}
const quantifiedE = (e: E): boolean => e.op === 'if' ? quantifiedIn(e.c) || quantifiedE(e.then) || quantifiedE(e.else) : 'a' in e && typeof e.a === 'object' ? quantifiedE(e.a) || ('b' in e && typeof e.b === 'object' && quantifiedE(e.b)) : false
const quantifiedIn = (c: C): boolean => c.op === 'all' || (c.op === 'not' ? quantifiedIn(c.x) : c.op === 'and' || c.op === 'or' ? c.xs.some(quantifiedIn) : c.op === 'flag' ? false : quantifiedE(c.a) || quantifiedE(c.b))

// A function: arguments in, a result out, each field of the result a term or a condition over the arguments, the
// params and the functions it reads. Its laws are decisions about the same terms it computes, so what is proven is what
// runs (`run` interprets the one-step rule; `compiled()` explicitly opts into generated JavaScript).
//   const reserve = fun('reserve').inputs({left: nat, used: nat}).returns(({left, used}) => ({granted: left.gt(0), left: left.minus(1), used: used.plus(1)}))
//   reserve.law('an empty budget grants nothing', ({left}) => left.eq(0), out => out.granted.not())
// (A field of no known kind, `any`, is a term.)
type ResultOf<V> = 0 extends 1 & V ? Term : [V] extends [Cond] ? Cond : [V] extends [Decimal<infer R>] ? Decimal<R> : [V] extends [Int] ? Int : [V] extends [Choice<infer K>] ? Choice<K> : [V] extends [Str] ? Str : [V] extends [Variant<infer C, infer T>] ? Variant<C, T> : [V] extends [Maybe<infer W>] ? Maybe<ResultOf<W>> : [V] extends [Term | number] ? Term : [V] extends [Record<string, unknown>] ? {[f in keyof V]: ResultOf<V[f]>} : Term
type Result<T> = {[k in keyof T]: ResultOf<T[k]>}
type DecimalVal<R extends DecimalRepr> = {number: number, string: string, bigint: bigint}[R]
type ValueOf<V> = 0 extends 1 & V ? number : [V] extends [Cond] ? boolean : [V] extends [Choice<infer K>] ? K : [V] extends [Str] ? string : [V] extends [Variant<infer C, infer T>] ? CaseRaw<C, T> : [V] extends [Maybe<infer W>] ? ValueOf<W> | null : [V] extends [Decimal<infer R>] ? DecimalVal<R> : [V] extends [Term | number | Int] ? number : [V] extends [Record<string, unknown>] ? {[f in keyof V]: ValueOf<V[f]>} : number
type CaseRaw<C extends Cases, T extends string = 'tag'> = {[k in keyof C]: {[t in T]: k} & {[f in keyof C[k]]: C[k][f] extends Kind<infer V> ? ValueOf<V> : never}}[keyof C]
type Value<T> = {[k in keyof T]: ValueOf<T[k]>}
// A request's runtime values: a carried map as a set of keys (or an array of them, or a map of key to natural), a carried
// list as an array of its items' values, anything else as its kind's value (what encodeInput takes).
type RawInputs<T> = {[k in keyof T]: T[k] extends MapRef ? ReadonlySet<number> | readonly number[] | ReadonlyMap<number, number> : T[k] extends SeqRef ? readonly number[] : T[k] extends SeqTable ? readonly (readonly number[])[] : T[k] extends CarriedList<infer V, infer _F> ? readonly ValueOf<V>[] : ValueOf<T[k]>}
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type Field = Term | Cond | Int | Decimal | Choice<string> | Str | Variant<any, any> | Maybe<any> | {[f: string]: Field | number}
// The kind a result field is kept in.
const kindOf = (t: Field | number | bigint): Kind<unknown> => (t instanceof Cond ? bool : t instanceof Int ? int : t instanceof Decimal ? decimal(t.places, {repr: t.repr}) : t instanceof Choice ? oneOf(...t.values) : t instanceof Str ? str({like: t.patterns})
  : t instanceof Variant ? t.kind : t instanceof Maybe ? maybe(kindOf(t.inner as Field)) : isRecord(t) ? record(Object.fromEntries(Object.entries(t).map(([f, x]) => [f, kindOf(x as Field)]))) : nat)
type FunRunner<P extends Obj, I extends Obj, O extends Obj> = (values: {[k in keyof I]: Raw}, params?: {[k in keyof P]?: Raw}) => Value<O>
export class Fun<P extends Obj = {}, I extends Obj = {}, O extends Obj = {}> {
  constructor(private readonly r: Rule<P, I>, private readonly out?: (env: never) => Record<string, TermLike | Field>) {}
  get name() { return this.r.name }
  params<K extends Kinds>(kinds: K): Fun<P & ValuesOf<K>, I, O> { return new Fun(this.r.params(kinds), this.out) as never }
  inputs<K extends Kinds>(kinds: K): Fun<P, I & ValuesOf<K>, O> { return new Fun(this.r.inputs(kinds), this.out) as never }
  fns<T extends Record<string, FnDef>>(defs: T): Fun<P & {[k in keyof T]: (...args: TermLike[]) => Term}, I, O> { return new Fun(this.r.fns(defs), this.out) as never }
  facts(f: (p: P) => Record<string, Cond | Forall>): Fun<P, I, O> { return new Fun(this.r.facts(f), this.out) }
  pre(f: (p: P) => Cond): Fun<P, I, O> { return new Fun(this.r.pre(f), this.out) }
  assume(f: (env: P & I) => Cond): Fun<P, I, O> { return new Fun(this.r.assume(f as never), this.out) }
  // The result (replaces an earlier one, so a variant is one call away).
  returns<T extends Record<string, TermLike | Field>>(f: (env: P & I) => T): Fun<P, I, Result<T>> { return new Fun(this.r, f as never) as never }

  private result(env: unknown): Record<string, Field> {
    if (!this.out) throw new Error(`${this.name}: no result (returns)`)
    return Object.fromEntries(Object.entries(this.out(env as never)).map(([k, t]) => [k, typeof t === 'number' || typeof t === 'bigint' ? lit(t) : t]))
  }
  // Whenever the arguments (and the result) meet `given`, the result meets `then`.
  law(name: string, given: (env: P & I, out: O) => Cond | Cond[], then: (out: O, env: P & I) => Cond): Decision {
    const d = lawOfFun(this as never, this.r.decide(name, env => given(env, this.result(env) as never), env => then(this.result(env) as never, env)))
    funLawCallbacks.set(d, {kind: 'law', given: given as never, then: then as never})
    const list = ownedFunLaws.get(this as never) ?? []
    list.push(d)
    ownedFunLaws.set(this as never, list)
    return d
  }
  // A law about two calls under the same params: `then(outA, outB, a, b)` given `given(a, b)` (noninterference, say).
  relate(name: string, given: (a: P & I, b: P & I) => Cond | Cond[], then: (outA: O, outB: O, a: P & I, b: P & I) => Cond): Decision {
    const d = lawOfFun(this as never, this.r.relate(name, given, (a, b) => then(this.result(a) as never, this.result(b) as never, a, b)))
    funLawCallbacks.set(d, {kind: 'relate'})
    const list = ownedFunLaws.get(this as never) ?? []
    list.push(d)
    ownedFunLaws.set(this as never, list)
    return d
  }

  // Against the code it describes: `reference` called with the same arguments (drawn by their kinds, or by `draw`, the
  // `edges` first) must return the same value for every field it returns (a field it leaves out is not compared). The
  // check for an encoding: that the terms here are what the real function computes, on its real inputs.
  //   cap.compare(({left, local}) => ({out: realCap(left, local)}), {edges: [{left: 2 ** 32 + 5, local: 10}]})
  compare(reference: (values: Value<I>, params: Value<P>) => Partial<Value<O>>, opts: Draws<Value<I>> & {params?: Value<P>} = {}): CompareAgreement {
    const rand = opts.rand ?? seeded(5), bound = compareCount(opts.bound ?? 1000, 'bound'), trials = compareCount(opts.trials ?? 2000, 'trials')
    const cap = compareCount(opts.maxCases ?? 100_000, 'maxCases', 1), params = compareCopy((opts.params ?? {}) as Value<P>), kinds = this.r['spec'].inputs
    const parameterKinds = this.r['spec'].params, finiteParams = !!finiteFields(parameterKinds, cap)
    const domain = opts.draw ? undefined : finiteFields(kinds, cap), r = this.rule, m = r.machine, run = r.interpreter({compileHelpers: true}), ps = r.encodeParams(params as never), execute = this.compiled()
    let checked = 0, skipped = 0
    const finish = (exhaustive: boolean, skippedParams = 0, failure?: string): CompareAgreement => ({
      ...compareResult(checked, exhaustive && finiteParams, skipped, skippedParams, failure),
      ...(parameterKinds.length ? {parameterScope: {kind: 'fixed' as const, values: compareCopy(params) as Record<string, unknown>}} : {}),
    })
    if (m.pre && !(m.bigint ? evalCBig(m.pre, ps as unknown as Record<string, bigint>, {scalars: {}, maps: {}}, m) : evalC(m.pre, ps, {scalars: {}, maps: {}}, m))) return finish(false, 1)
    const initial = run.init(ps), supplied = opts.edges ?? []
    const edges = domain ? supplied.filter((edge, i) => !supplied.slice(0, i).some(old => sameRaw(old, edge))) : supplied
    function* draws(): Generator<Value<I>> {
      for (const edge of edges) yield compareCopy(edge)
      if (domain) {
        for (const value of domain.values()) if (!edges.some(edge => sameRaw(edge, value))) yield value as Value<I>
      } else for (let i = 0; i < trials; i++) yield opts.draw?.(rand) ?? Object.fromEntries(kinds.map(([n, k]) => [n, k.sample(rand, bound)])) as Value<I>
    }
    for (const values of draws()) {
      const inp = r.encodeInput(values as never, params as never)
      const ok = m.bigint
        ? (!m.assume || evalCBig(m.assume, {...(ps as unknown as Record<string, bigint>), ...Object.fromEntries(Object.entries(inp as unknown as BigRequest).filter((e): e is [string, bigint] => typeof e[1] === 'bigint'))}, initial as unknown as BigState, m))
        : allowed(m, run, ps, initial, inp)
      if (!ok) { skipped++; continue }
      const ours = execute(values, params) as Record<string, unknown>, theirs = compareFields(reference(compareCopy(values), compareCopy(params)))
      checked++
      for (const [field, want] of Object.entries(theirs)) {
        if (!sameRaw(ours[field], want)) return finish(false, 0, `${this.name}, params ${shown(params)}, at ${shown(values)}: ${field} is ${shown(ours[field])} here, ${shown(want)} in the code it describes`)
      }
    }
    return finish(!!domain)
  }
  // The one-step rule it compiles to: the result's fields are its state (named out.<field>, apart from the arguments).
  get rule(): Rule<P, I> {
    const fields = Object.entries(this.result(this.r['env']({flags: false, state: false, queries: false})))
    const name = (k: string) => `out.${k}`
    return this.r.state(Object.fromEntries(fields.map(([k, t]) => { const kind = kindOf(t); return [name(k), kind.from(kind.empty())] })))
      .step(env => Object.fromEntries(Object.entries(this.result(env)).map(([k, t]) => [name(k), t])) as never) as never
  }
  private runtimeRule?: {rule: Rule<P, I>, fields: string[]}
  private runners: Partial<Record<'interpreted' | 'compiled', FunRunner<P, I, O>>> = {}
  private runner(mode: 'interpreted' | 'compiled'): FunRunner<P, I, O> {
    const cached = this.runners[mode]
    if (cached) return cached
    // Custom helpers are source code, including callbacks serialized by fnSource. Refuse before materializing a
    // machine rather than implicitly invoking Function in a runtime which the caller chose to interpret.
    const helpers = this.r['spec'].fns
    if (mode === 'interpreted' && helpers?.some(([, d]) => !sourceFreeDef(d))) throw new Error(`${this.name}: run() does not compile declared helper source (${helpers.map(([name]) => name).join(', ')}); use compiled() explicitly`)
    this.runtimeRule ??= {rule: this.rule, fields: Object.keys(this.result(this.r['env']({flags: false, state: false, queries: false})))}
    const {rule, fields} = this.runtimeRule, gen = mode === 'compiled' ? rule.compiled() : rule.interpreter()
    const execute: FunRunner<P, I, O> = (values, params = {}) => {
      const ps = rule.encodeParams(params as never)
      const st = rule.decode(gen.step(ps, gen.init(ps), rule.encodeInput(values as never, params as never)))
      return Object.fromEntries(fields.map(k => [k, st[`out.${k}`]])) as never
    }
    this.runners[mode] = execute
    return execute
  }
  // The default runtime interprets terms without generating JavaScript.
  run(values: {[k in keyof I]: Raw}, params: {[k in keyof P]?: Raw} = {}): Value<O> { return this.runner('interpreted')(values, params) }
  // Explicit dynamic-code opt-in. Cache this callable at startup; it has run()'s argument and result types.
  compiled(): FunRunner<P, I, O> { return this.runner('compiled') }
  emit(opts?: EmitFunOptions): EmitResult { return emitFun(this as never, opts) }
}
export const fun = (name: string): Fun => new Fun(rule(name))
// Owned laws & symbolic Fun law callbacks for core/emit.ts.
let inKindLaws = false
const ownedRuleLaws = new WeakMap<Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>, Law[]>()
const ownedRuleStepLaws = new WeakMap<Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>, StepLaw[]>()
const ownedFunLaws = new WeakMap<Fun<Obj, Obj, Obj>, Decision[]>()
const ownedLoopLaws = new WeakMap<LoopRule<Obj, Obj, Obj>, Law[]>()
const ownedFoldLaws = new WeakMap<FoldRule<Obj, Obj, Obj>, Law[]>()
const ownedRoseLaws = new WeakMap<RoseFold<Obj, Obj, Obj, Obj>, Law[]>()
const funLawCallbacks = new WeakMap<Decision, {kind: 'law', given: (env: never, out: never) => Cond | Cond[], then: (out: never, env: never) => Cond} | {kind: 'relate'}>()

export type KindInfo =
  | {kind: 'nat', max?: number}
  | {kind: 'bool'}
  | {kind: 'oneOf', values: readonly string[]}
  | {kind: 'int'}
  | {kind: 'decimal', places: number, round?: DecimalRound, repr?: DecimalRepr}
  | {kind: 'maybe', of: KindInfo}
  | {kind: 'record', fields: [string, KindInfo][]}
  | {kind: 'variant', tagKey: string, cases: [string, [string, KindInfo][]][]}
  | {kind: 'str', patterns: readonly string[], maxLength?: number}
  | {kind: 'fixed', width: 8 | 16 | 32 | 64, signed: boolean}
  | {kind: 'unknown', vars: string[]}

export function inspectKind(k: Kind<unknown>): KindInfo {
  if (k.inspect) return k.inspect()
  if (k instanceof NatKind) return k.maxValue === undefined ? {kind: 'nat'} : {kind: 'nat', max: k.maxValue}
  if (k instanceof BoolKind) return {kind: 'bool'}
  if (k instanceof OneOfKind) return {kind: 'oneOf', values: [...k.values]}
  if (k instanceof IntKind) return {kind: 'int'}
  if (k instanceof DecimalKind) return {kind: 'decimal', places: k.places, ...(k.round ? {round: k.round} : {}), ...(k.repr !== 'number' ? {repr: k.repr} : {})}
  if (k instanceof MaybeKind) return {kind: 'maybe', of: inspectKind(k.of)}
  if (k instanceof RecordKind) return {kind: 'record', fields: k.names.map(f => [f, inspectKind(k.fields[f]!)])}
  if (k instanceof VariantKind) return {kind: 'variant', tagKey: k.tagKey, cases: k.names.map(c => [c, Object.entries(k.cases[c]!).map(([f, fk]) => [f, inspectKind(fk as Kind<unknown>)])])}
  if (k instanceof StrKind) return {kind: 'str', patterns: [...k.patterns], ...(k.maxLength === undefined ? {} : {maxLength: k.maxLength})}
  const sample = k.value('x')
  if (sample instanceof FixedWord) return {kind: 'fixed', width: sample.width, signed: sample.signed}
  return {kind: 'unknown', vars: k.vars('x')}
}

export type CarriedListMeta = {
  readonly name: string
  readonly kind: KindInfo
  readonly rawKind: Kind<unknown>
  readonly folds: readonly {readonly name: string, readonly fromE: E, readonly stepE: E}[]
}

export type NodeTableMeta = {
  readonly name: string
  readonly kind: KindInfo
  readonly children: readonly string[]
  readonly folds: readonly {readonly name: string, readonly empty: number}[]
}

export type RuleMeta = {
  name: string
  params: [string, Kind<unknown>, KindInfo][]
  inputs: [string, Kind<unknown>, KindInfo][]
  state: [string, KindInfo][]
  maps: [string, number, KindInfo | undefined, Raw | undefined][]
  lists: string[]
  items: [string, KindInfo][]
  nodes: NodeTableMeta[]
  carried: string[]
  seqs: string[]
  seqTables: string[]
  carriedLists: CarriedListMeta[]
  rels: [string, readonly string[]][]
  skolems: {readonly params: readonly {readonly vars: readonly string[], readonly body: C}[], readonly inputs: readonly {readonly vars: readonly string[], readonly body: C}[]}
  hasCarried: boolean
  hasCounts: boolean
  hasLeasts: boolean
  hasHistory: boolean
  hasNodes: boolean
  hasRels: boolean
  hasSums: boolean
  ownedLaws: Law[]
  ownedStepLaws: StepLaw[]
}

export function inspectRuleMeta(r: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>): RuleMeta {
  const s = r['spec']
  // Ensure skolemsOf is populated for rules with exists(...) in pre/assume.
  if (!skolemsOf.has(r)) void r.machine
  const kindedVars = new Set((s.kinded ?? []).flatMap(([n, k]) => k.vars(n)))
  const itemLens = new Set((s.items ?? []).map(([n]) => `${n}_len`))
  const listNames = new Set(s.lists ?? [])
  const listLens = new Set((s.lists ?? []).map(n => `${n}_len`))
  const nodeSizes = new Set((s.nodes ?? []).map(([n]) => `${n}_size`))
  const state: [string, KindInfo][] = []
  const seenState = new Set<string>()
  for (const [n] of s.state) {
    if (kindedVars.has(n) || itemLens.has(n) || listLens.has(n) || nodeSizes.has(n)) continue
    if (!seenState.has(n)) { seenState.add(n); state.push([n, {kind: 'nat'}]) }
  }
  for (const [n, k] of s.kinded ?? []) {
    if (!seenState.has(n)) { seenState.add(n); state.push([n, inspectKind(k)]) }
  }
  const mapInit = new Map(s.maps)
  const cellVars = new Set((s.cells ?? []).flatMap(([n, k]) => k.vars(n)))
  const itemVars = new Set((s.items ?? []).flatMap(([n, k]) => k.vars(n)))
  const nodeVars = new Set((s.nodes ?? []).flatMap(([n, k, cs, fs]) => [...k.vars(n), ...cs.map(c => `${n}^${c}`), ...Object.keys(fs).map(f => `${n}$${f}`)]))
  const maps: [string, number, KindInfo | undefined, Raw | undefined][] = []
  for (const [n, dflt] of s.maps) {
    if (cellVars.has(n) || itemVars.has(n) || nodeVars.has(n) || listNames.has(n)) continue
    maps.push([n, dflt, undefined, undefined])
  }
  for (const [n, k] of s.cells ?? []) {
    const initParts = Object.fromEntries(k.vars(n).map(part => [part, mapInit.get(part) ?? 0]))
    maps.push([n, 0, inspectKind(k), k.decode(n, initParts)])
  }
  const hiddenInputs = new Set<string>([
    ...(s.seqs ?? []).map(n => `${n}_len`),
    ...(s.seqTables ?? []).map(n => `${n}_rows`),
    ...(s.lists2 ?? []).map(([n]) => `${n}_len`),
  ])
  const hiddenCarried = new Set<string>([
    ...(s.seqs ?? []),
    ...(s.seqTables ?? []).flatMap(n => [n, `${n}_base`, `${n}_len`]),
    ...(s.lists2 ?? []).flatMap(([n, k, fs]) => [...k.vars(n), ...Object.keys(fs).map(f => `${n}$${f}`)]),
  ])
  const pEnv = Object.fromEntries(s.params.map(([n, k]) => [n, k.value(n)]))
  const carriedLists: CarriedListMeta[] = (s.lists2 ?? []).map(([n, k, fs]) => {
    const itemSym = k.build('$clitem', part => v(part))
    const folds = Object.entries(fs).map(([fname, def]) => ({
      name: fname,
      fromE: termOf(typeof def.from === 'number' ? def.from : def.from(pEnv as never)),
      stepE: termOf(def.step(v('$clacc'), itemSym, pEnv as never)),
    }))
    return {name: n, kind: inspectKind(k), rawKind: k, folds}
  })
  const nodes: NodeTableMeta[] = (s.nodes ?? []).map(([n, k, cs, fs]) => ({
    name: n,
    kind: inspectKind(k),
    children: [...cs],
    folds: Object.entries(fs).map(([fname, def]) => ({name: fname, empty: def.empty})),
  }))
  const sk = skolemsOf.get(r) ?? {params: [], inputs: []}
  return {
    name: s.name,
    params: s.params.map(([n, k]) => [n, k, inspectKind(k)]),
    inputs: s.inputs.filter(([n]) => !hiddenInputs.has(n)).map(([n, k]) => [n, k, inspectKind(k)]),
    state,
    maps,
    lists: [...(s.lists ?? [])],
    items: (s.items ?? []).map(([n, k]) => [n, inspectKind(k)]),
    nodes,
    carried: (s.carried ?? []).filter(n => !hiddenCarried.has(n)),
    seqs: [...(s.seqs ?? [])],
    seqTables: [...(s.seqTables ?? [])],
    carriedLists,
    rels: (s.rels ?? []).map(([n, so]) => [n, [...so]] as [string, readonly string[]]),
    skolems: {params: sk.params, inputs: sk.inputs},
    hasCarried: !!(s.carried?.length || s.seqs?.length || s.seqTables?.length || s.lists2?.length),
    hasCounts: !!s.counts?.length,
    hasLeasts: !!s.leasts?.length,
    hasHistory: !!(s.record || s.queries.length || s.sums.length || s.keep || s.prune),
    hasNodes: !!s.nodes?.length,
    hasRels: !!s.rels?.length,
    hasSums: !!(s.sumsRead?.size),
    ownedLaws: [...(ownedRuleLaws.get(r) ?? [])],
    ownedStepLaws: [...(ownedRuleStepLaws.get(r) ?? [])],
  }
}

export type FunMeta = {
  name: string
  rule: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>
  params: [string, Kind<unknown>, KindInfo][]
  inputs: [string, Kind<unknown>, KindInfo][]
  outputs: [string, Kind<unknown>, KindInfo][]
  ownedLaws: Decision[]
}

export function inspectFunMeta(f: Fun<Obj, Obj, Obj>): FunMeta {
  const r = f['r'], s = r['spec']
  const rawFields = Object.entries(f['result'](r['env']({flags: false, state: false, queries: false})))
  const outputs: [string, Kind<unknown>, KindInfo][] = rawFields.map(([k, t]) => {
    const kd = kindOf(t)
    return [k, kd, inspectKind(kd)]
  })
  return {
    name: f.name,
    rule: f.rule as never,
    params: s.params.map(([n, k]) => [n, k, inspectKind(k)]),
    inputs: s.inputs.map(([n, k]) => [n, k, inspectKind(k)]),
    outputs,
    ownedLaws: [...(ownedFunLaws.get(f) ?? [])],
  }
}

export function funSymbolicLaw(f: Fun<Obj, Obj, Obj>, d: Decision): {kind: 'law', given: C[], then: C} | {kind: 'relate'} | undefined {
  const cb = funLawCallbacks.get(d)
  if (!cb) return undefined
  if (cb.kind === 'relate') return {kind: 'relate'}
  const r = f['r']
  const inEnv = r['env']({flags: false, state: false, queries: false})
  const rawFields = Object.entries(f['result'](inEnv))
  const symOut = Object.fromEntries(rawFields.map(([k, t]) => [k, kindOf(t).value(`$out.${k}`)]))
  const g = cb.given(inEnv as never, symOut as never)
  const t = cb.then(symOut as never, inEnv as never)
  return {kind: 'law', given: (Array.isArray(g) ? g : [g]).map(c => c.c), then: t.c}
}
// The function a law was stated about. Variants of one function share its arguments, so a law's terms alone don't say
// which result it is about; a guard (gdp.ts) takes only laws stated about the function it runs.
const lawsOfFuns = new WeakMap<Decision, Fun<Obj, Obj, Obj>>()
const lawOfFun = (f: Fun<Obj, Obj, Obj>, d: Decision): Decision => { lawsOfFuns.set(d, f); return d }
export const funOf = (d: Decision): Fun<Obj, Obj, Obj> | undefined => lawsOfFuns.get(d)
// One disagreement between a rule and the code it describes, or none: what compare returns.
export type Agreement = {checked: number, failure?: string}
// Exhaustive means all finite input combinations in this traversal, never all state histories or a proof.
export type CompareAgreement = Agreement & {exhaustive: boolean, skipped?: number, skippedParams?: number, parameterScope?: {kind: 'fixed', values: Record<string, unknown>}}
type Draws<T> = {trials?: number, bound?: number, rand?: Rand, edges?: T[], draw?: (rand: Rand) => T, maxCases?: number}
type FiniteDomain = {size: number, values: () => Iterable<Raw>}
const compareCount = (value: number, name: string, minimum = 0): number => {
  if (!Number.isSafeInteger(value) || value < minimum) throw new RangeError(`${name} must be a safe integer at least ${minimum}`)
  return value
}
// Determine cardinality before allocating or enumerating; custom and unbounded kinds sample instead.
const finiteKind = (kind: Kind<unknown>, cap: number): FiniteDomain | undefined => {
  if (kind instanceof NatKind) {
    if (kind.maxValue === undefined || kind.maxValue >= cap) return undefined
    const size = kind.maxValue + 1
    return {size, values: function* () { for (let i = 0; i < size; i++) yield i }}
  }
  if (kind instanceof BoolKind) return cap < 2 ? undefined : {size: 2, values: () => [false, true]}
  if (kind instanceof OneOfKind) return kind.values.length > cap ? undefined : {size: kind.values.length, values: () => kind.values}
  if (kind instanceof MaybeKind) {
    const inner = finiteKind(kind.of, cap - 1)
    return inner && {size: inner.size + 1, values: function* () { yield null; yield* inner.values() }}
  }
  if (kind instanceof RecordKind) return finiteFields(Object.entries(kind.fields), cap)
  if (kind instanceof VariantKind) {
    let size = 0
    const cases: [string, FiniteDomain][] = []
    for (const name of kind.names) {
      const domain = finiteFields(Object.entries(kind.cases[name]!), cap - size)
      if (!domain) return undefined
      size += domain.size; cases.push([name, domain])
    }
    return {size, values: function* () { for (const [name, domain] of cases) for (const fields of domain.values()) yield {[kind.tagKey]: name, ...fields as RawObject} }}
  }
  return undefined
}
const finiteFields = (fields: [string, Kind<unknown>][], cap: number): FiniteDomain | undefined => {
  if (cap < 1) return undefined
  let size = 1
  const domains: [string, FiniteDomain][] = []
  for (const [name, kind] of fields) {
    const domain = finiteKind(kind, Math.floor(cap / size))
    if (!domain) return undefined
    size *= domain.size; domains.push([name, domain])
  }
  function* at(index: number, entries: [string, Raw][]): Generator<Raw> {
    if (index === domains.length) { yield Object.fromEntries(entries); return }
    const [name, domain] = domains[index]!
    for (const value of domain.values()) yield* at(index + 1, [...entries, [name, value]])
  }
  return {size, values: () => at(0, [])}
}
const compareCopy = <T>(value: T): T => structuredClone(value)
const compareFields = (value: unknown): Record<string, unknown> => {
  if (!value || typeof value !== 'object' || Array.isArray(value) || typeof (value as {then?: unknown}).then === 'function') throw new TypeError('compare reference must return a synchronous object')
  return value as Record<string, unknown>
}
const compareResult = (checked: number, exhaustive: boolean, skipped: number, skippedParams = 0, failure?: string): CompareAgreement =>
  ({checked, exhaustive: exhaustive && checked > 0 && !skipped && !skippedParams && !failure, ...(skipped ? {skipped} : {}), ...(skippedParams ? {skippedParams} : {}), ...(failure ? {failure} : {})})

// A loop runs `body` while `while` holds, each turn with fresh inputs; it halts if a rank over the state and params
// (or a tuple of them, compared in order) drops on every turn.
export class LoopRule<P extends Obj = {}, I extends Obj = {}, S extends Obj = {}> {
  constructor(private readonly spec: {name: string, params: [string, Kind<unknown>][], inputs: [string, Kind<unknown>][], state: [string, number | ((p: never) => TermLike)][], while?: (env: never) => Cond, body?: (env: never) => Record<string, TermLike | undefined>, pre: ((p: never) => Cond)[], assume: ((env: never) => Cond)[], rank?: (env: never) => TermLike | TermLike[]}) {}
  private with(more: object): never { return new LoopRule({...this.spec, ...more}) as never }
  params<K extends Kinds>(kinds: K): LoopRule<P & ValuesOf<K>, I, S> { return this.with({params: [...this.spec.params, ...Object.entries(kinds)]}) }
  inputs<K extends Kinds>(kinds: K): LoopRule<P, I & ValuesOf<K>, S> { return this.with({inputs: [...this.spec.inputs, ...Object.entries(kinds)]}) }
  state<T extends Record<string, number | ((p: P) => TermLike)>>(init: T): LoopRule<P, I, S & {[k in keyof T]: Term}> { return this.with({state: [...this.spec.state, ...Object.entries(init)]}) }
  while(f: (env: P & S) => Cond): LoopRule<P, I, S> { return this.with({while: f}) }
  body(f: (env: P & I & S) => Partial<{[k in keyof S]: TermLike}>): LoopRule<P, I, S> { return this.with({body: f}) }
  pre(f: (p: P) => Cond): LoopRule<P, I, S> { return this.with({pre: [...this.spec.pre, f]}) }
  assume(f: (env: P & I & S) => Cond): LoopRule<P, I, S> { return this.with({assume: [...this.spec.assume, f]}) }
  rank(f: (env: P & S) => TermLike | TermLike[]): LoopRule<P, I, S> { return this.with({rank: f}) }
  law(name: string, f: (env: P & S) => Cond): Law {
    const out: Law = {name, holds: f(this.env(false) as never).c}
    const list = ownedLoopLaws.get(this as never) ?? []
    list.push(out)
    ownedLoopLaws.set(this as never, list)
    return out
  }
  emit(opts?: import('./emit.ts').EmitLoopOptions): import('./emit.ts').EmitResult { return emitLoop(this as never, opts) }
  private env(inputs = true): Record<string, unknown> {
    const out: Record<string, unknown> = {}
    for (const [n, k] of this.spec.params) out[n] = k.value(n)
    if (inputs) for (const [n, k] of this.spec.inputs) out[n] = k.value(n)
    for (const [n] of this.spec.state) out[n] = v(n)
    return out
  }
  get loop(): Loop {
    const s = this.spec, env = this.env(), pEnv = Object.fromEntries(s.params.map(([n, k]) => [n, k.value(n)]))
    if (!s.while || !s.body) throw new Error(`${s.name}: a loop needs while and body`)
    const pre = [...s.params.flatMap(([n, k]) => k.assume(n)).map(c => c.c), ...s.pre.map(f => f(pEnv as never).c)]
    const assume = [...s.inputs.flatMap(([n, k]) => k.assume(n)).map(c => c.c), ...s.assume.map(f => f(env as never).c)]
    return {
      name: s.name, params: s.params.flatMap(([n, k]) => k.vars(n)), inputs: s.inputs.flatMap(([n, k]) => k.vars(n)),
      state: Object.fromEntries(s.state.map(([n, init]) => [n, typeof init === 'function' ? termOf(init(pEnv as never)) : termOf(init)])),
      while: s.while(env as never).c,
      body: Object.fromEntries(Object.entries(s.body(env as never)).filter(([, t]) => t !== undefined).map(([n, t]) => [n, termOf(t!)])),
      ...(pre.length ? {pre: pre.length === 1 ? pre[0]! : {op: 'and', xs: pre}} : {}),
      ...(assume.length ? {assume: assume.length === 1 ? assume[0]! : {op: 'and', xs: assume}} : {}),
    }
  }
  get hasRank(): boolean { return !!this.spec.rank }
  get rankTerms(): E[] {
    if (!this.spec.rank) throw new Error(`${this.spec.name}: no rank`)
    const r = this.spec.rank(this.env(false) as never)
    return (Array.isArray(r) ? r : [r]).map(termOf)
  }
  randomParams(rand: Rand, bound: number): Record<string, number> { return Object.assign({}, ...this.spec.params.map(([n, k]) => k.random(n, rand, bound))) }
  randomInput(rand: Rand, bound: number): Record<string, number> { return Object.assign({}, ...this.spec.inputs.map(([n, k]) => k.random(n, rand, bound))) }
}
export const loop = (name: string): LoopRule => new LoopRule({name, params: [], inputs: [], state: [], pre: [], assume: []})

// --- proving ---------------------------------------------------------------------------------------------------------

// `run`: a real run from the start that breaks the law (params, and each request in order, a carried map as its cells),
// when a few random runs found one before the prover ran (a step law broken from a state no run is known to reach comes
// back with its `witness` alone).
// `found`: what the search found and proved beside the laws (`proveRule`'s, `proveSteps`'s), as laws to pass with them and
// as lemmas to state in `recur` or `carriesList` (source to paste).
// `witnesses`: for each law with "there exists", the witness it was proven through, as it reads.
// `k`: the laws were proven by k-induction (core/kind.ts; KInd.lean's kind_sound), as one, over k steps in a row.
// `assumes`: the proof rests on the states being reachable from the start: it needed invariants the search found
// (`laws`, their texts, as in `found.laws`; each proven from init), or k-induction. So the laws hold in every state a run
// from init reaches, and each step law holds from every such state, but not from every state the laws allow: a caller
// that steps the rule from states it didn't reach so (a host's, a stored one it didn't check) has no proof for those.
// Absent, every step law holds from every state where the laws (and the rule's kinds) hold, reachable or not, and the
// laws together are kept by every step from such a state. `{from: 'any'}` proves only so.
export type {SearchTermination, SearchContext, SearchTerminationFields} from './search-termination.ts'
export type Verdict = TranslationFields & import('./search-termination.ts').SearchTerminationFields & {proven: boolean, checked: boolean, stuck?: string, goal?: string, witness?: Record<string, number>, bigWitness?: Record<string, bigint>, why?: string, trees?: Record<string, Tree>, bigTrees?: Record<string, BigTree>, run?: {params: Record<string, number>, trace: Record<string, unknown>[]}, found?: Found, witnesses?: Record<string, string>, k?: number, assumes?: Assumes, rank?: E | E[], levels?: number[], fairRing?: Ring, acceleratedRun?: AcceleratedRun}
export type Assumes = {states: 'reachable', laws: string[]}

/** Summarize a rule verdict without treating a failed induction step as a
 * reachable bug, or exhaustive source replay as a successful proof. */
export function explainVerdict(v: Verdict) {
  const status = v.translation === 'unchecked' || v.translation === 'error' ? 'unknown'
    : v.proven && v.checked ? 'proven' : v.run ? 'refuted' : 'unknown'
  return {
    status, kernelProven: v.kernelProven ?? (v.proven && v.checked),
    translation: v.translation, translationChecks: v.translationChecks,
    assumes: v.assumes, discovered: v.found?.laws?.map(f => f.text) ?? [],
    reason: v.why ?? v.stuck,
  } as const
}
// `facts`: lemmas about the rule's functions (those known by their facts) proven from those facts by a cyclic proof
// (core/cycles.ts), the laws proven with them; `rank`: a loop's rank, found from its runs (`proveLoop` with none).
export type Found = {laws?: {law: Law, text: string, source?: string}[], lemmas?: Record<string, {lemmas?: string[], between?: string[]}>, facts?: string[], rank?: string}
// `search`: where the laws aren't proven and no run breaks them, what they need may be what nobody stated, so the
// prover looks for it within `ms` (10 s): lemmas about the rule's recurrences and its lists' folds (core/discover.ts),
// then lemmas about the functions known by their facts, each proven by a cyclic proof (core/cycles.ts; `cycles: false`
// leaves them out), then invariants (core/infer.ts), each proven by the kernel with the laws, the verdict theirs.
// `{search: false}`: the prover alone.
// `from`: the states the step laws are proven from. 'reachable' (the default): every state a run from init reaches, so
// the search may prove them with invariants it found (the verdict then says so: `assumes`). 'any': every state the laws
// and the rule's kinds allow, reachable or not, for a caller that steps the rule from states it is handed. The search
// then still looks for runs that break the laws and for lemmas about the rule's functions and lists (true in every
// state), never for an invariant, and a step law broken from a state the laws allow is refuted there, with the state
// (`stuck: 'sat'`, `witness`), reachable or not.
// `fast`: the laws proven as a set by kernel/prove.ts's proveSetFast (a search's set proof, asked again after a drop: what
// was settled before kept where it stands), not proveLaws; no cyclic certificate.
export type CandidateSeedAudit = {status:'checked'|'inconclusive',kind?:'usual'|'counted',kept:string[],dropped:{name:string,goal?:string,stuck?:'sat',reason?:string}[],reason?:string}
export type ProveOptions = {watchdogMs?: number, search?: boolean | {ms?: number, work?: number | WorkAmount, cycles?: boolean}, from?: 'reachable' | 'any', fast?: boolean, everystate?: EverystateHook,
  // Opt-in refinement policy; never renews the caller's work or wall budget.
  modelRounds?: ModelRoundPolicy,
  // Proposals only: every retained member and public goal is checked together.
  // A failed seed attempt falls through with no additional assumptions.
  candidateSeeds?: {kind?:'usual'|'counted',laws:Law[],counts?:NonNullable<Machine['counts']>,
    witnesses?:Record<string,import('./machine.ts').SomeWitness>,ghosts?:Pick<Ghosted,'vars'|'maps'>,report?:(audit:CandidateSeedAudit)=>void}}
// A verdict that isn't a checked proof, as the error a lemma, a guard or a gate is refused with (the verdict on `.verdict`).
export class Unproven extends Error {
  constructor(what: string, readonly verdict: Verdict) {
    const found = [verdict.goal && `goal ${verdict.goal}`, verdict.stuck, (verdict.witness || verdict.bigWitness) && `a counterexample: ${shown(verdict.witness ?? verdict.bigWitness)}`, verdict.why].filter(Boolean).join('; ')
    super(`${what}: ${verdict.proven ? 'proven, but the kernel did not check the proof' : `not proven${found ? ` (${found})` : ''}`}`)
  }
}
const goalsVerdict = (goals: Goal[], checkIt = true, forceBig = false): Verdict => {
  if (forceBig || goals.some(goalNeedsBig)) {
    const bigTrees: Record<string, BigTree> = {}
    for (const g of goals) {
      const out = growBig(g)
      if (!('tree' in out)) {
        const numW = out.witness && Object.values(out.witness).every(val => val >= -SAFE_BIG && val <= SAFE_BIG)
          ? Object.fromEntries(Object.entries(out.witness).map(([key, val]) => [key, Number(val)])) : undefined
        return {proven: false, checked: false, goal: g.name, stuck: out.stuck, ...(numW ? {witness: numW} : {}), ...(out.witness ? {bigWitness: out.witness} : {}), ...(out.why ? {why: out.why} : {})}
      }
      bigTrees[g.name] = out.tree
    }
    return {proven: true, checked: !checkIt || goals.every(g => checkBig(g, bigTrees[g.name]!)), bigTrees}
  }
  const trees: Record<string, Tree> = {}
  for (const g of goals) {
    const out = grow(g)
    if (!('tree' in out)) return {proven: false, checked: false, goal: g.name, stuck: out.stuck, ...(out.witness ? {witness: out.witness} : {}), ...(out.why ? {why: out.why} : {})}
    trees[g.name] = out.tree
  }
  return {proven: true, checked: !checkIt || goals.every(g => check(g, trees[g.name]!)), trees}
}
// The kinds' laws first, those the caller didn't pass already (by name).
const withKinds = (r: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>, laws: Law[]): Law[] => [...r.kindLaws().filter(k => !laws.some(l => l.name === k.name)), ...laws]
// A real run from the start that breaks a law or a step law, from a few random runs (each request drawn by its kinds,
// those the rule's assumption refuses skipped): a false law is refused at once, with the run, where the symbolic search
// would have to decide every case of its goal to reach one. Nothing here is trusted; a run it finds is a run the
// interpreter took. A function the rule reads is computed by its JavaScript, as the runtimes compute it; the kernel
// knows it only by its facts, which may also bound the params (a recurrence's induction machines take f(x) as a param
// fx), so params are drawn only where every fact holds: a fact about the params alone exactly, one about every key at
// each key (or tuple of keys) up to twice the bound. A rule whose function breaks its own facts there gets no run.
// The budget is counted, in the runs and requests tried (as core/infer.ts counts its runs), never timed, so a run within
// it is found on any machine. (A stop at 150 ms of wall time left a false law to the kernel whenever the first run alone
// took that long, a pause on a loaded container: core/pairs.test.ts's two groups, whose 944-hypothesis step goal then ran
// out its 944 s, in 7 of 130 runs of the suite's pairs job on Modal.)
// The tuples a law is read at count too (core/watch.ts's watchWork), at most `perTrial` for each trial a budget has: a law
// about five keys read at every tuple of a run's keys, at every step of 2,400 deeper trials, is half an hour of a 600 s
// search (sharded KV's); the runs that refute the pilot's broken variants read at most 2.2M of a budget's 6M.
const perTrial = 10_000
const refuteBudget = {trials: 60, depth: 6, bound: 3}
// A request as a run's trace shows it: each map it carries as an object of its cells.
const shownRequest = (input: Request) => Object.fromEntries(Object.entries(input).map(([n, x]) => [n, typeof x === 'number' ? x : Object.fromEntries(x as ReadonlyMap<number, number>)]))
// The search's own runs, before it looks for what the laws need: deeper and wider, from another seed.
const deeperBudget = {trials: 600, depth: 24, bound: 8, seed: 29}
// The budget's further runs (`searched`'s, past the deeper ones), `mixed`: over small values (bounds 1 to 4: keys
// that meet, small params); guided, each input the request's assumption pins to a term of the state set to it (x = t),
// one it bounds below moved from it by a small step (t <= x: a clock that only goes on); and near `near`, a
// counterexample's values (the kernel's, at a step from a state no run reached), each param and input taken from it
// half the time. `states: false`: the runs alone.
// (`until`: a wall, countedSearchNow()'s, past which no more trials or steps are taken: the work cap counts a law's tuples,
// not a request's assumption, which a rule carrying many maps decides at every try)
// (`pool`: the counterexample's other values (a map's cell: the time a request was received), each input taken from
// them a quarter of the time: a value the state holds is one an earlier request gave)
type RunBudget = typeof refuteBudget & {seed?: number, mixed?: boolean, near?: Record<string, number>, pool?: number[], states?: boolean, until?: number}
const conjuncts = (c: C | undefined): C[] => (!c ? [] : c.op === 'and' ? c.xs.flatMap(conjuncts) : [c])
function guidesOf(m: Machine): ((env: Record<string, number>, st: State, rand: Rand, bound: number) => [string, number] | undefined)[] {
  const isInput = (e: E): e is {op: 'var', name: string} => e.op === 'var' && m.inputs.includes(e.name)
  const free = (e: E) => !namesIn(e).some(n => m.inputs.includes(n))
  return conjuncts(m.assume).flatMap(c => {
    if (c.op !== '=' && c.op !== '<=' && c.op !== '<') return []
    const [x, t, up] = isInput(c.a) && free(c.b) && c.op === '=' ? [c.a, c.b, false] : isInput(c.b) && free(c.a) ? [c.b, c.a, c.op !== '='] : [undefined, undefined, false]
    if (!x || !t) return []
    return [(env, st, rand, bound) => { try { return [x.name, evalE(t, env, st, m) + (up ? (c.op === '<' ? 1 : 0) + rand(bound + 1) : 0)] } catch { return undefined } }]
  })
}
// Check every sum's `@cover` side goals (emitted for any summed map written at every key): if any cover goal fails to
// prove and kernel-check, refuse sum maintenance for this rule (`stuck: 'unknown'`) rather than running on an uncovered
// finite-cover approximation.
export function refusedSumCover(m: Machine, laws: Law[] = []): {goal: string, why: string} | undefined {
  if (!m.sums || !Object.keys(m.sums).length) return undefined
  const covers = sideGoals(m, laws).filter(g => g.name.includes(' @cover ') || g.name.endsWith(' @reset'))
  if (!covers.length) return undefined
  for (const g of covers) {
    const out = grow(g)
    if (!('tree' in out) || !check(g, out.tree)) {
      if (g.name.endsWith(' @reset')) {
        const sumName = g.name.slice(0, -' @reset'.length)
        return {
          goal: g.name,
          why: `sum ${sumName} cannot be reset to 0 across its reset guard`,
        }
      }
      const [sumName, mapName] = g.name.split(' @cover ')
      return {
        goal: g.name,
        why: `sum ${sumName ?? g.name} cannot be maintained across broadcast write to map ${mapName ?? 'unknown'} (outside its finite cover)`,
      }
    }
  }
  return undefined
}
// Independently replay a candidate concrete refutation on the original rule (before `withSumsOf`), computing every map
// sum directly from the state's maps and defaults rather than trusting `sumMachine`/`sumRuntime`. Returns true only when
// the trace is legal on the original rule and actually violates the target law or step law.
export function replayRefutation(
  originalRule: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>,
  laws: Law[],
  stepLaws: StepLaw[],
  params: Record<string, number>,
  trace: Request[],
  bound: number,
  target?: Law | StepLaw,
): boolean {
  const ks = divisorsIn([...laws, ...stepLaws] as never)
  const orig = ks.size ? originalRule.withDivisors(...ks) : originalRule
  const origMachine = orig.machine
  if (origMachine.pre && !evalC(origMachine.pre, params, {scalars: {}, maps: {}}, origMachine)) return false
  const origRun = interpret(origMachine)
  const origSums = origMachine.sums ?? {}
  const lawSums = sumsIn([laws, stepLaws]) ?? {}
  const extraSums = Object.entries(lawSums).filter(([name]) => !Object.hasOwn(origSums, name))
  const viewOf = (st: State): State => {
    for (const [name, sum] of Object.entries(origSums)) {
      if (st.scalars[name] !== exactMapSum(origMachine, name, sum, st)) throw new RangeError(`stale sum ${name}`)
    }
    if (!extraSums.length) return st
    const scalars = {...st.scalars}
    for (const [name, sum] of extraSums) scalars[name] = exactMapSum(origMachine, name, sum, st)
    return {...st, scalars}
  }
  const targets = target ? [target] : [...laws, ...stepLaws]
  const watchers = targets.map(w => ({w, on: watch(origMachine, origRun, w, params, bound)}))
  try {
    let st = origRun.init(params)
    let view = viewOf(st)
    if (trace.length === 0) return watchers.some(({w, on}) => !('then' in w) && !on.start(view))
    for (let i = 0; i < trace.length; i++) {
      const input = trace[i]!
      if (!allowed(origMachine, origRun, params, st, input)) return false
      const next = origRun.step(params, st, input)
      const nextView = viewOf(next)
      let failed = false
      for (const {on} of watchers) if (!on.step(view, input, nextView)) failed = true
      if (i === trace.length - 1) return failed
      st = next
      view = nextView
    }
    return false
  } catch (e) {
    if (e instanceof WallExpired || e instanceof WatchdogExpired) throw e
    if (e instanceof BudgetExpired) checkWorkEndpoint(e.phase)
    return false
  }
}
// Verify a candidate concrete refutation trace found during BFS/sampling against the original rule:
// checks facts at `params` and replays every step via `replayRefutation`. Never trusts the search's own state.
export function factsHoldAt(m: Machine, params: Record<string, number>, bound: number): boolean {
  const facts = (m.facts ?? []).filter(f => !isArithmetic(f.name.slice(0, f.name.indexOf(':'))))
  if (!facts.length) return true
  const holds = (f: Law): boolean => {
    const names = f.forall ? [f.forall, ...(f.keys ?? [])] : [], top = names.length > 1 ? bound : 2 * bound
    const at = (env: Record<string, number>, i: number): boolean => {
      checkWorkEndpoint('refutation fact bindings')
      return i === names.length ? evalC(f.holds, env, {scalars: {}, maps: {}}, m)
        : Array.from({length: top + 1}, (_, key) => key).every(key => at({...env, [names[i]!]: key}, i + 1))
    }
    try { return at(params, 0) } catch (e) { if (e instanceof WallExpired || e instanceof WatchdogExpired) throw e; if (e instanceof BudgetExpired) checkWorkEndpoint(e.phase); return false }
  }
  return facts.every(holds)
}
export function replayVerifiedRefutation(
  originalRule: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>,
  laws: Law[],
  stepLaws: StepLaw[],
  candidate: {law: Law, params: Record<string, number>, state: State, before?: State, trace: Request[]},
): Verdict | undefined {
  const bound = Math.max(4, ...Object.values(candidate.params))
  if (!factsHoldAt(originalRule.machine, candidate.params, bound)) return undefined
  if (!replayRefutation(originalRule, laws, stepLaws, candidate.params, candidate.trace, bound, candidate.law)) return undefined
  const at = candidate.trace.length === 0 ? '@start' : '@step'
  const before = candidate.before ?? candidate.state
  const lastInput = candidate.trace.at(-1)
  return refutedVerdict({
    goal: `${candidate.law.name} ${at}`,
    witness: {...candidate.params, ...before.scalars, ...(lastInput ? numbersOf(lastInput) : {})},
    run: {params: candidate.params, trace: candidate.trace.map(shownRequest)},
  })
}
// Model-only negative evidence for inference: never a source-law verdict.
export function refuteModelByRuns(r: Parameters<typeof refuteByRuns>[0], laws: Law[], stepLaws: StepLaw[] = [], original: Parameters<typeof refuteByRuns>[0] = r): ReturnType<typeof refuteByRuns> {
  return refuteByRuns(r, laws, stepLaws, refuteBudget, original)
}
function refuteByRuns(r: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>, laws: Law[], stepLaws: StepLaw[] = [], budget: RunBudget = refuteBudget, original: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj> = r): {goal: string, witness: Record<string, number>, run?: {params: Record<string, number>, trace: Record<string, unknown>[]}} | undefined {
  const m = r.machine
  if (m.bigint) return undefined
  const run = interpret(m), rand = seeded(budget.seed ?? 13), bound = budget.bound, shown = shownRequest, guides = budget.mixed ? guidesOf(m) : []
  // (Division by a constant is a function too, its facts Euclid's, which its JavaScript meets: not checked.)
  const facts = (m.facts ?? []).filter(f => !isArithmetic(f.name.slice(0, f.name.indexOf(':'))))
  const holds = (f: Law, params: Record<string, number>): boolean => {
    const names = f.forall ? [f.forall, ...(f.keys ?? [])] : [], top = names.length > 1 ? bound : 2 * bound
    const at = (env: Record<string, number>, i: number): boolean => {
      checkWorkEndpoint('refutation fact bindings')
      return i === names.length ? evalC(f.holds, env, {scalars: {}, maps: {}}, m)
        : Array.from({length: top + 1}, (_, key) => key).every(key => at({...env, [names[i]!]: key}, i + 1))
    }
    try { return at(params, 0) } catch (e) { if (e instanceof WallExpired || e instanceof WatchdogExpired) throw e; if (e instanceof BudgetExpired) checkWorkEndpoint(e.phase); return false }
  }
  // (those that read no param once)
  const readsParams = (f: Law) => m.params.some(p => JSON.stringify(f.holds).includes(`"name":${JSON.stringify(p)}`))
  let alone: boolean | undefined
  const factsHold = (params: Record<string, number>): boolean => (alone ??= facts.filter(f => !readsParams(f)).every(f => holds(f, params)))
    && facts.filter(readsParams).every(f => holds(f, params))
  const cap = watchWork.n + perTrial * budget.trials
  try {
    const late = () => { checkWorkEndpoint('refutation poll'); return pastWall() || budget.until !== undefined && countedSearchNow() > budget.until }
    for (let trial = 0; trial < budget.trials && watchWork.n <= cap && !late(); trial++) {
      // (`mixed`: the trials in turn at bounds 1 to 4, every fourth near)
      const bound = budget.mixed ? 1 + trial % 4 : budget.bound, guided = guides, near = budget.mixed && trial % 4 ? undefined : budget.near
      const params = r.randomParams(rand, bound)
      if (near) for (const p of m.params) if (near[p] !== undefined && rand(2)) params[p] = near[p]!
      if (m.pre && !evalC(m.pre, params, {scalars: {}, maps: {}}, m) || !factsHold(params)) continue
      const watching = [...laws, ...stepLaws].map(w => ({w, on: watch(m, run, w, params, bound)}))
      let st = run.init(params)
      const trace: Request[] = []
      // The witness: the params, the state the breaking step starts from (or the start) and its request's own values.
      const broken = (w: Law | StepLaw, at: string, before: State, input?: Request) =>
        ({goal: `${w.name} ${at}`, witness: {...params, ...before.scalars, ...(input ? numbersOf(input) : {})}, run: {params, trace: trace.map(shown)}})
      for (const {w, on} of watching) {
        if ('then' in w) continue
        let ok: boolean
        try { ok = on.start(st) } catch (e) { if (e instanceof WatchUndecided) continue; throw e }
        if (!ok && replayRefutation(original, laws, stepLaws, params, [], bound, w)) return broken(w, '@start', st)
      }
      for (let d = 0, tries = 0; d < budget.depth && tries < 40 && watchWork.n <= cap && !late(); tries++) {
        const input = r.randomInput(rand, bound, params)
        if (near) for (const x of m.inputs) if (near[x] !== undefined && typeof input[x] === 'number' && rand(2)) input[x] = near[x]!
        if (near && budget.pool?.length) for (const x of m.inputs) if (typeof input[x] === 'number' && !rand(4)) input[x] = budget.pool[rand(budget.pool.length)]!
        for (const g of guided) { const set = g({...params, ...st.scalars}, st, rand, bound); if (set && typeof input[set[0]] === 'number') input[set[0]] = set[1] }
        if (!allowed(m, run, params, st, input)) continue
        d++
        let next: State
        try { next = run.step(params, st, input) } catch (e) { if (e instanceof WallExpired || e instanceof WatchdogExpired) throw e; if (e instanceof BudgetExpired) checkWorkEndpoint(e.phase); break }
        trace.push(input)
        let unconfirmed = false
        for (const {w, on} of watching) {
          let ok: boolean
          try { ok = on.step(st, input, next) } catch (e) { if (e instanceof WatchUndecided) continue; throw e }
          if (!ok) {
            if (replayRefutation(original, laws, stepLaws, params, trace, bound, w)) return broken(w, !('then' in w) ? '@step' : (w.steps ?? 1) > 1 ? `@${w.steps} steps` : '@step law', st, input)
            unconfirmed = true
            break
          }
        }
        if (unconfirmed) break
        st = next
      }
    }
    // A step law holds from every state the laws allow, reached or not: from random such states (each scalar and cell
    // small, kept when every law and kind law holds there), a step that breaks it is a counterexample too, without a run.
    // On a wide rule (32 variables or more) the laws are tried so as well, since they are proven by one step from every
    // such state (the kernel's search, when it fails, ends at one, and there that search is the slow part), and a
    // variable of a kind is drawn as its kind draws (33 yes/nos drawn from 0..7 almost never make a lawful state).
    const steps1 = stepLaws.filter(sl => (sl.steps ?? 1) === 1), given = withKinds(r, laws)
    const wide = Object.keys(m.state).length + m.inputs.length >= 32, lawsHere = wide ? given : [], kinded = wide ? r.kindsOfState() : []
    for (let trial = 0; budget.states !== false && !m.history && (steps1.length || lawsHere.length) && trial < budget.trials * 4 && watchWork.n <= cap && !late(); trial++) {
      const params = r.randomParams(rand, bound)
      if (m.pre && !evalC(m.pre, params, {scalars: {}, maps: {}}, m) || !factsHold(params)) continue
      const scalars: Record<string, number> = Object.fromEntries(Object.keys(m.state).map(n => [n, rand(8)]))
      for (const [n, k] of kinded) Object.assign(scalars, k.random(n, rand, bound))
      const st: State = {scalars, maps: Object.fromEntries(Object.keys(m.maps ?? {}).map(n => [n, new Map(Array.from({length: rand(3)}, () => [rand(bound + 1), rand(bound + 1)] as const))]))}
      if (m.sums) {
        let sumOk = true
        for (const [name, sum] of Object.entries(m.sums)) {
          try { st.scalars[name] = exactMapSum(m, name, sum, st) } catch { sumOk = false; break }
        }
        if (!sumOk) continue
      }
      if (!given.every(l => { try { return watch(m, run, l, params, bound).start(st) } catch (e) { if (e instanceof WatchUndecided) return false; throw e } })) continue
      const input = r.randomInput(rand, bound, params)
      if (!allowed(m, run, params, st, input)) continue
      let next: State
      try { next = run.step(params, st, input) } catch (e) { if (e instanceof WallExpired || e instanceof WatchdogExpired) throw e; if (e instanceof BudgetExpired) checkWorkEndpoint(e.phase); continue }
      const witness = () => ({...params, ...st.scalars, ...numbersOf(input)})
      for (const sl of steps1) { try { if (!watch(m, run, sl, params, bound).step(st, input, next)) return {goal: `${sl.name} @step law`, witness: witness()} } catch (e) { if (!(e instanceof WatchUndecided)) throw e } }
      for (const l of lawsHere) { try { if (!watch(m, run, l, params, bound).step(st, input, next)) return {goal: `${l.name} @step`, witness: witness()} } catch (e) { if (!(e instanceof WatchUndecided)) throw e } }
    }
  } catch (e) { if (e instanceof WallExpired || e instanceof WatchdogExpired) throw e; if (e instanceof BudgetExpired) checkWorkEndpoint(e.phase); return undefined }
  return undefined
}
// The kernel's report as a verdict: its first goal left unproven, with its counterexample and why.
export const verdictOf = (out: Report): Verdict => retainFrom(({proven: out.proven && out.checked, checked: out.checked, ...(out.failed ? {goal: out.failed.goal, stuck: out.failed.stuck, ...(out.failed.witness ? {witness: out.failed.witness} : {}), ...(out.failed.bigWitness ? {bigWitness: out.failed.bigWitness} : {}), ...(out.failed.why ? {why: out.failed.why} : {})} : {}), ...(out.proven && !out.checked ? {stuck: 'unknown', why: 'kernel rejected the candidate proof'} : {})}), [out])
const refutedVerdict = (out: NonNullable<ReturnType<typeof refuteByRuns>>): Verdict => ({proven: false, checked: false, goal: out.goal, stuck: 'sat', witness: out.witness, ...(out.run ? {run: out.run} : {})})
// The divisors some laws read (modBy, divBy), noted on the rule so its machine declares them: a law may come from
// another instance of the same rule (a factory called twice).
const noting = <R extends Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>>(r: R, ...xs: object[]): R => {
  const ks = divisorsIn(xs as never); if (ks.size) r.dividesBy(...ks)
  const bks = bigDivisorsIn(xs as never); if (bks.size) r.dividesBy(...bks)
  return r
}
function workPlan(opts: ProveOptions): {work: number | WorkAmount | undefined, opts: ProveOptions} {
  const explicit = typeof opts.search === 'object' ? opts.search.work : undefined
  const ms = typeof opts.search === 'object' ? opts.search.ms : undefined
  if (explicit !== undefined && ms !== undefined) throw new RangeError('choose a work budget or a legacy ms budget, not both')
  const work = explicit ?? (completeWorkProfile.enabled ? ms === undefined ? completeWorkProfile.defaultUnits : ms * fullRate : undefined)
  if (work === undefined || opts.search === false) return {work, opts}
  const search = typeof opts.search === 'object' ? {...opts.search} : {}
  // An explicit public work grant remains a work grant through every plain
  // search phase. It must not be re-expressed as a counted-millisecond
  // deadline: the enclosing ledger endpoint is its sole semantic authority.
  if (explicit !== undefined) { delete search.ms; return {work, opts: {...opts, search}} }
  delete search.work
  // Legacy ms compatibility keeps its historical counted-clock scheduling.
  search.ms = typeof work === 'number' ? work / fullRate : workToNumber(workDivide(work, workFromNumber(fullRate)))
  return {work, opts: {...opts, search}}
}
function workVerdict(opts: ProveOptions, run: (opts: ProveOptions) => Verdict): Verdict {
  const plan = workPlan(opts)
  // An implicit child inherits the owner's hard allowance, not a fresh default.
  // Keep workPlan's validation and scheduling hint; let the owner's refusal
  // propagate to its handler rather than becoming this child's unknown verdict.
  const implicit = typeof opts.search !== 'object' || (opts.search.work === undefined && opts.search.ms === undefined)
  if (completeWorkProfile.enabled && workLedger.inBudget() && implicit) return run(plan.opts)
  if (plan.work === undefined) return run(plan.opts)
  try { return withBudget(plan.work, () => run(plan.opts)) }
  catch (error) {
    if (!(error instanceof BudgetExpired)) throw error
    // Once this child's scope has unwound, an exhausted ancestor still owns
    // its refusal. Do not turn the parent's cancellation into a child result.
    checkBudget(error.phase) // work-only: this call's own watchdog is still installed
    return {proven: false, checked: false, stuck: 'unknown', why: workRefusalWhy(error), stopped: true, termination: {kind: 'work-exhausted', phase: error.phase, scope: 'search'}, ...(workContext(error) ? {context: workContext(error)} : {})}
  }
}
function watchdogVerdict(ms: number | undefined, run: () => Verdict): Verdict {
  let result: Verdict | undefined
  try { return withSearchWatchdog(ms, () => result = run()) }
  catch (e) {
    if (!(e instanceof WatchdogExpired)) throw e
    checkWatchdog(e.termination.phase) // an expired ancestor still owns cancellation
    checkBudget(e.termination.phase) // an owned clock must not hide exhausted ancestor work
    if (completedSearch(result) || result?.stopped && result.termination) return result!
    return stoppedSearch({...result, proven: false, checked: false, stuck: 'unknown'}, e.termination)
  }
}
export function proveRule(r: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>, laws: Law[], opts: ProveOptions = {}): Verdict {
  return watchdogVerdict(opts.watchdogMs, () => withModelRounds(opts.modelRounds, () => withPublicRule(outermost => {
    const captureMachine = r.machine, hasCounts = !!Object.keys(captureMachine.counts ?? {}).length
    const result = workVerdict(opts, plan => withPublicSearchPolicy(hasCounts, () => proveRuleWall(r, laws, plan, captureMachine)))
    return outermost ? publishProof(result, captureMachine, laws) : result
  })))
}
function proveRuleWall(r: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>, laws: Law[], opts: ProveOptions, captureMachine: Machine): Verdict {
  const ms = typeof opts.search === 'object' ? opts.search.ms : undefined
  const run = (): Verdict => {
    let result: Verdict | undefined
    try {
      checkWall('rule preflight')
      const out = result = proveRuleIn(r, laws, opts, captureMachine)
      if (!completedSearch(out) && !(out.stopped && out.termination)) checkWall('rule result')
      return out
    } catch (e) {
      if (!(e instanceof WallExpired) && !(e instanceof WatchdogExpired)) throw e
      const out = {...result, proven: false, checked: false, stuck: 'unknown', why: result?.why ?? e.message}
      return e.termination ? stoppedSearch(out, e.termination) : out
    }
  }
  // One absolute wall for setup, sampling, generation and proof, not a fresh
  // allowance for each phase. Nested callers can only shorten it.
  const result = ms === undefined ? run() : withWall(searchWall(ms), run)
  return retainFrom(translationVerdict(r, laws, result), [result])
}
// The covering candidates of a law (core/covering.ts), tried as candidate seeds: each a law over sums the rule gains
// (withSumsOf), one a short run breaks left out, the rest dropped or kept by proveCandidateSeeds, whose kept family the
// kernel checks with the law. Undefined unless that is a checked proof: the search then goes on as if never asked.
function tryCovering(r: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>, law: Law, ms: number, originalRule: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj> = r): Verdict | undefined {
  return withStageWall(countedSearchNow() + ms, () => {
    const base = r.machine
    let kinds: Law[] | undefined
    const declare: DeclareSum = (map, at, plain) => {
      try {
        const name = sumOfTerm(map, at, plain)
        if (!Object.hasOwn(base.sums ?? {}, name)) {
          const k = kinds ?? (kinds = r.kindLaws())
          const cand: Machine = {...base, sums: {...base.sums, ...withSumResets(base, sumsIn([], [name]))}}
          const {goals} = sumMachine(cand, undefined, k)
          if (goals.length && refusedSumCover(cand, k)) return undefined
        }
        return name
      } catch (e) { if (e instanceof WallExpired || e instanceof WatchdogExpired) throw e; return undefined }
    }
    const seeds = coveringSeeds(base, law, declare)
    if (!seeds.length) return undefined
    const summed = r.withSumsOf(seeds), machine = summed.machine
    if (refusedSumCover(machine, withKinds(summed, [law]))) return undefined
    const alive = seeds.filter(s => !refuteByRuns(summed, [s], [], refuteBudget, originalRule)?.run)
    if (!alive.length) return undefined
    let seeded = proveCandidateSeeds(machine, withKinds(summed, [law]), alive)
    // (the sums alone first; then with the cell facts they lean on, each one a short run breaks left out)
    if (seeded.status !== 'checked') seeded = proveCandidateSeeds(machine, withKinds(summed, [law]), [...cellSeeds(base, law).filter(s => !refuteByRuns(summed, [s], [], refuteBudget, originalRule)?.run), ...alive], undefined, undefined, {dropUndecided: true})
    if (seeded.status !== 'checked') return undefined
    const found = seeded.kept.map(l => ({text: l.name, law: l}))
    return retainFrom({...verdictOf(seeded.closure), found: {laws: found}, ...withAssumes(found)}, [seeded.closure], {kind: 'inference', original: machine, laws: [law]})
  }, () => undefined)
}
function proveRuleIn(r: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>, laws: Law[], opts: ProveOptions, captureMachine: Machine): Verdict {
  const originalRule = r
  r = r.withSumsOf(laws, opts.candidateSeeds?.laws ?? [])
  noting(r, laws)
  if(opts.candidateSeeds) {
    if(opts.search === false || opts.from === 'any') throw Error('candidate seeds require reachable-state search')
    const machine = r.machine, extraCounts = opts.candidateSeeds.counts ?? {}
    const isCounted = opts.candidateSeeds.kind === 'counted' || Object.keys(machine.counts ?? {}).length > 0 || Object.keys(extraCounts).length > 0
    const seedCover = refusedSumCover(machine, withKinds(r, [...laws, ...opts.candidateSeeds.laws]))
    if (seedCover) {
      opts.candidateSeeds.report?.({status: 'inconclusive', ...(isCounted ? {kind: 'counted' as const} : {}), kept: [], dropped: [], reason: seedCover.why})
    } else if(isCounted) {
      const reserved = new Set([...Object.keys(machine.maps ?? {}),...Object.keys(machine.counts ?? {}),...Object.keys(machine.state),...Object.keys(machine.fns ?? {}),...(machine.inputMaps ?? []),...machine.params,...machine.inputs])
      if(Object.keys(extraCounts).some(n=>reserved.has(n))) throw Error('candidate count declaration must not override the source')
      const producer = {...machine,counts:{...machine.counts,...extraCounts}}
      const seeded = proveCountedCandidateSeeds(producer,withKinds(r,laws),opts.candidateSeeds.laws,typeof opts.search === 'object' ? opts.search.ms ?? 60_000 : 60_000)
      opts.candidateSeeds.report?.({status:seeded.status,kind:'counted',kept:seeded.status === 'checked' ? seeded.kept.map(l=>l.name) : [],
        dropped:seeded.status === 'checked' ? seeded.dropped.map(l=>({name:l.name,reason:'not retained by counted admission'})) : [],
        ...(seeded.status === 'inconclusive' ? {reason:seeded.reason} : {})})
      if(seeded.status === 'checked') return retainCounted({proven:true,checked:true,found:{laws:seeded.closure.laws.map(l=>({text:l.name}))}} as unknown as Verdict,seeded.closure)
    } else {
      const seeded = proveCandidateSeeds(machine,withKinds(r,laws),opts.candidateSeeds.laws,opts.candidateSeeds.witnesses,opts.candidateSeeds.ghosts)
      opts.candidateSeeds.report?.({status:seeded.status,kept:seeded.kept.map(l=>l.name),dropped:seeded.dropped,
        ...(seeded.status === 'inconclusive' ? {reason:seeded.reason} : {})})
      if(seeded.status === 'checked') return retainFrom(verdictOf(seeded.closure),[seeded.closure],{kind:'inference',original:machine,laws})
    }
  }
  const refuted = refuteByRuns(r, laws, [], refuteBudget, originalRule)
  checkWorkEndpoint('refutation result')
  // A state the laws allow whose step breaks one, with no run to it (a wide rule's: what the kernel's step goal would end
  // at), is a counterexample to induction: the laws may still hold, so the search goes on from it, as from the kernel's.
  // (A step law broken so is refused, proveSteps below: it holds from every state the laws allow, reached or not.)
  if (refuted?.run) return refutedVerdict(refuted)
  const coverRefusal = refusedSumCover(r.machine, withKinds(r, laws))
  if (coverRefusal) return {proven: false, checked: false, goal: coverRefusal.goal, stuck: 'unknown', why: coverRefusal.why}
  // A narrowly matched candidate gets a bounded attempt before unrestricted
  // inference. A failed helper proof is not a verdict about the caller's law.
  const search = typeof opts.search === 'object' ? opts.search : undefined
  const seedMs = search?.ms ?? 10_000
  if (opts.search !== false && opts.from !== 'any' && !opts.candidateSeeds && !captureMachine.bigint && laws.length === 1 &&
      !captureMachine.history && !Object.keys(captureMachine.sums ?? {}).length && !Object.keys(captureMachine.counts ?? {}).length &&
      !Object.keys(r.machine.sums ?? {}).length) {
    const law = laws[0]!
    if (search?.work === undefined && !completeWorkProfile.enabled && seedMs > 0 && Number.isFinite(seedMs)) {
      const lockstep = tryLockstepScalars(captureMachine, law, withKinds(r, [law]).slice(0, -1), Math.min(seedMs / 2, 26_000))
      if (lockstep) return lockstep
    }
    if (!Object.keys(captureMachine.fns ?? {}).length && law.forall && law.keys?.length === 1 &&
        (search?.work !== undefined || seedMs > 0 && Number.isFinite(seedMs))) {
      const start = countedSearchNow(), prove = () => {
        const seed = orderedPairSeed(captureMachine, law)
        if (!seed) return undefined
        const out = proveLaws(captureMachine, withKinds(r, [seed, law]))
        if (!out.proven || !out.checked) return undefined
        const found = [{text: seed.name, law: seed}]
        return retainFrom({...verdictOf(out), found: {laws: found}, ...withAssumes(found)}, [out], {kind: 'inference', original: captureMachine, laws})
      }
      const out = search?.work === undefined
        ? withStageWall(start + seedMs * (2 / 3), prove, () => undefined)
        : withStageWork(remainingStageWork(search.work, 2), prove, () => undefined)
      if (out) return out
      if (search?.work === undefined && search?.ms === undefined && !completeWorkProfile.enabled)
        opts = {...opts, search: {...search, ms: Math.max(0, seedMs - (countedSearchNow() - start))}}
    }
  }
  // A law that an aggregate total covers every item (core/covering.ts): the sums that tie the total to the items, as
  // candidates, within half of the search's time (25 s at most). Kept only as a checked proof of the law.
  if (opts.search !== false && opts.from !== 'any' && !opts.candidateSeeds && !captureMachine.bigint && laws.length === 1 && laws[0]!.forall &&
      search?.work === undefined && !completeWorkProfile.enabled && seedMs > 0 && Number.isFinite(seedMs)) {
    const covered = tryCovering(r, laws[0]!, Math.min(seedMs / 2, 25_000), originalRule)
    if (covered) return covered
  }
  if (refuted) return searched(r, laws, [], refutedVerdict(refuted), opts, originalRule)
  if (r === originalRule && !opts.candidateSeeds && !captureMachine.bigint && opts.from !== 'any' && opts.search !== false &&
      !completeWorkProfile.enabled && !(typeof opts.search === 'object' && opts.search.work !== undefined) && laws.length === 1) {
    const ms = typeof opts.search === 'object' ? opts.search.ms ?? 60_000 : 60_000
    // Rule.machine can allocate fresh write binders on each access. Check and
    // retain the same public snapshot, not a later alpha-renamed copy.
    const aggregate = searchAggregate(captureMachine, laws[0]!, () => withKinds(r, laws).slice(0, -1), ms)
    if (aggregate) return retainAggregate({proven:true,checked:true}, captureMachine, laws[0]!, aggregate.certificate, aggregate.kinds)
  }
  // A rule with counts: its goals are the counted ones (core/counts.ts searches them; the kernel checks the set).
  if (r.machine.counts && Object.keys(r.machine.counts).length) {
    let earlyVerdict: Verdict | undefined
    const c = searchCounted(r.machine, withKinds(r, laws), typeof opts.search === 'object' ? opts.search.ms ?? 60_000 : 60_000, {
      refuteLaws: laws,
      acceptViolation: v => {
        const verified = replayVerifiedRefutation(originalRule, laws, [], v)
        if (verified) { earlyVerdict = verified; return true }
        return false
      },
      ...(opts.everystate ? {everystate: opts.everystate} : {}),
    })
    if (earlyVerdict) return earlyVerdict
    if (c.run) return {proven: false, checked: false, stuck: 'sat', ...(c.goal ? {goal: c.goal} : {}), ...(c.witness ? {witness: c.witness} : {}), run: c.run, ...(c.why ? {why: c.why} : {})}
    if (c.violation) {
      const verified = replayVerifiedRefutation(originalRule, laws, [], c.violation)
      if (verified) return verified
    }
    return retainCounted({proven: c.proven, checked: c.proven, ...(c.why ? {why: c.why} : {}), found: {laws: c.laws.map(l => ({text: l.name}))}} as unknown as Verdict, c)
  }
  // A quantified existential law's witness search (proveSome/skolemOf) already explores smallOf(m); check the caller's
  // laws at param size 2 during that same small-instance BFS/walks so broken ∀∃ rules stop early with a replay-verified
  // trace while intact rules reuse the cached size-2 states in skolemOf at zero extra BFS cost (and multi-var tuple-each
  // rules avoid paying size-3 interpreter walks before witness search). The machine captured on entry only while it is
  // still the rule's: the divisors the laws read (mod 2's mod$2) are noted on the rule after that capture.
  const sm = r === originalRule && declaresDivisors(captureMachine, laws) ? captureMachine : r.machine
  if (opts.search !== false && opts.from !== 'any' && laws.some(l => l.some?.length && l.forall && !l.witness)) {
    let earlyVerdict: Verdict | undefined
    smallOfChecked(sm, {
      laws,
      accept: v => {
        const verified = replayVerifiedRefutation(originalRule, laws, [], v)
        if (verified) { earlyVerdict = verified; return true }
        return false
      },
    }, undefined, [2])
    if (earlyVerdict) return earlyVerdict
  }
  // Optional replay-verified finite falsification via everystate where core/bmc.ts refuses (maps, inputMaps, quantified
  // flags, products, or ∀/∃ laws): untrusted, confirms every violation on interpret(m) + watch before refuting.
  if (opts.everystate && opts.from !== 'any' && !bmcFits(r.machine, laws)) {
    const ev = falsifyMachineWithEverystate(r, laws, opts.everystate)
    if (ev) return refutedVerdict({goal: `${ev.law} @step (a run of ${ev.depth} steps from the start)`, witness: ev.witness, run: {params: ev.params, trace: ev.trace.map(shownRequest)}})
  }
  // (with a search budget, the laws as given within it on the wall: a step goal of hundreds of hypotheses has a second
  // each by its own budget, so the search would never start)
  const ms = typeof opts.search === 'object' ? opts.search.ms : undefined, given = () => (opts.fast ? proveSetFast : proveLaws)(sm, withKinds(r, laws)) as ReturnType<typeof proveLaws>
  // (a law with "there exists" about every key: half of it, as the plain search over its ghosts takes the law too; one
  // step goal of no_lost_keys' laws as given took 57 s of 60 choosing a witness term)
  // (an eighth where such a law binds several names: proveSome gives a ghost map to one bound name alone)
  const share = laws.some(l => (l.some?.length ?? 0) > 1 && l.forall) ? 8 : laws.some(l => l.some?.length && l.forall) ? 2 : 1
  // Quantified witness preflight needs a counted allocation: a slow attempt must
  // not seed different memoized decisions. Other laws keep their existing budget;
  // inference's query rate is not calibrated for their whole-set preflight.
  const explicitWork = typeof opts.search === 'object' ? opts.search.work : undefined
  // Whole-set preflight is only one search strategy. In work mode reserve a
  // deterministic eighth for it, rather than starving inference at the root.
  const preflight = explicitWork === undefined ? undefined : remainingStageWork(explicitWork, 8)
  const out = preflight !== undefined ? withStageWork(preflight, given, () => undefined) : ms === undefined ? given() : withStageWall(countedSearchNow() + ms / share, () =>
    share === 1 ? given() : counted(inferRates.work, () => withStageDeadline(clock() + ms / share, given, () => undefined)), () => undefined)
  const v: Verdict = out ? {...verdictOf(out), ...(out.witnesses && out.proven ? {witnesses: out.witnesses} : {})}
    : {proven: false, checked: false, stuck: 'unknown'}
  if (out) retainFrom(v, [out])
  return searched(r, laws, [], v, opts, originalRule, sm)
}
export function proveSteps(r: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>, laws: Law[], stepLaws: StepLaw[], opts: ProveOptions = {}): Verdict {
  return watchdogVerdict(opts.watchdogMs, () => workVerdict(opts, plan => proveStepsWall(r, laws, stepLaws, plan)))
}
function proveStepsWall(r: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>, laws: Law[], stepLaws: StepLaw[], opts: ProveOptions): Verdict {
  const ms = typeof opts.search === 'object' ? opts.search.ms : undefined
  // From any state, the caller's budget includes preflight runs and all initial
  // goals, not a fresh budget per goal. Keep reachable-state search unchanged.
  const run = (): Verdict => {
    try { return proveStepsIn(r, laws, stepLaws, opts) }
    catch (e) {
      if (!(e instanceof WallExpired) && !(e instanceof WatchdogExpired)) throw e
      const out = {proven: false, checked: false, stuck: 'unknown', why: e.message}
      return e.termination ? stoppedSearch(out, e.termination) : out
    }
  }
  const verdict = opts.from !== 'any' || ms === undefined ? run()
    : withWall(countedSearchNow() + ms, run)
  const translated = translationVerdict(r, [...laws, ...stepLaws], verdict)
  return publishStepProof(translated, verdict)
}
function proveStepsIn(r: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>, laws: Law[], stepLaws: StepLaw[], opts: ProveOptions): Verdict {
  const originalRule = r
  r = r.withSumsOf(laws, stepLaws)
  noting(r, laws, stepLaws)
  const refuted = refuteByRuns(r, laws, stepLaws, refuteBudget, originalRule)
  checkWorkEndpoint('refutation result')
  // (a step law broken from a state the laws allow, with no run to it: the laws may need an invariant there, or the run
  // be further than these runs go; the search goes on from it, as from the kernel's)
  if (refuted?.run) return refutedVerdict(refuted)
  if (!refuted && opts.everystate && opts.from !== 'any' && !bmcFits(r.machine, laws)) {
    const ev = falsifyMachineWithEverystate(r, laws, opts.everystate, {stepLaws})
    if (ev) return refutedVerdict({goal: `${ev.law} @step (a run of ${ev.depth} steps from the start)`, witness: ev.witness, run: {params: ev.params, trace: ev.trace.map(shownRequest)}})
  }
  const m = r.machine
  const coverRefusal = refusedSumCover(m, withKinds(r, laws))
  if (coverRefusal) return {proven: false, checked: false, goal: coverRefusal.goal, stuck: 'unknown', why: coverRefusal.why}
  // A bounded search for reachable-state supports. Keep from-any proofs,
  // explicit work accounting and real counterexample preflight unchanged.
  const sl = stepLaws.length === 1 ? stepLaws[0] : undefined
  const search = typeof opts.search === 'object' ? opts.search : undefined
  const ms = Math.min(55_000, (search?.ms ?? 10_000) * (11 / 12))
  let fallback = opts
  const enabled = sl && !m.bigint && opts.search !== false && opts.from !== 'any' &&
    search?.work === undefined && !inBudget() && !completeWorkProfile.enabled && ms > 0 && Number.isFinite(search?.ms ?? 10_000)
  const trySeeds = (law: StepLaw): Verdict | undefined => {
    const started = countedSearchNow()
    const seeded = withStageDeadline(clock() + ms, () => {
      for (const seeds of stepSeedFamilies(m, law).slice(0, law.forall ? 1 : 2)) {
        const found = quietly(() => tryStepSeed(m, laws, r.kindLaws(), law, seeds))
        if (found?.checked.proven && found.checked.checked && found.checked.proof) return {...found,seeds}
      }
      return undefined
    }, () => undefined)
    if (seeded) {
      const found = seeded.seeds.map(law => ({law, text: law.name}))
      return retainStepProof({...verdictOf(seeded.checked), found: {laws: found}, ...withAssumes(found)},
        {machine: m, family: seeded.family, step: law, report: seeded.checked, ...(seeded.kindProof ? {kindProof: seeded.kindProof} : {})})
    }
    const elapsed = Math.max(0, countedSearchNow() - started)
    if (elapsed >= 1) fallback = {...opts, search:{...search, ms:Math.max(0,(search?.ms ?? 10_000)-elapsed)}}
    return undefined
  }
  // For a one-row law the sparse attempt avoids the large default instance
  // set entirely. The other shapes only try seeding after a non-inductive step.
  const sparse = enabled && sl?.forall && !laws.length ? trySeeds(sl) : undefined
  if (sparse) return sparse
  const v = refuted ? refutedVerdict(refuted) : verdictOf(proveStepLaws(m, withKinds(r, laws), stepLaws))
  if (enabled && sl && !sl.forall && v.stuck === 'sat') {
    const strengthened = trySeeds(sl)
    if (strengthened) return strengthened
  }
  return searched(r, laws, stepLaws, v, fallback, originalRule)
}
// The one-step laws as laws the bounded runs read (core/bmc.ts takes laws alone): a ghost per step law, set once a step
// it is about breaks it (`then` read with each primed name the step's update), and the law that it is never set. Only a
// machine bmc takes (no maps, no history) and a step law over no key; the ghost changes no run of the machine.
function stepGhosts(m: Machine, stepLaws: StepLaw[]): {machine: Machine, laws: Law[]} | undefined {
  const plain = stepLaws.filter(sl => (sl.steps ?? 1) === 1 && !sl.forall && !sl.keys?.length)
  if (!plain.length || Object.keys(m.maps ?? {}).length || m.history || m.inputMaps?.length) return undefined
  const flags = Object.fromEntries(Object.keys(m.step.flags ?? {}).map(f => [f, {op: 'flag', name: f} as C]))
  const after = {vars: Object.fromEntries(Object.keys(m.state).map(n => [`${n}'`, m.step.state?.[n] ?? {op: 'var', name: n} as E])), maps: {}, flags}
  const ghosts: Record<string, E> = {}, out: Law[] = []
  for (const [i, sl] of plain.entries()) {
    const name = `broken$${i}`, whens = sl.when === undefined ? [] : Array.isArray(sl.when) ? sl.when : [sl.when]
    if (name in m.state) return undefined
    ghosts[name] = {op: 'if', c: {op: 'and', xs: [...whens, {op: 'not', x: substC(sl.then, after)}]}, then: {op: 'const', value: 1}, else: {op: 'var', name}}
    out.push({name: sl.name, holds: {op: '<=', a: {op: 'var', name}, b: {op: 'const', value: 0}}})
  }
  // (as core/compose.ts's `ghost`: each starts at 0, nothing of the machine reads it)
  try { return {machine: {...m, state: {...m.state, ...Object.fromEntries(Object.keys(ghosts).map(n => [n, {op: 'const', value: 0} as E]))}, step: {...m.step, state: {...m.step.state, ...ghosts}}}, laws: out} } catch { return undefined }
}
// The search, where the prover alone didn't prove the laws and nothing refuted them: the lemmas first where the rule has
// recurrences or carried lists (the rule made again with them), then invariants over what it then is. The verdict is the
// prover's on the laws with what was found; when nothing is found, the prover's own (with why).
// A machine captured earlier is still the rule's for these laws when it already declares every divisor they read (the
// divisors noted on the rule after the capture are its only change here).
const declaresDivisors = (m: Machine, laws: Law[]): boolean => [...divisorsIn(laws as never)].every(k => !!m.fns?.[modName(k)]) && [...bigDivisorsIn(laws as never)].every(k => !!m.fns?.[modName(k)])
let searchOriginalRule: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj> | undefined
let searchCaptureMachine: Machine | undefined
function searched(r: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>, laws: Law[], stepLaws: StepLaw[], v: Verdict, opts: ProveOptions, original: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj> = r, capture?: Machine): Verdict {
  const prev = searchOriginalRule, prevCap = searchCaptureMachine
  searchOriginalRule = original
  searchCaptureMachine = capture
  try { return searchedIn(r, laws, stepLaws, v, opts) }
  catch (e) {
    // Keep the initial SAT/goal/model before the outer catch can replace it.
    // The exception carries provenance stamped before the clock scope unwinds.
    if (e instanceof BudgetExpired) { captureWorkContext(e, searchContext(v)); throw e }
    if ((!(e instanceof WallExpired) && !(e instanceof WatchdogExpired)) || !e.termination) throw e
    return stoppedSearch(v, e.termination)
  } finally {
    searchOriginalRule = prev
    searchCaptureMachine = prevCap
  }
}
function searchedIn(r: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>, laws: Law[], stepLaws: StepLaw[], v: Verdict, opts: ProveOptions): Verdict {
  const original = searchOriginalRule ?? r
  const any = opts.from === 'any'
  if ((v.proven && v.checked) || v.run || v.acceleratedRun?.checked || v.stuck === 'sat' && (any || !/@step|@\d+ steps/.test(v.goal ?? ''))) return v
  if (r.machine.bigint) return v
  if (opts.search === false) {
    if (opts.everystate && !any) {
      const ev = falsifyMachineWithEverystate(r, laws, opts.everystate, {stepLaws})
      if (ev) return refutedVerdict({goal: `${ev.law} @step (a run of ${ev.depth} steps from the start)`, witness: ev.witness, run: {params: ev.params, trace: ev.trace.map(shownRequest)}})
    }
    return v
  }
  // The deeper runs; then runs over small values (keys that meet, small params), whose requests meet their
  // assumption's equalities and clocks, or near the counterexample the verdict ends at.
  // (the three within the search's budget again, on the wall: past it they stop, and the search starts as it would)
  const explicitWork = typeof opts.search === 'object' ? opts.search.work : undefined
  const ms = explicitWork === undefined ? (typeof opts.search === 'object' && opts.search.ms !== undefined ? opts.search.ms : 10_000) : Infinity, runsUntil = explicitWork === undefined ? countedSearchNow() + ms : Infinity
  for (const b of [deeperBudget, {...deeperBudget, bound: 1, seed: 31, states: false}, {...deeperBudget, trials: 1200, seed: 41, states: false, mixed: true, ...(v.witness ? {near: v.witness} : {})}]) {
    const deeper = refuteByRuns(r, laws, stepLaws, {...b, until: runsUntil}, original)
    if (deeper?.run) return refutedVerdict(deeper)
  }
  // (then, for a law of steps or one that divides by an hour or more (a clock's days), near it with its other values,
  // where it holds some past the small ones: a time the state keeps is one an earlier request gave)
  const m0 = r.machine, clocked = stepLaws.length > 0 || [...divisorsIn(laws.map(l => l.holds))].some(k => k >= 3600)
  const pool = clocked ? [...new Set(Object.entries(v.witness ?? {}).filter(([k, x]) => !m0.inputs.includes(k) && !m0.params.includes(k) && x > deeperBudget.bound).map(([, x]) => x))] : []
  if (pool.length) { const deeper = refuteByRuns(r, laws, stepLaws, {...deeperBudget, trials: 300, seed: 43, states: false, mixed: true, near: v.witness, pool, until: runsUntil}, original); if (deeper?.run) return refutedVerdict(deeper) }
  const until = explicitWork === undefined ? clock() + (typeof opts.search === 'object' && opts.search.ms !== undefined ? opts.search.ms : 10_000) : Infinity
  // Work uses only its ledger; legacy stages retain their captured real/count endpoint.
  if (explicitWork !== undefined) return searchedUntil(r, laws, stepLaws, v, opts, until)
  return withStageWall(countedSearchNow() + Math.max(0, until - clock()), () => {
    const out = searchedUntil(r, laws, stepLaws, v, opts, until)
    if (!completedSearch(out)) checkWall('search result')
    return out
  }, () => stoppedSearch(v, {kind: 'work-exhausted', phase: 'search stage', scope: 'stage'}))
}
// Two machines alike up to the names of the keys their quantified flags and writes at every key bind (the rule builds
// fresh ones each time it is read): each bound name by its place of first binding.
const sameMachine = (a: Machine, b: Machine): boolean => {
  const canon = (m: Machine) => {
    const t = JSON.stringify(m), bs = [...new Set([...t.matchAll(/"(?:each|key)":"([^"]+)"|"keys":\[([^\]]*)\]/g)].flatMap(x => (x[1] ? [x[1]] : [...x[2]!.matchAll(/"([^"]+)"/g)].map(y => y[1]!))))]
    const at = new Map(bs.map((x, i) => [x, `$b${i}`]))
    return t.replace(/"(name|each|key)":"([^"]+)"/g, (all, f: string, x: string) => (at.has(x) ? `"${f}":"${at.get(x)}"` : all)).replace(/"keys":\[([^\]]*)\]/g, (_all, xs: string) => `"keys":[${xs.replace(/"([^"]+)"/g, (a2, x: string) => (at.has(x) ? `"${at.get(x)}"` : a2))}]`)
  }
  return canon(a) === canon(b)
}
function searchedUntil(r: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>, laws: Law[], stepLaws: StepLaw[], v: Verdict, opts: ProveOptions, until: number): Verdict {
  const any = opts.from === 'any', explicitWork = typeof opts.search === 'object' ? opts.search.work : undefined
  // Bounded runs (core/bmc.ts): a law broken k steps from the start, a model of the kernel's k-step goal, the run taken
  // by the interpreter. The shallow depths first, within a fortieth of the search's budget (at most 250 ms, counted in
  // the cost model's work: kernel/prove.ts's `counted` with `full`); the deeper ones only where the invariant search
  // finds nothing, within the tenth (at most a second) kept from it, so a law the search proves costs no more than the
  // shallow depths.
  const total = until - clock(), tail = Math.min(1000, total / 10)
  let reached = 0
  const ghosted = stepGhosts(r.machine, stepLaws)
  // (with the step laws' ghosts, a wall stop too, at the budget: their goals cost the cost model more than its clock
  // counts, a wide rule's past twice its wall time; and the last runs always, the search's tail on the wall too)
  const bounded = (ms: number, from: number, wall = !!ghosted) => counted(fullRate, () => withStageAllowance(ms, () => findBoundedRun(ghosted?.machine ?? r.machine, [...laws, ...(ghosted?.laws ?? [])], {ms, from, steps: true, ...(wall ? {wall: countedSearchNow() + ms} : {}), progress: k => { reached = k }}), () => undefined), true)
  const refutedBy = (b: NonNullable<ReturnType<typeof bounded>>): Verdict => refutedVerdict({goal: `${b.law} @step (a run of ${b.depth} steps from the start)`, witness: b.witness, run: {params: b.params, trace: b.trace.map(shownRequest)}})
  const shallow = bounded(Math.min(250, total / 40), 1)
  if (shallow) return refutedBy(shallow)
  if (opts.everystate && !any) {
    const ev = falsifyMachineWithEverystate(r, laws, opts.everystate, {stepLaws})
    if (ev) return refutedBy(ev)
  }
  // k-induction (core/kind.ts): the plain laws as one, over k = 2, 3, ... steps in a row, the rule's kinds assumed;
  // within a twentieth of the budget (at most 500 ms, counted so too).
  if (!any && !stepLaws.length && laws.every(l => !l.forall && !l.keys?.length && !l.some?.length)) {
    const ms = Math.min(500, total / 20), kinds = withKinds(r, []).filter(k => !laws.some(l => l.name === k.name))
    const kd = counted(fullRate, () => withStageAllowance(ms, () => proveKInduction(r.machine, kinds, conjunction(laws), {ms}), () => undefined), true)
    if (kd?.proven && kd.checked) return {proven: true, checked: true, k: kd.k!, assumes: {states: 'reachable', laws: []}}
  }
  // A compressed repeat is untrusted until the unchanged kernel proves its
  // admitted affine steps and exact replay checks the original failed law.
  // Translated source requires its own native replay; a model repeat is not it.
  if (!any && !stepLaws.length && !isSourceBound(r, laws) && !stepWorkProfile.enabled && !inBudget() &&
      laws.every(l => !l.forall && !l.keys?.length && !l.some?.length) && total > 1_000) {
    const ms = Math.min(1_500, total / 12), machine = r.machine
    const acc = counted(fullRate, () => withStageAllowance(ms, () => findAcceleratedRefutation(machine, laws, {
      ms,
      wall: performance.now() + ms,
      shownRequest,
      randomParams: (rand, bound) => r.randomParams(rand, bound),
      randomInput: (rand, bound, ps) => r.randomInput(rand, bound, ps),
    }), () => undefined), true)
    if (acc?.checked && checkAcceleratedRun(machine, laws, acc))
      return {proven: false, checked: false, goal: `${acc.law} @accelerated (${formatAcceleratedSummary(acc)})`, stuck: 'sat', witness: acc.witness, acceleratedRun: acc}
  }
  let rule = r, lemmas: Found['lemmas']
  const {fns, lists} = r.parts
  if (lists.length || fns.some(([, d]) => recurOf(d))) {
    const d = withStageDeadline(until, () => discover(r, laws, stepLaws, v), () => undefined)
    if (d?.verdict.proven && d.verdict.checked) return retainFrom({...d.verdict, found: {lemmas: d.found}}, [d.verdict])
    if (d && Object.keys(d.found).length) (rule = d.rule, lemmas = d.found)
  }
  // Functions known by their facts alone (not a recurrence): lemmas about them, fitted to their values and proven from
  // the facts as cyclic claims, the laws proven with them as facts.
  if ((typeof opts.search !== 'object' || opts.search.cycles !== false) && fns.some(([, d]) => !recurOf(d)) && rule.machine.facts?.length && until - clock() > 500) {
    const c = withStageDeadline(until, () => cycleLemmas(rule.machine, withKinds(rule, laws), stepLaws, {ms: (until - clock()) / 2}), () => undefined)
    if (c?.proven && c.checked) return {proven: true, checked: true, found: {...(lemmas ? {lemmas} : {}), facts: c.found.map(f => f.text)}}
  }
  // Laws about the ids a counter hands out (core/fresh.ts), within a tenth of what is left: the laws with them, then
  // the invariant search with them given.
  // (each found invariant proven from init: none where the step laws hold from any state)
  if (any) return {...v, why: [v.why, 'no invariant searched for: {from: \'any\'}'].filter(Boolean).join('; ')}
  // Unguarded per-key multi-map accounting seeds (core/unguard-seeds.ts): lift guard-decoupled
  // conjuncts from latched ∀-laws, sample-filter, and check with the ordinary kernel.
  if (!stepLaws.length && !laws.some(l => l.some?.length) && Object.keys(rule.machine.maps ?? {}).length && (explicitWork !== undefined || until - clock() - tail >= 500)) {
    const fm = !lemmas && rule === r && searchCaptureMachine ? searchCaptureMachine : rule.machine
    const raw = laws.flatMap(l => proposeUnguardedSeeds(fm, l))
    if (raw.length) {
      const draws = {params: (rand: Rand, bound: number) => rule.randomParams(rand, bound), input: (rand: Rand, bound: number, ps: Record<string, number>) => rule.randomInput(rand, bound, ps)}
      const cands = filterUnguardedSeeds(fm, raw, draws)
      const kinds = rule.kindLaws()
      for (const h of cands) {
        const rem = until - clock() - tail
        if (explicitWork === undefined && rem < 500) break
        const share = Math.min(12_000, rem / 3)
        const allLaws = [...kinds, h, ...laws]
        const out = explicitWork === undefined
          ? counted(fullRate, () => withStageDeadline(clock() + share, () => proveLaws(fm, allLaws), () => undefined), true)
          : withStageWork(remainingStageWork(explicitWork, 4), () => proveLaws(fm, allLaws), () => undefined)
        if (out?.proven && out.checked) {
          const found = [{law: h, text: h.name}]
          return retainFrom({proven: true, checked: true, found: {laws: found, ...(lemmas ? {lemmas} : {})}, assumes: reachableBy(found)}, [out], {kind: 'inference', original: fm, laws})
        }
      }
    }
  }
  let fresh: FreshLaw[] = []
  if (Object.keys(rule.machine.maps ?? {}).length && until - clock() - tail > 1000) {
    const fm = rule.machine, share = (until - clock() - tail) / 10
    fresh = withStageDeadline(clock() + share, () => freshLaws(fm, rule.kindLaws(), {params: (rand, bound) => rule.randomParams(rand, bound), input: (rand, bound, ps) => rule.randomInput(rand, bound, ps)}, {ms: share}), () => [])
    if (fresh.length) {
      // (counted, as the laws' own search: the same verdict on any machine)
      const given = [...withKinds(rule, laws), ...fresh.map(f => f.law)], out = counted(fullRate, () => withStageDeadline(clock() + share, () => (stepLaws.length ? proveStepLaws(fm, given, stepLaws) : proveLaws(fm, given)), () => undefined), true)
      if (out?.proven && out.checked) return retainFrom({proven: true, checked: true, found: {laws: fresh, ...(lemmas ? {lemmas} : {})}, assumes: reachableBy(fresh)}, [out])
    }
  }
  let ms = until - clock() - tail
  if (ms < 500) return v
  // (a law with "there exists" about no key: its ghost chosen with the engine's cubes kept, within half of it)
  if (!stepLaws.length && laws.some(l => l.some?.length) && laws.every(l => !l.some?.length || !l.forall)) {
    let c: Verdict | undefined
    try { c = withStageWall(countedSearchNow() + ms / 2, () => withStageDeadline(clock() + ms / 2, () => someCone(rule, laws, ms / 2), () => undefined), () => undefined) } catch (e) { if (e instanceof BudgetExpired) throw e; if (knobs.GDP_EXISTS_LOG === '1') console.error(`exists: cone failed: ${String((e as Error).stack ?? e).slice(0, 600)}`) }
    if (c) return retainFrom({...c, found: {...c.found, ...(lemmas ? {lemmas} : {})}}, [c])
    if ((ms = until - clock() - tail) < 500) return v
  }
  // (the search's own wall ends where the tail begins: the last bounded runs keep it)
  const tailAt = () => countedSearchNow() + Math.max(0, until - tail - clock())
  // (a law about every key with "there exists": the search over its plain form, the value at its ghost map's cell, the
  // ghosts' own laws beside it, on the rule with the ghosts (exists.ts's skolemOf), its verdict `back`'s; no join, whose
  // convex forms can't state a cell read at a key a ghost holds: the engine alone (the join's first whole-set query on
  // db_ae's plain laws took 234 counted s, past the budget, before the engine)
  const skM = !lemmas && rule === r && searchCaptureMachine && declaresDivisors(searchCaptureMachine, laws) ? searchCaptureMachine : rule.machine
  if (!stepLaws.length && laws.some(l => l.some?.length && l.forall && !l.witness)) {
    let earlyVerdict: Verdict | undefined
    if (laws.some(l => l.some?.length === 1 && l.forall && !l.witness)) {
      smallOfChecked(skM, {
        laws,
        accept: cand => {
          const verified = replayVerifiedRefutation(searchOriginalRule ?? r, laws, [], cand)
          if (verified) { earlyVerdict = verified; return true }
          return false
        },
      })
      if (earlyVerdict) return earlyVerdict
    }
  }
  const sk = !stepLaws.length && laws.some(l => l.some?.length && l.forall) ? skolemOf(skM, laws) : undefined
  const target = sk ? rule.withGhosts(sk.ghost) : rule, sought = sk?.laws ?? laws
  // (the set the search proved, as it proved it, over the rule with the ghosts (its goals settled again where they stand),
  // the ghosts checked to be the original's (kernel.ts's ghostedOk): each law with "there exists" holds, its value at its
  // ghost map's cell (GhostMap.lean's forall_some_of_ghostmap); else proveSome's own proof of the laws as stated)
  // (the trees of the search's verdict are the ghosted machine's: no part of the ∃ verdict)
  const back = (over: typeof rule, found: {law: Law}[], fast = true): Partial<Verdict> => {
    if (!sk) return {}
    // (a machine with sums or a history takes no ghost map (GhostMap.lean's SGhostedM is over SMachine): proveSome there)
    const ls = [...fresh.map(f => f.law), ...sought, ...found.map(f => f.law)], pm = over.withSumsOf(ls).machine
    const plain = over === target && !pm.history && !Object.keys(pm.sums ?? {}).length ? proveRule(over, ls, {search: false, fast}) : undefined
    // (the kernel's ∃ reading, GhostMap.lean's forall_some_of_ghostsubst: the plain laws proven of the original with all
    // the ghosts, each ∃ law's body with its witness term in place, the very law object proven (its keys with it: terra's
    // review, a law alike in name and body but about no key would prove less))
    const G: Ghosted = {orig: rule.machine, vars: {}, maps: sk.maps}
    if (knobs.GDP_EXISTS_LOG === '1') console.error(`exists: back: plain ${plain ? `${plain.proven} ${plain.checked}` : 'none'}, machine ${sameMachine(over.machine, ghostedMachine(G))}`)
    if (plain?.proven && plain.checked && sameMachine(over.machine, ghostedMachine(G))
      && laws.filter(l => l.some?.length).every(l => { const q = sk.plains[l.name]; return !!q && ls.includes(q.plain) && someOfGhostsOk(G, l, q.plain, q.sub) }))
      return retainFrom({proven: true, checked: true, witnesses: sk.witnesses}, [plain], {kind: 'skolem', original: G.orig, laws, G, plains: sk.plains, family: ls})
    // (proveSome over the original: the found laws that read no ghost map)
    const own = found.filter(f => Object.keys(sk.maps).every(mp => !JSON.stringify(f.law.holds).includes(`"map":${JSON.stringify(mp)}`)))
    const out = proveSome(rule.machine, [...withKinds(rule, laws), ...fresh.map(f => f.law), ...own.map(f => f.law)], {mapMs: Math.max(5_000, (until - clock()) / 2)})
    return retainFrom({...verdictOf(out), ...(out.witnesses && out.proven ? {witnesses: out.witnesses} : {})}, [out])
  }
  // (the plain law's candidate supports, exists.ts's ghostSupports: Houdini within half of what is left, each with the
  // rest assumed, the failing dropped, until none fails; then the set through `back`, the ∃ verdict as the search's)
  if (sk?.cands.length) {
    const tm = target.machine, hUntil = clock() + (until - clock()) / 2
    const native = Object.values(sk.maps).some(g => !('each' in g.write) && g.write.key.op === 'tup')
    let keep = [...sk.cands]
    for (let round = 0; round < 8 && clock() < hUntil; round++) {
      const ls = withKinds(target, [...fresh.map(f => f.law), ...sought, ...keep])
      const helpers = withKinds(target, [...fresh.map(f => f.law), ...keep])
      const drop = keep.filter(c => {
        if (clock() >= hUntil) return true
        const budget = Math.min(3_000, hUntil - clock())
        // Keep support selection deterministic on slow VMs, including native
        // tuple supports. Nested counted searches retain their existing clock.
        return counted(fullRate, () => {
          const end = clock() + budget
          if (!native) return !withStageDeadline(end, () => proveLaw(tm, ls, ls.indexOf(c)), () => undefined)?.proven
          // Try local provenance before instantiating every witness. All three
          // attempts share the same existing support-query allocation.
          if (round === 0 && withStageDeadline(Math.min(end, clock() + 500), () => proveSetFast(tm, [c]), () => undefined)?.proven) return false
          const local = witnessSupport(tm, helpers, c, Object.keys(sk.maps))
          if (withStageDeadline(Math.min(end, clock() + 1_000), () => proveLaw(tm, local, local.indexOf(c)), () => undefined)?.proven) return false
          return !withStageDeadline(end, () => proveLaw(tm, ls, ls.indexOf(c)), () => undefined)?.proven
        }, true)
      })
      if (clock() >= hUntil) break
      if (knobs.GDP_EXISTS_LOG === '1') console.error(`exists: ghost supports round ${round}: ${keep.length} kept, ${drop.length} dropped: ${keep.map(c => c.name).join('; ').slice(0, 1500)}`)
      if (!drop.length) {
        for (const l of native ? sought : []) {
          const local = witnessSupport(tm, ls, l)
          if (local.length < ls.length) withStageDeadline(Math.min(hUntil, clock() + 3_000), () => proveLaw(tm, local, local.indexOf(l)), () => undefined)
        }
        const b = back(target, keep.map(law => ({law})), native)
        if (knobs.GDP_EXISTS_LOG === '1') console.error(`exists: ghost supports set: ${b.proven ? 'proven' : `${b.goal} ${b.stuck} ${b.why ?? ''}`}`)
        if (b.proven && b.checked) { const found = keep.map(law => ({law, text: law.name})); return retainFrom({...b, proven: true, checked: true, found: {laws: [...fresh, ...found], ...(lemmas ? {lemmas} : {})}, ...withAssumes([...fresh, ...found])}, [b]) }
        break
      }
      keep = keep.filter(c => !drop.includes(c))
    }
  }
  let searchStop: SearchTermination | undefined
  const stageStopped = (): undefined => { searchStop = {kind: 'work-exhausted', phase: 'invariant search', scope: 'stage'}; return undefined }
  const original = searchOriginalRule ?? r
  const inferenceBudget = explicitWork === undefined ? {ms} : {work: explicitWork}
  const refuteOpts = !sk ? {refuteLaws: laws, refute: (cand: {law: Law, params: Record<string, number>, state: State, before?: State, trace: Request[]}) => replayVerifiedRefutation(original, laws, stepLaws, cand)} : {}
  const infer = () => inferLaws(target, [...fresh.map(f => f.law), ...sought], stepLaws, {...inferenceBudget, ...refuteOpts, ...((rule === r && !fresh.length) || sk ? {first: v} : {}), ...(sk ? {join: 0} : {}), ...(opts.everystate ? {everystate: opts.everystate} : {})})
  const inf = explicitWork === undefined ? withStageWall(tailAt(), infer, stageStopped) : infer()
  if (inf?.run) return inf
  if (!(inf?.proven && inf.checked)) {
    // The sum of each map the step writes (withMapSums): the search again over the rule with them, within half of what
    // is left (at most 20 s), where a law of cells against a total needs one (no ERC20 balance past the supply).
    const summed = target.withMapSums()
    if (summed && until - clock() - tail > 1000) {
      const infer2 = () => inferLaws(summed, [...fresh.map(f => f.law), ...sought], stepLaws, {...(explicitWork === undefined ? {ms: Math.min(20_000, (until - clock() - tail) / 2)} : {work: explicitWork}), ...refuteOpts, ...(opts.everystate ? {everystate: opts.everystate} : {})})
      const inf2 = explicitWork === undefined ? withStageWall(tailAt(), infer2, stageStopped) : infer2()
      if (inf2?.run) return inf2
      searchStop = inf2?.termination ?? searchStop
      if (inf2?.proven && inf2.checked) { const {found, stats: _s2, ...verdict} = inf2; void _s2; const b = back(summed, found); if (!sk || (b.proven && b.checked)) return retainFrom({...(sk ? {} : verdict), ...b, proven: true, checked: true, found: {laws: [...fresh, ...found], ...(lemmas ? {lemmas} : {})}, ...withAssumes([...fresh, ...found])}, sk ? [inf2, b] : [inf2]) }
    }
    // (a step law's ghost: at most 10 s of it, as its goals cost more than the laws')
    const deep = bounded(Math.max(0, Math.min(until - clock(), ghosted && !laws.length ? 10_000 : Infinity)), Math.max(1, reached), true)
    if (deep) return refutedBy(deep)
    const termination = inf?.termination ?? searchStop
    return termination ? stoppedSearch(v, termination) : {...v, why: [v.why, inf ? `the search found nothing that proves it in ${Math.round(inf.stats.ms)} ms` : 'the search reached its stage deadline'].filter(Boolean).join('; ')}
  }
  const {found, stats: _stats, ...verdict} = inf
  void _stats
  const b = back(target, found)
  if (sk && !(b.proven && b.checked)) return {...v, ...b, why: [v.why, 'the set found over the ghost maps is not proven with the laws as stated'].filter(Boolean).join('; ')}
  return retainFrom({...(sk ? {proven: true, checked: true} : verdict), ...b, found: {laws: [...fresh, ...found], ...(lemmas ? {lemmas} : {})}, ...withAssumes([...fresh, ...found])}, sk ? [inf, b] : [inf])
}
// A law with "there exists" about no key, which the join can't take as its goal: its witness core/exists.ts's ghostOf;
// then core/counts.ts's pipeline: the candidates, the engine's template two keys at the bound value's places, framed by
// the law's conjuncts that read the value and no map, kept by the cone (each proven from the kept ones and itself), the
// kernel's proveLaw their proof; then the laws with those kept. (A law about every key goes the usual way: its ghost
// maps' goals ran past the search's wall here, firewall's, and won nothing.)
function someCone(r: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>, laws0: Law[], ms: number): Verdict | undefined {
  const until = clock() + ms, m = r.machine, yes: C = {op: '<=', a: {op: 'const', value: 0}, b: {op: 'const', value: 0}}
  const laws = laws0.map(l => (l.some?.length && !l.forall && !l.witness ? {...l, witness: ghostOf(m, l)} : l))
  if (laws.some(l => l.some?.length && !l.forall && !l.witness)) return undefined
  const named = (d: C, l: Law) => l.some!.some(x => JSON.stringify(d).includes(`"name":${JSON.stringify(x)}`))
  // (two keys at the bound value's places, the law's conjuncts that read the value and no map their frame)
  const shapeOf = (l: Law): Law => {
    const x = l.some![0]!, at = (c: C, k: string) => substVars(c, {[x]: {op: 'var', name: k}}), ks = ['k$some', 'k2$some']
    const cs = l.holds.op === 'and' ? l.holds.xs : [l.holds], frame = cs.filter(c => named(c, l) && !JSON.stringify(c).includes('"op":"get"')), rest = cs.filter(c => !frame.includes(c))
    return {name: l.name, forall: ks[0], keys: [ks[1]!], holds: {op: 'or', xs: [{op: 'not', x: {op: 'and', xs: ks.flatMap(k => frame.map(c => at(c, k)))}}, ...ks.flatMap(k => rest.map(c => at(c, k))), yes]}}
  }
  const shapes = laws.map(l => (l.some?.length ? shapeOf(l) : l))
  const set = [...withKinds(r, []), ...candidates(r, m, shapes, shapes, [], ms, until)]
  // (a cube the kernel refuses to state, one past its key rules, is never kept)
  const plain = (law: Law, ls: Law[], ms2: number): Tried<true> => {
    try { const o = withStageDeadline(Math.min(until, clock() + ms2), () => proveLaw(m, ls, ls.indexOf(law)), () => undefined); return o ? o.proven ? {proof: true} : {stuck: o.stuck} : {stuck: 'unknown'} } catch (e) { if (e instanceof BudgetExpired) throw e; return {stuck: ''} }
  }
  const proven = cone(m, set, plain, until), kept = set.filter(c => proven.has(c.name))
  if (knobs.GDP_EXISTS_LOG === '1') console.error(`exists: cone ${kept.length} of ${set.length} kept: ${kept.map(l => l.name).join('; ').slice(0, 2000)}`)
  if (clock() > until) return undefined
  const v = verdictOf(proveSome(m, [...laws, ...kept.filter(c => !laws.some(l => l.name === c.name))]))
  return v.proven && v.checked ? retainFrom({...v, found: {laws: kept.map(l => ({law: l, text: l.name}))}, ...withAssumes(kept.map(l => ({text: l.name})))}, [v]) : undefined
}
// What a verdict proven with these found laws rests on: the states reachable from init (each found law is proven so).
const reachableBy = (found: {text: string}[]): Assumes => ({states: 'reachable', laws: found.map(f => f.text)})
const withAssumes = (found: {text: string}[]): {assumes?: Assumes} => (found.length ? {assumes: reachableBy(found)} : {})
export type {StepLaw}
export type {Liveness}
// A liveness about every key: its key a param of the rule's (leadsTo's `forall`), which no step reads.
export type KeyedLiveness = Liveness & {forall?: string}
// The rule a keyed liveness is proven on: the rule with its key as one more param (a natural), any other rule as it is.
export const keyed = <R extends Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>>(r: R, l: KeyedLiveness): R => (l.forall ? r.params({[l.forall]: nat}) as unknown as R : r)
export function proveLeadsTo(r: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>, laws: Law[], l: KeyedLiveness, opts: {ms?: number, everystate?: EverystateHook} = {}): Verdict {
  const out = proveLeadsToIn(r, laws, l, opts, !isSourceBound(r, [...laws, l]))
  return publishLiveProof(translationVerdict(r, [...laws, l], out), out)
}
function proveLeadsToIn(r: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>, laws: Law[], l: KeyedLiveness, opts: {ms?: number, everystate?: EverystateHook}, allowRing: boolean): Verdict {
  r = keyed(r, l).withSumsOf(laws, l)
  noting(r, laws, l)
  if (laws.some(law => law.some?.length)) throw new Error(`${r.machine.name}: a law with "there exists" goes to proveRule or proveSteps; a liveness takes plain laws (the ones its proof printed, Verdict.witnesses)`)
  const coverRefusal = refusedSumCover(r.machine, withKinds(r, laws))
  if (coverRefusal) return {proven: false, checked: false, goal: coverRefusal.goal, stuck: 'unknown', why: coverRefusal.why}
  if (Array.isArray(l.rank) && !l.rank.length) {
    const ms = opts.ms ?? 10_000, until = clock() + ms
    const draws = {params: (rand: Rand, bound: number) => r.randomParams(rand, bound), input: (rand: Rand, bound: number, ps: Record<string, number>) => r.randomInput(rand, bound, ps)}
    const m = r.machine, ringMs = Math.min(15_000, ms / 4)
    // Fast finite liveness/fairness refutation via everystate-seeded fair ring before rank synthesis:
    // only refutes when the kernel (`refutedBy`) certifies the ring (and never on source-bound extracted rules).
    if (opts.everystate && allowRing && !completeWorkProfile.enabled) {
      const ring = findRing(m, withKinds(r, laws), l, {...draws, rule: r}, {ms: Math.min(2000, Math.max(200, (until - clock()) / 4)), everystate: opts.everystate})
      if (ring?.verdict.refuted) {
        return {
          proven: false,
          checked: false,
          goal: `${l.name} @liveness (refuted by fair lasso)`,
          stuck: 'sat',
          fairRing: ring.ring,
          run: {params: ring.ring.params, trace: ring.ring.stem.map(shownRequest)},
          why: `refuted by kernel-checked fair ring (${ring.verdict.fair?.join(', ') ?? 'fair'}) seeded by everystate`,
        }
      }
    }
    // History queries can keep a helpful request disabled indefinitely. Search
    // for a checked ring within the normal grant; never use a model ring as a
    // counterexample for extracted source or with unverified function facts.
    if (m.history && allowRing && !completeWorkProfile.enabled && ringMs > 1000 && Number.isFinite(ms)) {
      const found = withStageDeadline(clock() + ringMs, () => findRing(m, withKinds(r, laws), l, draws, {ms: ringMs}), () => undefined)
      if (found?.verdict.refuted) return {proven: false, checked: false, goal: l.name, stuck: 'sat', fairRing: found.ring}
    }
    // (the laws about the keys a counter hands out or a high-water mark bounds, core/fresh.ts, within a twentieth: given
    // to both searches, each proven again with the rank)
    const share = (until - clock()) / 20, fresh = Object.keys(r.machine.maps ?? {}).length ? withStageDeadline(clock() + share, () => freshLaws(r.machine, r.kindLaws(), draws, {ms: share}), () => []) : []
    laws = [...laws, ...fresh.map(x => x.law)]
    const ds = {...draws, rule: r, state: (rand: Rand, bound: number) => Object.assign({}, ...r.kindsOfState().map(([n, kd]) => kd.random(n, rand, bound)))}
    // Strong fairness admits upward helpful handoffs at a fixed rank. Give guard-distance ranks a bounded first
    // look: the affine fit can spend the entire grant without finding a truncated distance to a guard bound.
    const firstMs = Math.min(15_000, (until - clock()) / 4), base = withKinds(r, laws)
    const early = completeWorkProfile.enabled ? undefined : withStageDeadline(Math.min(until, clock() + firstMs), () => l.fairness === 'strong' ?
      (firstMs > 1000 ? leadsByTerms(r.machine, base, l, ds, {ms: firstMs, ...(opts.everystate ? {everystate: opts.everystate} : {})}) : undefined) :
      leadsByWriteSupports(r.machine, base, l, firstMs), () => undefined)
    let f = early?.proven && early.checked ? early : until > clock() ?
      findLeadsTo(r.machine, base, l, {...draws, rule: r}, {ms: until - clock()}) :
      {proven: false, checked: false, why: 'liveness search reached its deadline'}
    // Where the rank fitted to the runs isn't the one: a rank of the rule's own terms (core/live.ts), in the time left.
    if (!(f.proven && f.checked) && until - clock() > 500) {
      const g = leadsByTerms(r.machine, withKinds(r, laws), l, ds, {ms: until - clock(), ...(opts.everystate ? {everystate: opts.everystate} : {})})
      if (g.proven && g.checked) f = g
    }
    // The sum of each map the step writes (withMapSums), where neither found a rank: both again over the rule with them,
    // in the time left (a refund that needs the escrow's balance to cover every deposit).
    const summed = !(f.proven && f.checked) && until - clock() > 1000 ? r.withMapSums() : undefined
    if (summed) {
      const sd = {params: (rand: Rand, bound: number) => summed.randomParams(rand, bound), input: (rand: Rand, bound: number, ps: Record<string, number>) => summed.randomInput(rand, bound, ps)}
      const f2 = findLeadsTo(summed.machine, withKinds(summed, laws), l, {...sd, rule: summed}, {ms: until - clock()})
      if (f2.proven && f2.checked) f = f2
      else if (until - clock() > 500) {
        const g2 = leadsByTerms(summed.machine, withKinds(summed, laws), l, {...sd, rule: summed, state: (rand, bound) => Object.assign({}, ...summed.kindsOfState().map(([n, kd]) => kd.random(n, rand, bound)))}, {ms: until - clock(), ...(opts.everystate ? {everystate: opts.everystate} : {})})
        if (g2.proven && g2.checked) f = g2
      }
    }
    const helpers = [...fresh, ...(f.laws ?? []).map((law, i) => ({law, text: f.found?.laws[i] ?? law.name}))]
    return retainLiveProof({proven: f.proven, checked: f.checked, ...(f.proven && f.rank ? {rank: f.rank} : {}), ...(f.proven && f.levels ? {levels: f.levels} : {}), ...(f.goal ? {goal: f.goal, stuck: f.stuck} : {}), ...(f.witness ? {witness: f.witness} : {}), ...(f.why ? {why: f.why} : {}),
      ...(f.found ? {found: {rank: f.found.rank, ...(helpers.length ? {laws: helpers} : {})}} : {}), ...(f.proven ? withAssumes(helpers) : {})}, 'evidence' in f ? f.evidence : undefined)
  }
  const machine = r.machine, family = withKinds(r, laws), out = proveLiveness(machine, family, l)
  const liveness = out.levels ? {...l, levels: out.levels} : l
  return retainLiveProof({...verdictOf(out), ...(out.proven && out.checked && out.levels ? {levels: out.levels} : {})}, {machine, laws: family, liveness, report: out})
}
// A leads-to refuted by a fair run that never gets there (core/live.ts's findRing, checked by refutedBy): a stem from
// the start, then round a ring of sets each request of which the kernel proves allowed and into the next set, fair to
// each helpful request (taken in the ring, or never allowed in a set). Undefined where none is found within `ms`.
export function refuteLeadsTo(r: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>, laws: Law[], l: KeyedLiveness, opts: {ms?: number, everystate?: EverystateHook} = {}): ReturnType<typeof findRing> {
  if (isSourceBound(r, [...laws, l]) || completeWorkProfile.enabled) return undefined
  const k = keyed(r, l).withSumsOf(laws, l)
  noting(k, laws, l)
  if (refusedSumCover(k.machine, withKinds(k, laws))) return undefined
  return findRing(k.machine, withKinds(k, laws), l, {params: (rand, bound) => k.randomParams(rand, bound), input: (rand, bound, ps) => k.randomInput(rand, bound, ps), rule: k}, opts)
}
// `ms`: the budget (the prover's own per goal, 20 s or a second a hypothesis, where none is given), on the clock the
// prover reads (the counted one inside a counted search): past it the verdict is unknown.
export const proveDecision = (d: Decision, opts: {ms?: number} = {}): Verdict => {
  const go = () => (d.steps ? proveSteps(d.steps.rule as never, [], [d.steps.law], {search: false}) : goalsVerdict([d.goal], true, ruleUsesBigInt((d.rule as unknown as {spec: Spec}).spec)))
  return translationVerdict(d.rule, [d.goal], opts.ms === undefined ? go() : withStageDeadline(clock() + opts.ms, go, () => ({proven: false, checked: false, stuck: 'unknown'})))
}
// A decision's callbacks against its condition, on random params and requests: `given` and `then` each run with every
// value known, against what the interpreter evaluates of the decision built from them.
export function crossCheckDecision(d: Decision, opts: {trials?: number, bound?: number, rand?: Rand} = {}): {checked: number, failure?: string} {
  const src = sources.get(d)?.decision
  if (!src) return {checked: 0}
  const r = d.rule, m = r.machine, bound = opts.bound ?? 4, rand = opts.rand ?? seeded(11), own = d.given.slice(d.given.length - src.own)
  let checked = 0
  for (let i = 0; i < (opts.trials ?? 500); i++) {
    const ps = r.randomParams(rand, bound), input = r.randomInput(rand, bound, ps), values = {...ps, ...numbersOf(input)}
    // a map a request carries reads 0 past its cells (a list's encoding keeps no 0 cell)
    const carried = Object.entries(input).filter((e): e is [string, ReadonlyMap<number, number>] => typeof e[1] !== 'number')
    const st: State = {scalars: {}, maps: Object.fromEntries(carried.map(([n, cells]) => [n, new Map(cells)])), defaults: Object.fromEntries(carried.map(([n]) => [n, 0]))}
    const keys = exactKeys(keysOf(bound, st), values, st)
    const sc: Scope = {vars: values, maps: Object.fromEntries(Object.entries(st.maps).map(([n, cells]) => [n, {cells, dflt: 0}])), keys, flags: {}}
    const [g, t] = inScope(sc, () => { const env = r['env']({flags: false, state: false, queries: false}) as never, g = src.given(env); return [all(...(Array.isArray(g) ? g : [g])).ok, src.then(env).ok] })
    for (const [what, ok, c] of [['given', g, own], ['then', t, [d.then]]] as const) {
      if (ok === undefined) continue
      checked++
      const want = c.every(x => evalC(x, values, st, m))
      if (ok !== want) return {checked, failure: `decision "${d.name}": its ${what} callback says ${ok}, the decision proven says ${want}, at ${JSON.stringify(values)}`}
    }
  }
  return {checked}
}
// With no rank stated, the rank is searched for from the loop's runs (core/cycles.ts's findRank), with the invariants it
// needs (inferLaws), within `ms` (10 s); the verdict is the kernel's on the rank and the laws found, in `found`.
// The certificate, by default, is the cyclic proof of its halting goals (kernel/prove.ts's certLoop, translated from the
// usual trees, which are then its input and not checked again); where none is made, the usual trees, checked.
export const proveLoop = (l: LoopRule<Obj, Obj, Obj>, laws: Law[], opts: {ms?: number} = {}): Verdict => {
  if (l.hasRank) {
    const t0 = countedSearchNow(), goals = loopObligations(l.loop, laws, l.rankTerms), v = goalsVerdict(goals, !certOn())
    if (!v.proven) return v
    const c = certLoop(l.loop, laws, l.rankTerms, v.trees!, countedSearchNow() - t0)
    return c && !c.checked && certOn() ? {...v, checked: goals.every(g => check(g, v.trees![g.name]!))} : v
  }
  const t0 = countedSearchNow(), out = findRank(l.loop, laws, opts)
  if (out.proven && out.checked && out.rank && out.trees) certLoop(l.loop, [...laws, ...(out.laws ?? [])], out.rank, out.trees, countedSearchNow() - t0)
  return {proven: out.proven, checked: out.checked, ...(out.trees ? {trees: out.trees} : {}), ...(out.goal ? {goal: out.goal, stuck: out.stuck} : {}), ...(out.witness ? {witness: out.witness} : {}), ...(out.why ? {why: out.why} : {}),
    ...(out.found ? {found: {rank: out.found.rank, ...(out.laws?.length ? {laws: out.laws.map((law, i) => ({law, text: out.found!.laws[i] ?? law.name}))} : {})}} : {})}
}

// "Some run never ends", the claim a halting loop refutes (NonTerm.lean's NeverEnds): for some params meeting the
// precondition, and `from` where it is given (it strengthens the precondition), a run of turns from the start that goes
// on forever. Searched within `ms` (10 s) by core/nonterm.ts: a closed recurrent set with the turn from each of its
// states given by terms (a lasso's set is the cycle's states), a start and a stem into it; the kernel checks the stem and
// that the set is closed (kernel.ts's checkRecur), and Lean checks it again from toLean's `{id, neverEnds: v.loop, recur:
// v.recur}` (Kern.never_ends_of). `run`: the start and the stem's turns; `by`: a lasso, a policy's lasso or a set.
export type NeverEnds = Verdict & {recur?: Recur, loop?: Loop, by?: string}
export function proveNeverEnds<P extends Obj, I extends Obj, S extends Obj>(l: LoopRule<P, I, S>, opts: {ms?: number, from?: (p: P) => Cond, everystate?: EverystateHook} = {}): NeverEnds {
  const loop = (opts.from ? l.pre(opts.from) : l).loop
  const f = findNeverEnds(loop, {ms: opts.ms ?? 10_000, ...(opts.everystate ? {everystate: opts.everystate} : {})})
  if (!f.recur) return {proven: false, checked: false, ...(f.why ? {why: f.why} : {}), loop}
  return {proven: f.proven, checked: f.checked && checkRecur(loop, f.recur), recur: f.recur, loop, ...(f.by ? {by: f.by} : {}), run: {params: f.recur.start, trace: f.recur.stem}}
}

// --- folds over trees ---------------------------------------------------------------------------------------------------

// A tree as a runtime value: a leaf with its inputs, or a node with its own inputs and two subtrees.
export type TreeValue<I> = {leaf: I} | {node: I, left: TreeValue<I>, right: TreeValue<I>}
// A fold over binary trees (the kernel's Fold, proven by Kern.fold_sound in Lean): each leaf's values from its inputs and
// the params, each node's from its own inputs, the params and its two children's values. A law about the values holds
// of every tree when it holds at every leaf and at every node whose children meet it: induction over the tree, which
// the kernel checks as two goals and Lean again.
//   const rollup = fold('spend roll-up').params({cap: nat}).inputs({c: nat})
//     .leaf(({c, cap}) => ({spend: min(c, cap), count: 1}))
//     .node(({c, cap}, l, r) => ({spend: l.spend.plus(r.spend).plus(min(c, cap)), count: l.count.plus(r.count).plus(1)}))
//   proveFold(rollup, [rollup.law('within the cap', ({spend, count, cap}) => spend.atMost(count.mul(cap)))])
type FoldSpec = {name: string, params: [string, Kind<unknown>][], inputs: [string, Kind<unknown>][], pre: ((p: never) => Cond)[], assume: ((env: never) => Cond)[],
  leaf?: (env: never) => Record<string, TermLike>, node?: (env: never, left: never, right: never) => Record<string, TermLike>}
export class FoldRule<P extends Obj = {}, I extends Obj = {}, S extends Obj = {}> {
  constructor(private readonly spec: FoldSpec) {}
  private with(more: Partial<FoldSpec>): never { return new FoldRule({...this.spec, ...more}) as never }
  get name() { return this.spec.name }
  params<K extends Kinds>(kinds: K): FoldRule<P & ValuesOf<K>, I, S> { return this.with({params: [...this.spec.params, ...Object.entries(kinds)]}) }
  inputs<K extends Kinds>(kinds: K): FoldRule<P, I & ValuesOf<K>, S> { return this.with({inputs: [...this.spec.inputs, ...Object.entries(kinds)]}) }
  pre(f: (p: P) => Cond): FoldRule<P, I, S> { return this.with({pre: [...this.spec.pre, f as (p: never) => Cond]}) }
  // What every leaf's and node's inputs satisfy (with their kinds' own assumptions).
  assume(f: (env: P & I) => Cond): FoldRule<P, I, S> { return this.with({assume: [...this.spec.assume, f as (env: never) => Cond]}) }
  leaf<T extends Record<string, TermLike>>(f: (env: P & I) => T): FoldRule<P, I, {[k in keyof T]: Term}> { return this.with({leaf: f as never}) }
  node(f: (env: P & I, left: S, right: S) => {[k in keyof S]: TermLike}): FoldRule<P, I, S> { return this.with({node: f as never}) }
  // Nodes with any number of children (RoseFold): the children's values folded into `kids`, from `from` by `step` (which
  // reads the params), each lemma a law of every prefix of every node's children that meet the fold's laws.
  children<A extends Record<string, number | ((p: P) => TermLike)>>(from: A, step: (acc: {[k in keyof A]: Term}, kid: S, p: P) => {[k in keyof A]: TermLike},
    lemmas: Record<string, (acc: {[k in keyof A]: Term}, p: P) => Cond> = {}): RoseFold<P, I, S, {[k in keyof A]: Term}> {
    return new RoseFold(this.spec, {from: from as never, step: step as never, lemmas: lemmas as never})
  }
  private env(inputs = true): Record<string, unknown> {
    const out: Record<string, unknown> = {}
    for (const [n, k] of this.spec.params) out[n] = k.value(n)
    if (inputs) for (const [n, k] of this.spec.inputs) out[n] = k.value(n)
    return out
  }
  private names(): string[] {
    if (!this.spec.leaf) throw new Error(`${this.spec.name}: a fold needs a leaf`)
    return Object.keys(this.spec.leaf(this.env() as never))
  }
  private side(prefix: string): Record<string, Term> { return Object.fromEntries(this.names().map(n => [n, v(`${prefix}${n}`)])) }
  // A law about the values (and the params): it reads no input.
  law(name: string, f: (env: P & S) => Cond): Law {
    const out: Law = {name, holds: f({...this.env(false), ...this.side('')} as never).c}
    const list = ownedFoldLaws.get(this as never) ?? []
    list.push(out)
    ownedFoldLaws.set(this as never, list)
    return out
  }
  emit(opts?: import('./emit.ts').EmitFoldOptions): import('./emit.ts').EmitResult { return emitFold(this as never, opts) }
  get fold(): Fold {
    const s = this.spec
    if (!s.leaf || !s.node) throw new Error(`${s.name}: a fold needs a leaf and a node`)
    const env = this.env(), pEnv = this.env(false)
    const pre = [...s.params.flatMap(([n, k]) => k.assume(n)).map(c => c.c), ...s.pre.map(f => f(pEnv as never).c)]
    const assume = [...s.inputs.flatMap(([n, k]) => k.assume(n)).map(c => c.c), ...s.assume.map(f => f(env as never).c)]
    const terms = (r: Record<string, TermLike>) => Object.fromEntries(Object.entries(r).map(([n, t]) => [n, termOf(t)]))
    const leaf = terms(s.leaf(env as never)), node = terms(s.node(env as never, this.side('l_') as never, this.side('r_') as never))
    return {name: s.name, params: s.params.flatMap(([n, k]) => k.vars(n)), inputs: s.inputs.flatMap(([n, k]) => k.vars(n)), leaf, node,
      ...(pre.length ? {pre: pre.length === 1 ? pre[0]! : {op: 'and', xs: pre}} : {}), ...(assume.length ? {assume: assume.length === 1 ? assume[0]! : {op: 'and', xs: assume}} : {})}
  }
  // The values of a tree, by the terms that were proven (each leaf's and node's inputs as their kinds encode them; one
  // that doesn't meet `assume` is refused, as the laws are claimed only of trees that meet it).
  run(tree: TreeValue<{[k in keyof I]: Raw}>, params: {[k in keyof P]?: Raw} = {}): {[k in keyof S]: number} {
    const f = this.fold, ps = encode(this.spec.params, params as Record<string, Raw>), none: Machine = {name: f.name, params: [], inputs: [], state: {}, step: {}}
    const st: State = {scalars: {}, maps: {}}
    if (f.pre && !evalC(f.pre, ps, st, none)) throw new RangeError(`${f.name}: the params don't meet its precondition`)
    const go = (t: TreeValue<Record<string, Raw>>): Record<string, number> => {
      const own = 'leaf' in t ? t.leaf : t.node, env: Record<string, number> = {...ps, ...encode(this.spec.inputs, own)}
      if (f.assume && !evalC(f.assume, env, st, none)) throw new RangeError(`${f.name}: ${JSON.stringify(own)} doesn't meet its assumption`)
      if ('leaf' in t) return Object.fromEntries(Object.entries(f.leaf).map(([n, e]) => [n, evalE(e, env, st, none)]))
      const l = go(t.left), r = go(t.right)
      const both = {...env, ...Object.fromEntries(Object.entries(l).map(([n, x]) => [`l_${n}`, x])), ...Object.fromEntries(Object.entries(r).map(([n, x]) => [`r_${n}`, x]))}
      return Object.fromEntries(Object.entries(f.node).map(([n, e]) => [n, evalE(e, both, st, none)]))
    }
    return go(tree as TreeValue<Record<string, Raw>>) as never
  }
  // The builders against what they built, on random trees: each value by the callbacks' own arithmetic against the
  // terms the kernel proved (as run evaluates them), and each law's callback against its condition.
  crossCheck(laws: Law[] = [], opts: {trials?: number, depth?: number, bound?: number, rand?: Rand} = {}): Agreement {
    const s = this.spec, rand = opts.rand ?? seeded(13), bound = opts.bound ?? 6, f = this.fold
    let checked = 0
    const sample = (kinds: [string, Kind<unknown>][]) => Object.fromEntries(kinds.map(([n, k]) => [n, k.sample(rand, bound)]))
    const tree = (d: number): TreeValue<Record<string, Raw>> => (d === 0 || rand(3) === 0 ? {leaf: sample(s.inputs)} : {node: sample(s.inputs), left: tree(d - 1), right: tree(d - 1)})
    const known = (vals: Record<string, number>) => Object.fromEntries(Object.entries(vals).map(([n, x]) => [n, new Term({op: 'const', value: x}, x)]))
    for (let t = 0; t < (opts.trials ?? 200); t++) {
      const params = sample(s.params), ps = encode(s.params, params)
      const pv = known(ps), pEnv = Object.fromEntries(s.params.map(([n, k]) => [n, k.build(n, part => pv[part]!)]))
      const builder = (tr: TreeValue<Record<string, Raw>>): Record<string, number> | undefined => {
        const own = 'leaf' in tr ? tr.leaf : tr.node, iv = known(encode(s.inputs, own)), env = {...pEnv, ...Object.fromEntries(s.inputs.map(([n, k]) => [n, k.build(n, part => iv[part]!)]))}
        const out = 'leaf' in tr ? s.leaf!(env as never) : (() => { const l = builder(tr.left), r = builder(tr.right); return l && r ? s.node!(env as never, known(l) as never, known(r) as never) : undefined })()
        if (!out) return undefined
        const vals = Object.entries(out).map(([n, x]) => [n, valOf(x)] as const)
        return vals.every(([, x]) => x !== undefined) ? Object.fromEntries(vals) as Record<string, number> : undefined
      }
      const tr = tree(opts.depth ?? 3)
      let ours: Record<string, number>
      try { ours = this.run(tr as never, params as never) } catch { continue }
      const theirs = builder(tr)
      if (!theirs) continue
      for (const [n, x] of Object.entries(theirs)) { checked++; if (ours[n] !== x) return {checked, failure: `${f.name}: ${n} is ${x} by its callbacks, ${ours[n]} by the terms proven, for ${JSON.stringify(tr)}`} }
      for (const law of laws) {
        const ok = evalC(law.holds, {...ps, ...ours}, {scalars: {}, maps: {}}, {name: f.name, params: [], inputs: [], state: {}, step: {}})
        checked++
        if (!ok) return {checked, failure: `${f.name}: law ${law.name} fails for ${JSON.stringify(tr)} with params ${JSON.stringify(params)}`}
      }
    }
    return {checked}
  }
}
export const fold = (name: string): FoldRule => new FoldRule({name, params: [], inputs: [], pre: [], assume: []})
// A fold's laws proven over every tree (a rose fold's own laws, its children's lemmas, with them).
export const proveFold = (f: {fold: Fold, lemmas?: Law[]}, laws: Law[]): Verdict => {
  // (by default the certificate a cyclic proof, core/cyclic.ts's certCyclic, the usual trees its input; where none is
  // made, the usual trees checked)
  const all = [...(f.lemmas ?? []), ...laws], t0 = countedSearchNow(), v = goalsVerdict(foldObligations(f.fold, all), !certOn()), usualMs = countedSearchNow() - t0
  if (cyclicOn()) crossCyclic('fold', f.fold.name, v.proven && v.checked, () => { const {facts, specs} = foldNodes(f.fold, all); return proveCyclic(facts, specs) }, usualMs,
    v.trees && (st => translatedProof(() => JSON.stringify(['fold', f.fold, all]), () => foldNodes(f.fold, all, v.trees, st), st)))
  if (certOn() && v.proven) {
    const c = certCyclic('fold', f.fold.name, v.trees && (st => translatedProof(() => JSON.stringify(['fold', f.fold, all]), () => foldNodes(f.fold, all, v.trees, st), st)), () => { const {facts, specs} = foldNodes(f.fold, all); return proveCyclic(facts, specs) }, usualMs)
    if (!c.checked) { uncovered('fold', f.fold.name, c.why); v.checked = foldObligations(f.fold, all).every(g => v.trees?.[g.name] !== undefined && check(g, v.trees[g.name]!)) }
  }
  return v
}

const asTerm = (t: TermLike): Term => (t instanceof Term ? t : lit(t))
// A tree whose nodes have any number of children, as a runtime value.
export type RoseValue<I> = {leaf: I} | {node: I, children: RoseValue<I>[]}
type RoseSpec = {from: Record<string, number | ((p: never) => TermLike)>, step: (acc: never, kid: never, p: never) => Record<string, TermLike>, lemmas: Record<string, (acc: never, p: never) => Cond>}
// A fold over trees whose nodes have any number of children, as the kernel's binary fold (so the kernel and Lean's
// fold_sound check it as they check any fold): a node's children become a chain of glue nodes, each folding one child
// into the values of the rest (`kids`, from `from` at the chain's end), and the node reads the chain's values. Every
// tree node carries `kind$` (0 a node or leaf of the tree, 1 a glue node or the chain's end) and its role as an input; a
// law of the fold is claimed where kind$ is 0, each lemma where it is 1. A binary tree no rose tree maps to (a child
// where a chain belongs, or a chain where a child does) is read as one that does: a node reads a chain only, a glue
// node a child only, so the laws are proven of every binary tree, and of each rose tree's image in particular.
//   fold('org chart').params({cap: nat}).inputs({pay: nat})
//     .leaf(({pay}) => ({cost: pay, heads: 1}))
//     .children({cost: 0, heads: 0}, (acc, kid) => ({cost: acc.cost.plus(kid.cost), heads: acc.heads.plus(kid.heads)}))
//     .node(({pay}, kids) => ({cost: kids.cost.plus(pay), heads: kids.heads.plus(1)}))
export class RoseFold<P extends Obj = {}, I extends Obj = {}, S extends Obj = {}, A extends Obj = {}> {
  constructor(private readonly spec: FoldSpec, private readonly kids: RoseSpec, private readonly nodeOf?: (env: never, kids: never) => Record<string, TermLike>) {}
  get name() { return this.spec.name }
  node(f: (env: P & I, kids: A) => {[k in keyof S]: TermLike}): RoseFold<P, I, S, A> { return new RoseFold(this.spec, this.kids, f as never) }
  private env(inputs = true): Record<string, unknown> {
    const out: Record<string, unknown> = {}
    for (const [n, k] of this.spec.params) out[n] = k.value(n)
    if (inputs) for (const [n, k] of this.spec.inputs) out[n] = k.value(n)
    return out
  }
  private names(): string[] {
    if (!this.spec.leaf) throw new Error(`${this.spec.name}: a fold needs a leaf`)
    return Object.keys(this.spec.leaf(this.env() as never))
  }
  private side(prefix: string): Record<string, Term> { return Object.fromEntries(this.names().map(n => [n, v(`${prefix}${n}`)])) }
  private accs(prefix: string): Record<string, Term> { return Object.fromEntries(Object.keys(this.kids.from).map(a => [a, v(`${prefix}kids$${a}`)])) }
  private start(p: Record<string, unknown>): Record<string, Term> { return Object.fromEntries(Object.entries(this.kids.from).map(([a, x]) => [a, typeof x === 'number' ? lit(x) : asTerm(x(p as never))])) }
  // A law about the values and the params, claimed of every node and leaf of the tree.
  law(name: string, f: (env: P & S) => Cond): Law {
    const out: Law = {name, holds: v('kind$').atLeast(1).or(f({...this.env(false), ...this.side('')} as never)).c}
    const list = ownedRoseLaws.get(this as never) ?? []
    list.push(out)
    ownedRoseLaws.set(this as never, list)
    return out
  }
  emit(opts?: import('./emit.ts').EmitFoldOptions): import('./emit.ts').EmitResult { return emitFold(this as never, opts) }
  // The children's lemmas (claimed of every glue node), and that kind$ is 0 or 1: proveFold adds them.
  get lemmas(): Law[] {
    const p = this.env(false)
    return [{name: `${this.spec.name}: kind$ is 0 or 1`, holds: v('kind$').atMost(1).c},
      ...Object.entries(this.kids.lemmas).map(([n, l]) => ({name: n, holds: v('kind$').eq(0).or(l(this.accs('') as never, p as never)).c}))]
  }
  get fold(): Fold {
    const s = this.spec, node = this.nodeOf
    if (!s.leaf || !node) throw new Error(`${s.name}: a fold needs a leaf and a node`)
    const env = this.env(), pEnv = this.env(false), names = this.names(), accNames = Object.keys(this.kids.from)
    const role = v('role$'), real = role.eq(0)
    const pre = [...s.params.flatMap(([n, k]) => k.assume(n)).map(c => c.c), ...s.pre.map(f => f(pEnv as never).c)]
    const own = all(...s.inputs.flatMap(([n, k]) => k.assume(n)), ...s.assume.map(f => f(env as never)))
    const assume = role.atMost(1).and(role.eq(1).or(own)).c
    const start = this.start(pEnv)
    // A leaf of the tree, or the end of a chain (no children yet).
    const leafOut = s.leaf(env as never)
    const leaf: Record<string, E> = {...Object.fromEntries(names.map(n => [n, when(real, leafOut[n]!, 0).e])),
      ...Object.fromEntries(accNames.map(a => [`kids$${a}`, when(real, 0, start[a]!).e])), 'kind$': when(real, 0, 1).e}
    // A node reads the chain on its left (its children's values); a glue node folds its left child into the rest.
    const lAcc = this.accs('l_'), rAcc = this.accs('r_'), lk = v('l_kind$'), rk = v('r_kind$')
    const kidsIn = Object.fromEntries(accNames.map(a => [a, when(lk.eq(1), lAcc[a]!, start[a]!)]))
    const rest = Object.fromEntries(accNames.map(a => [a, when(rk.eq(1), rAcc[a]!, start[a]!)]))
    const nodeOut = node(env as never, kidsIn as never), stepped = this.kids.step(rest as never, this.side('l_') as never, pEnv as never)
    const nodeE: Record<string, E> = {...Object.fromEntries(names.map(n => [n, when(real, nodeOut[n]!, 0).e])),
      ...Object.fromEntries(accNames.map(a => [`kids$${a}`, when(real, 0, when(lk.eq(0), stepped[a]!, rest[a]!)).e])), 'kind$': when(real, 0, 1).e}
    return {name: s.name, params: s.params.flatMap(([n, k]) => k.vars(n)), inputs: [...s.inputs.flatMap(([n, k]) => k.vars(n)), 'role$'], leaf, node: nodeE,
      ...(pre.length ? {pre: pre.length === 1 ? pre[0]! : {op: 'and', xs: pre}} : {}), assume}
  }
  // The values of a rose tree, by the terms proven (the tree as the binary tree the fold reads it as).
  run(tree: RoseValue<{[k in keyof I]: Raw}>, params: {[k in keyof P]?: Raw} = {}): {[k in keyof S]: number} {
    const f = this.fold, ps = encode(this.spec.params, params as Record<string, Raw>), none: Machine = {name: f.name, params: [], inputs: [], state: {}, step: {}}
    const st: State = {scalars: {}, maps: {}}
    if (f.pre && !evalC(f.pre, ps, st, none)) throw new RangeError(`${f.name}: the params don't meet its precondition`)
    const zero = Object.fromEntries(f.inputs.map(n => [n, 0]))
    const at = (exprs: Record<string, E>, env: Record<string, number>) => Object.fromEntries(Object.entries(exprs).map(([n, e]) => [n, evalE(e, env, st, none)]))
    const kidsOf = (vals: Record<string, number>, prefix: string) => Object.fromEntries(Object.entries(vals).map(([n, x]) => [`${prefix}${n}`, x]))
    const chain = (cs: RoseValue<Record<string, Raw>>[]): Record<string, number> => {
      const env = {...ps, ...zero, 'role$': 1}
      if (!cs.length) return at(f.leaf, env)
      return at(f.node, {...env, ...kidsOf(go(cs[0]!), 'l_'), ...kidsOf(chain(cs.slice(1)), 'r_')})
    }
    const go = (t: RoseValue<Record<string, Raw>>): Record<string, number> => {
      const own = 'leaf' in t ? t.leaf : t.node, env: Record<string, number> = {...ps, ...encode(this.spec.inputs, own), 'role$': 0}
      if (f.assume && !evalC(f.assume, env, st, none)) throw new RangeError(`${f.name}: ${JSON.stringify(own)} doesn't meet its assumption`)
      if ('leaf' in t) return at(f.leaf, env)
      return at(f.node, {...env, ...kidsOf(chain(t.children), 'l_'), ...kidsOf(chain([]), 'r_')})
    }
    const out = go(tree as RoseValue<Record<string, Raw>>)
    return Object.fromEntries(this.names().map(n => [n, out[n]!])) as never
  }
  // The builders against what they built, on random rose trees: each value by the callbacks' own arithmetic (the
  // children folded by step, then the node) against the terms proven, and each law and lemma at the root.
  crossCheck(laws: Law[] = [], opts: {trials?: number, depth?: number, bound?: number, rand?: Rand} = {}): Agreement {
    const s = this.spec, rand = opts.rand ?? seeded(17), bound = opts.bound ?? 6, f = this.fold
    let checked = 0
    const sample = (kinds: [string, Kind<unknown>][]) => Object.fromEntries(kinds.map(([n, k]) => [n, k.sample(rand, bound)]))
    const tree = (d: number): RoseValue<Record<string, Raw>> => (d === 0 || rand(3) === 0 ? {leaf: sample(s.inputs)} : {node: sample(s.inputs), children: Array.from({length: rand(4)}, () => tree(d - 1))})
    const known = (vals: Record<string, number>) => Object.fromEntries(Object.entries(vals).map(([n, x]) => [n, new Term({op: 'const', value: x}, x)]))
    const nums = (out: Record<string, TermLike>) => { const vals = Object.entries(out).map(([n, x]) => [n, valOf(x)] as const); return vals.every(([, x]) => x !== undefined) ? Object.fromEntries(vals) as Record<string, number> : undefined }
    for (let t = 0; t < (opts.trials ?? 200); t++) {
      const params = sample(s.params), ps = encode(s.params, params)
      const pv = known(ps), pEnv = Object.fromEntries(s.params.map(([n, k]) => [n, k.build(n, part => pv[part]!)]))
      const builder = (tr: RoseValue<Record<string, Raw>>): Record<string, number> | undefined => {
        const own = 'leaf' in tr ? tr.leaf : tr.node, iv = known(encode(s.inputs, own)), env = {...pEnv, ...Object.fromEntries(s.inputs.map(([n, k]) => [n, k.build(n, part => iv[part]!)]))}
        if ('leaf' in tr) return nums(s.leaf!(env as never))
        let acc: Record<string, number> | undefined = nums(this.start(pEnv))
        for (const c of [...tr.children].reverse()) { const kid = builder(c); acc = acc && kid && nums(this.kids.step(known(acc) as never, known(kid) as never, pEnv as never)) }
        return acc && nums(this.nodeOf!(env as never, known(acc) as never))
      }
      const tr = tree(opts.depth ?? 3)
      let ours: Record<string, number>
      try { ours = this.run(tr as never, params as never) } catch { continue }
      const theirs = builder(tr)
      if (!theirs) continue
      for (const [n, x] of Object.entries(theirs)) { checked++; if (ours[n] !== x) return {checked, failure: `${f.name}: ${n} is ${x} by its callbacks, ${ours[n]} by the terms proven, for ${JSON.stringify(tr)}`} }
      for (const law of laws) {
        checked++
        if (!evalC(law.holds, {...ps, ...ours, 'kind$': 0}, {scalars: {}, maps: {}}, {name: f.name, params: [], inputs: [], state: {}, step: {}})) return {checked, failure: `${f.name}: law ${law.name} fails for ${JSON.stringify(tr)} with params ${JSON.stringify(params)}`}
      }
    }
    return {checked}
  }
}

export type LoopMeta = {
  readonly name: string
  readonly params: readonly [string, Kind<unknown>, KindInfo][]
  readonly inputs: readonly [string, Kind<unknown>, KindInfo][]
  readonly state: readonly string[]
  readonly loop: Loop
  readonly ownedLaws: readonly Law[]
}

export function inspectLoopMeta(l: LoopRule<Obj, Obj, Obj>): LoopMeta {
  const s = l['spec']
  return {
    name: s.name,
    params: s.params.map(([n, k]) => [n, k, inspectKind(k)]),
    inputs: s.inputs.map(([n, k]) => [n, k, inspectKind(k)]),
    state: s.state.map(([n]) => n),
    loop: l.loop,
    ownedLaws: [...(ownedLoopLaws.get(l) ?? [])],
  }
}

export type FoldMeta = {
  readonly name: string
  readonly rose: boolean
  readonly params: readonly [string, Kind<unknown>, KindInfo][]
  readonly inputs: readonly [string, Kind<unknown>, KindInfo][]
  readonly outputs: readonly string[]
  readonly fold: Fold
  readonly roseStart?: Readonly<Record<string, E>>
  readonly roseStep?: Readonly<Record<string, E>>
  readonly roseNode?: Readonly<Record<string, E>>
  readonly roseLeaf?: Readonly<Record<string, E>>
  readonly ownedLaws: readonly Law[]
}

export function inspectFoldMeta(f: FoldRule<Obj, Obj, Obj> | RoseFold<Obj, Obj, Obj, Obj>): FoldMeta {
  if (f instanceof RoseFold) {
    const s = f['spec']
    const params = s.params.map(([n, k]) => [n, k, inspectKind(k)] as [string, Kind<unknown>, KindInfo])
    const inputs = s.inputs.map(([n, k]) => [n, k, inspectKind(k)] as [string, Kind<unknown>, KindInfo])
    const pEnv = f['env'](false), env = f['env'](true), names = f['names']()
    const startMap = f['start'](pEnv)
    const accNames = Object.keys(f['kids'].from)
    const accVars = Object.fromEntries(accNames.map(a => [a, v(`$acc_${a}`)]))
    const kidVars = Object.fromEntries(names.map(n => [n, v(`$kid_${n}`)]))
    const stepRaw = f['kids'].step(accVars as never, kidVars as never, pEnv as never) as Record<string, TermLike>
    const nodeRaw = f['nodeOf']!(env as never, accVars as never) as Record<string, TermLike>
    const leafRaw = s.leaf!(env as never) as Record<string, TermLike>
    return {
      name: s.name,
      rose: true,
      params,
      inputs,
      outputs: names,
      fold: f.fold,
      roseStart: Object.fromEntries(Object.entries(startMap).map(([a, t]) => [a, t.e])),
      roseStep: Object.fromEntries(Object.entries(stepRaw).map(([a, t]) => [a, termOf(t)])),
      roseNode: Object.fromEntries(Object.entries(nodeRaw).map(([n, t]) => [n, termOf(t)])),
      roseLeaf: Object.fromEntries(Object.entries(leafRaw).map(([n, t]) => [n, termOf(t)])),
      ownedLaws: [...(ownedRoseLaws.get(f) ?? [])],
    }
  }
  const s = f['spec']
  const params = s.params.map(([n, k]) => [n, k, inspectKind(k)] as [string, Kind<unknown>, KindInfo])
  const inputs = s.inputs.map(([n, k]) => [n, k, inspectKind(k)] as [string, Kind<unknown>, KindInfo])
  const names = f['names']()
  return {
    name: s.name,
    rose: false,
    params,
    inputs,
    outputs: names,
    fold: f.fold,
    ownedLaws: [...(ownedFoldLaws.get(f) ?? [])],
  }
}

// Statecharts (core/chart.ts): states nested and in parallel regions, compiled to a rule.
export {Chart, chart, type StateNode, type Transition} from './chart.ts'
// Minimal refuting runs (core/minimize.ts): a run that breaks a law, cut down until no single request can go.
export {minimizeRun, minimizeRunDetailed, type MinimizeOptions, type Minimized, type RunRequest, type RunTrace} from './minimize.ts'
// Emit standalone zero-dependency TypeScript source from proven rules, functions, rational rules, statecharts, folds and loops.
export {emitRule, emitFun, emitRatRule, emitChart, emitFold, emitLoop, machineDigest, qMachineDigest, GDP_WIRED_VERSION, type EmitResult, type EmitLawReport, type EmitRuleOptions, type EmitFunOptions, type EmitRatOptions, type EmitChartOptions, type EmitFoldOptions, type EmitLoopOptions, type EmitBundle} from './emit.ts'
// Machine-readable assumption ledger: every trust premise behind a verdict, CLI check, or Lean export.
export {machineAssumptions, ruleOutAssumptions, type AssumptionLedger, type AssumptionLedgerSchema, type LeanAssumptionSummary, type MachineAssumptionsOptions, type RuleOutAssumptionInput, type TranslationBoundary, type UnprovedFnAssumption} from './assumptions.ts'
// Guard synthesis and rule repair (core/synth.ts): derive weakest linear guards via Fourier-Motzkin projection, verified by the kernel.
export {projectLinear, replaceFlag, repairRule, synthesizeGuard, synthesizeMachineGuard, type SynthesizeGuardOptions, type SynthesizeGuardResult, type TightWitness} from './synth.ts'
// Provable TypeScript runtime policy shields (core/shield.ts): multi-flag runtime gating, gdp-ts proof minting, red-team auditing, and trace export.
export {ShieldDenied, createShield, deserializeShieldState, redTeam, serializeShieldState, type PolicyShield, type PolicyShieldFor, type RedTeamFinding, type RedTeamReport, type SerializedShieldState, type ShieldDecision, type ShieldDecisionKind, type ShieldEvent, type ShieldOptions, type ShieldOptionsFor} from './shield.ts'
// Rule evolution (core/evolve.ts): semantic rule diffing and live-state migration safety proofs.
export {diffRules, proveMigration, type DiffDirectionVerdict, type DiffRelation, type DiffRulesOptions, type DiffRulesOptionsFor, type DiffRulesResult, type ProveMigrationOptions, type ProveMigrationResult} from './evolve.ts'
// Modular assume-guarantee compositional contracts (core/contracts.ts).
export {contract, proveContract, proveWithContracts, type ContractCertificate, type ContractInput, type ContractReadEnv, type ContractSpec, type MapWriteShape, type ProveWithContractsResult, type ReadonlyMapRef} from './contracts.ts'
// Relational tables, foreign keys, and grouped aggregates (core/tables.ts).
export {BuiltRelationalRule, RelationalRuleBuilder, TableDef, countBy, relationalRule, sumBy, table, type AggregateDef, type AggregateRef, type DecodedRow, type ForeignKeyDef, type RelationalRuntime, type TableAggBuilder, type TableMutation, type TableRef} from './tables.ts'
// Parameterized per-key liveness (core/keyed-live.ts).
export {leadsToForAll, proveLeadsToForAll, type ForAllLiveness, type KeyedHelpfulSpec, type KeyedLivenessSpec} from './keyed-live.ts'
// First-class quorum and threshold counting theories (core/quorum.ts).
export {proveQuorumPigeonhole, quorum, quorumTheory, type QuorumPolicyKind, type QuorumSpec, type QuorumTheory} from './quorum.ts'
// Rule hygiene audits and tight extremal bounds (core/inspect.ts).
export {auditMachine, auditRule, boundsOf, boundsOfMachine, type AlwaysTrueFlagFinding, type AuditOptions, type AuditReport, type BoundResult, type BoundWitness, type BoundsOptions, type BoundsReport, type DeadFlagFinding, type ShadowedArmFinding, type VacuousStepLawFinding} from './inspect.ts'
// Codebase-wide multi-rule conflict detection (core/conflicts.ts): schema, joint satisfiability, Owicki-Gries interference, decisions, and cross-rule dead flags.
export {checkConflicts, checkMachineConflicts, type CheckConflictsOptions, type ConflictReport, type CrossDeadFlagConflict, type DecisionConflict, type InterferenceConflict, type MachineEntry, type RuleEntry, type SatisfiabilityConflict, type SchemaConflict} from './conflicts.ts'

export {searchAsync, type SearchOptions, type SearchResult} from './machine.ts'
