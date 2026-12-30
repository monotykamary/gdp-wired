// Effect (the `effect` package, 3.x and 4.x) as a front end (`gdp-wired/effect`): a service whose make effect creates
// Refs and returns an object of methods, read as core/extract.ts reads a factory's object of functions
// (core/extract-shapes.ts). Each Ref (Ref, SynchronizedRef, SubscriptionRef, 4.x's TxRef) is a field of the state, each
// method an event, its success value `<method>_result`, a failure (Effect.fail, Effect.die, `yield* new E(...)`) the
// step's refusal, Clock.currentTimeMillis an input, a Semaphore of 1's withPermits(1) a lock; each method is one step
// (true where calls don't interleave). What is read and refused, with the reasons, is in
// skills/gdp-wired/references/writing-rules.md ("Effect services") and research/effect/README.md.
//
//   const x = extractEffect('./limiter.ts')   // a path or a URL; the service inferred; effect from the file's project
//   proveRule(x.rule!, [x.rule!.law('never below zero', ({tokens}) => tokens.atLeast(0))])
//
// {entry: 'make'} names the service, {effect} gives the module, {code, file} reads code in memory; the code-first form,
// extractEffect(code, {file, entry, effect}), stays. The check runs the code on that Effect: the service made, and each request run, by Effect.runSyncExit with a
// Clock fixed at the request's time (4.x's TestClock.setTime yields to its scheduler, which runSync can't), every Ref
// read after it. `conforms(rule, service)` runs a rule written by hand beside a running service; `fromSchema(schema)` is
// a Schema's kind.
import ts from 'typescript'
import * as dsl from './dsl.ts'
import type {Rule} from './dsl.ts'
import {type Law, type Rand, interpret, lcg, seeded} from './machine.ts'
import {allowed} from './watch.ts'
import {BudgetExpired, checkWorkEndpoint} from './wall.ts'
import {WatchdogExpired} from './search-watchdog.ts'
import * as I from './extract-ir.ts'
import {type DeclSpan, type EffectAtom, type Exec, type Path, Refusal, type Setup, type Source, type V, assertNoReservedHarness, bare as strip, beside, declSpanOf, impure, initEffectAtom, memberName, mergeEffectAtom, normalize, placed, refuse, shapeOf, sourceOf, text, where} from './extract-read.ts'
import {type FactoryOf, readFactory, setupOf} from './extract-shapes.ts'
import {type ExtractOptions, type Extraction, fromModel, namesOf} from './extract.ts'
import {check, sandbox} from './extract-check.ts'
import {Parts, type ScheduleRule, readSchedule, replaySchedule, scheduleConforms, scheduleRule} from './effect-schedule.ts'
import {asRule, lift} from './system.ts'
import {attachSource, inheritSource, rememberNative} from './source-check.ts'
import {type Prim, rewritePrims} from './effect-prims.ts'
export {minimizeRun, minimizeRunDetailed, proveRule, proveSteps} from './dsl.ts'
export {jitterRun, replaySchedule, scheduleConforms, stepper} from './effect-schedule.ts'
export {primitiveConforms, primitiveLaws, primitiveRule} from './effect-prims.ts'

// eslint-disable-next-line @typescript-eslint/no-explicit-any
type Mod = Record<string, any>
export type EffectOptions = Omit<ExtractOptions, 'entry'> & {
  // The service: its make effect's name (`make`, a Layer, an Effect.Service class, `Tag.make`); by default the one the
  // file has.
  entry?: string,
  // The `effect` package the code is written for: the check runs the code on it. By default the one the file imports
  // (its project's node_modules).
  effect?: Mod,
  // Other modules the code imports, for the check (by their specifier).
  modules?: Record<string, unknown>,
  // Calls from many fibers at once: a method that runs several transactions (or Ref operations) is one step per
  // transaction, the fibers interleaving them (core/system.ts's lift: each fiber's place and locals its own, the Refs
  // shared). By default on where the service uses transactions (STM, TRef, TxRef, Effect.tx) and a method spans several.
  fibers?: boolean,
  // (core/effect-prims.ts's: the Refs that are each fiber's own under many fibers, as a method's carried values are)
  perFiber?: string[],
  // (a queue's capacity given by a parameter of the make: the primitives' own rules, proven for every capacity)
  capacityParam?: boolean,
}
const REFS = new Set(['Ref', 'SynchronizedRef', 'SubscriptionRef', 'TxRef', 'TRef']), MAKES = ['make', 'makeUnsafe', 'unsafeMake']
// (Effect's RateLimiter: 3.x's gives its permits back on a fiber of its own, forked into the make effect's scope, on
// timers; 4.x's (effect/persistence) keeps its counters in a store every user of it shares)
const RATE = 'a RateLimiter (not modelled: 3.x\'s gives its permits back on timers of a fiber forked into the scope, 4.x\'s keeps its counters in a store shared by its every user): write the window in Refs read with Clock.currentTimeMillis, or a rule by hand beside it (conforms)'
const STM = (api: string) => `${api} (of STM: gen, commit, succeed, sync, void, fail, die, check and retry are read)`, MATCH = (x: string) => `${x}: a matcher (write the dispatch as a switch on _tag, or ifs)`
// The Effect line the file is read for (4.x unless the project's effect is 3.x), and the policies its methods retry or
// repeat with, each read into its schedule's rule.
let V4 = true
export type MethodSchedule = {at: string, use: 'retry' | 'repeat', source: string, rule: ScheduleRule}
let found: MethodSchedule[] = []
const SLEPT = '$slept'
// Where on a path the step has changed a Ref so far (a condition in the heap, so merges and helpers carry it).
const CHANGED = '$changed'
const changedOn = (p: Path, k = CHANGED): I.B => { const o = p.heap.get(k); return o?.k === 'alias' && o.to.t === 'bool' ? o.to.e : I.F }
// Inside a transaction (STM.gen, STM.commit, 4.x's Effect.tx), the writes made before it: what a failure there keeps
// (the transaction's own are rolled back).
const OUTER = '$outer', flagged = (b: I.B) => ({k: 'alias', to: {t: 'bool', e: b}}) as never
const changedExpr = (e: {op: string, c?: I.B, a?: unknown, b?: unknown}, ce: object): I.B =>
  I.same(e, ce) ? I.F : (e.op === 'ite' || e.op === 'kite') && e.c ? I.bite(e.c, changedExpr(e.a as never, ce), changedExpr(e.b as never, ce)) : I.T
const changedOf = (v: V, c: V): I.B => (v.t === 'phi' ? I.bite(v.c, changedOf(v.a, c), changedOf(v.b, c)) : v.t === 'ref' && c.t === 'ref' && v.id === c.id ? I.F
  : (v.t === 'num' || v.t === 'bool' || v.t === 'str' || v.t === 'choice') && v.t === c.t ? changedExpr(v.e as never, (c as unknown as {e: object}).e) : I.T)

// --- the reader -----------------------------------------------------------------------------------------------------
// The module of Effect a name is (Ref for `import * as Ref from 'effect/Ref'`, `import {Ref} from 'effect'`, or `E.Ref`
// of `import * as E from 'effect'`), with the member read of it: 'Ref.get'.
function apiOf(s: Setup, e: ts.Expression): string | undefined {
  e = strip(e)
  if (!ts.isPropertyAccessExpression(e)) return undefined
  const mod = (x: ts.Expression): string | undefined => {
    x = strip(x)
    if (ts.isPropertyAccessExpression(x)) return mod(x.expression) === '' ? memberName(x.name) : undefined
    let d: ts.Node | undefined = ts.isIdentifier(x) ? s.checker.getSymbolAtLocation(x)?.declarations?.[0] : undefined
    const spec = (() => { let n = d; while (n && !ts.isImportDeclaration(n)) n = n.parent; return n && ts.isStringLiteral(n.moduleSpecifier) ? n.moduleSpecifier.text : undefined })()
    if (d && ts.isNamespaceImport(d)) return spec === 'effect' ? '' : spec?.match(/^effect\/(\w+)$/)?.[1]
    return d && ts.isImportSpecifier(d) && spec === 'effect' ? (d = d.propertyName ?? d.name, (d as ts.Identifier).text) : undefined
  }
  const m = mod(e.expression)
  return m ? `${m}.${memberName(e.name)}` : undefined
}
const callOf = (s: Setup, e: ts.Expression) => (e = strip(e), ts.isCallExpression(e) ? apiOf(s, e.expression) : undefined)
// A function a service writes: Effect.fn('name')(function* ...), Effect.fn(function* ...), Effect.fnUntraced(...), an
// arrow or a function.
function fnOf(s: Setup, e: ts.Expression): ts.FunctionLikeDeclaration | undefined {
  e = strip(e)
  if (ts.isArrowFunction(e) || ts.isFunctionExpression(e)) return e
  const head = ts.isCallExpression(e) ? (ts.isCallExpression(e.expression) ? callOf(s, e.expression) : apiOf(s, e.expression)) : undefined
  if (!ts.isCallExpression(e) || (head !== 'Effect.fn' && head !== 'Effect.fnUntraced')) return undefined
  const g = e.arguments[0] && strip(e.arguments[0])
  if (!g || !ts.isFunctionExpression(g) || !g.asteriskToken) return undefined
  if (e.arguments.length > 1) refuse(e.arguments[1]!, `${head} with combinators after its body (their effects aren't read)`)
  return g
}
const genOf = (s: Setup, e: ts.Expression, which = 'Effect.gen'): ts.FunctionExpression | undefined => {
  if (callOf(s, e) !== which) return undefined
  const args = (strip(e) as ts.CallExpression).arguments, g = args.at(-1)
  if (args.length !== 1) refuse(e, `${which} with a this (a generator of one function is read)`)
  return g && ts.isFunctionExpression(g) && g.asteriskToken ? g : refuse(e, `${which} of other than a function*`)
}
// A type's type argument: Ref<A>'s A, Effect<A, E, R>'s A, Generator<Y, R, N>'s R.
const argOf = (s: Setup, t: ts.Type, i: number): ts.Type | undefined => (t.aliasTypeArguments ?? (t.flags & ts.TypeFlags.Object ? s.checker.getTypeArguments(t as ts.TypeReference) : undefined))?.[i]
const lastReturn = (b: ts.Node | undefined) => { const st = b && ts.isBlock(b) ? b.statements.at(-1) : undefined; return st && ts.isReturnStatement(st) ? st.expression : b && !ts.isBlock(b) ? b as ts.Expression : undefined }

// Per-extraction atomicity tracker populated directly by the reader as each method is symbolically executed.
type AtomTracker = {
  pass: 'first' | 'final'
  mutableClosure: Map<string, ts.Node>
  methods: Map<string, EffectAtom>
  failAtoms: Map<string, EffectAtom>
  currentMethod?: string
  syncSeq: number
}
const makeAtomTracker = (): AtomTracker => ({pass: 'first', mutableClosure: new Map(), methods: new Map(), failAtoms: new Map(), syncSeq: 0})
const addUniqueStr = (xs: string[], x: string): string[] => (xs.includes(x) ? xs : [...xs, x])
const addUniqueNode = (xs: ts.Node[], x: ts.Node): ts.Node[] => (xs.includes(x) ? xs : [...xs, x])
const bumpTopScope = (scopeOps: number[]): number[] => {
  if (!scopeOps.length) return scopeOps
  const next = [...scopeOps]
  next[next.length - 1] = next[next.length - 1]! + 1
  return next
}

// The service's make: the generator whose statements make the Refs and return the object, its params, and how the check
// makes the service (by calling the entry, or the effect captured where it is written).
function factoryOf(s: Setup, entry: string, tracker?: AtomTracker): FactoryOf {
  const [name, member] = entry.split('.'), NO = 'no make effect (an Effect.gen, a function returning one, Effect.fn, or Layer.effect of one)'
  let decl: ts.Node | undefined
  for (const st of s.sf.statements) {
    if ((ts.isFunctionDeclaration(st) || ts.isClassDeclaration(st)) && st.name?.text === name) decl = st
    if (ts.isVariableStatement(st)) for (const d of st.declarationList.declarations) if (ts.isIdentifier(d.name) && d.name.text === name) decl = d
  }
  if (!decl) return refuse(s.sf.statements[0] ?? s.sf, `no ${name} in the file`)
  const spans: DeclSpan[] = []
  const pushSpan = (sp: DeclSpan) => { if (!spans.some(x => x.file === sp.file && x.start === sp.start && x.end === sp.end)) spans.push(sp) }
  const addSpan = (n: ts.Node) => pushSpan(declSpanOf(s.sf, n))
  // The make effect as written (a class's option or static member, a variable's value), through Layer.effect and names.
  let e: ts.Expression | undefined, at: ts.Node = decl
  if (ts.isClassDeclaration(decl)) {
    const opts = member ? undefined : decl.heritageClauses?.[0]?.types[0]?.expression, o = opts && ts.isCallExpression(opts) && opts.arguments[1] ? strip(opts.arguments[1]) : undefined
    const prop = member ? decl.members.find(x => (ts.isPropertyDeclaration(x) || ts.isMethodDeclaration(x)) && memberName(x.name) === member) : o && ts.isObjectLiteralExpression(o) ? o.properties.find(p => ts.isPropertyAssignment(p) && ['make', 'effect', 'scoped'].includes(memberName(p.name))) : undefined
    if (member) {
      if (prop) pushSpan({file: s.sf.fileName, start: prop.getStart(s.sf), end: prop.end})
    } else addSpan(decl)
    if (prop && ts.isMethodDeclaration(prop)) return fromFunction(prop)
    e = (prop as ts.PropertyDeclaration | ts.PropertyAssignment | undefined)?.initializer
  } else {
    addSpan(decl)
    if (ts.isVariableDeclaration(decl)) e = decl.initializer
    else if (ts.isFunctionDeclaration(decl)) return fromFunction(decl)
  }
  for (let i = 0; e && i < 8; i++) {
    e = strip(e)
    const api = callOf(s, e), d = ts.isIdentifier(e) ? s.checker.getSymbolAtLocation(e)?.valueDeclaration : undefined
    if ((api === 'Layer.effect' || api === 'Layer.scoped') && ts.isCallExpression(e)) e = e.arguments[1]
    else if (d && ts.isVariableDeclaration(d) && d.getSourceFile() === s.sf) { e = d.initializer; at = d; addSpan(d) } else break
  }
  if (!e) return refuse(at, `${entry}: ${NO}`)
  const gen = genOf(s, e), f = gen ? undefined : fnOf(s, e)
  if (gen) return made(gen, [], e)
  if (f && ts.isFunctionExpression(f) && f.asteriskToken) return made(f, f.parameters)
  return f ? fromFunction(f) : refuse(e, `${entry}: ${text(e)} is ${NO.replace('no make effect', 'no make effect the reader reads')}`)

  function fromFunction(f: ts.FunctionLikeDeclaration): FactoryOf {
    const r = lastReturn(f.body), g = r && genOf(s, r)
    if (!g || (ts.isBlock(f.body!) && f.body.statements.length > 1)) return refuse(f, `${entry} returns no Effect.gen (a function whose body is the make effect is read)`)
    return made(g, f.parameters)
  }
  // The make effect at `capture` (a value, not a function): captured where the code makes it, so the check runs it.
  function made(fn: ts.FunctionExpression, params: readonly ts.ParameterDeclaration[], capture?: ts.Expression): FactoryOf {
    let o = lastReturn(fn.body) && strip(lastReturn(fn.body)!)
    if (o && ts.isCallExpression(o) && ts.isPropertyAccessExpression(o.expression) && memberName(o.expression.name) === 'of' && o.arguments.length === 1) o = strip(o.arguments[0]!)
    if (!o || !ts.isObjectLiteralExpression(o)) return refuse(fn, `${entry}'s make effect returns no object of methods (\`return {...}\` or \`return Tag.of({...})\`)`)
    const refs = new Map<string, string>(), locks = new Set<ts.Node>(), effects = new Map<ts.Node, ts.Expression>()
    s.effect = hook(s, refs, locks, effects, tracker)
    if (tracker) {
      s.onStateAccess = (fieldName, _kind, p, node) => {
        if (tracker.pass !== 'final' || !p.atom || !tracker.mutableClosure.has(fieldName)) return p
        const a = p.atom
        if (a.txDepth > 0) refuse(node, `${fieldName}: closure state cannot be used inside a transaction (only TxRef and TRef participate in a transaction)`)
        const epoch = `${a.yieldEpoch}:${a.syncId}`
        const touchedState = addUniqueStr(a.touchedState, fieldName)
        const closureStateTouched = addUniqueStr(a.closureStateTouched, fieldName)
        if (a.lastClosureEpoch === epoch) return {...p, atom: {...a, touchedState, closureStateTouched}}
        const inAtomic = a.txDepth > 0 || a.locks.length > 0
        return {
          ...p,
          atom: {
            ...a,
            units: inAtomic ? a.units : a.units + 1,
            rawStateOps: a.rawStateOps + 1,
            unlockedStateOps: inAtomic ? a.unlockedStateOps : a.unlockedStateOps + 1,
            stateAfterSleptClock: a.stateAfterSleptClock || a.sleptAfterClock,
            touchedState,
            closureStateTouched,
            lastClosureEpoch: epoch,
            closureMultiStep: a.closureMultiStep || (!inAtomic && a.lastClosureEpoch !== undefined),
            scopeOps: inAtomic ? bumpTopScope(a.scopeOps) : a.scopeOps,
          },
        }
      }
    }
    s.notes.add(`${entry} is an Effect service: its state is its Refs, each method an event, a failure the step's refusal; each method is one step, which holds where calls don't interleave (one at a time, or under a Semaphore of 1)`)
    const R = 'require("gdp-wired:effect")', run = (f: string) => `{ const f = ${f}; return __R.run(typeof f === 'function' ? f(...args) : f, __gdp_clock(), __gdp_observe_clock) }`
    return {
      fn, params, obj: o, declSpans: spans,
      ...(tracker ? {
        initAtom: initEffectAtom,
        onFields: (fields, written, first) => {
          tracker.pass = first ? 'first' : 'final'
          if (!first) {
            tracker.methods.clear(); tracker.failAtoms.clear(); tracker.mutableClosure.clear(); tracker.currentMethod = undefined
            for (const fl of fields) if (!refs.has(fl.name) && ((!fl.param && !fl.isConst) || written.has(fl.name))) tracker.mutableClosure.set(fl.name, fl.node)
          }
        },
        beginMethod: mName => { if (tracker.pass === 'final') tracker.currentMethod = mName },
        endMethod: (mName, atoms) => {
          if (tracker.pass !== 'final') return
          let acc = tracker.failAtoms.get(mName)
          for (const a of atoms) acc = mergeEffectAtom(acc, a)
          tracker.methods.set(mName, acc ?? initEffectAtom())
          tracker.currentMethod = undefined
        },
      } : {}),
      decl: d => {
        const init = d.initializer && strip(d.initializer), id = (d.name as ts.Identifier).text
        if (!init) return undefined
        if (fnOf(s, init)) return 'helper'
        const call = ts.isYieldExpression(init) && init.expression ? strip(init.expression) : init, api = callOf(s, call) ?? '', [m = '', op = ''] = api.split('.')
        if (REFS.has(m) && MAKES.includes(op)) {
          const start = (call as ts.CallExpression).arguments[0] ?? refuse(call, `${api}() with no start`)
          const t = argOf(s, s.checker.getTypeAtLocation(d.name), 0) ?? refuse(d, `${text(d)}: no type for the Ref's value`)
          refs.set(id, m)
          return {shape: shapeOf(t, s.checker, d), init: start}
        }
        if (m === 'STM') return refuse(d, STM(api))
        if (m === 'RateLimiter' || /\bRateLimiter\b/.test(call.getText())) return refuse(d, RATE)
        if (m === 'Semaphore' || /^Effect\.(unsafeM|m)akeSemaphore$/.test(api)) {
          const n = (call as ts.CallExpression).arguments[0]
          if (!n || !ts.isNumericLiteral(n) || n.text !== '1') return refuse(d, `${text(d)}: a Semaphore of other than 1 permit (one of 1 is read as a lock)`)
          locks.add(d); return 'helper'
        }
        if (ts.isYieldExpression(init)) return refuse(d, `${id}: ${text(init)} run while the service is made (its value comes from outside the Refs read)`)
        // An effect the service keeps (`const next = Ref.modify(...)`): made again, and run, where a method yields it.
        if (s.checker.getTypeAtLocation(d.name).getSymbol()?.getName() === 'Effect') { effects.set(d, init); return 'helper' }
        return undefined
      },
      fnOf: x => fnOf(s, x),
      result: f => { const t = s.checker.getReturnTypeOfSignature(s.checker.getSignatureFromDeclaration(f)!); return argOf(s, t, f.asteriskToken ? 1 : 0) ?? refuse(f, `${text(f)}: no type for its result (${s.checker.typeToString(t)})`) },
      run: (_, v, at2, p) => (v.t === 'eff' ? v.run(p) : refuse(at2, `${text(at2)} returns a ${v.t} where a method returns an effect`)),
      get: n => (refs.has(n) ? `${n}: ${R}.get(${JSON.stringify(refs.get(n))}, ${n})` : undefined),
      set: n => (refs.has(n) ? `${R}.set(${JSON.stringify(refs.get(n))}, ${n}, __s.${n});` : undefined),
      calls: `const __R = ${R}; __gdp.$new = function (...args) ${run(capture ? 'globalThis.__gdpMake' : `__gdp[${JSON.stringify(entry)}]`)}; __gdp.$method = function (name, args) ${run('this[name]')}; __gdp.$get = function () { return this.__gdpGet() }; __gdp.$at = function (fields, args) { const o = __gdp.$new(...args); o.__gdpSet(fields); return o }`,
      ...(capture ? {extra: [[capture.getStart(), '(globalThis.__gdpMake = '], [capture.end, ')']] as [number, string][]} : {}),
      start: [[CHANGED, {k: 'alias', to: {t: 'bool', e: I.F}}]],
    }
  }
}

// Effect's expressions in a step: yield* runs an effect; Ref's, Effect's and Clock's calls make one (an `eff` value, run
// where it is yielded, so a helper or a branch may make it and another place run it).
const LOGS = new Set(['log', 'logTrace', 'logDebug', 'logInfo', 'logWarning', 'logError', 'logFatal', 'annotateCurrentSpan']), FAILS = new Set(['fail', 'failSync', 'die', 'dieMessage'])
const ANNOTATIONS = new Set(['Effect.withSpan', 'Effect.withLogSpan', 'Effect.annotateLogs', 'Effect.annotateSpans'])
// What a Ref operation answers: the value before, the value after, or nothing; and whether it takes a value or a function.
const ANSWERS: Record<string, 'old' | 'new' | 'none'> = {get: 'old', set: 'none', getAndSet: 'old', setAndGet: 'new', update: 'none', updateAndGet: 'new', getAndUpdate: 'old', modify: 'none'}
function hook(s: Setup, refs: Map<string, string>, locks: Set<ts.Node>, effects: Map<ts.Node, ts.Expression>, tracker?: AtomTracker) {
  const eff = (run: (p: Path) => [V, Path]): V => ({t: 'eff', run}), undef: V = {t: 'undef'}
  const lockOf = (x: ts.Expression | undefined): ts.Node | undefined => { const d = x && ts.isIdentifier(x) ? s.checker.getSymbolAtLocation(x)?.valueDeclaration : undefined; return d && locks.has(d) ? d : undefined }
  const mapAtom = (p: Path, f: (a: EffectAtom) => EffectAtom): Path => (p.atom ? {...p, atom: f(p.atom)} : p)
  const recordRefOp = (p: Path, refName: string): Path => mapAtom(p, a => {
    const inAtomic = a.txDepth > 0 || a.locks.length > 0
    return {
      ...a,
      units: inAtomic ? a.units : a.units + 1,
      rawStateOps: a.rawStateOps + 1,
      unlockedStateOps: inAtomic ? a.unlockedStateOps : a.unlockedStateOps + 1,
      stateAfterSleptClock: a.stateAfterSleptClock || a.sleptAfterClock,
      touchedState: addUniqueStr(a.touchedState, refName),
      scopeOps: inAtomic ? bumpTopScope(a.scopeOps) : a.scopeOps,
    }
  })
  const enterTx = (p: Path): Path => mapAtom(p, a => ({
    ...a,
    txDepth: a.txDepth + 1,
    scopeOps: a.txDepth === 0 && a.locks.length === 0 ? [...a.scopeOps, 0] : a.scopeOps,
  }))
  const exitTx = (p: Path): Path => mapAtom(p, a => {
    const txDepth = Math.max(0, a.txDepth - 1)
    if (txDepth > 0 || a.locks.length > 0) return {...a, txDepth}
    const innerOps = a.scopeOps.at(-1) ?? 0
    return {...a, txDepth, scopeOps: a.scopeOps.slice(0, -1), units: innerOps > 0 ? a.units + 1 : a.units}
  })
  const enterLock = (p: Path, lock: ts.Node): Path => mapAtom(p, a => ({
    ...a,
    locks: [...a.locks, lock],
    scopeOps: a.txDepth === 0 && a.locks.length === 0 ? [...a.scopeOps, 0] : a.scopeOps,
  }))
  const exitLock = (p: Path, lock: ts.Node): Path => mapAtom(p, a => {
    const nextLocks = a.locks.length ? a.locks.slice(0, -1) : []
    if (a.txDepth > 0 || nextLocks.length > 0) return {...a, locks: nextLocks}
    const innerOps = a.scopeOps.at(-1) ?? 0
    return {
      ...a,
      locks: nextLocks,
      scopeOps: a.scopeOps.slice(0, -1),
      units: innerOps > 0 ? a.units + 1 : a.units,
      locksUsed: innerOps > 0 ? addUniqueNode(a.locksUsed, lock) : a.locksUsed,
      multiOpLocks: innerOps >= 2 ? addUniqueNode(a.multiOpLocks, lock) : a.multiOpLocks,
    }
  })
  const enterSync = (p: Path): Path => mapAtom(p, a => ({...a, syncDepth: a.syncDepth + 1, syncId: tracker ? ++tracker.syncSeq : a.syncId + 1}))
  const exitSync = (p: Path): Path => mapAtom(p, a => ({...a, syncDepth: Math.max(0, a.syncDepth - 1)}))
  const bumpYield = (p: Path): Path => mapAtom(p, a => ({...a, yieldEpoch: a.yieldEpoch + 1}))
  const locked = (lock: ts.Node, inner: V, at: ts.Node): V => (inner.t !== 'eff' ? refuse(at, `${text(at)}: a lock of other than an effect`) : eff(q => {
    const [v, q2] = inner.run(enterLock(q, lock))
    return [v, exitLock(q2, lock)]
  }))
  // An error made of pure values: `new E({...})` of a class (an error class has no effects), or a plain value.
  const effectful = (x: ts.Expression) => (x = strip(x), ts.isNewExpression(x) && ts.isIdentifier(x.expression) ? (x.arguments ?? []).some(impure) : impure(x))
  // A failure: the step refused where it is reached; where a Ref has been changed on the path, the Ref keeps it.
  const fail = (ex: Exec, at: ts.Node, q: Path, when: I.B = I.T): [V, Path] => {
    const kept = q.heap.has(OUTER) ? changedOn(q, OUTER) : changedOn(q), at2 = {...q, pc: [...q.pc, when]}
    if (!ex.known(at2, I.not(kept))) refuse(at, `fails after writing ${q.wrote.join(', ')}${q.heap.has(OUTER) ? ' before the transaction' : ''}: a Ref keeps what was written (a rule's refusal leaves the state as it was)`)
    if (tracker?.pass === 'final' && tracker.currentMethod && at2.atom && ex.feasible(at2)) {
      tracker.failAtoms.set(tracker.currentMethod, mergeEffectAtom(tracker.failAtoms.get(tracker.currentMethod), at2.atom)!)
    }
    ex.throws.push({pc: at2.pc})
    return [undef, {...q, pc: [...q.pc, I.not(when)]}]
  }
  // A transaction: its writes kept where it succeeds, rolled back where it fails or waits (one inside another joins it).
  const tx = (inner: V, at: ts.Node): V => (inner.t !== 'eff' ? refuse(at, `${text(at)}: a transaction of other than an effect`) : eff(q => {
    if (q.heap.has(OUTER)) return inner.run(q)
    const [v, q2] = inner.run(enterTx({...q, heap: new Map(q.heap).set(OUTER, flagged(changedOn(q))).set(CHANGED, flagged(I.F))}))
    const heap = new Map(q2.heap).set(CHANGED, flagged(I.or(changedOn(q2, OUTER), changedOn(q2))))
    heap.delete(OUTER)
    return [v, exitTx({...q2, heap})]
  }))
  // A transaction that waits (STM.check of false, STM.retry, 4.x's Effect.txRetry): the request isn't taken until a TRef it
  // read changes, a refusal in the rule.
  const waits = (ex: Exec, at: ts.Node, q: Path, when: I.B = I.T): [V, Path] => {
    if (!q.heap.has(OUTER)) refuse(at, `${text(at)} outside a transaction`)
    s.notes.add('a transaction that waits (STM.check, STM.retry, Effect.txRetry) is not taken until a TRef it read changes: the rule refuses the request (it is taken later as a new one)')
    return fail(ex, at, q, when)
  }
  // A function's body run on a path, with the locals where it was made.
  const body = (ex: Exec, f: ts.FunctionLikeDeclaration, at: ts.Node, locals: Map<string, V>, args: V[] = []) => eff(q => ex.inline({decl: f}, args, at, q, locals))
  return (ex: Exec, e: ts.Expression, p: Path): [V, Path] | undefined => {
    if (ts.isYieldExpression(e)) {
      if (!e.asteriskToken || !e.expression) return refuse(e, 'yield without * (Effect.gen runs an effect with yield*)')
      const x = strip(e.expression)
      // A yielded error (Schema.TaggedError, Data.TaggedError): its failure.
      if (ts.isNewExpression(x)) return effectful(x) ? refuse(x, `${text(x)}: an error made with effects`) : fail(ex, x, p)
      const [v, q] = ex.ev(x, p)
      if (v.t !== 'eff') return refuse(x, `yield* of ${text(x)}, not an effect the reader runs (a ${v.t})`)
      const [v2, q2] = v.run(q)
      return [v2, bumpYield(q2)]
    }
    if (ts.isIdentifier(e)) {
      const d = s.checker.getSymbolAtLocation(e)?.valueDeclaration, init = d && effects.get(d)
      if (!init) return undefined
      const [v, q] = ex.ev(init, {...p, locals: new Map()})
      return [v, {...q, locals: p.locals}]
    }
    if (ts.isPropertyAccessExpression(e)) {
      const api = apiOf(s, e)
      if (api === 'Effect.void' || api === 'Effect.unit' || api === 'STM.void' || api === 'STM.unit') return [eff(q => [undef, q]), p]
      if (api === 'Effect.txRetry' || api === 'STM.retry') return [eff(q => waits(ex, e, q)), p]
      if (api === 'Effect.yieldNow') return [eff(q => [undef, mapAtom(q, a => ({...a, sleptAfterClock: a.sleptAfterClock || a.sawClock, yieldEpoch: a.yieldEpoch + 1}))]), p]
      if (api === 'Clock.currentTimeMillis') return [eff(q => {
        if (q.heap.has(SLEPT)) refuse(e, 'the clock read after a repeat that waits (the time has moved on by its delays)')
        const [v, q2] = ex.now(e, q)
        return [v, mapAtom(q2, a => ({...a, sawClock: true}))]
      }), p]
      if (api?.startsWith('Clock.')) return refuse(e, `${api} (Clock.currentTimeMillis is read, as an input)`)
      if (!api && ['_tag', 'value'].includes(memberName(e.name)) && /^Option<|^(Some|None)</.test(s.checker.typeToString(s.checker.getTypeAtLocation(e.expression)))) return refuse(e, `${text(e)}: an Option's ${memberName(e.name)} (Option.isSome, isNone, getOrElse and getOrUndefined are read)`)
      if (api && /^(Random|DateTime|Crypto|Console|Config|FileSystem)\./.test(api) && ts.isYieldExpression(e.parent)) return refuse(e, `${api}: an answer from outside the Refs read (Clock.currentTimeMillis is the one read, as an input)`)
      return undefined
    }
    if (!ts.isCallExpression(e)) return undefined
    const callee = strip(e.expression), api = apiOf(s, callee), [m = '', op = ''] = api?.split('.') ?? [], one = e.arguments[0]
    // A lock: sem.withPermit(effect), sem.withPermits(1)(effect), Semaphore.withPermits(sem, 1)(effect).
    if (ts.isPropertyAccessExpression(callee) && memberName(callee.name) === 'withPermit' && e.arguments.length === 1) {
      const lock = lockOf(callee.expression)
      if (lock) { const [v, q] = ex.ev(one!, p); return [locked(lock, v, e), q] }
    }
    if (ts.isCallExpression(callee) && e.arguments.length === 1) {
      const inner = strip(callee.expression), n = callee.arguments.at(-1)
      const lock = ts.isPropertyAccessExpression(inner) && memberName(inner.name) === 'withPermits' ? (lockOf(inner.expression) ?? (apiOf(s, inner) === 'Semaphore.withPermits' ? lockOf(callee.arguments[0]) : undefined)) : undefined
      if (lock) {
        if (!n || !ts.isNumericLiteral(n) || n.text !== '1') return refuse(e, 'withPermits of other than 1 (a Semaphore of 1 is a lock; more permits let calls interleave)')
        const [v, q] = ex.ev(one!, p)
        return [locked(lock, v, e), q]
      }
    }
    // x.pipe(...): only annotations (a span, a log annotation) are read through.
    if (ts.isPropertyAccessExpression(callee) && memberName(callee.name) === 'pipe' && !api) {
      const head = strip(callee.expression)
      if (e.arguments.length === 1 && apiOf(s, e.arguments[0]!) === 'STM.commit') { const [v, q] = ex.ev(head, p); return [tx(v, head), q] }
      if (callOf(s, head)?.startsWith('Match.')) return refuse(head, MATCH(text(head)))
      let [v, q] = ex.ev(callee.expression, p)
      for (const a of e.arguments) {
        const c = callOf(s, a) ?? ''
        if (ANNOTATIONS.has(c)) continue
        if ((c === 'Effect.retry' || c === 'Effect.repeat') && (strip(a) as ts.CallExpression).arguments.length === 1) { v = scheduled(ex, c, v, (strip(a) as ts.CallExpression).arguments[0]!, e); continue }
        return refuse(a, `${text(a)} in a pipe (a combinator's effect isn't read: write the step in Effect.gen)`)
      }
      return [v, q]
    }
    // A helper of the same files written with Effect.fn: its body run where it is yielded.
    if (ts.isIdentifier(callee)) {
      const d = s.checker.getSymbolAtLocation(callee)?.valueDeclaration
      const f = d && ts.isVariableDeclaration(d) && d.initializer && s.ours(d.getSourceFile()) ? fnOf(s, d.initializer) : undefined
      if (!f?.asteriskToken) return undefined
      const [args, q] = ex.args(e.arguments, p)
      return [body(ex, f, e, new Map(), args), q]
    }
    if (REFS.has(m)) return refOp(ex, e, m, op, p)
    if ((api === 'Effect.retry' || api === 'Effect.repeat') && e.arguments.length === 2) { const [v, q] = ex.ev(one!, p); return [scheduled(ex, api, v, e.arguments[1]!, e), q] }
    if (api === 'Effect.tx' || api === 'STM.commit') { const [v, q] = ex.ev(one ?? refuse(e, `${api}()`), p); return [tx(v, e), q] }
    if (m === 'STM') {
      if (op === 'gen') return [tx(body(ex, genOf(s, e, 'STM.gen')!, e, p.locals), e), p]
      if (op === 'check') {
        const f = one && fnOf(s, one)
        if (!f || f.parameters.length || ts.isBlock(f.body!)) return refuse(e, 'STM.check of other than () => condition written here')
        return [eff(q => { const [c, q1] = ex.ev(f.body as ts.Expression, q); return c.t === 'bool' ? waits(ex, e, q1, I.not(c.e)) : refuse(e, `STM.check of other than a condition (${c.t})`) }), p]
      }
      if (!['succeed', 'sync', 'fail', 'failSync', 'die', 'dieMessage'].includes(op)) return refuse(e, STM(api!))
    }
    if (m === 'Effect' || m === 'STM') {
      if (op === 'gen') return [body(ex, genOf(s, e)!, e, p.locals), p]
      if (op === 'succeed') { const [v, q] = ex.ev(one ?? refuse(e, 'Effect.succeed()'), p); return [eff(r => [v, r]), q] }
      if (op === 'sync') {
        const fn = fnOf(s, one ?? refuse(e, 'Effect.sync()')) ?? refuse(e, 'Effect.sync of other than a function written here')
        const syncLocals = p.locals
        return [eff(q => { const [v, q2] = ex.inline({decl: fn}, [], e, enterSync(q), syncLocals); return [v, exitSync(q2)] }), p]
      }
      if (FAILS.has(op)) return e.arguments.some(effectful) ? refuse(e, `Effect.${op} of a value that has effects`) : [eff(q => fail(ex, e, q)), p]
      if (op === 'sleep') {
        if (e.arguments.some(impure)) return refuse(e, 'Effect.sleep of a value that has effects')
        return [eff(q => [undef, mapAtom({...q, heap: new Map(q.heap).set(SLEPT, flagged(I.T))}, a => ({...a, sleptAfterClock: a.sleptAfterClock || a.sawClock, yieldEpoch: a.yieldEpoch + 1}))]), p]
      }
      if (LOGS.has(op)) {
        if (e.arguments.some(impure)) return refuse(e, `Effect.${op} of values that have effects`)
        s.notes.add('Effect.log and span annotations are left out (they write nothing the rule keeps)')
        return [eff(q => [undef, q]), p]
      }
      if (m === 'STM') return refuse(e, STM(api!))
      return refuse(e, op === 'fn' || op === 'fnUntraced' ? `Effect.${op} as a value inside a step (a method or a helper of the service is read)` : `Effect.${op} (Effect.gen, Effect.fn bodies, succeed, sync, fail, die, void and log are read; the effect of ${op} isn't)`)
    }
    if (m === 'Match') return refuse(e, MATCH(api!))
    if (m === 'Option') return option(ex, e, op, p)
    if (m === 'RateLimiter') return refuse(e, RATE)
    if (m === 'Queue') return refuse(e, `${api}: a Queue other than one the service's make effect makes (yield* Queue.bounded(n), dropping, sliding, unbounded or make, read as its model)`)
    if (m === 'TRef') return refuse(e, `${api} (a TRef the service's make effect makes is read: get, set, update, modify and their variants)`)
    if (m === 'Semaphore') return refuse(e, `${api} (a Semaphore of 1 made by the service, as a lock, is read)`)
    return undefined
  }
  // Effect.retry / Effect.repeat of an effect read here, with a schedule (or {times, schedule, while, until}). The
  // policy is read into its schedule's rule (its laws proven on their own: x.schedules). The effect is what the service
  // does to its Refs, so each attempt of a retry fails as the first did (a failure leaves the Refs as they were, and the
  // attempts read nothing else that moves): the step is the effect's, the policy's delays passing only on the way to the
  // failure. A repeat runs it again as many times as the policy goes on, counted by running the policy's rule.
  function scheduled(ex: Exec, api: string, v: V, policy: ts.Expression, at: ts.CallExpression): V {
    const use = api === 'Effect.retry' ? 'retry' : 'repeat', pol = strip(policy)
    if (v.t !== 'eff') return refuse(at, `${api} of other than an effect`)
    let sched: ts.Expression | undefined, times: number | undefined
    if (ts.isObjectLiteralExpression(pol)) {
      for (const pr of pol.properties) {
        const k = ts.isPropertyAssignment(pr) ? memberName(pr.name) : ''
        if (k === 'schedule') sched = (pr as ts.PropertyAssignment).initializer
        else if (k === 'times') { const n = strip((pr as ts.PropertyAssignment).initializer); times = ts.isNumericLiteral(n) ? Number(n.text) : refuse(n, `${use}'s times of other than a number written here`) }
        else if ((k === 'while' || k === 'until') && use === 'retry') s.notes.add(`${use}'s ${k} reads the error: each attempt fails with the same one, so it decides only how many attempts are made`)
        else return refuse(pr, `${use}'s ${text(pr)} (schedule, times${use === 'retry' ? ', while and until' : ''} are read)`)
      }
    } else sched = pol
    const outer = (n: ts.Node): never => refuse(n, `${text(n)}: a ${use} policy reading the service's params (one written with literals and consts is read: the check runs it)`)
    const P = new Parts(), base = sched ? readSchedule(sched, {api: x => apiOf(s, x), checker: s.checker, v4: V4, params: new Map(), sf: s.sf, outer}, P) : undefined
    let frag = base?.frag
    if (times !== undefined) { const lim = (frag ?? {step: () => ({cont: dsl.yes, delay: dsl.lit(0), next: {}}), names: []}) as typeof frag & object, n = times; frag = {...lim, step: (env, get, c) => { const x = lim.step(env, get, c); return {...x, cont: x.cont.and(c.attempt.lt(n))} }} }
    if (!frag) return refuse(at, `${use} with no schedule and no times (it would go on forever)`)
    const sr = scheduleRule(frag, P, `${use} policy`, V4)
    // (a method may be read more than once: one entry a place)
    if (!found.some(f => f.at === where(at))) found.push({at: where(at), use, source: sched ? sched.getText() : `{times: ${times}}`, rule: sr})
    // The policy run as Effect drives it, each attempt taking no time: how many times it goes on (for every input it
    // may be fed, drawn), and how long it waits in all.
    const g = sr.rule.compiled(), ps = sr.rule.encodeParams({} as never), rand = (() => { let x = 7; return (n: number) => (x = lcg(x)) % Math.max(1, n) })()
    const runOnce = (draw: boolean) => {
      let st = g.init(ps), n = 0, waited = 0
      for (; n < 1000; n++) {
        const inp: Record<string, unknown> = {took: 0}
        for (const [f, k] of sr.fields) inp[f === '_tag' ? 'input__tag' : f === 'input' ? 'input' : `input_${f}`] = (k as never as {sample: (r: (n: number) => number, b: number) => unknown}).sample(draw ? rand : () => 0, 3)
        for (const j of sr.jitters) inp[j.name] = 0
        try { st = g.step(ps, st, sr.rule.encodeInput(inp as never)) } catch { return {stops: true, n, waited} }
        const d = sr.rule.decode(st) as Record<string, number | boolean>
        if (d.done) return {stops: true, n, waited}
        waited += Number(d.delay)
      }
      return {stops: false, n, waited}
    }
    const runs = [runOnce(false), ...(sr.fields.size ? Array.from({length: 8}, () => runOnce(true)) : [])]
    if (runs.some(r => !r.stops)) return refuse(policy, `a ${use} whose policy goes on past 1000 attempts${use === 'retry' ? ' around an effect read here, which fails the same way each time: the call would never return' : ''} (bound it: recurs, upTo, times)`)
    if (sr.jitters.length) s.notes.add(`the ${use} policy's jitter is left to its rule (x.schedules): it moves only the time the step waits`)
    if (use === 'retry') {
      s.notes.add(`${text(at)}: retried with ${sched ? text(sched) : `{times: ${times}}`}; each attempt fails as the first did (the effect reads only the Refs, which a failure leaves as they were), so the step is the effect's; the policy's own laws are proven on its rule (x.schedules)`)
      return eff(q => withoutClock(ex, 'the clock read in an effect that is retried (each attempt reads a later time: a loop the step doesn\'t unroll)', () => v.run(q)))
    }
    if (sr.fields.size) return refuse(sched!, 'a repeat whose policy reads the effect\'s result (a loop the step doesn\'t unroll)')
    const n = runs[0]!.n, waited = runs[0]!.waited
    if (n > 16) return refuse(policy, `a repeat that runs the effect ${n + 1} times (up to 17 are unrolled)`)
    let host: ts.Node = at
    while (host.parent && (ts.isCallExpression(host.parent) || ts.isParenthesizedExpression(host.parent) || ts.isPropertyAccessExpression(host.parent))) host = host.parent
    if (!ts.isYieldExpression(host.parent) || !ts.isExpressionStatement(host.parent.parent)) return refuse(at, 'the value of a repeat (its policy\'s output): yield* it as a statement')
    s.notes.add(`${text(at)}: the effect runs ${n + 1} times in the step (its policy goes on ${n} times)${waited ? `, waiting ${waited} ms in all` : ''}`)
    return eff(q => {
      let r: [V, Path] = [undef, q]
      withoutClock(ex, 'the clock read in an effect that is repeated (each run reads a later time)', () => { for (let i = 0; i <= n; i++) r = v.run(r[1]) })
      return [undef, waited ? {...r[1], heap: new Map(r[1].heap).set(SLEPT, flagged(I.T))} : r[1]]
    })
  }
  // f run with the clock refused where it is read (an effect run again later in the step reads a later time).
  function withoutClock<T>(ex: Exec, why: string, f: () => T): T {
    const own = Object.getOwnPropertyDescriptor(ex, 'now')
    Object.defineProperty(ex, 'now', {value: (n: ts.Node) => refuse(n, why), configurable: true, writable: true})
    try { return f() } finally { if (own) Object.defineProperty(ex, 'now', own); else delete (ex as {now?: unknown}).now }
  }
  // Option's constructors and reads, over a value that may be missing (Queue.poll's answer): some, none, isSome, isNone,
  // getOrElse (of a default written here) and getOrUndefined.
  function option(ex: Exec, e: ts.CallExpression, op: string, p: Path): [V, Path] {
    const [a, b] = e.arguments, has = (v: V): I.B => (v.t === 'opt' ? v.has : v.t === 'undef' ? I.F : I.T), n = e.arguments.length
    if (op === 'none' && !n) return [{t: 'undef'}, p]
    if (op === 'some' && n === 1) { const [v, q] = ex.ev(a!, p); return [{t: 'opt', has: I.T, v}, q] }
    if ((op === 'isSome' || op === 'isNone') && n === 1) { const [v, q] = ex.ev(a!, p); return [{t: 'bool', e: op === 'isSome' ? has(v) : I.not(has(v))}, q] }
    if (op === 'getOrUndefined' && n === 1) return ex.ev(a!, p)
    if (op === 'getOrElse' && n === 2) {
      const f = fnOf(s, b!)
      if (!f || f.parameters.length || ts.isBlock(f.body!) || impure(f.body!)) return refuse(b!, 'Option.getOrElse of other than () => a value written here')
      const [v, q] = ex.ev(a!, p), [d, q2] = ex.ev(f.body as ts.Expression, q)
      return [v.t === 'opt' ? ex.phiV(v.has, v.v, d, e) : v.t === 'undef' ? d : v, q2]
    }
    return refuse(e, `Option.${op} (some, none, isSome, isNone, getOrElse and getOrUndefined are read)`)
  }
  // Ref.op(ref, ...): the ref a Ref the service made (by its name), its value the state's field.
  function refOp(ex: Exec, e: ts.CallExpression, m: string, op: string, p: Path): [V, Path] {
    const r = e.arguments[0] && strip(e.arguments[0]), base = op.replace(/Effect$/, ''), answer = ANSWERS[base], f = e.arguments[1]
    if (MAKES.includes(op)) return refuse(e, `${m}.${op} in a step (each call would make a new Ref: the service's Refs are made by its make effect)`)
    if (!r) return refuse(e, `${m}.${op} with no Ref`)
    if (!answer) return refuse(e, `${m}.${op} (get, set, update, modify, updateAndGet, getAndUpdate, getAndSet and setAndGet are read)`)
    const name = ts.isIdentifier(r) && refs.has(r.text) && s.closure?.has(s.checker.getSymbolAtLocation(r)?.valueDeclaration as ts.Node) ? r.text : refuse(r, `${text(r)}: a Ref other than one the service's make effect makes (a Ref held in a value, or given to it)`)
    const self: V = {t: 'ref', id: 'this'}
    // A Ref set to a value: where it is the one it held, nothing changes.
    const put = (v: V, q: Path): Path => {
      const changed = changedOf(v, ex.field(self, name, r, q)[0])
      if (changed.op === 'const' && !changed.v) return q
      const [w, q2] = ex.whole(v, q, r), q3 = ex.writeField(self, name, w, q2, r)
      return {...q3, heap: new Map(q3.heap).set(CHANGED, {k: 'alias', to: {t: 'bool', e: I.or(changedOn(q3), changed)}})}
    }
    // The new value: the one given (set), or the function's of the old (update, modify: a function written here).
    const locals = p.locals, fn = base === 'get' || /[sS]et/.test(base) ? undefined : f && (fnOf(s, f) ?? (ts.isIdentifier(f) ? (d => (d && ts.isFunctionDeclaration(d) && s.ours(d.getSourceFile()) ? d : undefined))(s.checker.getSymbolAtLocation(f)?.valueDeclaration) : undefined))
    if (base !== 'get' && !/[sS]et/.test(base) && (!fn || fn.asteriskToken)) return f ? refuse(f, `${m}.${op} of other than a function written here`) : refuse(e, `${m}.${op} with no function`)
    const [given, q0] = /[sS]et/.test(base) ? ex.ev(f ?? refuse(e, `${m}.${op} with no value`), p) : [undefined, p]
    return [eff(q => {
      if (q.heap.has(OUTER) && m !== 'TxRef' && m !== 'TRef') refuse(e, `${m}.${op} inside a transaction (only TxRef and TRef participate in a transaction)`)
      const [c, q1] = ex.field(self, name, r, q)
      if (base === 'get') return [c, recordRefOp(q1, name)]
      let [v, q2]: [V, Path] = given ? [given, q1] : ex.inline({decl: fn!}, [c], f!, q1, ts.isIdentifier(f!) ? new Map() : locals)
      if (/Effect$/.test(op)) [v, q2] = v.t === 'eff' ? v.run(q2) : refuse(f!, `${m}.${op}'s function returns other than an effect`)
      if (base === 'modify') {
        if (v.t !== 'tuple' || v.xs.length !== 2) return refuse(f!, `${m}.${op}'s function returns other than [result, value]`)
        return [v.xs[0]!, recordRefOp(put(v.xs[1]!, q2), name)]
      }
      return [answer === 'old' ? c : answer === 'new' ? v : undef, recordRefOp(put(v, q2), name)]
    }), q0]
  }
}

// --- running the code -----------------------------------------------------------------------------------------------
// Effects run synchronously on the Effect given (3.x or 4.x), the clock fixed at the request's time; a failure (a typed
// one, a defect, or an effect that would wait) is thrown, as the check reads a refusal.
export type Runner = {run: (eff: unknown, now?: number, observeClock?: (t: number) => void) => unknown, exit: (eff: unknown, now: number, observeClock?: (t: number) => void) => {ok: true, value: unknown} | {ok: false, error: string}, get: (mod: string, ref: unknown) => unknown, set: (mod: string, ref: unknown, v: unknown) => unknown}
export function runner(E: Mod): Runner {
  const {Effect, Exit, Cause, Clock} = E, v4 = 'TxRef' in E
  if (!Effect?.runSyncExit) throw new Error('effect: give the `effect` package itself (import * as effect from \'effect\')')
  let now = 0, onClock: ((t: number) => void) | undefined
  const readMillis = () => { onClock?.(now); return now }
  // A Clock at `now`: 4.x names its unsafe reads currentTime<X>Unsafe, 3.x unsafeCurrentTime<X>.
  // Effect.fn span tracing reads nanos internally; only millisecond reads observe the service's clock.
  const unsafe = (x: string) => (v4 ? `currentTime${x}Unsafe` : `unsafeCurrentTime${x}`), ns = () => BigInt(now) * 1_000_000n
  // (a sleep, a retry's or a repeat's, passes at once: the clock moves on by its duration)
  const clock = Object.create(Effect.runSync(v4 ? Effect.clockWith((c: unknown) => Effect.succeed(c)) : Effect.clock), {[unsafe('Millis')]: {value: readMillis}, currentTimeMillis: {value: Effect.sync(readMillis)}, [unsafe('Nanos')]: {value: ns}, currentTimeNanos: {value: Effect.sync(ns)},
    sleep: {value: (d: unknown) => Effect.sync(() => { now += E.Duration.toMillis(d) })}})
  const exit = (eff: unknown, t: number, observeClock?: (t: number) => void): {ok: true, value: unknown} | {ok: false, error: string} => {
    if (!Effect.isEffect(eff)) return {ok: false, error: `not an effect: ${String(eff).slice(0, 60)}`}
    now = t
    onClock = observeClock
    // (3.x on a scheduler of its own, so a fiber left waiting, a transaction that retries, is interrupted at once: it
    // would otherwise wake and commit inside a later request)
    let x: Mod, waiting: {fiber: Mod} | undefined
    try {
      if (v4) {
        x = Effect.runSyncExit(Effect.provideService(eff, Clock.Clock, clock))
        waiting = Exit.isSuccess(x) ? undefined : (x.cause.reasons ?? []).map((r: {defect?: unknown}) => r.defect).find((d: unknown) => d && typeof d === 'object' && 'fiber' in d)
        waiting?.fiber.interruptUnsafe()
      } else {
        // (on a scheduler of its own: what yields to it (a SynchronizedRef's lock) runs on when it is flushed; a fiber still
        // waiting then is interrupted there)
        const sch = new E.Scheduler.SyncScheduler()
        x = Effect.runSyncExit(Effect.withScheduler(Effect.withClock(eff, clock), sch))
        const fiber = Exit.isSuccess(x) ? undefined : (x.cause.defect as {fiber?: Mod} | undefined)?.fiber
        if (fiber) {
          for (let i = 0; i < 64 && !(x = fiber.unsafePoll()); i++) sch.flush()
          if (!x) { waiting = {fiber}; fiber.unsafeInterruptAsFork(E.FiberId.none); sch.flush() }
        }
      }
    } finally { onClock = undefined }
    if (x && Exit.isSuccess(x)) return {ok: true, value: x.value}
    return {ok: false, error: waiting ? 'it waits (an effect that suspends: a transaction that retries, a fiber it waits for)' : String(Cause.pretty(x.cause)).split('\n')[0]!}
  }
  const run = (eff: unknown, t = now, observeClock?: (t: number) => void) => { const x = exit(eff, t, observeClock); if (!x.ok) throw new Error(x.error); return x.value }
  return {run, exit, get: (mod, ref) => run(E[mod].get(ref)), set: (mod, ref, v) => run(E[mod].set(ref, v))}
}

// Decide single-step atomicity exclusively from what the reader actually read and inlined per method (no parallel AST walk).
function analyzeAtomicity(model: {events: {call: string}[]}, tracker: AtomTracker, file: string): {multiMethods: string[], nonAtomicReason?: string, refusal?: {where: string, what: string}} {
  const methodNames = [...new Set(model.events.map(e => e.call))]
  const unclassified = methodNames.filter(n => !tracker.methods.has(n))
  const multiMethods: string[] = [], sleptClockMethods: string[] = []
  const multiLocks = new Set<ts.Node>(), lockedMultiMethods: string[] = []
  for (const name of methodNames) {
    const a = tracker.methods.get(name)
    if (!a) continue
    if (a.units >= 2) multiMethods.push(name)
    if (a.stateAfterSleptClock) sleptClockMethods.push(name)
    if (a.multiOpLocks.length) { lockedMultiMethods.push(name); a.multiOpLocks.forEach(l => multiLocks.add(l)) }
  }
  const lockGapMethods: string[] = []
  if (multiLocks.size) {
    const soleLock = multiLocks.size === 1 ? [...multiLocks][0]! : undefined
    for (const name of methodNames) {
      const a = tracker.methods.get(name)
      if (!a || a.rawStateOps === 0) continue
      if (a.unlockedStateOps > 0 || !soleLock || a.locksUsed.length !== 1 || a.locksUsed[0] !== soleLock) lockGapMethods.push(name)
    }
  }
  // Closure `let`/mutable state in Effect services is refused unless provably touched only inside one atomic step.
  const unsafeClosureMethods = methodNames.filter(name => {
    const a = tracker.methods.get(name)
    return !!a && a.closureStateTouched.length > 0 && (a.closureMultiStep || a.units >= 2 || a.stateAfterSleptClock || lockGapMethods.includes(name))
  })
  if (unsafeClosureMethods.length || (tracker.mutableClosure.size > 0 && (multiMethods.length || sleptClockMethods.length || lockGapMethods.length || unclassified.length))) {
    const touchedNames = [...new Set(methodNames.flatMap(n => tracker.methods.get(n)?.closureStateTouched ?? []))]
    const names = touchedNames.length ? touchedNames : [...tracker.mutableClosure.keys()]
    const firstNode = tracker.mutableClosure.get(names[0]!)
    const at = firstNode ? where(firstNode) : file
    const whereMethods = unsafeClosureMethods.length ? unsafeClosureMethods : [...new Set([...multiMethods, ...sleptClockMethods, ...lockGapMethods, ...unclassified])]
    return {
      multiMethods,
      refusal: {
        where: at,
        what: `closure state ${names.join(', ')} is not provably confined to one atomic step (${whereMethods.join(', ')}): concurrent calls can interleave; use Ref / Ref.modify, a Semaphore(1) lock across all stateful methods, or one synchronous Effect.sync step`,
      },
    }
  }
  if (unclassified.length) {
    return {multiMethods, nonAtomicReason: `${unclassified.join(', ')} could not be classified as a single atomic step`}
  }
  if (multiMethods.length) {
    const refNames = [...new Set(multiMethods.flatMap(n => tracker.methods.get(n)?.touchedState ?? []))]
    const verb = multiMethods.length === 1 ? 'reads and writes' : 'read and write'
    const pron = multiMethods.length === 1 ? 'it' : 'them'
    return {
      multiMethods,
      nonAtomicReason: `${multiMethods.join(', ')} ${verb} ${refNames.length ? refNames.join(', ') : 'state'} in separate steps; concurrent calls can interleave: make ${pron} atomic with Ref.modify, a Semaphore(1) lock or a transaction`,
    }
  }
  if (sleptClockMethods.length) {
    const refNames = [...new Set(sleptClockMethods.flatMap(n => tracker.methods.get(n)?.touchedState ?? []))]
    return {
      multiMethods: sleptClockMethods,
      nonAtomicReason: `${sleptClockMethods.join(', ')} reads the clock and updates ${refNames.length ? refNames.join(', ') : 'state'} across a suspension; concurrent calls can interleave: remove the suspension or guard all stateful methods with a Semaphore(1) lock`,
    }
  }
  if (lockGapMethods.length) {
    const verb = lockGapMethods.length === 1 ? 'accesses' : 'access'
    return {
      multiMethods,
      nonAtomicReason: `${lockGapMethods.join(', ')} ${verb} state outside the Semaphore(1) lock held by ${lockedMultiMethods.join(', ')}; concurrent calls can interleave: guard all stateful methods with the same Semaphore(1) lock, or use Ref.modify or a transaction`,
    }
  }
  return {multiMethods: []}
}

export function extractEffect(at: Source, opts: EffectOptions = {}): Extraction {
  let m, code: string, file: string, E: Mod | undefined, nonAtomicReason: string | undefined
  const tracker = makeAtomTracker()
  try {
    ;({code, file} = sourceOf(at, opts.file, 'input.ts'))
    assertNoReservedHarness(code, file, opts.files)
    E = opts.effect ?? beside<Mod>(file, 'effect')
    if (!E) throw new Refusal(file, 'no effect package resolves from the file (install it in its project, or give it: {effect: await import(\'effect\')})')
    V4 = 'TxRef' in E; found = []
    const sch = scheduleEntry(code, file, opts)
    if (sch) return fromScheduleEntry(code, file, sch, E, opts)
    const entry = opts.entry ?? serviceOf(code, file, opts)
    const pr = modelled(code, file, entry, E, opts)
    if (pr) return pr
    // Explicit fibers: true or multi-transaction STM/TxRef services use the multi-fiber lifter directly (preserving STM lifting and refusals).
    if (opts.fibers === true || (opts.fibers !== false && TX.test(code))) {
      const fl = fibered(code, file, entry, E, opts)
      if (fl && 'ok' in fl) return fl
    }
    m = readFactory(code, placed(file), {...opts, entry}, s => factoryOf(s, entry, tracker)); m.file = file
    if (!opts.entry) m.notes.unshift(`the entry inferred: ${entry}, the file's one make effect`)
    const analysis = analyzeAtomicity(m, tracker, file)
    if (analysis.refusal) return {ok: false, refusals: [analysis.refusal], notes: []}
    nonAtomicReason = analysis.nonAtomicReason
    if (analysis.multiMethods.length && opts.fibers !== false) {
      const fl = fibered(code, file, entry, E, opts, nonAtomicReason, m.declSpans)
      if (fl && 'ok' in fl) return fl
    }
  } catch (e) {
    if (e instanceof Refusal) return {ok: false, refusals: [{where: e.where, what: e.what}], notes: []}
    throw e
  }
  // The modules the code imports, by specifier (effect, effect/<Module>), and the check's runner.
  const model = m, modules = {effect: E, ...Object.fromEntries(Object.entries(E).map(([k, x]) => [`effect/${k}`, x])), 'gdp-wired:effect': runner(E), ...opts.modules}
  const schedules = found
  const checkOpts = nonAtomicReason ? {...opts.check, lawCrossCheck: false} : opts.check
  const out = {...fromModel(model, file, opts.domains, [], (rule, sorts) => check(code, file, model, rule, sorts, {...checkOpts, modules, ...(opts.files ? {files: opts.files} : {}), ...(opts.domains ? {given: opts.domains} : {})})), names: namesOf(model), ...(schedules.length ? {schedules} : {})} as Extraction
  if (nonAtomicReason && out.ok && out.rule) {
    const token = out.evidence ?? {}
    rememberNative(token, {enabled: false, complete: false, scope: 'sampled', reason: nonAtomicReason, observations: []})
    attachSource(out.rule, token, out.invariants ?? [])
  }
  return out
}
// --- Effect's primitives: a Queue, a Semaphore (core/effect-prims.ts) ----------------------------------------------------
// The service with its primitives written again as their model (TxRefs, or TRefs, in transactions), read as any: each
// instance's fields beside the service's Refs, the laws that hold of every use its invariants, the one that depends on
// the use a law to prove of the service (`primitives`).
export type Primitive = Prim & {invariants: Law[], laws: Law[], lemmas?: Law[]}
function modelled(code: string, file: string, entry: string, E: Mod, opts: EffectOptions): Extraction | undefined {
  if (!/\b(Queue|Semaphore|makeSemaphore|unsafeMakeSemaphore)\b/.test(code)) return undefined
  const s = setupOf(code, placed(file), {}, opts.files), f0 = factoryOf(s, entry), w = rewritePrims(s, f0, x => apiOf(s, x), V4, {params: !!opts.capacityParam})
  if (!w) return undefined
  const x = extractEffect(w.code, {...opts, check: {...opts.check, lawCrossCheck: false}, capacityParam: false, file: normalize(placed(file)), entry, effect: E, perFiber: w.prims.flatMap(p => (p.kind === 'semaphore' ? [`${p.name}_held`] : []))})
  if (!x.ok || !x.rule) return {...x, notes: [...w.notes, ...x.notes]}
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  type St = Record<string, any>
  const r = x.rule as never as {law: (name: string, f: (s: St) => unknown) => Law}
  // (a field's value: under fibers an integer is the machine's two naturals, x and x$neg)
  const maps = new Set(Object.keys(x.rule.machine.maps ?? {}))
  const val = (st: St, n: string): dsl.Int => (st[n] instanceof dsl.Int ? st[n] : `${n}$neg` in st ? new dsl.Int(st[n], st[`${n}$neg`]) : dsl.Int.of(st[n]))
  const prims: Primitive[] = w.prims.map(p => {
    const f = (n: string) => `${p.name}_${n}`
    if (p.kind === 'queue') return {...p, laws: [], invariants: [r.law(p.capacity === undefined ? `${p.name} never gives more than it was given` : `${p.name} holds at most ${p.capacity} items`, st => {
      const h = val(st, f('head')), t = val(st, f('tail'))
      return p.capacity === undefined ? h.atMost(t) : h.atMost(t).and(t.atMost(h.plus(typeof p.capacity === 'number' ? p.capacity : val(st, p.capacity))))
    })]}
    const total = (st: St) => (typeof p.permits === 'number' ? p.permits : val(st, p.permits))
    // (what the fibers hold sums to what is taken: one fiber's own, or under many fibers the sum of each's)
    const held = (st: St) => (maps.has(f('held')) ? new dsl.Int((st[f('held')] as dsl.MapRef).sum(), maps.has(`${f('held')}$neg`) ? (st[`${f('held')}$neg`] as dsl.MapRef).sum() : dsl.lit(0)) : val(st, f('held')))
    // (under many fibers, the lemmas the use law rests on where each fiber gives back only what it took, withPermits':
    // no fiber's own below nothing, and so not their sum)
    const neg = `${f('held')}$neg`, lemmas = maps.has(neg) ? [r.law(`${p.name}: no fiber gives back more permits than it took`, st => dsl.forall(k => (st[neg] as dsl.MapRef).at(k).eq(0))),
      r.law(`${p.name}: what its fibers hold is never below nothing`, st => (st[neg] as dsl.MapRef).sum().eq(0))] : []
    return {...p, invariants: [r.law(`${p.name} never has more permits taken than ${typeof p.permits === 'number' ? `its ${p.permits}` : p.permits}`, st => val(st, f('taken')).atMost(total(st))), r.law(`${p.name}'s permits taken are those its fibers hold`, st => val(st, f('taken')).eq(held(st)))],
      laws: [r.law(`${p.name} is never released past what was taken`, st => val(st, f('taken')).atLeast(0))], lemmas}
  })
  const lemmas = prims.flatMap(p => p.lemmas ?? []), invariants = [...x.invariants ?? [], ...prims.flatMap(p => p.invariants)]
  // Rewritten Queue/Semaphore models do not run native primitives; never treat their check as native source confirmation.
  if (!x.fibers && x.evidence) {
    rememberNative(x.evidence, {enabled: false, complete: false, scope: 'sampled', reason: 'Effect Queue/Semaphore primitives are checked through a rewritten model, not native source replay', observations: []})
    attachSource(x.rule, x.evidence, invariants)
  }
  return {...x, invariants, notes: [...w.notes, ...x.notes], primitives: prims, ...(lemmas.length ? {lemmas} : {}), ...(f0.declSpans ? {declSpans: f0.declSpans} : {})} as Extraction
}
// The extraction with its lemmas (laws that hold where the code uses its primitives as they are meant to be, a
// semaphore's permits given back by the fiber that took them) proven first, each with the invariants and those proven
// before it: the proven ones, with what their search found, join the invariants every law is proven beside; the others
// are left out (a lemma is no claim: the laws stated are).
export type LemmaAttempt = {name: string, verdict?: dsl.Verdict, failure?: {name: string, message: string}}
// work and watchdogMs are PER LEMMA, like the legacy ms option, not a
// whole-call grant. Every child is clamped to any enclosing work/watchdog
// scope; callers needing a shared total can wrap this synchronous helper.
export function withLemmas(x: Extraction, opts: {ms?: number, work?: number, watchdogMs?: number} = {}): {x: Extraction, proven: string[], unproven: string[], attempts: LemmaAttempt[]} {
  if (opts.work !== undefined && opts.ms !== undefined) throw new RangeError('choose a work budget or a legacy ms budget, not both')
  const lemmas = (x as {lemmas?: Law[]}).lemmas ?? [], inv = [...x.invariants ?? []], proven: string[] = [], unproven: string[] = []
  const attempts: LemmaAttempt[] = []
  if (!x.rule) return {x, proven, unproven, attempts}
  for (const l of lemmas) {
    let v: dsl.Verdict | undefined, failure: LemmaAttempt['failure']
    const proofOptions = {search: opts.work === undefined ? {ms: opts.ms ?? 30_000} : {work: opts.work}, ...(opts.watchdogMs === undefined ? {} : {watchdogMs: opts.watchdogMs})}
    try { v = dsl.proveRule(x.rule, [...inv, l], proofOptions) } catch (error) {
      // An enclosing work owner must observe its own cancellation. A helper
      // cannot renew that authority by treating the error as a dropped lemma.
      if (error instanceof BudgetExpired) { checkWorkEndpoint(error.phase); throw error }
      if (error instanceof WatchdogExpired) throw error
      failure = {name: error instanceof Error ? error.name : typeof error, message: error instanceof Error ? error.message : String(error)}
      v = undefined
    }
    // Keep local optional-lemma stops separate from the eventual source-law
    // verdict. An owned refusal is data, never an invented ancestor expiry.
    attempts.push({name: l.name, ...(v ? {verdict: v} : {failure})})
    // These are mathematical supports, not source claims. The caller's marked
    // rule still requires native finalization; a native translation error is not admitted.
    if (v && ((v.proven && v.checked) || (v.kernelProven === true && v.translation === 'unchecked'))) { inv.push(l, ...(v.found?.laws ?? []).map(f => f.law)); proven.push(l.name) } else unproven.push(l.name)
  }
  return {x: {...x, invariants: inv}, proven, unproven, attempts}
}

// --- many fibers: a method that is several steps ---------------------------------------------------------------------
// A method's atomic units: the statements of its body that run an effect on the service's state (a transaction, a Ref
// operation, a helper's), each a step another fiber's may come between. A failure, a log, a sleep or a wait runs no
// such effect. A method of two or more is read as its steps: the service written again with one fiber's place in it
// (`__gdp_pc`) and what it carries from one step to the next (its arguments, its locals) in Refs of its own, read and
// checked as any service; then lift (core/system.ts) makes those Refs every fiber's at once (maps keyed by `fiber`, an
// input), the service's own Refs shared, and each request one fiber's next step.
const QUIET = new Set(['Effect.fail', 'Effect.failSync', 'Effect.die', 'Effect.dieMessage', 'Effect.void', 'Effect.unit', 'Effect.succeed', 'Effect.sync', 'Effect.sleep', 'Effect.yieldNow', 'Effect.txRetry', 'Clock.currentTimeMillis', 'STM.fail', 'STM.failSync', 'STM.die', 'STM.dieMessage', 'STM.void', 'STM.unit', 'STM.succeed', 'STM.sync', 'STM.retry', 'STM.check', ...[...LOGS].map(l => `Effect.${l}`)])
const TX = /\b(TRef|TxRef|STM)\.|Effect\.tx\b/, WAITS = new Set(['Effect.txRetry', 'STM.retry'])
function fibered(code: string, file: string, entry: string, E: Mod, opts: EffectOptions, reasonOverride?: string, origDeclSpans?: DeclSpan[]): Extraction | {nonAtomicReason: string} | undefined {
  const s = setupOf(code, placed(file), {}, opts.files), f = factoryOf(s, entry)
  const declSpans = origDeclSpans ?? f.declSpans
  const failing = (y: ts.YieldExpression) => { const x = y.expression && strip(y.expression); return !!x && (ts.isNewExpression(x) || /^(Effect|STM)\.(fail|failSync|die|dieMessage)$/.test((ts.isCallExpression(x) ? callOf(s, x) : '') ?? '')) }
  // Collect the service's declared Refs and Semaphore(1) locks from make's body.
  const serviceRefs = new Set<string>(), serviceLocks = new Set<ts.Node>()
  if (f.fn.body && ts.isBlock(f.fn.body)) {
    for (const st of f.fn.body.statements) {
      if (!ts.isVariableStatement(st)) continue
      for (const d of st.declarationList.declarations) {
        if (!ts.isIdentifier(d.name) || !d.initializer) continue
        const init = strip(d.initializer), call = ts.isYieldExpression(init) && init.expression ? strip(init.expression) : init
        const api = callOf(s, call) ?? '', [m = '', op = ''] = api.split('.')
        if (REFS.has(m) && MAKES.includes(op)) serviceRefs.add(d.name.text)
        else if (m === 'Semaphore' || /^Effect\.(unsafeM|m)akeSemaphore$/.test(api)) {
          const n = (call as ts.CallExpression).arguments[0]
          if (n && ts.isNumericLiteral(n) && n.text === '1') serviceLocks.add(d)
        }
      }
    }
  }
  const lockOf = (x: ts.Expression | undefined): ts.Node | undefined => {
    const d = x && ts.isIdentifier(x) ? s.checker.getSymbolAtLocation(x)?.valueDeclaration : undefined
    return d && serviceLocks.has(d) ? d : undefined
  }
  const lockCall = (e: ts.CallExpression): {lock: ts.Node, body: ts.Expression} | undefined => {
    if (e.arguments.length !== 1) return undefined
    const callee = strip(e.expression), body = e.arguments[0]!
    if (ts.isPropertyAccessExpression(callee) && memberName(callee.name) === 'withPermit') {
      const lock = lockOf(callee.expression)
      return lock ? {lock, body} : undefined
    }
    if (ts.isCallExpression(callee)) {
      const inner = strip(callee.expression), n = callee.arguments.at(-1)
      if (ts.isPropertyAccessExpression(inner) && memberName(inner.name) === 'withPermits' && n && ts.isNumericLiteral(n) && n.text === '1') {
        const lock = lockOf(inner.expression) ?? (apiOf(s, inner) === 'Semaphore.withPermits' ? lockOf(callee.arguments[0]) : undefined)
        if (lock) return {lock, body}
      }
    }
    return undefined
  }
  // How many effects on the state a piece of a method runs one after another, each a point another fiber's step may
  // come between: a Ref or TRef operation, a transaction or a Semaphore(1) lock's body one each; an Effect.gen's or a
  // helper's body counted through; a branch its larger side; a repeat several; a failure, a log, a sleep, a Clock read
  // or a wait none.
  const TXS = new Set(['Effect.tx', 'STM.gen', 'STM.commit'])
  type ScanCtx = {raw: boolean, inLock?: ts.Node, inTx: boolean, refs: Set<string>, locks: Set<ts.Node>, lockedMulti: Set<ts.Node>, unlockedOps: number, seen: Set<ts.Node>}
  const makeCtx = (raw = false): ScanCtx => ({raw, inTx: false, refs: new Set(), locks: new Set(), lockedMulti: new Set(), unlockedOps: 0, seen: new Set()})
  const units = (n: ts.Node, ctx: ScanCtx): number => {
    if (ts.isFunctionLike(n)) return 0
    if (ts.isIfStatement(n)) return units(n.expression, ctx) + Math.max(units(n.thenStatement, ctx), n.elseStatement ? units(n.elseStatement, ctx) : 0)
    if (ts.isConditionalExpression(n)) return units(n.condition, ctx) + Math.max(units(n.whenTrue, ctx), units(n.whenFalse, ctx))
    // (a yield inside the effect's arguments runs before it: its own points first)
    if (ts.isYieldExpression(n)) { let inner = 0; if (n.expression) ts.forEachChild(n.expression, c => { inner += units(c, ctx) }); return inner + (n.expression ? ran(n.expression, ctx) : 0) }
    let t = 0
    ts.forEachChild(n, c => { t += units(c, ctx) })
    return t
  }
  const helper = (x: ts.Expression): ts.FunctionLikeDeclaration | undefined => { const d = ts.isIdentifier(x) ? s.checker.getSymbolAtLocation(x)?.valueDeclaration : undefined; return d && ts.isVariableDeclaration(d) && d.initializer ? fnOf(s, d.initializer) ?? (genOf(s, d.initializer) as ts.FunctionLikeDeclaration | undefined) : undefined }
  const bodyUnits = (fn: ts.FunctionLikeDeclaration, ctx: ScanCtx): number => (!fn.body ? 0 : ts.isBlock(fn.body) ? units(fn.body, ctx) : ran(fn.body as ts.Expression, ctx))
  const ran = (e0: ts.Expression, ctx: ScanCtx): number => {
    const e = strip(e0)
    if (ts.isNewExpression(e)) return 0
    const api = (ts.isCallExpression(e) ? callOf(s, e) : apiOf(s, e)) ?? ''
    if (QUIET.has(api)) return 0
    if (TXS.has(api)) {
      const innerCtx: ScanCtx = {...ctx, raw: true, inTx: true}
      let inner = 1
      if (ts.isCallExpression(e)) {
        if (api === 'STM.gen') { const g = genOf(s, e, 'STM.gen'); inner = g ? bodyUnits(g, innerCtx) : 1 }
        else if (e.arguments[0]) inner = ran(e.arguments[0], innerCtx)
      }
      ctx.unlockedOps += 0 // transactions serialize via STM, not a Semaphore lock
      return ctx.raw ? inner : inner > 0 ? 1 : 0
    }
    if (ts.isCallExpression(e)) {
      const lc = lockCall(e)
      if (lc) {
        const innerCtx: ScanCtx = {...ctx, raw: true, inLock: lc.lock}
        const inner = ran(lc.body, innerCtx)
        if (inner > 0) {
          ctx.locks.add(lc.lock)
          if (inner >= 2) ctx.lockedMulti.add(lc.lock)
        }
        return ctx.raw ? inner : inner > 0 ? 1 : 0
      }
      const callee = strip(e.expression)
      if (ts.isPropertyAccessExpression(callee) && memberName(callee.name) === 'pipe' && !api) {
        const fs = e.arguments.map(a => callOf(s, a) ?? apiOf(s, a) ?? '')
        if (fs.includes('STM.commit')) {
          const inner = ran(callee.expression, {...ctx, raw: true, inTx: true})
          return ctx.raw ? inner : inner > 0 ? 1 : 0
        }
        const head = ran(callee.expression, ctx)
        return fs.includes('Effect.repeat') && head ? Math.max(2, head) : head
      }
      if (api === 'Effect.gen') { const g = genOf(s, e); return g ? bodyUnits(g, ctx) : 1 }
      if (api === 'Effect.retry') return e.arguments[0] ? ran(e.arguments[0], ctx) : 1
      if (api === 'Effect.repeat') { const h = e.arguments[0] ? ran(e.arguments[0], ctx) : 1; return h ? Math.max(2, h) : 0 }
      const [m = '', op = ''] = api.split('.')
      if (REFS.has(m)) {
        const r = e.arguments[0] && strip(e.arguments[0])
        if (r && ts.isIdentifier(r) && serviceRefs.has(r.text)) ctx.refs.add(r.text)
        if (!ctx.inLock && !ctx.inTx) ctx.unlockedOps++
        let extra = 0
        if (/Effect$/.test(op) && e.arguments[1]) {
          const cb = fnOf(s, e.arguments[1])
          if (cb) extra = bodyUnits(cb, ctx)
        }
        return 1 + extra
      }
      const h = helper(callee)
      if (h) {
        if (ctx.seen.has(h)) return 1
        ctx.seen.add(h)
        const n = bodyUnits(h, ctx)
        ctx.seen.delete(h)
        return n
      }
    }
    if (ts.isIdentifier(e)) {
      const d = s.checker.getSymbolAtLocation(e)?.valueDeclaration
      if (d && ts.isVariableDeclaration(d) && d.initializer && !fnOf(s, d.initializer)) {
        if (ctx.seen.has(d)) return 1
        ctx.seen.add(d)
        const n = ran(d.initializer, ctx)
        ctx.seen.delete(d)
        return n
      }
    }
    if (!ctx.inLock && !ctx.inTx) ctx.unlockedOps++
    return 1
  }
  // The methods: each property of the returned object, its function where the make effect writes it.
  type M = {name: string, fn: ts.FunctionExpression, at: ts.Expression, units: number[], stmts: readonly ts.Statement[]}
  type Meta = {name: string, refs: Set<string>, locks: Set<ts.Node>, lockedMulti: Set<ts.Node>, unlockedOps: number, rawOps: number}
  const methods: M[] = [], several: [string, ts.Node, number][] = [], metas: Meta[] = []
  for (const pr of f.obj.properties) {
    const name = pr.name ? memberName(pr.name) : ''
    let init: ts.Expression | undefined = ts.isPropertyAssignment(pr) ? pr.initializer : ts.isShorthandPropertyAssignment(pr) ? pr.name : undefined
    if (init && ts.isIdentifier(strip(init))) { const d = (ts.isShorthandPropertyAssignment(pr) ? s.checker.getShorthandAssignmentValueSymbol(pr) : s.checker.getSymbolAtLocation(strip(init)))?.valueDeclaration; init = d && ts.isVariableDeclaration(d) ? d.initializer : init }
    const fn = init && fnOf(s, init)
    if (!fn?.body) continue
    const rawCtx = makeCtx(true), rawOps = bodyUnits(fn, rawCtx)
    metas.push({name, refs: rawCtx.refs, locks: rawCtx.locks, lockedMulti: rawCtx.lockedMulti, unlockedOps: rawCtx.unlockedOps, rawOps})
    if (!ts.isFunctionExpression(fn) || !fn.asteriskToken || !ts.isBlock(fn.body)) {
      const n = bodyUnits(fn, makeCtx(false))
      if (n >= 2) several.push([name, fn, n])
      continue
    }
    const stmts = fn.body.statements, per = stmts.map(st => units(st, makeCtx(false))), units0 = stmts.flatMap((_, i) => (per[i]! > 0 ? [i] : []))
    if (per.reduce((a, b) => a + b, 0) >= 2) for (const [i, n] of per.entries()) if (n >= 2) several.push([name, stmts[i]!, n])
    methods.push({name, fn, at: init!, units: units0, stmts})
  }
  const split = methods.filter(mt => mt.units.length >= 2 || several.some(([n]) => n === mt.name))
  const multiNames = [...new Set([...split.map(mt => mt.name), ...several.map(([n]) => n)])]
  // Check cross-method lock consistency: if any method relies on a Semaphore(1) lock across >=2 raw state ops,
  // every stateful method must guard its state operations with that same Semaphore(1) lock.
  const multiLocks = new Set<ts.Node>(), lockedMultiMethods: string[] = []
  for (const mt of metas) if (mt.lockedMulti.size) { lockedMultiMethods.push(mt.name); mt.lockedMulti.forEach(l => multiLocks.add(l)) }
  const lockGapMethods: string[] = []
  if (multiLocks.size) {
    const soleLock = multiLocks.size === 1 ? [...multiLocks][0]! : undefined
    for (const mt of metas) {
      if (mt.rawOps === 0) continue
      if (mt.unlockedOps > 0 || !soleLock || !mt.locks.has(soleLock) || mt.locks.size > 1) lockGapMethods.push(mt.name)
    }
  }
  let nonAtomicReason: string | undefined = reasonOverride
  if (!nonAtomicReason && multiNames.length) {
    const refNames = [...new Set(multiNames.flatMap(n => [...(metas.find(mt => mt.name === n)?.refs ?? [])]))]
    const verb = multiNames.length === 1 ? 'reads and writes' : 'read and write'
    const pron = multiNames.length === 1 ? 'it' : 'them'
    nonAtomicReason = `${multiNames.join(', ')} ${verb} ${refNames.length ? refNames.join(', ') : 'state'} in separate steps; concurrent calls can interleave: make ${pron} atomic with Ref.modify, a Semaphore(1) lock or a transaction`
  } else if (!nonAtomicReason && lockGapMethods.length) {
    const verb = lockGapMethods.length === 1 ? 'accesses' : 'access'
    nonAtomicReason = `${lockGapMethods.join(', ')} ${verb} state outside the Semaphore(1) lock held by ${lockedMultiMethods.join(', ')}; concurrent calls can interleave: guard all stateful methods with the same Semaphore(1) lock, or use Ref.modify or a transaction`
  }
  if (!multiNames.length) return nonAtomicReason ? {nonAtomicReason} : undefined
  if (opts.fibers === false) return {nonAtomicReason: nonAtomicReason!}
  // For plain-Ref services (or when called after reader-driven atomicity detection), if lifting refuses
  // (e.g. non-scalar carried local, FunctionDeclaration helper, or multi-op expression), fall back cleanly so the
  // caller retains the sequential model with native confirmation explicitly disabled and nonAtomicReason attached.
  const canFallback = opts.fibers === undefined && (!!reasonOverride || !TX.test(code))
  try {
  // (each step of a method read for many fibers is one statement of its body, with one effect on the state at most)
  for (const [name, at, n] of several) refuse(at, `${name}: ${text(at)} runs ${n} effects on the state one after another${ts.isStatement(at) ? ' in one statement' : ''}, and another fiber's step may come between them: write the method as Effect.fn('${name}')(function* ...) with each in a statement of its own (each a step), or in one transaction`)
  // Each split method's segments, the names each carries on, and the service written again.
  if (/\b__gdp_/.test(code)) return refuse(s.sf.statements[0] ?? s.sf, 'a name of the code starts with __gdp_ (the names the fibers\' places and carried values are given)')
  const edits: [number, number, string][] = [], decls: string[] = [], resumes: string[] = [], made = new Set(['__gdp_pc'])
  const tyOf = (n: ts.Node) => { const t = s.checker.getTypeAtLocation(n), str = s.checker.typeToString(s.checker.getBaseTypeOfLiteralType(t)); return t.flags & ts.TypeFlags.BooleanLike ? ['boolean', 'false'] : t.flags & ts.TypeFlags.NumberLike ? ['number', '0'] : t.isUnion() && t.types.every(u => u.isStringLiteral()) ? [s.checker.typeToString(t), JSON.stringify((t.types[0] as ts.StringLiteralType).value)] : t.flags & ts.TypeFlags.StringLike ? ['string', "''"] : refuse(n, `${text(n)} is carried from one step to the next, and is a ${str} (a number, a boolean or a string is carried)`) }
  split.forEach((mt, mi) => {
    const base = (mi + 1) * 100, K = mt.units.length, segs: ts.Statement[][] = []
    mt.units.forEach((u, k) => segs.push([...mt.stmts.slice(k === 0 ? 0 : mt.units[k - 1]! + 1, u + 1), ...(k === K - 1 ? mt.stmts.slice(u + 1) : [])]))
    for (const [k, seg] of segs.entries()) for (const st of seg) {
      // (a later step's failing transaction: the call would end with the earlier steps' writes kept and this one's rolled
      // back, which a refusal of this step leaves the fiber waiting on instead)
      if (k > 0) { const go = (x: ts.Node, inner: boolean) => { if (ts.isYieldExpression(x) && inner && failing(x)) refuse(x, `${mt.name}: a transaction that fails in a step after the first (the call ends there, its earlier steps' writes kept): fail in the first step, or wait (STM.check, Effect.txRetry) instead`); ts.forEachChild(x, c => go(c, inner || ts.isFunctionLike(x))) }; go(st, false) }
    }
    // What a later step reads of an earlier one: the arguments and the locals declared at the top of a segment.
    const carried = new Map<ts.Node, string>()
    for (const p of mt.fn.parameters) if (ts.isIdentifier(p.name)) carried.set(p, p.name.text)
    segs.forEach(seg => seg.forEach(st => { if (ts.isVariableStatement(st)) for (const d of st.declarationList.declarations) carried.set(d, ts.isIdentifier(d.name) ? d.name.text : refuse(d, `${mt.name}: ${text(d)} (a name is carried, not a pattern)`)) }))
    const usedIn = (seg: ts.Statement[]) => { const u = new Set<ts.Node>(); const go = (x: ts.Node) => { if (ts.isIdentifier(x)) { const d = s.checker.getSymbolAtLocation(x)?.valueDeclaration; if (d && carried.has(d)) u.add(d) } ts.forEachChild(x, go) }; seg.forEach(go); return u }
    const later = segs.map((_, k) => { const u = new Set<ts.Node>(); segs.slice(k + 1).forEach(sg => usedIn(sg).forEach(d => u.add(d))); return u })
    const ref = (d: ts.Node) => `__gdp_${mt.name}_${carried.get(d)}`
    const kept = new Set<ts.Node>(); later.forEach(u => u.forEach(d => kept.add(d)))
    for (const d of kept) { const [t, zero] = tyOf(d); decls.push(`const ${ref(d)} = yield* __gdp_Ref.make<${t}>(${zero})`); made.add(ref(d)) }
    // (where each carried name is defined: a parameter, or the segment that declares it)
    const defined = (d: ts.Node, k: number) => (ts.isParameter(d) ? k === 0 : segs[k]!.some(st => st.pos <= d.pos && d.end <= st.end))
    const body = (seg: ts.Statement[], k: number) => {
      // (what it reads of earlier steps loaded first; what a later step reads stored last: defined here, or loaded here
      // and perhaps assigned again)
      const used = usedIn(seg)
      const loads = k === 0 ? '' : [...used].filter(d => !defined(d, k)).map(d => `let ${carried.get(d)} = yield* __gdp_Ref.get(${ref(d)})\n`).join('')
      const stores = [...later[k]!].filter(d => defined(d, k) || used.has(d) || ts.isParameter(d) && k === 0).map(d => `yield* __gdp_Ref.set(${ref(d)}, ${carried.get(d)})\n`).join('')
      // (a return ends the call, its value left out (under fibers a step's result is no part of the rule): what it
      // returns is run, then the fiber goes back to where it starts. In a later step a failure outside a transaction ends
      // the call too, as a return (the earlier steps' writes kept, as Effect keeps them); a wait, or a failure in the
      // first step, leaves the fiber where it is)
      const textOf = (st: ts.Statement): string => {
        let t = st.getText(); const rs: ts.Node[] = []
        const go = (x: ts.Node) => { if (ts.isReturnStatement(x) || k > 0 && ts.isExpressionStatement(x) && ts.isYieldExpression(strip(x.expression)) && failing(strip(x.expression) as ts.YieldExpression)) rs.push(x); if (!ts.isFunctionLike(x)) ts.forEachChild(x, go) }
        go(st)
        for (const r of rs.reverse()) {
          const y = ts.isReturnStatement(r) ? r.expression && strip(r.expression) : strip((r as ts.ExpressionStatement).expression), fails = !!y && ts.isYieldExpression(y) && failing(y)
          // (a wait leaves the fiber where it is; so does a failure in the first step, which ends the call with nothing done)
          if (y && ts.isYieldExpression(y) && (WAITS.has(apiOf(s, strip(y.expression!)) ?? '') || fails && k === 0)) continue
          const run = fails || !y ? '' : `${ts.isYieldExpression(y) ? '' : 'void '}(${y.getText()}); `
          t = t.slice(0, r.getStart() - st.getStart()) + `{ ${run}${k > 0 ? 'yield* __gdp_Ref.set(__gdp_pc, 0); ' : ''}return }` + t.slice(r.end - st.getStart())
        }
        return t
      }
      return `${loads}${seg.map(textOf).join('\n')}\n${stores}yield* __gdp_Ref.set(__gdp_pc, ${k === K - 1 ? 0 : base + k + 2})`
    }
    resumes.push(...segs.slice(1).map((seg, j) => `if (__gdp_p === ${base + j + 2}) {\n${body(seg, j + 1)}\n}`))
    const params = mt.fn.parameters.map(p => p.getText()).join(', ')
    edits.push([mt.fn.getStart(), mt.fn.end, `function* (${params}) {\nconst __gdp_p = yield* __gdp_Ref.get(__gdp_pc)\nif (__gdp_p !== 0) return yield* __gdp_resume()\n${body(segs[0]!, 0)}\n}`])
  })
  const ret = (f.fn.body as ts.Block).statements.at(-1)!
  edits.push([ret.getStart(), ret.getStart(), `const __gdp_pc = yield* __gdp_Ref.make<number>(0)\n${decls.join('\n')}\nconst __gdp_resume = __gdp_Effect.fn('__gdp_resume')(function* () {\nconst __gdp_p = yield* __gdp_Ref.get(__gdp_pc)\n${resumes.join(' else ')}\n})\n`])
  let out = code
  for (const [a, b, t] of edits.sort((x, y) => y[0] - x[0])) out = out.slice(0, a) + t + out.slice(b)
  out = `import {Effect as __gdp_Effect, Ref as __gdp_Ref} from 'effect'\n${out}`
  // One fiber: the service written again, read and checked as any.
  // (by its absolute path, `..` resolved: the checker reads the code written again there, not the file on disk)
  const one = extractEffect(out, {...opts, check: {...opts.check, lawCrossCheck: false}, file: normalize(placed(file)), entry, effect: E, fibers: false})
  if (!one.ok || !one.rule) {
    if (canFallback) return {nonAtomicReason: nonAtomicReason!}
    return {...one, notes: [`read as one fiber's steps (${split.map(mt => `${mt.name}: ${mt.units.length}`).join(', ')}), the service written again:`, out, ...one.notes]}
  }
  const m0 = one.rule.machine, model = one.model!
  // (an integer is two naturals, x and x$neg)
  const local = (n0: string) => { const n = n0.replace(/\$neg$/, ''); return made.has(n) || !!opts.perFiber?.includes(n) || model.outputs.some(o => n === o || n.startsWith(`${o}_`)) || n === 'failed' }
  const shared = Object.keys(m0.state).filter(n => !local(n))
  if (m0.inputs.includes('fiber')) return {ok: false, refusals: [{where: file, what: 'a method takes an argument named fiber (the name the fibers are told apart by)'}], notes: []}
  const lifted = lift(m0, 'fiber', shared)
  const parts = (one.rule as never as {parts: {params: [string, dsl.Kind<unknown>][], inputs: [string, dsl.Kind<unknown>][]}}).parts
  // (the kinds of the requests' choices kept; an integer is its two naturals, x and x$neg, as the machine has it)
  const named = new Set([...lifted.params, ...lifted.inputs]), whole = ([n]: [string, unknown]) => named.has(n) && !named.has(`${n}$neg`)
  // (and the shared integers' kinds: a law reads an integer of the service's as it does where the rule is one fiber's)
  const one2 = one.rule as never as {kindsOfState: () => [string, dsl.Kind<unknown>][], kindsOfCells: () => [string, dsl.Kind<unknown>][]}
  const ints = [...one2.kindsOfState().filter(([n]) => shared.includes(n) && shared.includes(`${n}$neg`)), ...one2.kindsOfCells().filter(([n, k]) => k.vars(n).every(p => !local(p)))]
  const rule = asRule({...lifted, name: `${m0.name}, every fiber`}, Object.fromEntries([...parts.params, ...parts.inputs].filter(whole).concat(ints)))
  // Lifting is not transparent native replay: retain provenance and the explicit non-atomic reason, never the old journal.
  inheritSource(one.rule, rule)
  const names = (one.names ?? []).filter(n => !(n.role === 'state' && local(n.rule)) && n.role !== 'result' && !made.has(n.code))
  const inv = (one.invariants ?? []).filter(l => ![...JSON.stringify(l.holds).matchAll(/"name":"([^"]*)"/g)].some(m => local(m[1]!)))
  if (nonAtomicReason) {
    const token = {}
    rememberNative(token, {enabled: false, complete: false, scope: 'sampled', reason: nonAtomicReason, observations: []})
    attachSource(rule, token, inv)
  }
  const steps = split.map((mt, mi) => ({name: mt.name, steps: mt.units.length, base: (mi + 1) * 100}))
  return {...one, rule, names: [...names, {code: 'fiber', rule: 'fiber', role: 'input'}], invariants: inv, fibers: steps, replay: undefined, ...(declSpans ? {declSpans} : {}),
    notes: [`calls from many fibers at once: ${split.map(mt => `${mt.name} is ${mt.units.length} steps`).join(', ')} (each transaction or Ref operation one), the fibers interleaving them: the rule is every fiber's (lift: each fiber's place and what it carries a map keyed by the input fiber, the service's Refs (${shared.filter(n => !n.endsWith('$neg')).join(', ')}) shared); each other method is one step. A request is one fiber's next step: a fiber in the middle of a call takes its next step whatever method the request names. A failure in a later step ends the call as a return does. A law reads the service's Refs`, ...one.notes],
    source: out}
  } catch (e) {
    if (canFallback && e instanceof Refusal) return {nonAtomicReason: nonAtomicReason!}
    throw e
  }
}

// A run of every fiber's rule as what each fiber does: starts a call (with its arguments), or takes the next step of the
// call it is in.
export {fiberRun} from './fiber-run.ts'

// --- a schedule as the entry ------------------------------------------------------------------------------------------
// A declaration whose value is a Schedule (or a function returning one, its parameters the rule's params): the named
// entry, else the file's one schedule where it has no service.
type SchedEntry = {name: string, expr: ts.Expression, params: string[], s: Setup, declSpan: DeclSpan}
const isSchedule = (s: Setup, e: ts.Expression): boolean => {
  e = strip(e)
  if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && memberName(e.expression.name) === 'pipe' && !apiOf(s, e.expression)) return isSchedule(s, e.expression.expression)
  return (ts.isCallExpression(e) ? apiOf(s, e.expression) : apiOf(s, e))?.startsWith('Schedule.') ?? false
}
function scheduleEntry(code: string, file: string, opts: EffectOptions): SchedEntry | undefined {
  if (!/\bSchedule\b/.test(code)) return undefined
  const s = setupOf(code, placed(file), {}, opts.files), found: SchedEntry[] = []
  for (const st of s.sf.statements) {
    const decls = ts.isVariableStatement(st) ? st.declarationList.declarations.filter(d => ts.isIdentifier(d.name) && d.initializer).map(d => [(d.name as ts.Identifier).text, d.initializer!, d] as const)
      : ts.isFunctionDeclaration(st) && st.name ? [[st.name.text, st, st] as const] : []
    for (const [name, init, declNode] of decls) {
      if (opts.entry && opts.entry !== name) continue
      const f = ts.isFunctionDeclaration(init) ? init : ts.isArrowFunction(strip(init as ts.Expression)) || ts.isFunctionExpression(strip(init as ts.Expression)) ? strip(init as ts.Expression) as ts.FunctionLikeDeclaration : undefined
      const body = f ? lastReturn(f.body) : init as ts.Expression
      if (!body || !isSchedule(s, body) || (f && ts.isBlock(f.body!) && f.body.statements.length > 1)) continue
      found.push({name, expr: body, params: (f?.parameters ?? []).map(p => (ts.isIdentifier(p.name) ? p.name.text : refuse(p, `${text(p)}: a parameter other than a name`))), s, declSpan: declSpanOf(s.sf, declNode)})
    }
  }
  if (opts.entry) return found[0]
  // (a file with a service reads the service; else its one schedule, the exported ones first)
  if (found.length === 0) return undefined
  try { serviceOf(code, file, opts); return undefined } catch (e) { if (!(e instanceof Refusal)) throw e }
  const exported = found.filter(f => new RegExp(`export\\s+(?:const|function)\\s+${f.name}\\b`).test(code))
  const pick = exported.length ? exported : found
  if (pick.length > 1) throw new Refusal(file, `several schedules in the file (${pick.map(f => f.name).join(', ')}): name one (entry)`)
  return pick[0]
}
// The schedule read into its rule, and checked by stepping the file's own schedule on Effect beside it.
function fromScheduleEntry(code: string, file: string, e: SchedEntry, E: Mod, opts: EffectOptions): Extraction {
  const t0 = Date.now(), v4 = 'TxRef' in E, s = e.s
  const params = new Map<ts.Node, string>()
  const fnDecl = (() => { let n: ts.Node | undefined = e.expr; while (n && !ts.isFunctionLike(n)) n = n.parent; return n as ts.FunctionLikeDeclaration | undefined })()
  for (const p of fnDecl?.parameters ?? []) if (ts.isIdentifier(p.name)) params.set(p, p.name.text)
  const P = new Parts()
  for (const n of e.params) P.params.set(n, dsl.nat)
  let sr: ScheduleRule
  try { sr = scheduleRule(readSchedule(e.expr, {api: x => apiOf(s, x), checker: s.checker, v4, params, sf: s.sf}, P).frag, P, e.name, v4) } catch (x) {
    if (x instanceof Refusal) return {ok: false, refusals: [{where: x.where, what: x.what}], notes: []}
    throw x
  }
  const notes = [`${e.name} is an Effect ${v4 ? '4' : '3'} Schedule: each step is one of its decisions (go on after a delay, or stop), at the time the attempt before it ended; attempt, retries, delay, elapsed and done are the rule's own${e.params.length ? `; its parameters (${e.params.join(', ')}) are the rule's params, naturals` : ''}`, ...sr.notes]
  const modules = {effect: E, ...Object.fromEntries(Object.entries(E).map(([k, x]) => [`effect/${k}`, x])), ...opts.modules}
  const box = sandbox(code, file, [e.name], modules, undefined, opts.files)
  const value = box.get(e.name), make = (p: Record<string, number>) => (typeof value === 'function' ? (value as (...a: number[]) => unknown)(...e.params.map(n => p[n]!)) : value)
  const runs = (opts.check as {runs?: number} | undefined)?.runs ?? 60, c = scheduleConforms(sr, make, E, {runs, depth: 14})
  const evidence = {runs, requests: c.checked, fromStates: 0, probes: {conditions: 0, witnesses: 0, steps: 0}, refusedBoth: 0, outside: 0, edge: 0, compiledAgreed: c.checked, coverage: {arms: 0, hit: 0, missed: []}, ms: Date.now() - t0, ...(c.failure ? {mismatch: c.failure} : {})}
  const source = `// ${e.name}: ${e.expr.getText().replace(/\s+/g, ' ')}\n${sr.rule.machine.name}: state ${Object.keys(sr.rule.machine.state).join(', ')}; inputs ${sr.rule.machine.inputs.join(', ')}${sr.rule.machine.params.length ? `; params ${sr.rule.machine.params.join(', ')}` : ''}`
  // Schedule conformance checks transitions, not native source-law semantics.
  attachSource(sr.rule, evidence, [])
  if (c.failure) return {ok: false, rule: sr.rule, source, refusals: [{where: file, what: `the rule and Effect's own schedule part: ${c.failure}`}], notes, names: sr.names, evidence}
  return {ok: true, rule: sr.rule, source, refusals: [], notes, names: sr.names, evidence, schedule: sr, declSpans: [e.declSpan], replay: run => replaySchedule(sr, make(run.params), E, run)} as Extraction
}
// A schedule written as source (an expression over Schedule and Duration, with `params` its free names) read into its
// rule and checked against the schedule Effect makes of it: fromSchedule('Schedule.exponential("10 millis").pipe(Schedule.upTo({times: 5}))', {effect}).
export function fromSchedule(source: string, opts: {effect: Mod, params?: string[], name?: string, runs?: number}): Extraction {
  const ps = opts.params ?? [], name = opts.name ?? 'schedule'
  const code = `import {Duration, Effect, Schedule} from 'effect'\nexport const ${name} = (${ps.map(p => `${p}: number`).join(', ')}) => ${source}\n`
  return extractEffect(code, {file: 'schedule.ts', entry: name, effect: opts.effect, check: {runs: opts.runs ?? 60}} as EffectOptions)
}

// The service a file has: of its declarations (the exported ones first), those whose make effect reads, one make effect
// however many names reach it (make, and a Layer of it).
function serviceOf(code: string, file: string, opts: EffectOptions): string {
  const s = setupOf(code, placed(file), {}, opts.files), found: [string, ts.Node][] = []
  const exported = (st: ts.Statement) => !!(ts.canHaveModifiers(st) && ts.getModifiers(st)?.some(x => x.kind === ts.SyntaxKind.ExportKeyword))
  for (const pass of [true, false]) {
    for (const st of s.sf.statements.filter(x => exported(x) === pass)) {
      const names = ts.isVariableStatement(st) ? st.declarationList.declarations.flatMap(d => (ts.isIdentifier(d.name) ? [d.name.text] : []))
        : (ts.isFunctionDeclaration(st) || ts.isClassDeclaration(st)) && st.name ? [st.name.text, ...(ts.isClassDeclaration(st) ? st.members.flatMap(x => (ts.isPropertyDeclaration(x) && ts.isIdentifier(x.name) ? [`${st.name!.text}.${x.name.text}`] : [])) : [])] : []
      for (const n of names) { try { const f = factoryOf(s, n); if (!found.some(([, g]) => g === f.fn)) found.push([n, f.fn]) } catch (e) { if (!(e instanceof Refusal)) throw e } }
    }
    if (found.length) break
  }
  if (found.length > 1) throw new Refusal(file, `several services in the file (${found.map(([n]) => n).join(', ')}): name one (entry)`)
  return found[0]?.[0] ?? refuse(s.sf.statements[0] ?? s.sf, 'no make effect in the file (an Effect.gen whose Refs its methods write, a function returning one, Effect.fn, or Layer.effect of one): name the entry')
}

// A rule written by hand beside a running service: `runs` runs of `depth` requests drawn by `draw` (the rule's inputs),
// each made of the service by `request` (an effect, run with the clock at the input named by `now`) and of the rule.
// They must fail together (the rule's assumption or step refuses where the effect fails), and after each step every
// field `observe` reads of the service (an effect or a value) must be the rule's state's, or `view`'s of it.
export type Service<S> = {
  effect: Mod,
  make: (params: Record<string, unknown>) => unknown,
  request: (service: S, input: Record<string, unknown>, params: Record<string, unknown>) => unknown,
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  observe?: (service: S, result: any, input: Record<string, unknown>) => unknown,
  view?: (state: Record<string, unknown>, input: Record<string, unknown>) => Record<string, unknown>,
  now?: string,
}
export function conforms<S>(r: Rule, svc: Service<S>, opts: {draw: (rand: Rand) => Record<string, unknown>, params?: (rand: Rand) => Record<string, unknown>, runs?: number, depth?: number, seed?: number}): {checked: number, failure?: string} {
  const R = runner(svc.effect), rand = seeded(opts.seed ?? 1), g = r.compiled(), interp = interpret(r.machine), isEffect = (x: unknown) => svc.effect.Effect.isEffect(x) as boolean
  let checked = 0
  for (let run = 0; run < (opts.runs ?? 100); run++) {
    const params = opts.params?.(rand) ?? {}, ps = r.encodeParams(params as never), m0 = svc.make(params), made = isEffect(m0) ? R.exit(m0, 0) : {ok: true as const, value: m0}
    if (!made.ok) return {checked, failure: `the service with ${JSON.stringify(params)} fails to be made: ${made.error}`}
    const self = made.value as S, sent: string[] = []
    let st = g.init(ps)
    for (let d = 0; d < (opts.depth ?? 12); d++) {
      const input = opts.draw(rand), now = svc.now ? Number(input[svc.now]) : 0
      let enc, ok: boolean
      try { enc = r.encodeInput(input as never, params as never) } catch (e) { return {checked, failure: `${JSON.stringify(input)} is outside the rule's inputs: ${(e as Error).message}`} }
      sent.push(JSON.stringify(input))
      const at = `${Object.keys(params).length ? `with ${JSON.stringify(params)}, ` : ''}after ${sent.join(', ')}`
      try { ok = allowed(r.machine, interp, ps, st, enc) && (g.step(ps, g.fork(st), enc), true) } catch { ok = false }
      const x = R.exit(svc.request(self, input, params), now)
      if (ok !== x.ok) return {checked, failure: `${at}: the ${x.ok ? 'service takes the request' : `service fails (${(x as {error: string}).error})`}, the rule ${ok ? 'takes it' : 'refuses it'}`}
      if (!ok) continue
      st = g.step(ps, st, enc)
      if (svc.observe) {
        let o = svc.observe(self, (x as {value: unknown}).value, input)
        if (isEffect(o)) o = R.run(o, now)
        const mine = r.decode(st) as Record<string, unknown>, want = svc.view ? svc.view(mine, input) : mine
        for (const [k, v] of Object.entries(o as Record<string, unknown>)) if (JSON.stringify(v) !== JSON.stringify(want[k])) return {checked, failure: `${at}: the service's ${k} is ${JSON.stringify(v)}, the rule's ${JSON.stringify(want[k])}`}
      }
      checked++
    }
  }
  return {checked}
}

// The decoded Schema frontend is independent of service extraction and keeps Effect optional.
export {fromSchema, SchemaError, SchemaKind} from './effect-schema.ts'
export type {SchemaConstraint, SchemaDiagnostic, SchemaLike, SchemaOptions, SchemaReport, SchemaSymbolic, SchemaValue} from './effect-schema.ts'

// First-class `@effect/workflow` (Effect 3.x) & `effect/workflow` (Effect 4.x) verification frontend (zero Effect imports).
export {
  WORKFLOW_STATUS,
  WorkflowShieldDenied,
  auditWorkflowDeterminism,
  auditWorkflowSourceDeterminism,
  checkWorkflowJournalCompatibility,
  createWorkflowShield,
  extractWorkflow,
  gatedActivity,
  inspectWorkflowSource,
  isWorkflowShieldDenied,
  memoryShieldStore,
  proveCrashReplayEquivalence,
  proveWorkflow,
  proveWorkflowLiveness,
  proveWorkflowMigration,
  shieldedActivity,
  workflowConforms,
  workflowRule,
} from './effect-workflow.ts'
export type {
  ActivityContext,
  CrashReplayEquivalenceResult,
  DurableShieldStore,
  ExtractWorkflowOptions,
  ExtractedWorkflow,
  GatedActivityGateOptions,
  GatedActivityShieldOptions,
  JournalCompatibilityIssue,
  ShieldCheckpoint,
  ShieldRecordedDecision,
  ShieldedActivityOptions,
  WorkflowActivityStep,
  WorkflowAuditSummary,
  WorkflowAwaitStep,
  WorkflowConformanceResult,
  WorkflowDeterminismOptions,
  WorkflowDeterminismReport,
  WorkflowDeterminismViolation,
  WorkflowLivenessOptions,
  WorkflowLivenessResult,
  WorkflowMigrationOptions,
  WorkflowMigrationResult,
  WorkflowModel,
  WorkflowProofResult,
  WorkflowRuntime,
  WorkflowRuntimeModules,
  WorkflowScenario,
  WorkflowShield,
  WorkflowShieldOptions,
  WorkflowSleepStep,
  WorkflowSpec,
  WorkflowStatus,
  WorkflowStepAst,
  WorkflowStepMeta,
  WorkflowStepSpec,
  WorkflowViolationKind,
} from './effect-workflow.ts'
