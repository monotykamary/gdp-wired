// "From leads to to" with no rank stated, where the rank fitted to the runs (core/cycles.ts's findLeadsTo) is not the
// one: a rank made of the rule's own terms, chosen by the steps it must lower. Its components are drawn from
// - the control: a variable its kind bounds (a chart's state, a status, a flag), ranked by the steps between its
//   values (each strongly connected set of values one level, the levels in the order the steps go);
// - the distances the rule compares: for each comparison a < b or a <= b of its guards, its steps, the law and the
//   helpful requests (the request's own inputs replaced by what it sends), over the state, the params and the cells
//   they read, the distance until it changes (b ∸ a, a + 1 ∸ b and the like): a counter up to a limit, a clock up to a
//   deadline, a timestamp's distance from the time;
// - a state variable alone, and the constant 0.
// The steps are taken from runs from the start and from random states the laws allow, where `from` holds and `to`
// doesn't (the kernel's goals are about every such state, reached or not): a helpful request's in its region must
// lower the rank unless strong fairness permits an upward handoff. Under weak fairness a step that leaves a
// region must also lower; the remaining steps must not raise the rank. Components are
// chosen in order, each one no step raises that lowers the most of those left. The rank is then the kernel's
// (proveLiveness), with the invariants inferLaws finds where its goals need some. Nothing new is trusted.
import {type C, type E, type Law, type Machine, type Rand, type Request, type State, evalC, evalE, interpret, seeded, walk} from './machine.ts'
import {type Liveness, type Subst, falseC, livenessHelpful, livenessParts, plainOf, substC, substE} from '../kernel/kernel.ts'
import {clock, proveLiveness, proveProgress, proveStepLaws, withDeadline} from '../kernel/prove.ts'
import {allowed, watch} from './watch.ts'
import {type LeadsVerdict, showE} from './cycles.ts'
import {inferLaws} from './infer.ts'
import {type EverystateHook, findLassoWithEverystate} from './tla.ts'
import {isSourceBound} from './source-check.ts'
import {withStageDeadline} from './dsl-deadline.ts'
import {BudgetExpired, WallExpired} from './wall.ts'
import {WatchdogExpired} from './search-watchdog.ts'
import {findAdversaryRingWithGames, synthesizeLivenessWithGames} from './game-synth.ts'

type Env = Record<string, number>
// `rule`: the rule the machine is, for inferLaws (which draws its runs and states by the rule's kinds).
export type Draws = {params: (rand: Rand, bound: number) => Env, input: (rand: Rand, bound: number, ps: Env) => Request, state?: (rand: Rand, bound: number) => Env, rule?: Parameters<typeof inferLaws>[0]}
type Step = {ps: Env, s: State, t: State, lower: boolean, handoffs?: {from: number[], to: number[]}}
const id = (t: unknown) => JSON.stringify(t)
const k = (value: number): E => ({op: 'const', value}), v = (name: string): E => ({op: 'var', name})
const sub = (a: E, b: E): E => ({op: 'sub', a, b}), plus1 = (a: E): E => ({op: 'add', a, b: k(1)})

// The comparisons a condition or term makes, each side a term.
function comparisons(t: unknown): [E, E][] {
  const out: [E, E][] = []
  walk(t, o => { if ((o.op === '<' || o.op === '<=' || o.op === '=') && typeof o.a === 'object' && typeof o.b === 'object') out.push([o.a as E, o.b as E]) })
  // (a side that decides a flag or a quantifier is no term of the state)
  return out.filter(p => { let plain = true; walk(p, o => { if (o.op === 'flag' || o.op === 'all') plain = false }); return plain })
}
const reads = (e: E, names: string[]): boolean => { let hit = false; walk(e, o => { if (o.op === 'var' && names.includes(o.name as string)) hit = true }); return hit }
const constant = (e: E): boolean => { let c = true; walk(e, o => { if (o.op === 'var' || o.op === 'get') c = false }); return c }

// The candidate components that don't depend on the steps: the distances, each variable alone.
function distances(m: Machine, l: Liveness): E[] {
  const helpful = livenessHelpful(l), atoms: [E, E][] = [...comparisons([m.step, m.assume, l.from, l.to, helpful.map(h => h.when)])]
  // a guard as the helpful request meets it: its inputs replaced by the terms it sends
  for (const h of helpful) {
    const s = {vars: h.request, maps: {}, flags: {}}
    for (const [a, b] of comparisons([m.step, m.assume])) atoms.push([substE(a, s), substE(b, s)])
  }
  const out = new Map<string, E>()
  const add = (e: E) => { if (!constant(e) && !reads(e, m.inputs)) out.set(id(e), e) }
  for (const [a, b] of atoms) {
    if (reads(a, m.inputs) || reads(b, m.inputs) || constant(a) && constant(b)) continue
    for (const e of [sub(b, a), sub(a, b), sub(plus1(a), b), sub(plus1(b), a)]) add(e)
  }
  for (const x of Object.keys(m.state)) add(v(x))
  return [...out.values()]
}

// A variable's values ranked by the steps between them: each strongly connected set one level, a level above every one
// a step goes to from it (Tarjan's components, then the longest path down).
function controlRank(x: E, value: (e: E, st: Step, after: boolean) => number, steps: Step[]): E | undefined {
  const graph = new Map<number, Set<number>>()
  const node = (a: number) => graph.get(a) ?? (graph.set(a, new Set()), graph.get(a)!)
  for (const st of steps) { const a = value(x, st, false), b = value(x, st, true); if (Number.isNaN(a) || Number.isNaN(b)) return undefined; node(b); if (a !== b) node(a).add(b) }
  if (graph.size < 2 || graph.size > 16) return undefined
  const index = new Map<number, number>(), low = new Map<number, number>(), comp = new Map<number, number>(), stack: number[] = []
  let n = 0, c = 0
  const visit = (a: number): void => {
    index.set(a, n); low.set(a, n++); stack.push(a)
    for (const b of graph.get(a)!) {
      if (!index.has(b)) { visit(b); low.set(a, Math.min(low.get(a)!, low.get(b)!)) } else if (!comp.has(b)) low.set(a, Math.min(low.get(a)!, index.get(b)!))
    }
    if (low.get(a) === index.get(a)) { let b: number; do { b = stack.pop()!; comp.set(b, c) } while (b !== a); c++ }
  }
  for (const a of graph.keys()) if (!index.has(a)) visit(a)
  const level = new Map<number, number>()
  // (Tarjan numbers a component after every one it reaches: so in that order each level is known before it is needed)
  const members = Array.from({length: c}, (_, i) => [...graph.keys()].filter(a => comp.get(a) === i))
  for (const ms of members) {
    let lv = 0
    for (const a of ms) for (const b of graph.get(a)!) if (comp.get(b) !== comp.get(a)) lv = Math.max(lv, level.get(comp.get(b)!)! + 1)
    level.set(comp.get(ms[0]!)!, lv)
  }
  const values = [...graph.keys()].sort((p, q) => p - q).map(a => [a, level.get(comp.get(a)!)!] as const)
  if (values.every(([, lv]) => lv === 0)) return undefined
  return values.slice(0, -1).reduceRight<E>((rest, [a, lv]) => ({op: 'if', c: {op: '=', a: x, b: k(a)}, then: k(lv), else: rest}), k(values.at(-1)![1]))
}

// The variables a kind law bounds by a small constant (x < c, x <= c).
const bounded = (m: Machine, laws: Law[]): string[] => {
  const out = new Set<string>()
  for (const law of laws) if (!law.forall) walk(law.holds, o => {
    const a = o.a as E | undefined, b = o.b as E | undefined
    if ((o.op === '<' || o.op === '<=') && a?.op === 'var' && a.name in m.state && b?.op === 'const' && b.value <= 32) out.add(a.name)
  })
  return [...out]
}

export function leadsByTerms(m: Machine, laws: Law[], l: Liveness, draws: Draws, opts: {ms?: number, everystate?: EverystateHook} = {}): LeadsVerdict {
  const t0 = clock(), until = t0 + (opts.ms ?? 10_000), rand = seeded(31), run = interpret(m), helpful = livenessHelpful(l)
  if (opts.everystate) {
    const ring = findRing(m, laws, l, draws, {ms: Math.min(1500, Math.max(200, (until - t0) / 4)), everystate: opts.everystate})
    if (ring?.verdict.refuted) {
      return {proven: false, checked: false, goal: `${l.name} @liveness (refuted by fair lasso)`, stuck: 'sat', why: `refuted by kernel-checked fair ring (${ring.verdict.fair?.join(', ') ?? 'fair'}) seeded by everystate`}
    }
  }
  const env = (ps: Env, st: State): Env => ({...ps, ...st.scalars})
  const holds = (c: C, ps: Env, st: State) => { try { return evalC(c, env(ps, st), st, m) } catch { return undefined } }
  const pending = (ps: Env, st: State) => holds(l.from, ps, st) === true && holds(l.to, ps, st) === false
  const regions = (ps: Env, st: State) => helpful.map(h => holds(h.when, ps, st) === true)
  const steps: Step[] = [], finishes = new Set<number>()
  const strong = l.fairness === 'strong'
  const takenIn = (ps: Env, st: State, input: Request, was: boolean[]) => helpful.flatMap((h, i) =>
    was[i] && Object.entries(h.request).every(([name, term]) => evalE(term, env(ps, st), st, m) === input[name]) ? [i] : [])
  // One step from a pending state: a helpful request in its region (its named inputs at the state, the rest drawn), or
  // any request; kept where it stays pending.
  const take = (ps: Env, st: State, bound: number, h?: number): State | undefined => {
    for (let tries = 0; tries < 20; tries++) {
      try {
        const input = draws.input(rand, bound, ps)
        if (h !== undefined) for (const [x, t] of Object.entries(helpful[h]!.request)) input[x] = evalE(t, env(ps, st), st, m)
        if (!allowed(m, run, ps, st, input)) continue
        const next = run.step(ps, st, input)
        if (pending(ps, st)) {
          const was = regions(ps, st), nextPending = pending(ps, next)
          if (strong) {
            const from = takenIn(ps, st, input, was)
            if (nextPending) steps.push({ps, s: st, t: next, lower: false, handoffs: {from, to: regions(ps, next).flatMap((b, i) => b ? [i] : [])}})
            else if (holds(l.to, ps, next)) for (const i of from) finishes.add(i)
          } else if (nextPending) {
            const now = regions(ps, next)
            steps.push({ps, s: st, t: next, lower: h !== undefined || was.some((r, i) => r && !now[i])})
          }
        }
        return next
      } catch { /* refused: another */ }
    }
    return undefined
  }
  const pick = (ps: Env, st: State): number | undefined => { const rs = regions(ps, st).flatMap((r, i) => (r ? [i] : [])); return rs.length && rand(2) ? rs[rand(rs.length)] : undefined }
  const sampleUntil = t0 + Math.min(1500, (until - t0) / 8)
  // runs from the start
  for (const bound of [2, 4, 8]) for (let trial = 0; trial < 20 && clock() < sampleUntil; trial++) {
    let ps: Env, st: State | undefined
    try { ps = draws.params(rand, bound); if (m.pre && !evalC(m.pre, ps, {scalars: {}, maps: {}}, m)) continue; st = run.init(ps) } catch { continue }
    for (let turn = 0; turn < 80 && st; turn++) st = pending(ps, st) ? take(ps, st, bound, pick(ps, st)) : take(ps, st, bound)
  }
  // random states the laws allow
  if (!m.history) for (let trial = 0, found = 0; trial < 4000 && found < 300 && clock() < sampleUntil; trial++) {
    const bound = 4
    let ps: Env
    try { ps = draws.params(rand, bound); if (m.pre && !evalC(m.pre, ps, {scalars: {}, maps: {}}, m)) continue } catch { continue }
    const scalars: Env = {...Object.fromEntries(Object.keys(m.state).map(n => [n, rand(8)])), ...(draws.state?.(rand, bound) ?? {})}
    const st: State = {scalars, maps: Object.fromEntries(Object.keys(m.maps ?? {}).map(n => [n, new Map(Array.from({length: rand(3)}, () => [rand(bound + 1), rand(bound + 1)] as const))]))}
    try { if (!pending(ps, st) || !laws.every(law => watch(m, run, law, ps, bound).start(st))) continue } catch { continue }
    found++
    take(ps, st, bound, pick(ps, st))
  }
  // Strong fairness allows an ordinary step to leave a region at the same rank. A helpful step may also keep
  // the rank if it hands off to a strictly higher-level region. Propose levels from sampled distances to a
  // helping region observed to finish; the unchanged checker must prove each handoff, descent and enabledness.
  const dist = helpful.map((_, i) => finishes.has(i) ? 0 : helpful.length)
  if (strong && !l.levels) for (let round = 0; round < helpful.length; round++) {
    for (const {handoffs} of steps) if (handoffs) for (const i of handoffs.from) for (const j of handoffs.to) {
      dist[i] = Math.min(dist[i]!, dist[j]! + 1)
    }
  }
  const levels = strong ? l.levels ?? dist.map(d => helpful.length - d) : undefined
  const mustLower = (from: number[], to: number[]) => from.some(i => !to.some(j => levels![i]! < levels![j]!))
  if (levels) for (const s of steps) if (s.handoffs) s.lower = mustLower(s.handoffs.from, s.handoffs.to)
  const goalOf = (rank: E[]): Liveness => ({...l, rank, ...(levels ? {levels} : {})})
  // A goal's counterexample as a step (the kernel names a cell by its map and its key's linear form, `M[d:1,1:2]`): the
  // state, params and request it gives (0 where it gives none), stepped by the interpreter. The step a goal fails at
  // is one the rank must allow; so the ranks are chosen again with it, a few rounds.
  const fromWitness = (w: Record<string, number>, goal: string): boolean => {
    const ps = Object.fromEntries(m.params.map(p => [p, w[p] ?? 0])), maps: State['maps'] = Object.fromEntries(Object.keys(m.maps ?? {}).map(n => [n, new Map()]))
    for (const [name, x] of Object.entries(w)) {
      const at = name.indexOf('[')
      if (at < 0 || !name.endsWith(']') || !maps[name.slice(0, at)]) continue
      let key = 0
      for (const part of name.slice(at + 1, -1).split(',')) { const c = part.lastIndexOf(':'), n = part.slice(0, c); key += Number(part.slice(c + 1)) * (n === '1' ? 1 : w[n] ?? 0) }
      if (Number.isInteger(key) && key >= 0) maps[name.slice(0, at)]!.set(key, x)
    }
    const st: State = {scalars: Object.fromEntries(Object.keys(m.state).map(x => [x, w[x] ?? 0])), maps}
    const input: Request = Object.fromEntries(m.inputs.map(i => [i, w[i] ?? 0]))
    try {
      if (!pending(ps, st) || !allowed(m, run, ps, st, input)) return false
      const next = run.step(ps, st, input)
      if (!pending(ps, next)) return false
      const was = regions(ps, st), now = regions(ps, next), h = /helpful request (\d+)/.exec(goal)
      const lower = strong ? (h ? mustLower([Number(h[1]) - 1], now.flatMap((b, i) => b ? [i] : [])) :
        mustLower(takenIn(ps, st, input, was), now.flatMap((b, i) => b ? [i] : []))) : !!h || was.some((r, i) => r && !now[i])
      steps.push({ps, s: st, t: next, lower})
      return true
    } catch { return false }
  }
  if (!steps.length) return {proven: false, checked: false, why: 'no step sampled from a state where it is pending'}
  // The components, then the ranks: each component the one no step raises that lowers the most steps left to lower.
  const value = (e: E, ps: Env, st: State) => { try { return evalE(e, env(ps, st), st, m) } catch { return NaN } }
  const fixed = distances(m, l), text = (rank: E[]) => `(${rank.map(showE).join(', ')})`, tried = new Set<string>()
  // the control: the variables a kind law bounds, and the cells `from` and `to` read at a key of the params (a liveness
  // about every key reads its key's cells: a status per key)
  const cells = new Map<string, E>()
  walk([l.from, l.to], o => { if (o.op === 'get' && !reads(o.key as E, [...m.inputs, ...Object.keys(m.state)]) && !id(o.key).includes('"op":"get"')) cells.set(id(o), o as unknown as E) })
  const controls = [...bounded(m, laws).map(v), ...cells.values()]
  let last: ReturnType<typeof proveLiveness> | undefined, best: E[] | undefined
  // (the ranks alone until two thirds of the time are spent: the rest for the invariants the first one needs)
  const ranksUntil = until - (until - clock()) / 3
  for (let round = 0; round < 6 && ranksUntil - clock() > 200; round++) {
    const cands = [...controls.map(x => controlRank(x, (e, st, after) => value(e, st.ps, after ? st.t : st.s), steps)).filter((e): e is E => !!e), ...fixed]
    const vals = cands.map(e => steps.map(st => [value(e, st.ps, st.s), value(e, st.ps, st.t)] as const))
    const build = (banned: Set<number>): E[] | undefined => {
      let left = steps.map((_, i) => i)
      const rank: number[] = []
      for (let turn = 0; turn < 4 && left.some(i => steps[i]!.lower); turn++) {
        let pick = -1, most = 0
        for (let c = 0; c < cands.length; c++) {
          if (banned.has(c) || rank.includes(c)) continue
          const vs = vals[c]!
          if (!left.every(i => vs[i]![1] <= vs[i]![0])) continue
          const n = left.filter(i => steps[i]!.lower && vs[i]![1] < vs[i]![0]).length
          if (n > most) (pick = c, most = n)
        }
        if (pick < 0) return undefined
        rank.push(pick)
        left = left.filter(i => !(vals[pick]![i]![1] < vals[pick]![i]![0]))
      }
      return left.some(i => steps[i]!.lower) ? undefined : (rank.length ? rank.map(c => cands[c]!) : [k(0)])
    }
    // the first rank, then those without its first component
    const ranks: E[][] = [], first = build(new Set())
    if (first) ranks.push(first)
    for (let c = 0; c < cands.length && ranks.length < 3 && first; c++) {
      if (id(cands[c]) !== id(first[0])) continue
      const r = build(new Set([c]))
      if (r && !ranks.some(x => id(x) === id(r))) ranks.push(r)
    }
    const fresh = ranks.filter(r => !tried.has(id(r)))
    if (!fresh.length) break
    let learnt = false
    for (const rank of fresh) {
      const ms = ranksUntil - clock()
      if (ms < 200) break
      tried.add(id(rank)); best ??= rank
      last = withStageDeadline(clock() + ms * (strong ? 0.9 : 1 / 3), () => proveLiveness(m, laws, goalOf(rank)), () => undefined)
      if (last?.proven && last.checked) return {proven: true, checked: true, rank, levels, laws: [], evidence: {machine: m, laws, liveness: goalOf(rank), report: last}, found: {rank: text(rank), laws: []}}
      if (last?.failed?.witness && fromWitness(last.failed.witness, last.failed.goal)) learnt = true
    }
    if (!learnt) break
  }
  if (!best) {
    if (until - clock() > 250) {
      const gs = synthesizeLivenessWithGames(m, laws, l, draws, {ms: until - clock(), refute: refutedBy})
      if (gs.proven && gs.checked) return gs
    }
    return {proven: false, checked: false, why: `no rank of the rule's terms that the ${steps.length} steps sampled allow`}
  }
  // the first rank with the invariants its goals need
  const rank = best, lv: Liveness = goalOf(rank), ms = until - clock()
  if (ms > 300) {
    const {stay, cover, helps} = livenessParts(m, lv), inf = inferLaws(draws.rule ?? m, laws, [stay, cover, ...helps], {ms: ms * 0.65, ...(opts.everystate ? {everystate: opts.everystate} : {})})
    const kept = inf.found.filter(f => !f.law.some?.length), more = kept.map(f => f.law)
    if (inf.proven && more.length) {
      const again = withStageDeadline(until, () => proveLiveness(m, [...laws, ...more], lv), () => undefined)
      if (again?.proven && again.checked) return {proven: true, checked: true, rank, levels: lv.levels, laws: more, evidence: {machine: m, laws: [...laws, ...more], liveness: lv, report: again}, found: {rank: text(rank), laws: kept.map(f => f.text)}}
    }
  }
  if (until - clock() > 250) {
    const gs = synthesizeLivenessWithGames(m, laws, l, draws, {ms: until - clock(), refute: refutedBy})
    if (gs.proven && gs.checked) return gs
  }
  const failed = last?.failed ? {goal: last.failed.goal, stuck: last.failed.stuck, ...(last.failed.witness ? {witness: last.failed.witness} : {})} : {}
  return {proven: false, checked: false, rank, found: {rank: text(rank), laws: []}, ...failed, why: `rank ${text(rank)} of the rule's terms, from ${steps.length} steps sampled; the kernel's goals not proven with it`}
}

// --- a run that never gets there ------------------------------------------------------------------------------------

// A leads-to refuted by a run: a stem (requests from the start, at `params`) to a state of the first of a ring of sets
// where `from` holds and `to` doesn't; then round the ring forever: from each set R_j its request (a term per input over
// the state and params; inputs left out are 0), which the kernel proves allowed in every reachable state of R_j and
// taking it into R_{j+1} (R_n = R_0) with `from` kept and `to` not reached (kernel.ts's progressObligations). Which of
// Live.lean's fairness hypotheses the run meets, each helpful request h (its named inputs, its region W) checked:
// - 'taken' (sleads_sound: h taken infinitely often): some R_j's request names h's inputs as h does;
// - 'weak' (sleads_wf_soundA: h taken infinitely often where from some point on it is always allowed): taken, or in
//   some R_j no request with h's named inputs is allowed (a step law whose `then` is false);
// - 'strong' (sleads_sf_soundA: h taken in W infinitely often where it is allowed in W infinitely often): taken at some
//   R_j inside W (R_j's own request allowed there, a step law with R_j's request outside W false), or in every R_j no
//   request with h's named inputs is allowed in W.
// "Allowed" is the machine's assumption: the condition `a` of the theorems the kernel's claims use (the machine's own,
// or a sums rule's, which implies it where the machine is), so a request no state of R_j allows is not enabled there in
// their sense either. The law is refuted when the run meets its fairness (strong where it says so, else weak). Nothing is
// trusted beyond the kernel's goals; the params meet the precondition and the stem runs on the interpreter. Untrusted,
// as the rest of this file.
export type Ring = {params: Env, stem: Request[], sets: {holds: C, request: Record<string, E>}[]}
export type Fairness = 'taken' | 'weak' | 'strong'
export type RingVerdict = {refuted: boolean, fair?: Fairness[], why?: string}
const historyQueries = (m: Machine): string[] => Object.keys(m.history?.queries ?? {})
const unsupportedRingMachine = (m: Machine): boolean => {
  // Facts can restrict which parameters start a run. No name or bounded
  // sample certifies a universally quantified fact. Refuse derived inputs,
  // external functions, primitive traps and non-scalar client requests too.
  if (m.primitiveFailure || m.facts?.length || Object.keys(m.fns ?? {}).length || Object.keys(m.leasts ?? {}).length ||
      m.inputMaps?.length || Object.keys(m.counts ?? {}).length || Object.keys(m.sums ?? {}).length) return true
  if (!m.history) return false
  // The progress check supplies placeholders for original history queries.
  // It can show enabledness only if the real assumption cannot read them.
  let flag = false
  walk(m.assume, o => { if (o.op === 'flag') flag = true })
  return !!(m.history.prune || flag || m.assume && readsC(m.assume, historyQueries(m)) ||
    Object.values(m.step.maps ?? {}).some(w => 'each' in w))
}
const natural = (x: unknown): boolean => typeof x === 'number' && Number.isSafeInteger(x) && x >= 0
function ringScope(m: Machine) {
  const plain = plainOf(m), vars = new Set([...m.params, ...Object.keys(plain.state)])
  // Quantified/flag conditions and functions are not client policy syntax;
  // all reads must be of explicit old state or parameters at every step.
  function term(t: E, depth = 0): boolean {
    if (!t || depth > 64) return false
    const sub = (x: E) => term(x, depth + 1)
    switch (t.op) {
      case 'var': return vars.has(t.name)
      case 'const': return natural(t.value)
      case 'get': return Object.hasOwn(plain.maps ?? {}, t.map) && sub(t.key)
      case 'if': return condition(t.c, depth + 1) && sub(t.then) && sub(t.else)
      case 'mul': return natural(t.k) && sub(t.a)
      case 'proj': return (t.k === 0 || t.k === 1) && sub(t.a)
      case 'add': case 'sub': case 'max': case 'min': case 'prod': case 'tup': return sub(t.a) && sub(t.b)
      default: return false
    }
  }
  function condition(c: C, depth = 0): boolean {
    if (!c || depth > 64) return false
    switch (c.op) {
      case '<': case '<=': case '=': return term(c.a, depth + 1) && term(c.b, depth + 1)
      case 'and': case 'or': return Array.isArray(c.xs) && c.xs.every(x => condition(x, depth + 1))
      case 'not': return condition(c.x, depth + 1)
      case 'all': case 'flag': return false
      default: return false
    }
  }
  return {term, condition}
}
const postState = (m: Machine): Subst => {
  const plain = plainOf(m) // log sums are state in the actual postcondition
  return {vars: Object.fromEntries(Object.keys(plain.state).map(x => [x, v(`${x}'`)])),
    maps: Object.fromEntries(Object.keys(plain.maps ?? {}).map(map => [map, (key: E): E => ({op: 'get', map: `${map}'`, key})])), flags: {}}
}
export function refutedBy(m: Machine, laws: Law[], l: Liveness, ring: Ring): RingVerdict {
  try { return checkRing(m, laws, l, ring) }
  catch (e) {
    if (e instanceof BudgetExpired || e instanceof WallExpired || e instanceof WatchdogExpired) throw e
    return {refuted: false, why: String(e)}
  }
}
function checkRing(m: Machine, laws: Law[], l: Liveness, ring: Ring): RingVerdict {
  if (isSourceBound(m, [...laws, l])) return {refuted: false, why: 'a model ring is not a source counterexample'}
  if (unsupportedRingMachine(m)) return {refuted: false, why: 'ring proof does not support these machine facts, functions, requests or history effects'}
  livenessParts(m, {...l, rank: [k(0)]})
  const n = ring.sets.length, queries = historyQueries(m), inputs = m.inputs.filter(i => !queries.includes(i))
  const run = interpret(m), helpful = livenessHelpful(l), scope = ringScope(m)
  const exactNaturals = (xs: object, names: string[]) => Object.keys(xs).length === names.length && names.every(name => Object.hasOwn(xs, name) && natural((xs as Record<string, unknown>)[name]))
  if (!n) return {refuted: false, why: 'no set'}
  if (!exactNaturals(ring.params, m.params) || ring.stem.some(req => !exactNaturals(req, inputs))) return {refuted: false, why: 'malformed ring parameters or stem request'}
  if (![l.from, l.to, ...helpful.map(h => h.when), ...ring.sets.map(s => s.holds)].every(c => scope.condition(c)))
    return {refuted: false, why: 'ring predicates must read only the state and parameters'}
  if ([...helpful, ...ring.sets].some(s => Object.entries(s.request).some(([name, t]) => !inputs.includes(name) || !scope.term(t))))
    return {refuted: false, why: 'ring request needs a client field and a state-relative value'}
  if (m.pre && !evalC(m.pre, ring.params, {scalars: {}, maps: {}}, m)) return {refuted: false, why: 'the params break the precondition'}
  let st = run.init(ring.params)
  for (const [i, req] of ring.stem.entries()) {
    if (!allowed(m, run, ring.params, st, req)) return {refuted: false, why: `the stem's request ${i + 1} is not allowed`}
    st = run.step(ring.params, st, req)
  }
  const at = (c: C) => evalC(c, {...ring.params, ...st.scalars}, st, m)
  if (!at(l.from) || at(l.to) || !at(ring.sets[0]!.holds)) return {refuted: false, why: 'the stem ends where `from` doesn\'t hold, `to` does, or outside the first set'}
  const after = postState(m)
  const clientRequest = (r: Record<string, E>) => Object.fromEntries(inputs.map(i => [i, r[i] ?? k(0)]))
  // Replay a full initial lap in the actual interpreter, including request
  // evaluation and hidden queries. Beyond that lap the certificate is about
  // the kernel's unbounded natural model, not indefinite host execution.
  for (const [j, set] of ring.sets.entries()) {
    const req = Object.fromEntries(Object.entries(clientRequest(set.request)).map(([name, t]) => [name, evalE(t, {...ring.params, ...st.scalars}, st, m)]))
    if (!Object.values(req).every(natural) || !allowed(m, run, ring.params, st, req))
      return {refuted: false, why: `ring ${j + 1}: its first recurring request is not allowed`}
    st = run.step(ring.params, st, req)
    if (!at(l.from) || at(l.to) || !at(ring.sets[(j + 1) % n]!.holds))
      return {refuted: false, why: `ring ${j + 1}: interpreter did not stay pending and move into the next set`}
  }
  for (const [j, set] of ring.sets.entries()) {
    const next = ring.sets[(j + 1) % n]!.holds, then: C = {op: 'and', xs: [substC(next, after), substC(l.from, after), {op: 'not', x: substC(l.to, after)}]}
    const p = proveProgress(m, laws, {name: `${l.name}: ring ${j + 1}`, when: set.holds, then,
      request: {...clientRequest(set.request), ...Object.fromEntries(queries.map(q => [q, k(0)]))}})
    if (!p.proven || !p.checked) return {refuted: false, why: `ring ${j + 1}: its request not proven allowed and into the next set${p.failed ? ` (${p.failed.goal})` : ''}`}
    if (queries.length) {
      // The interpreter computes the queries from its log. Recheck closure with every query left free, since
      // the placeholder in progress's total request does not bind the original log.
      const req = Object.entries(clientRequest(set.request)).map(([x, t]): C => ({op: '=', a: v(x), b: t}))
      const allQueries = proveStepLaws(m, laws, [{name: `${l.name}: ring ${j + 1} with query values free`,
        when: {op: 'and', xs: [set.holds, ...req]}, then}])
      if (!allQueries.proven || !allQueries.checked) return {refuted: false, why: `ring ${j + 1}: closure not proven without pinning history queries`}
    }
  }
  // "no allowed request from a state of R_j meets these": a step law whose `then` is false
  const never = (what: string, ...cs: C[]) => { const r = proveStepLaws(m, laws, [{name: `${l.name}: ${what}`, when: {op: 'and', xs: cs}, then: falseC}]); return r.proven && r.checked }
  const named = (req: Record<string, E>): C[] => Object.entries(req).map(([x, t]): C => ({op: '=', a: v(x), b: t}))
  const fair = new Set<Fairness>(['taken', 'weak', 'strong'])
  for (const [i, h] of helpful.entries()) {
    const takes = ring.sets.map(set => Object.entries(h.request).every(([x, t]) => id(clientRequest(set.request)[x]) === id(t)))
    if (!takes.some(Boolean)) fair.delete('taken')
    if (!takes.some(Boolean) && !ring.sets.some(set => never(`helpful request ${i + 1} not allowed`, set.holds, ...named(h.request)))) fair.delete('weak')
    if (!ring.sets.some((set, j) => takes[j] && never(`helpful request ${i + 1} taken in its region`, set.holds, {op: 'not', x: h.when}, ...named(clientRequest(set.request))))
      && !ring.sets.every(set => never(`helpful request ${i + 1} not allowed in its region`, set.holds, h.when, ...named(h.request)))) fair.delete('strong')
    if (!fair.size) return {refuted: false, fair: [], why: `helpful request ${i + 1}: the run is fair to it under no notion`}
  }
  const want: Fairness = l.fairness === 'strong' ? 'strong' : 'weak', out = [...fair]
  return {refuted: fair.has(want), fair: out, ...(fair.has(want) ? {} : {why: `the run is not ${want}ly fair`})}
}

// A lasso, found: a stem from the start, then a cycle of k steps the runs take, each from a state where `from` holds and
// `to` doesn't. The runs: from each state a random stem reaches, a walk of up to 3,000 steps, each a helpful request
// allowed there (in turn: the time passing in them, every deadline small params allow passed) or, in every other walk,
// half of them any request (drawn as the runs draw them, each input a helpful request names at its value there with odds
// of a half: the environment acting on the same key, a crash between two helpful steps). A state's abstraction is the
// literals of the rule's comparisons (its guards and steps, also as each helpful request meets them, `from`, `to`, the
// regions) true there; a step back to an abstraction the walk had (in its last 64 steps) closes a cycle, taken where the
// walk since then is fair to each helpful request as the law asks (weakly: taken, or not allowed at a state of it;
// strongly: taken in its region, or allowed there at none), the shortest, and where it runs again for 3,000 steps through
// the same abstractions (a cycle a deadline ends is none). Its sets R_0..R_{k-1} are the abstractions of
// its states, its requests the walk's (an input a helpful request's term where it has that value, else its value); a
// literal of R_{j+1} that R_j's request isn't proven to keep is dropped (Houdini, round the cycle) until each is kept;
// then refutedBy checks the ring. The first ring refuted; else the first checked; undefined where no cycle is found.
export function findRing(m: Machine, laws: Law[], l: Liveness, draws: Draws, opts: {ms?: number, everystate?: EverystateHook} = {}): {ring: Ring, verdict: RingVerdict} | undefined {
  if (unsupportedRingMachine(m) || isSourceBound(m, [...laws, l])) return
  const until = clock() + (opts.ms ?? 10_000), rand = seeded(17), run = interpret(m), helpful = livenessHelpful(l), H = helpful.length
  const queries = new Set(historyQueries(m)), client = m.inputs.filter(i => !queries.has(i))
  const env = (ps: Env, st: State): Env => ({...ps, ...st.scalars})
  const holds = (c: C, ps: Env, st: State) => { try { return evalC(c, env(ps, st), st, m) } catch { return undefined } }
  const value = (e: E, ps: Env, st: State) => { try { return evalE(e, env(ps, st), st, m) } catch { return NaN } }
  const pending = (ps: Env, st: State) => holds(l.from, ps, st) === true && holds(l.to, ps, st) === false
  const full = (r: Record<string, E>) => Object.fromEntries(m.inputs.map(i => [i, r[i] ?? k(0)]))
  const concrete = (r: Record<string, E>, ps: Env, st: State): Request => Object.fromEntries(client.map(i => [i, evalE(r[i] ?? k(0), env(ps, st), st, m)]))
  const atoms = new Map<string, C>()
  const add = (t: unknown, subst?: Subst) => walk(t, o => {
    if ((o.op !== '<' && o.op !== '<=' && o.op !== '=') || typeof o.a !== 'object' || typeof o.b !== 'object') return
    const atom = o as unknown as C
    // Specialize only flag-free comparisons, including those in the separately collected flag definitions.
    if (id(atom).includes('"op":"flag"')) return
    const c = subst ? substC(atom, subst) : atom
    if (!readsC(c, m.inputs) && scope.condition(c) && !constant(c as never)) atoms.set(id(c), c)
  })
  const scope = ringScope(m)
  const parts = [m.assume, m.step]
  add([l.from, l.to, helpful.map(h => h.when), parts])
  for (const h of helpful) add(parts, {vars: full(h.request), maps: {}, flags: {}})
  const lits = [...atoms.values()], litsAt = (ps: Env, st: State) => lits.flatMap(c => { const b = holds(c, ps, st); return b === undefined ? [] : [b ? c : {op: 'not', x: c} as C] })
  const keyAt = (ps: Env, st: State) => lits.map(c => { const b = holds(c, ps, st); return b === undefined ? 2 : +b }).join('')
  const after = postState(m)
  type At = {st: State, req: Request, key: string, taken: boolean[], allows: boolean[], region: boolean[]}
  const fair = (cyc: At[]) => helpful.every((_, h) => (l.fairness === 'strong'
    ? cyc.some(a => a.taken[h] && a.region[h]) || cyc.every(a => !(a.allows[h] && a.region[h]))
    : cyc.some(a => a.taken[h] || !a.allows[h])))
  // a request as terms at a state
  const termsOf = (req: Request, ps: Env, st: State): Record<string, E> => Object.fromEntries(client.map(i => [i, helpful.map(h => h.request[i]).find(t => t && value(t, ps, st) === req[i]) ?? k(req[i] as number)]))
  const kept = (when: C[], then: C[], request: Record<string, E>) => {
    const p = withDeadline(Math.min(until, clock() + 2000), () => proveProgress(m, laws, {name: 'kept', when: {op: 'and', xs: when}, then: {op: 'and', xs: then.map(c => substC(c, after))}, request: full(request)}))
    return p.proven && p.checked
  }
  const check = (ps: Env, stem: Request[], cyc: At[], reqs: Record<string, E>[]): {ring: Ring, verdict: RingVerdict} | undefined => {
    const sets = cyc.map(a => litsAt(ps, a.st))
    for (let round = 0, changed = true; changed && round < 8 && clock() < until; round++) {
      changed = false
      for (let j = 0; j < sets.length; j++) {
        const u = (j + 1) % sets.length
        if (kept(sets[j]!, sets[u]!, reqs[j]!)) continue
        const keep = sets[u]!.filter(c => kept(sets[j]!, [c], reqs[j]!))
        if (!keep.length) return undefined
        sets[u] = keep; changed = true
      }
    }
    const ring: Ring = {params: ps, stem, sets: sets.map((s, j) => ({holds: {op: 'and', xs: s}, request: reqs[j]!}))}
    return {ring, verdict: withDeadline(until, () => refutedBy(m, laws, l, ring))}
  }
  // the cycle run again from where it closed, its requests as terms, for 3,000 steps: each allowed, pending after, at
  // the abstraction it had (so the time passes every deadline small params allow: a cycle a deadline ends is none)
  const repeats = (ps: Env, st: State, cyc: At[], reqs: Record<string, E>[]) => {
    try {
      for (let n = 0; n < 3000;) for (const [j, a] of cyc.entries()) {
        if (clock() >= until) return false
        const q = concrete(reqs[j]!, ps, st)
        if (keyAt(ps, st) !== a.key || !allowed(m, run, ps, st, q)) return false
        st = run.step(ps, st, q); n++
        if (!pending(ps, st)) return false
      }
      return true
    } catch { return false }
  }
  const tried = new Set<string>()
  let first: {ring: Ring, verdict: RingVerdict} | undefined
  const walkFrom = (ps: Env, st: State, noisy: boolean, stem: Request[]) => {
    const path: At[] = [], seen = new Map<string, number[]>()
    let key = keyAt(ps, st)
    for (let n = 0, turn = 0; n < 3000 && clock() < until; n++) {
      const allows = helpful.map(h => { try { return allowed(m, run, ps, st, concrete(h.request, ps, st)) } catch { return false } })
      let req: Request | undefined
      if (allows.some(Boolean) && (!noisy || rand(2))) {
        const i = [...allows.keys()].find(i => i >= turn && allows[i]) ?? allows.indexOf(true)
        turn = (i + 1) % H; req = concrete(helpful[i]!.request, ps, st)
      } else for (let tries = 0; tries < 20 && !req; tries++) {
        try {
          const r = draws.input(rand, 4, ps), h = helpful[rand(H)]
          if (h) for (const [x, t] of Object.entries(h.request)) if (rand(2)) r[x] = evalE(t, env(ps, st), st, m)
          if (allowed(m, run, ps, st, r)) req = r
        } catch { /* refused: another */ }
      }
      if (!req) return undefined
      const r = req, at: At = {st, req: r, key, allows,
        taken: helpful.map(h => Object.entries(h.request).every(([x, t]) => value(t, ps, st) === r[x])), region: helpful.map(h => holds(h.when, ps, st) === true)}
      let next: State
      try { next = run.step(ps, st, r) } catch { return undefined }
      if (!pending(ps, next)) return undefined
      seen.set(at.key, [...(seen.get(at.key) ?? []), path.length]); path.push(at); st = next
      key = keyAt(ps, st)
      for (const i of [...(seen.get(key) ?? [])].reverse()) {
        if (path.length - i > 64) break
        const cyc = path.slice(i)
        if (!fair(cyc)) continue
        const reqs = cyc.map(a => termsOf(a.req, ps, a.st)), shape = id([cyc.map(a => a.key), reqs])
        if (!tried.has(shape)) {
          tried.add(shape)
          if (!repeats(ps, st, cyc, reqs)) break
          const out = check(ps, [...stem, ...path.slice(0, i).map(a => a.req)], cyc, reqs)
          if (out?.verdict.refuted) return out
          first ??= out
        }
        break
      }
    }
    return undefined
  }
  // Seed candidate fair cycles directly from everystate's complete-graph liveness checker before random walks;
  // every seeded cycle still passes fairness, repetition, Houdini literal abstraction and kernel `refutedBy`.
  if (opts.everystate && clock() < until) {
    const seededLassos = findLassoWithEverystate(draws.rule ?? m, l, opts.everystate)
    for (const {params: ps, stem, cycle, states, cycleStart} of seededLassos) {
      if (clock() >= until) break
      const cyc: At[] = []
      let okPending = true
      for (let j = 0; j < cycle.length; j++) {
        const st = states[cycleStart + j]!, req = cycle[j]!
        if (!pending(ps, st)) { okPending = false; break }
        const allows = helpful.map(h => { try { return allowed(m, run, ps, st, concrete(h.request, ps, st)) } catch { return false } })
        const taken = helpful.map(h => Object.entries(h.request).every(([x, t]) => value(t, ps, st) === req[x]))
        const region = helpful.map(h => holds(h.when, ps, st) === true)
        cyc.push({st, req, key: keyAt(ps, st), allows, taken, region})
      }
      if (!okPending || !cyc.length || !fair(cyc)) continue
      const reqs = cyc.map(a => termsOf(a.req, ps, a.st)), shape = id([cyc.map(a => a.key), reqs])
      if (tried.has(shape)) continue
      tried.add(shape)
      if (!repeats(ps, cyc[0]!.st, cyc, reqs)) continue
      const out = check(ps, stem, cyc, reqs)
      if (out?.verdict.refuted) return out
      first ??= out
    }
  }
  for (let trial = 0; trial < 400 && clock() < until; trial++) {
    let ps: Env, st: State
    try { ps = draws.params(rand, 2 + (trial % 3) * 2); if (m.pre && !evalC(m.pre, ps, {scalars: {}, maps: {}}, m)) continue; st = run.init(ps) } catch { continue }
    const stem: Request[] = []
    for (let turn = 0; turn < 40 && clock() < until; turn++) {
      if (turn > 0 && pending(ps, st)) { const out = walkFrom(ps, st, trial % 2 === 1, stem); if (out) return out }
      try {
        const req = draws.input(rand, 4, ps)
        if (!allowed(m, run, ps, st, req)) continue
        st = run.step(ps, st, req); stem.push(req)
      } catch { /* refused: another */ }
    }
  }
  if (!first?.verdict.refuted && until - clock() > 250) {
    const adv = findAdversaryRingWithGames(m, laws, l, draws, refutedBy, {ms: until - clock()})
    if (adv?.verdict.refuted) return adv
  }
  return first
}
const readsC = (c: C, names: string[]): boolean => { let hit = false; walk(c, o => { if (o.op === 'var' && names.includes(o.name as string)) hit = true }); return hit }
