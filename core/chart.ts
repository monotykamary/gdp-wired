// Statecharts as rules: states (nested, each compound with its initial child and, if asked, the child it was last in),
// parallel regions (at the root or nested inside a compound), events with a payload, guarded transitions that set the
// chart's extended state, final states. A chart compiles to one plain rule, its step a choice among transitions, so
// everything proven about rules holds of charts and nothing here is trusted: the kernel proves the rule it builds.
//
//   const order = chart('order').context({retries: 0}).states({
//     new: {}, active: {states: {paid: {}, shipped: {}}, history: true}, refunded: {final: true}, delivered: {final: true},
//   })
//     .on('pay', {from: 'new', to: 'active'})
//     .on('ship', {from: 'active.paid', to: 'active.shipped'})
//     .on('refund', {from: 'active.paid', to: 'refunded'})
//     .on('deliver', {from: 'active.shipped', to: 'delivered'})
//   order.check() // every state reached (with the run that reaches it), none stuck, no event ambiguous
//
// Semantics, per region and per event: of the transitions whose source holds and whose guard holds, the one with the
// most specific source (an inner state over its parent) is taken, then the first declared; the regions react to the
// same event at once. A transition into a compound state enters its initial child, or the child it was last in when the
// compound keeps its history; a transition into a parallel state enters every region of it at its initial state.
// `set` writes the extended state (a variable two regions both set takes the first region's).
import {type Kind, type ProveOptions, type Rule, type TermLike, type Verdict, Choice, Cond, Term, all, any, no, oneOf, proveRule, proveSteps, rule, when, yes} from './dsl.ts'
import {type C, type Law, type Machine, type Request, type State, interpret, numbersOf} from './machine.ts'
import {allowed} from './watch.ts'
import {reservedName} from './dsl-binders.ts'
import type {StepLaw} from '../kernel/kernel.ts'
import {type EverystateHook, checkWithEverystate, falsifyMachineWithEverystate, normalizeEverystateHook, replayEverystateTrace} from './tla.ts'
import {type EmitChartOptions, type EmitResult, emitChart} from './emit.ts'

// A state: a leaf, a compound with its children (the first is the initial one unless `initial` names another), or a
// parallel state (`parallel: true`) whose children are orthogonal regions running at once.
export type StateNode = {states?: Record<string, StateNode>, initial?: string, history?: boolean, final?: boolean, parallel?: boolean}
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type Obj = Record<string, any>
// What a guard, a `set` and a law's `before` read: params, payload, context, the event, whether a region is in a state,
// and a compound's history (the state it was last in, a full path: last('active').is('active.shipped')).
type Env<P, I, X> = P & I & X & {event: Choice<string>, in: (path: string) => Cond, last: (compound: string) => Choice<string>}
type After<X> = X & {in: (path: string) => Cond, last: (compound: string) => Choice<string>}
// Without `to`, an internal transition: the state stays as it is (nothing is exited or entered) and `set` runs. With
// `fresh`, the target is entered at its initial states all the way down, not where a compound keeping its history was
// last (as XState enters a state any way but through its history node).
export type Transition<P, I, X> = {from: string | string[], to?: string, fresh?: boolean, when?: (env: Env<P, I, X>) => Cond, set?: (env: Env<P, I, X>) => Partial<{[k in keyof X]: X[k] extends Choice<infer K> ? K | X[k] : TermLike | Cond | X[k]}>}

type Region = {
  // Unique region identifier (top-level single: 'state'; top-level parallel: region name; nested: '<parentPath>.<key>').
  name: string,
  // Public path prefix for states inside this region ('' for single-region root; 'payment' for top-level region; 'editing.bold' for nested).
  prefix: string,
  // State variable name in the compiled Rule.
  field: string,
  // For a nested parallel region: the parent region and the leaf state in that parent that activates this region.
  parent?: {region: Region, state: string},
  leaves: string[],
  finals: Set<string>,
  // Leaf states of this region that are themselves parallel states (activating child regions).
  parallels: Set<string>,
  compounds: Map<string, {initial: string, history: boolean}>,
  historyFields: Map<string, string>,
}
type Placed<P, I, X> = Transition<P, I, X> & {
  event: string,
  // The region whose state variable this transition controls (the LCA region of source and target).
  region: string,
  // The leaf states of `region` from which this transition may fire.
  sources: string[],
  // Extra guard when a transition originates from inside a nested parallel region and targets an ancestor state.
  sourceGuards: {region: Region, leaves: string[]}[],
  // Local target path within `region` (if `to` is given).
  toLocal?: string,
  // Sub-region target overrides when `to` targets a specific descendant inside a nested parallel state.
  subTargets: Map<string, string>,
  depth: number,
  order: number,
}

export class Chart<P extends Obj = {}, I extends Obj = {}, X extends Obj = {}> {
  constructor(private readonly s: {name: string, params: Obj, inputs: Obj, context: Obj, outputs: Obj, regions: [string, StateNode][], on: [string, Transition<P, I, X>][], field?: string, events?: string[]}) {}
  private with(more: object): never { return new Chart({...this.s, ...more} as never) as never }

  params<K extends Record<string, Kind<unknown>>>(kinds: K): Chart<P & {[k in keyof K]: K[k] extends Kind<infer V> ? V : never}, I, X> { return this.with({params: {...this.s.params, ...kinds}}) }
  // The payload an event brings (every event brings the same fields; one reads those it needs).
  inputs<K extends Record<string, Kind<unknown>>>(kinds: K): Chart<P, I & {[k in keyof K]: K[k] extends Kind<infer V> ? V : never}, X> { return this.with({inputs: {...this.s.inputs, ...kinds}}) }
  // The extended state: a natural from a number, or any kind from `kind.from(init)`.
  context<T extends Record<string, number | {kind: Kind<unknown>, init: unknown}>>(init: T): Chart<P, I, X & {[k in keyof T]: T[k] extends {kind: Kind<infer V>} ? V : Term}> { return this.with({context: {...this.s.context, ...init}}) }
  // What each step decides, read after it (a command, a verdict): every output starts each step at its default, and a
  // transition taken may set it, so a step where none fires reads the default, never the last step's value. A default
  // is a number, a choice (`oneOf(...).from('denied')`) or a yes/no (`bool.from(false)`).
  outputs<T extends Record<string, number | {kind: Kind<unknown>, init: unknown}>>(init: T): Chart<P, I, X & {[k in keyof T]: T[k] extends {kind: Kind<infer V>} ? V : Term}> { return this.with({outputs: {...this.s.outputs, ...init}}) }
  // The events, in the order they are encoded (by default, the order they are first used in `on`).
  events(...names: string[]): Chart<P, I, X> { return this.with({events: names}) }
  // One region's states (a chart of one region names its states plainly: 'active.paid'); `field` names the state
  // variable the rule keeps them in (`state` by default).
  states(tree: Record<string, StateNode>, opts: {initial?: string, field?: string} = {}): Chart<P, I, X> { return this.with({regions: [['state', {states: tree, initial: opts.initial}]], field: opts.field}) }
  // Parallel regions, each with its own states, reacting to the same events: paths start with the region ('payment.paid').
  regions(regions: Record<string, StateNode>): Chart<P, I, X> { return this.with({regions: Object.entries(regions)}) }
  on(event: string, t: Transition<P, I, X>): Chart<P, I, X> { return this.with({on: [...this.s.on, [event, t]]}) }

  // --- the rule it compiles to -------------------------------------------------------------------------------------
  private built?: {rule: Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>, regions: Region[], placed: Placed<P, I, X>[], events: string[]}
  private build() {
    if (this.built) return this.built
    const s = this.s, single = s.regions.length === 1 && s.regions[0]![0] === 'state'
    if (!s.regions.length) throw new Error(`${s.name}: a chart needs states`)

    const regions: Region[] = []
    const buildRegion = (name: string, prefix: string, field: string, root: StateNode, parent?: {region: Region, state: string}): Region => {
      const reg: Region = {name, prefix, field, parent, leaves: [], finals: new Set(), parallels: new Set(), compounds: new Map(), historyFields: new Map()}
      regions.push(reg)
      const walk = (path: string, node: StateNode) => {
        const kids = Object.entries(node.states ?? {})
        if (node.parallel) {
          if (!kids.length) throw new Error(`${s.name}: parallel state ${path || name} needs regions`)
          if (node.history) throw new Error(`${s.name}: parallel state ${path || name} cannot keep history`)
          // A nested parallel state is a leaf of its enclosing region; each child is a nested orthogonal region.
          reg.leaves.push(path)
          reg.parallels.add(path)
          for (const [k, kid] of kids) {
            if (/[.*[\],:]/.test(k)) throw new Error(`${s.name}: the state name ${k} has a reserved character`)
            const childPrefix = prefix ? `${prefix}.${path}.${k}` : path ? `${path}.${k}` : k
            const childField = `${field}.${path}.${k}`
            if (!Object.keys(kid.states ?? {}).length) throw new Error(`${s.name}: region ${childPrefix} needs states`)
            buildRegion(childPrefix, childPrefix, childField, kid, {region: reg, state: path})
          }
          return
        }
        if (!kids.length) { reg.leaves.push(path); if (node.final) reg.finals.add(path); return }
        const initial = node.initial ?? kids[0]![0]
        if (!node.states![initial]) throw new Error(`${s.name}: ${path || name}'s initial state ${initial} isn't one of its states`)
        reg.compounds.set(path, {initial, history: !!node.history})
        for (const [k, kid] of kids) {
          if (/[.*[\],:]/.test(k)) throw new Error(`${s.name}: the state name ${k} has a reserved character`)
          walk(path ? `${path}.${k}` : k, kid)
        }
      }
      walk('', root)
      return reg
    }
    for (const [name, root] of s.regions) {
      const prefix = single ? '' : name, field = single ? s.field ?? 'state' : name
      buildRegion(name, prefix, field, root)
    }

    // Allocate readable legacy names first, before fallbacks, so an encoded name cannot steal one.
    // Include every declared field and generated flag: history is storage, never an alias for user data.
    const usedNames = new Set([...regions.map(r => r.field), ...Object.keys(s.params), ...Object.keys(s.inputs),
      ...Object.keys(s.context), ...Object.keys(s.outputs), 'event', ...s.on.flatMap((_, i) => [`on${i}`, `take${i}`])])
    const histories = regions.flatMap(r => [...r.compounds].filter(([c, v]) => c && v.history).map(([c]) => ({r, c})))
    for (const {r, c} of histories) {
      const legacy = `${r.field}.last.${c}`
      if (!reservedName(legacy) && !usedNames.has(legacy)) { r.historyFields.set(c, legacy); usedNames.add(legacy) }
    }
    // Encode UTF-16 code units (including lone surrogates) injectively, in a namespace outside `.last.`.
    const hex = (x: string) => Array.from({length: x.length}, (_, i) => x.charCodeAt(i).toString(16).padStart(4, '0')).join('')
    for (const {r, c} of histories) if (!r.historyFields.has(c)) {
      const base = `gdp$chart$history$${hex(r.field)}$${hex(c)}`
      let name = base, n = 0
      while (usedNames.has(name)) name = `${base}$${++n}`
      r.historyFields.set(c, name); usedNames.add(name)
    }

    const byName = new Map(regions.map(r => [r.name, r]))
    const chainOf = (r: Region): Region[] => (r.parent ? [...chainOf(r.parent.region), r] : [r])
    const inside = (a: Region, b: Region): boolean => a === b || (!!a.parent && inside(a.parent.region, b))

    // Resolve a public path (e.g. 'active.paid', 'editing.bold.on', 'payment.paid') to the deepest region owning it
    // and its local path inside that region.
    const locate = (path: string): [Region, string] => {
      const sorted = [...regions].sort((a, b) => b.prefix.length - a.prefix.length)
      for (const r of sorted) {
        if (!r.prefix) return [r, path]
        if (path === r.prefix) return [r, '']
        if (path.startsWith(`${r.prefix}.`)) return [r, path.slice(r.prefix.length + 1)]
      }
      throw new Error(`${s.name}: ${path} names no region (${regions.filter(r => !r.parent).map(x => x.name).join(', ')})`)
    }
    const under = (r: Region, path: string) => {
      const out = r.leaves.filter(l => path === '' || l === path || l.startsWith(`${path}.`))
      if (!out.length) throw new Error(`${s.name}: no state ${path} in ${r.name}`)
      return out
    }
    const enterOf = (r: Region, path: string): string => {
      const c = r.compounds.get(path)
      return c ? enterOf(r, path ? `${path}.${c.initial}` : c.initial) : path
    }
    const lcaRegion = (a: Region, b: Region): Region | undefined => {
      const ca = chainOf(a), cb = chainOf(b)
      let out: Region | undefined
      for (let i = 0; i < Math.min(ca.length, cb.length) && ca[i] === cb[i]; i++) out = ca[i]
      return out
    }
    const liftTo = (r: Region, local: string, anc: Region): {leaf: string, guards: {region: Region, leaves: string[]}[]} => {
      if (r === anc) return {leaf: local, guards: []}
      const guards: {region: Region, leaves: string[]}[] = [{region: r, leaves: under(r, local)}]
      let cur = r
      while (cur.parent && cur.parent.region !== anc) {
        guards.push({region: cur.parent.region, leaves: [cur.parent.state]})
        cur = cur.parent.region
      }
      return {leaf: cur.parent!.state, guards}
    }

    const used = [...new Set(s.on.map(([e]) => e))], events = s.events ?? used
    for (const e of used) if (!events.includes(e)) throw new Error(`${s.name}: the event ${e} isn't one of the events declared (${events.join(', ')})`)
    if (new Set(events).size !== events.length) throw new Error(`${s.name}: an event is declared twice`)
    if (!events.length) throw new Error(`${s.name}: a chart needs transitions`)

    const placed: Placed<P, I, X>[] = s.on.map(([event, t], order) => {
      const rawFroms = Array.isArray(t.from) ? t.from : [t.from]
      const froms = rawFroms.map(locate)
      const toLoc = t.to === undefined ? undefined : locate(t.to)
      if (toLoc) under(toLoc[0], toLoc[1])
      let lca = froms[0]![0]
      for (const [r] of froms.slice(1)) {
        const next = lcaRegion(lca, r)
        if (!next) throw new Error(`${s.name}: a transition on ${event} goes from one region to another (${rawFroms.join(', ')})`)
        lca = next
      }
      if (toLoc) {
        const next = lcaRegion(lca, toLoc[0])
        if (!next) throw new Error(`${s.name}: a transition on ${event} goes from one region to another (${t.to ?? rawFroms.join(', ')})`)
        lca = next
      }
      const srcLeaves = new Set<string>()
      const srcGuards: {region: Region, leaves: string[]}[] = []
      for (const [r, p] of froms) {
        if (r === lca) {
          for (const l of under(r, p)) srcLeaves.add(l)
        } else {
          if (froms.length > 1) throw new Error(`${s.name}: multi-source transition on ${event} crossing nested parallel boundary`)
          const lifted = liftTo(r, p, lca)
          srcLeaves.add(lifted.leaf)
          srcGuards.push(...lifted.guards)
        }
      }
      let toLocal: string | undefined
      const subTargets = new Map<string, string>()
      if (toLoc) {
        if (toLoc[0] === lca) toLocal = toLoc[1]
        else {
          let cur = toLoc[0], curLocal = toLoc[1]
          while (cur !== lca) {
            subTargets.set(cur.name, curLocal)
            curLocal = cur.parent!.state
            cur = cur.parent!.region
          }
          toLocal = curLocal
        }
      }
      const depths = rawFroms.map(p => (p === '' ? 0 : p.split('.').length))
      return {...t, event, region: lca.name, sources: [...srcLeaves], sourceGuards: srcGuards, toLocal, subTargets, depth: Math.min(...depths), order}
    })
    // Most specific source first, then the order declared: the first enabled in this order is taken.
    placed.sort((a, b) => b.depth - a.depth || a.order - b.order)

    const lastOf = (r: Region, c: string) => r.historyFields.get(c)!
    const state: Obj = {}
    for (const r of regions) {
      const kind = oneOf(...r.leaves)
      state[r.field] = kind.from(enterOf(r, ''))
      for (const [c, {history}] of r.compounds) if (history && c) state[lastOf(r, c)] = kind.from(enterOf(r, c))
    }
    for (const [k, v] of Object.entries({...s.context, ...s.outputs})) state[k] = v
    const guardEnv = (env: Obj) => this.wrap(env) as Env<P, I, X>
    // Entering a path: a leaf, or a compound's last child (with history, unless fresh) or its initial one.
    const entered = (env: Obj, r: Region, path: string, fresh = false): Choice<string> => {
      const c = r.compounds.get(path), field = env[r.field] as Choice<string>
      if (!c) return field.of(path)
      if (c.history && path && !fresh) return env[lastOf(r, path)] as Choice<string>
      return entered(env, r, path ? `${path}.${c.initial}` : c.initial, fresh)
    }
    let built = rule(s.name).params(s.params as never).inputs({event: oneOf(...events), ...s.inputs} as never).state(state as never) as Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj>
    // A set of a region's states as ranges of their indices (n <= 2, 3 <= n <= 4): a few comparisons, where one test per
    // state would be a disjunction the prover splits on; the whole region is no condition at all.
    const among = (env: Obj, r: Region, leaves: string[]): Cond => {
      const n = (env[r.field] as Choice<string>).index, ix = leaves.map(l => r.leaves.indexOf(l)).sort((a, b) => a - b), top = r.leaves.length - 1, ranges: [number, number][] = []
      for (const i of ix) { const last = ranges.at(-1); if (last && i === last[1] + 1) last[1] = i; else ranges.push([i, i]) }
      return any(...ranges.map(([a, b]) => (a === 0 && b === top ? yes : a === b ? n.eq(a) : a === 0 ? n.atMost(b) : b === top ? n.atLeast(a) : n.atLeast(a).and(n.atMost(b)))))
    }
    const activeCond = (env: Obj, r: Region): Cond => (r.parent ? all(activeCond(env, r.parent.region), (env[r.parent.region.field] as Choice<string>).is(r.parent.state)) : yes)
    const regionOf = (t: Placed<P, I, X>) => byName.get(t.region)!

    built = built.flags((env: Obj) => Object.fromEntries(placed.map((t, i) => {
      const r = regionOf(t)
      return [`on${i}`, all(
        (env.event as Choice<string>).is(t.event),
        activeCond(env, r),
        among(env, r, t.sources),
        ...t.sourceGuards.map(g => among(env, g.region, g.leaves)),
        ...(t.when ? [t.when(guardEnv(env))] : []),
      )]
    }))) as never
    // A transition is taken when it is enabled and no higher-priority transition in the same region (or an ancestor /
    // descendant region conflicting with it on its event) is enabled.
    built = built.flags((env: Obj) => Object.fromEntries(placed.map((t, i) => {
      const rt = regionOf(t)
      const blockers: Cond[] = []
      placed.forEach((u, j) => {
        if (j === i || u.event !== t.event) return
        const ru = regionOf(u)
        if (j < i && u.region === t.region && u.sources.some(l => t.sources.includes(l))) {
          blockers.push((env[`on${j}`] as Cond).not())
        } else if (ru !== rt && inside(rt, ru) && u.toLocal !== undefined && j < i) {
          blockers.push((env[`on${j}`] as Cond).not())
        } else if (ru !== rt && inside(ru, rt) && t.toLocal !== undefined && j < i) {
          blockers.push((env[`on${j}`] as Cond).not())
        }
      })
      return [`take${i}`, all(env[`on${i}`] as Cond, ...blockers)]
    }))) as never
    built = built.step((env: Obj) => {
      const out: Obj = {}
      // Process regions top-down (parents are pushed before children in `regions`).
      for (const r of regions) {
        const initChoice = (env[r.field] as Choice<string>).of(enterOf(r, ''))
        const own = grouped(
          placed.map((t, i) => [t, i] as const).filter(([t]) => t.region === r.name && t.toLocal !== undefined)
            .map(([t, i]) => ({i, region: r.name, value: entered(env, r, t.toLocal!, t.fresh)})),
          env, env[r.field],
        )
        if (!r.parent) {
          out[r.field] = own
        } else {
          const wasActive = activeCond(env, r)
          const nowActive = activeCond(out, r)
          const ancEnters = placed.map((t, i) => [t, i] as const).filter(([t]) => t.toLocal !== undefined && r.parent !== undefined && inside(r.parent.region, regionOf(t)))
          const reentered = ancEnters.length ? any(...ancEnters.map(([, i]) => env[`take${i}`] as Cond)) : no
          const override = grouped(
            ancEnters.filter(([t]) => t.subTargets.has(r.name)).map(([t, i]) => ({i, region: t.region, value: entered(env, r, t.subTargets.get(r.name)!, t.fresh)})),
            env, initChoice,
          )
          const nextChoice: Choice<string> = when(all(wasActive, reentered.not()), own as Choice<string>, override as Choice<string>)
          out[r.field] = when(nowActive, nextChoice, initChoice)
        }
        for (const [c, {history}] of r.compounds) if (history && c) out[lastOf(r, c)] = when(any(...under(r, c).map(l => (out[r.field] as Choice<string>).is(l))), out[r.field], env[lastOf(r, c)])
      }
      // Context keeps its value where no transition taken sets it; an output falls back to its default.
      for (const k of [...Object.keys(s.context), ...Object.keys(s.outputs)]) {
        const sets = placed.map((t, i) => [t, i] as const).filter(([t]) => t.set).map(([t, i]) => ({i, region: t.region, value: t.set!(guardEnv(env))[k as keyof X] as unknown})).filter(x => x.value !== undefined)
        const base = k in s.outputs ? defaultOf(env[k], s.outputs[k], k) : env[k]
        if (sets.length || k in s.outputs) out[k] = grouped(sets.map(x => ({...x, value: typeof x.value === 'string' ? (env[k] as Choice<string>).of(x.value) : typeof x.value === 'boolean' ? (x.value ? yes : no) : x.value})), env, base)
      }
      return out
    }) as never
    this.built = {rule: built, regions, placed, events}
    return this.built
  }
  // The rule the chart compiles to: its state is each region's state (`state`, or the region's name), each compound's
  // last child where it keeps its history, and the context; its inputs the event and the payload.
  get rule(): Rule<Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj> { return this.build().rule }
  // Each region's name and state variable in the compiled rule (a single-region chart has one, named 'state').
  regionFields(): {name: string, field: string}[] { return this.build().regions.map(r => ({name: r.name, field: r.field})) }
  // Whether a region is in a state (a compound: any state within it; a nested parallel state: its parent active and
  // the nested region in that state), for laws: chart.in(env, 'active').
  in(env: Obj, path: string): Cond {
    const {regions} = this.build()
    const active = (r: Region): Cond => (r.parent ? all(active(r.parent.region), (env[r.parent.region.field] as Choice<string>).is(r.parent.state)) : yes)
    const sorted = [...regions].sort((a, b) => b.prefix.length - a.prefix.length)
    for (const r of sorted) {
      if (r.prefix && path !== r.prefix && !path.startsWith(`${r.prefix}.`)) continue
      const p = !r.prefix ? path : path === r.prefix ? '' : path.slice(r.prefix.length + 1)
      if (p === '') return active(r)
      const leaves = r.leaves.filter(l => l === p || l.startsWith(`${p}.`))
      if (!leaves.length) throw new Error(`${this.s.name}: no state ${path}`)
      return all(active(r), any(...leaves.map(l => (env[r.field] as Choice<string>).is(l))))
    }
    throw new Error(`${this.s.name}: no state ${path}`)
  }
  // A compound's history: the state it was last in (its initial one before it was ever left), for laws: chart.last(env, 'active').
  last(env: Obj, compound: string): Choice<string> {
    const {regions} = this.build()
    const sorted = [...regions].sort((a, b) => b.prefix.length - a.prefix.length)
    for (const r of sorted) {
      if (r.prefix && compound !== r.prefix && !compound.startsWith(`${r.prefix}.`)) continue
      const c = !r.prefix ? compound : compound === r.prefix ? '' : compound.slice(r.prefix.length + 1)
      if (r.compounds.get(c)?.history) return env[r.historyFields.get(c)!] as Choice<string>
    }
    throw new Error(`${this.s.name}: ${compound} keeps no history`)
  }
  private wrap(env: Obj): Obj { return Object.assign(Object.create(null), env, {in: (p: string) => this.in(env, p), last: (c: string) => this.last(env, c)}) }
  law(name: string, f: (env: After<P & X>) => Cond): Law {
    const l = this.rule.law(name, (env: Obj) => f(this.wrap(env) as never))
    const list = ownedChartLaws.get(this as never) ?? []
    list.push(l)
    ownedChartLaws.set(this as never, list)
    return l
  }
  stepLaw(name: string, then: (before: Env<P, I, X>, after: After<X>) => Cond, when?: (before: Env<P, I, X>) => Cond): StepLaw {
    const l = this.rule.stepLaw(name, (b: Obj, a: Obj) => then(this.wrap(b) as never, this.wrap(a) as never), when && ((b: Obj) => when(this.wrap(b) as never)))
    const list = ownedChartStepLaws.get(this as never) ?? []
    list.push(l)
    ownedChartStepLaws.set(this as never, list)
    return l
  }
  emit(opts?: EmitChartOptions): EmitResult { return emitChart(this as never, opts) }
  // What the chart keeps true by its construction: each compound's history is one of its own states. Proven beside the
  // laws `prove` and `check` are given (as a rule's kind laws are), since a law about entering a compound may need it.
  chartLaws(): Law[] {
    const {rule: r, regions} = this.build()
    return regions.flatMap(reg => [...reg.compounds].filter(([c, {history}]) => history && c).map(([c]) =>
      r.law(`${reg.prefix ? `${reg.prefix}.` : ''}${c} remembers one of its own states`, (env: Obj) => any(...reg.leaves.filter(l => l.startsWith(`${c}.`)).map(l => (env[reg.historyFields.get(c)!] as Choice<string>).is(l))))))
  }
  prove(laws: Law[] = [], stepLaws: StepLaw[] = [], opts: ProveOptions = {}): Verdict { const given = [...this.chartLaws(), ...laws]; return stepLaws.length ? proveSteps(this.rule, given, stepLaws, opts) : proveRule(this.rule, given, opts) }

  // Export the finite reachable state graph (explored under `params`, `bound`, `maxStates`) as Graphviz DOT.
  toDot(opts: {params?: Obj, bound?: number, maxStates?: number} = {}): string {
    const {rule: r, regions, events} = this.build(), m = r.machine, run = interpret(m), bound = opts.bound ?? 2
    const single = regions.length === 1 && regions[0]!.name === 'state', label = (reg: Region, l: string) => (single ? l : `${reg.name}.${l}`)
    const params = opts.params ? r.encodeParams(opts.params as never) : Object.fromEntries(m.params.map(p => [p, bound]))
    const tops = new Map<string, number>()
    const conj = (c: typeof m.assume): NonNullable<typeof m.assume>[] => (c === undefined ? [] : c.op === 'and' ? c.xs.flatMap(conj) : [c])
    for (const c of conj(m.assume)) if ((c.op === '<' || c.op === '<=') && c.a.op === 'var' && c.b.op === 'const') tops.set(c.a.name, c.op === '<' ? c.b.value - 1 : c.b.value)
    const requests = m.inputs.reduce<Request[]>((acc, n) => acc.flatMap(t => Array.from({length: Math.min(tops.get(n) ?? bound, 15) + 1}, (_, i) => ({...t, [n]: i}))), [{}])
    const key = (st: State) => JSON.stringify([st.scalars, Object.entries(st.maps).map(([n, c]) => [n, [...c]])])
    const start = run.init(params), startKey = key(start)
    const ids = new Map<string, number>([[startKey, 0]]), nodes: {id: number, st: State}[] = [{id: 0, st: start}]
    const queue = [startKey], edges = new Set<string>(), edgeLines: string[] = []
    const maxStates = opts.maxStates ?? 20_000
    const esc = (s: string) => s.replace(/\\/g, '\\\\').replace(/"/g, '\\"')
    const regionFields = new Set(regions.map(reg => reg.field))

    while (queue.length) {
      const k = queue.shift()!, fromId = ids.get(k)!, st = nodes[fromId]!.st
      for (const req of requests) {
        if (!allowed(m, run, params, st, req)) continue
        const next = run.step(params, st, req), nk = key(next)
        if (nk === k) continue
        let toId = ids.get(nk)
        if (toId === undefined) {
          if (nodes.length >= maxStates) continue
          toId = nodes.length
          ids.set(nk, toId)
          nodes.push({id: toId, st: next})
          queue.push(nk)
        }
        const evIdx = typeof req.event === 'number' ? req.event : -1
        const ev = events[evIdx] ?? String(evIdx)
        const payload = Object.entries(numbersOf(req)).filter(([n]) => n !== 'event').map(([n, v]) => `${n}=${v}`).join(',')
        const lbl = payload ? `${ev}(${payload})` : ev
        const ek = `${fromId}->${toId}:${lbl}`
        if (!edges.has(ek)) { edges.add(ek); edgeLines.push(`  s${fromId} -> s${toId} [label="${esc(lbl)}"];`) }
      }
    }

    const lines = [`digraph "${esc(this.s.name)}" {`, '  rankdir=LR;']
    for (const {id, st} of nodes) {
      const regText = regions.map(reg => label(reg, reg.leaves[st.scalars[reg.field]!]!)).join(' | ')
      const ctxText = Object.entries(st.scalars)
        .filter(([n, v]) => !regionFields.has(n) && !n.includes('.last.') && v !== start.scalars[n])
        .map(([n, v]) => `${n}=${v}`).join(', ')
      const nodeLabel = ctxText ? `${regText}\\n${ctxText}` : regText
      const isFinal = regions.every(reg => reg.finals.has(reg.leaves[st.scalars[reg.field]!]!))
      const attrs = [`label="${esc(nodeLabel)}"`, ...(isFinal ? ['shape=doublecircle'] : []), ...(id === 0 ? ['style=filled'] : [])]
      lines.push(`  s${id} [${attrs.join(', ')}];`)
    }
    lines.push(...edgeLines, '}')
    return `${lines.join('\n')}\n`
  }

  // --- the checks a chart's author expects -------------------------------------------------------------------------
  // reached: each state, with the first run from the start that reaches it (a breadth-first walk of the compiled rule
  // over every event and small payloads, `bound` the largest natural tried, under `params`), or `unreachable` where the
  // prover proves no run reaches it, or `unknown`. When `everystate` is supplied, states left `unknown` after the JS
  // BFS are checked deeper via replay-verified `everystate` falsification, and `deadlock: true` checks for reachable
  // non-final states with no enabled transition. `dot: true` attaches a Graphviz DOT rendering of the explored graph.
  // stuck: states with no transition out that aren't final. ambiguous: two transitions of one region, as specific as
  // each other, both enabled by one request (the first declared is taken; the check names the pair and a request that
  // enables both), each pair proven apart otherwise.
  check(opts: {params?: Obj, bound?: number, maxStates?: number, everystate?: EverystateHook, deadlock?: boolean, dot?: boolean} = {}): {
    ok: boolean,
    reached: Record<string, {run: Obj[]} | 'unreachable' | 'unknown'>,
    stuck: string[],
    ambiguous: {event: string, transitions: [number, number], verdict: Verdict}[],
    deadlock?: {found: boolean, verified?: boolean, run?: Obj[], state?: Obj, distinct?: number, depth?: number},
    dot?: string,
  } {
    const {rule: r, regions, placed, events} = this.build(), m = r.machine, run = interpret(m), bound = opts.bound ?? 2
    const label = (reg: Region, l: string) => (reg.prefix ? `${reg.prefix}.${l}` : l)
    const isActive = (reg: Region, st: State): boolean => (!reg.parent || (isActive(reg.parent.region, st) && reg.parent.region.leaves[st.scalars[reg.parent.region.field]!] === reg.parent.state))
    const params = opts.params ? r.encodeParams(opts.params as never) : Object.fromEntries(m.params.map(p => [p, bound]))
    // Every request: each event, each payload variable over its range (a kind bounded by a small constant in full).
    const tops = new Map<string, number>()
    const conj = (c: typeof m.assume): NonNullable<typeof m.assume>[] => (c === undefined ? [] : c.op === 'and' ? c.xs.flatMap(conj) : [c])
    for (const c of conj(m.assume)) if ((c.op === '<' || c.op === '<=') && c.a.op === 'var' && c.b.op === 'const') tops.set(c.a.name, c.op === '<' ? c.b.value - 1 : c.b.value)
    const requests = m.inputs.reduce<Request[]>((acc, n) => acc.flatMap(t => Array.from({length: Math.min(tops.get(n) ?? bound, 15) + 1}, (_, i) => ({...t, [n]: i}))), [{}])
    const key = (st: State) => JSON.stringify([st.scalars, Object.entries(st.maps).map(([n, c]) => [n, [...c]])])
    const start = run.init(params), seen = new Map<string, {st: State, from?: string, by?: Request}>([[key(start), {st: start}]]), queue = [key(start)]
    const reachedAt = new Map<string, string>()
    const note = (k: string, st: State) => {
      for (const reg of regions) {
        if (!isActive(reg, st)) continue
        const l = reg.leaves[st.scalars[reg.field]!]!
        if (!reg.parallels.has(l) && !reachedAt.has(label(reg, l))) reachedAt.set(label(reg, l), k)
      }
    }
    note(queue[0]!, start)
    // Breadth first, so each state's run is a shortest one; done once every atomic state has one.
    const states = regions.reduce((n, reg) => n + reg.leaves.filter(l => !reg.parallels.has(l)).length, 0)
    while (queue.length && seen.size < (opts.maxStates ?? 20_000) && reachedAt.size < states) {
      const k = queue.shift()!, st = seen.get(k)!.st
      for (const req of requests) {
        if (!allowed(m, run, params, st, req)) continue
        const next = run.step(params, st, req), nk = key(next)
        if (seen.has(nk)) continue
        seen.set(nk, {st: next, from: k, by: req}); queue.push(nk); note(nk, next)
      }
    }
    const decodeReq = (req: Request): Obj => ({...numbersOf(req), event: events[req.event as number]})
    const runTo = (k: string): Obj[] => { const out: Obj[] = []; for (let at = seen.get(k)!; at.by; at = seen.get(at.from!)!) out.unshift(decodeReq(at.by)); return out }
    // States no run reached: proven unreachable together (one may lean on another), else each on its own.
    const reached: Record<string, {run: Obj[]} | 'unreachable' | 'unknown'> = {}, missed: {name: string, law: Law}[] = []
    for (const reg of regions) for (const l of reg.leaves) {
      if (reg.parallels.has(l)) continue
      const name = label(reg, l), at = reachedAt.get(name)
      if (at) reached[name] = {run: runTo(at)}
      else missed.push({name, law: r.law(`${name} is never reached`, (env: Obj) => this.in(env, name).not())})
    }
    const proven = (v: Verdict) => v.proven && v.checked
    const allMissed = missed.length > 0 && proven(proveRule(r, [...this.chartLaws(), ...missed.map(x => x.law)], {search: false}))
    for (const x of missed) reached[x.name] = allMissed || proven(proveRule(r, [...this.chartLaws(), x.law], {search: false})) ? 'unreachable' : 'unknown'
    // Optional deeper reachability via everystate for any state still `unknown` after the JS BFS (replay-verified).
    if (opts.everystate) {
      for (const x of missed) {
        if (reached[x.name] !== 'unknown') continue
        const ev = falsifyMachineWithEverystate(this, [x.law], opts.everystate, {params: [params], rawParams: true, bound})
        if (ev) reached[x.name] = {run: ev.trace.map(decodeReq)}
      }
    }
    // Optional runtime guard-deadlock check via everystate: a reachable non-final state where no transition is enabled.
    let deadlock: {found: boolean, verified?: boolean, run?: Obj[], state?: Obj, distinct?: number, depth?: number} | undefined
    if (opts.deadlock && opts.everystate) {
      const h = normalizeEverystateHook(opts.everystate)
      const anyTake: C = {op: 'or', xs: placed.map((_, i) => ({op: 'flag', name: `take${i}`}))}
      const allFinal: C | undefined = regions.every(reg => reg.finals.size > 0)
        ? {op: 'and', xs: regions.map(reg => ({op: 'or', xs: [...reg.finals].map(f => ({op: '=', a: {op: 'var', name: reg.field}, b: {op: 'const', value: reg.leaves.indexOf(f)}}))}))}
        : undefined
      const activeGuard: C = allFinal ? {op: 'or', xs: [allFinal, anyTake]} : anyTake
      const activeMachine: Machine = {...m, assume: m.assume ? {op: 'and', xs: [m.assume, activeGuard]} : activeGuard}
      try {
        const res = checkWithEverystate(activeMachine, h.check, {
          ...(h.inputs ? {inputs: h.inputs} : {}),
          ...(h.keys !== undefined ? {keys: h.keys} : {}),
          ...(h.stateConstraint ? {stateConstraint: h.stateConstraint} : {}),
          ...(h.simulate !== undefined ? {simulate: h.simulate} : {}),
          params,
          rawParams: true,
          bound: h.bound ?? bound,
          deadlock: true,
          recordInputs: true,
          actionNames: {input: 'event', names: events},
        })
        if (res.result.status === 'deadlock' && res.result.trace?.length) {
          const replay = replayEverystateTrace(this, res.emitted, {result: res.result, model: res.model})
          const finalSt = replay.states.at(-1)
          const isFinal = finalSt ? regions.every(reg => reg.finals.has(reg.leaves[finalSt.scalars[reg.field]!]!)) : false
          deadlock = {
            found: true,
            verified: replay.verified && !isFinal,
            run: replay.requests.map(decodeReq),
            ...(finalSt ? {state: r.decode(finalSt) as Obj} : {}),
            distinct: res.result.distinct,
            depth: res.result.depth,
          }
        } else if (res.result.status === 'ok') {
          deadlock = {found: false, distinct: res.result.distinct, depth: res.result.depth}
        }
      } catch { /* unsupported feature: leave deadlock undefined */ }
    }
    // A way out is a transition to a state (either in this region or in an ancestor region exiting this parallel state).
    const hasExit = (reg: Region, l: string): boolean =>
      placed.some(t => t.toLocal !== undefined && t.region === reg.name && t.sources.includes(l)) ||
      (!!reg.parent && hasExit(reg.parent.region, reg.parent.state))
    const stuck = regions.flatMap(reg => reg.leaves.filter(l => !reg.parallels.has(l) && !reg.finals.has(l) && !hasExit(reg, l)).map(l => label(reg, l)))
    // Pairs as specific as each other, on one event, from a state they share: proven never both enabled, all at once,
    // and only where that fails each on its own (to name the pair and the request).
    const pairs: {t: Placed<P, I, X>, u: Placed<P, I, X>, law: StepLaw}[] = []
    placed.forEach((t, i) => placed.forEach((u, j) => {
      if (j <= i || t.region !== u.region || t.event !== u.event || t.depth !== u.depth || !t.sources.some(l => u.sources.includes(l))) return
      pairs.push({t, u, law: r.stepLaw(`transitions ${t.order} and ${u.order} on ${t.event} are never both enabled`, (env: Obj) => all(env[`on${i}`] as Cond, env[`on${j}`] as Cond).not())})
    }))
    const ambiguous: {event: string, transitions: [number, number], verdict: Verdict}[] = []
    if (pairs.length && !proven(proveSteps(r, this.chartLaws(), pairs.map(x => x.law), {search: false})))
      for (const {t, u, law} of pairs) { const v = proveSteps(r, this.chartLaws(), [law], {search: false}); if (!proven(v)) ambiguous.push({event: t.event, transitions: [t.order, u.order], verdict: v}) }
    const ok = !stuck.length && !ambiguous.length && !(deadlock?.found && deadlock.verified) && Object.values(reached).every(x => x !== 'unknown')
    return {
      ok,
      reached,
      stuck,
      ambiguous,
      ...(deadlock ? {deadlock} : {}),
      ...(opts.dot ? {dot: this.toDot(opts)} : {}),
    }
  }
}
// The value a step writes: of the transitions taken, the first in order that writes one. Transitions of one region exclude
// one another, so consecutive ones of a region writing the same value share one `when` (any of them taken); the order
// between regions is kept.
function grouped(writes: {i: number, region: string, value: unknown}[], env: Obj, base: unknown): never {
  const keyOf = (v: unknown) => JSON.stringify(v instanceof Choice ? v.index.e : v instanceof Cond ? v.c : v instanceof Term ? v.e : v)
  const groups: {region: string, key: string, value: unknown, takes: Cond[]}[] = []
  for (const w of writes) {
    const key = keyOf(w.value)
    let g: (typeof groups)[number] | undefined
    for (let j = groups.length - 1; j >= 0 && groups[j]!.region === w.region; j--) if (groups[j]!.key === key) { g = groups[j]; break }
    if (g) g.takes.push(env[`take${w.i}`] as Cond)
    else groups.push({region: w.region, key, value: w.value, takes: [env[`take${w.i}`] as Cond]})
  }
  return groups.reduceRight<unknown>((acc, g) => when(any(...g.takes), g.value as never, acc as never), base) as never
}
export const chart = (name: string): Chart => new Chart({name, params: {}, inputs: {}, context: {}, outputs: {}, regions: [], on: []})
const ownedChartLaws = new WeakMap<Chart<Obj, Obj, Obj>, Law[]>()
const ownedChartStepLaws = new WeakMap<Chart<Obj, Obj, Obj>, StepLaw[]>()
export function inspectChart(c: Chart<Obj, Obj, Obj>): {ownedLaws: Law[], ownedStepLaws: StepLaw[]} {
  return {ownedLaws: [...(ownedChartLaws.get(c) ?? [])], ownedStepLaws: [...(ownedChartStepLaws.get(c) ?? [])]}
}
// An output's default as a value of its kind: a number, a choice's named value, or a yes/no.
function defaultOf(current: unknown, init: unknown, name: string): unknown {
  if (typeof init === 'number') return init
  const {kind, init: v} = init as {kind: Kind<unknown>, init: unknown}
  if (current instanceof Choice) return current.of(v as string)
  if (typeof v === 'boolean') return v ? yes : no
  if (typeof v === 'number') return v
  throw new Error(`the output ${name}'s default is a number, a choice or a yes/no, not ${String(v)} of ${kind.constructor.name}`)
}
