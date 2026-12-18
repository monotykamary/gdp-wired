// Guard synthesis & rule repair: derive the weakest guard for a named flag of a Rule (or Machine) so every stated
// invariant and 1-step law holds, then verify the repaired rule with the trusted kernel.
//
// Nothing here is trusted: Fourier-Motzkin projection over the rule's linear step branches proposes a guard, and the
// repaired rule is always checked by `proveSteps` (the kernel + prover) before `proven: true, checked: true` is
// returned. Every tightness claim is backed by a concrete counterexample witness or breaking run on a relaxed guard.
import {type C, type E, type Law, type Machine, type Request, all, any, atMost, less, n, not, plus, same, search, times, walk, x} from './machine.ts'
import {type Constraint, type Lin, add, k, negate, show, solve, sub, v} from './solver.ts'
import {Cond, type ProveOptions, type Rule, type StepLaw, type Verdict, inspectKind, proveSteps} from './dsl.ts'
import {substC, substE} from '../kernel/kernel.ts'
import {asRule} from './system.ts'

// eslint-disable-next-line @typescript-eslint/no-explicit-any
type AnyRule = Rule<any, any, any, any, any, any, any, any>
type Spec = ConstructorParameters<typeof Rule>[0]
const specOf = (r: AnyRule): Spec => (r as unknown as {spec: Spec}).spec

const ZERO: E = n(0)
const TRUE_C: C = atMost(ZERO, ZERO)
const FALSE_C: C = less(ZERO, ZERO)

const linVars = (lin: Lin): string[] => Object.keys(lin).filter(key => key !== '1')
const gcd = (a: number, b: number): number => {
  let x0 = Math.abs(a), y0 = Math.abs(b)
  while (y0 !== 0) { const t = x0 % y0; x0 = y0; y0 = t }
  return x0
}
const scaleLin = (lin: Lin, factor: number): Lin => {
  const out: Lin = {}
  for (const [key, coeff] of Object.entries(lin)) {
    const val = coeff * factor
    if (val !== 0) out[key] = val
  }
  return out
}

// Fourier-Motzkin projection of linear integer inequalities onto `keep`.
// Returns undefined if the intermediate row count exceeds `maxRows`.
export function projectLinear(constraints: Constraint[], keep: readonly string[], maxRows = 512): Lin[] | undefined {
  const keepSet = new Set(keep)
  let rows = constraints.map(c => c.lin)
  const others = [...new Set(rows.flatMap(linVars))].filter(name => !keepSet.has(name))
  for (const target of others) {
    const pos = rows.filter(r => (r[target] ?? 0) > 0)
    const neg = rows.filter(r => (r[target] ?? 0) < 0)
    const next = rows.filter(r => (r[target] ?? 0) === 0)
    const seen = new Set<string>(next.map(show))
    for (const p of pos) {
      for (const negRow of neg) {
        const a = p[target]!, b = -negRow[target]!, g = gcd(a, b)
        const combined = add(scaleLin(p, b / g), scaleLin(negRow, a / g))
        const vs = linVars(combined)
        const h = vs.reduce((acc, key) => gcd(acc, combined[key]!), 0)
        const normalized: Lin = h > 1
          ? {
            ...Object.fromEntries(vs.map(key => [key, combined[key]! / h])),
            ...(Math.ceil((combined['1'] ?? 0) / h) !== 0 ? {1: Math.ceil((combined['1'] ?? 0) / h)} : {}),
          }
          : combined
        const key = show(normalized)
        if (!seen.has(key)) {
          seen.add(key)
          next.push(normalized)
          if (next.length > maxRows) return undefined
        }
      }
    }
    rows = next
  }
  return rows
}

function minimizeRows(rows: Lin[], given: Constraint[]): Lin[] {
  const seen = new Set<string>()
  let kept: Lin[] = []
  for (const r of rows) {
    if (linVars(r).length === 0 && (r['1'] ?? 0) <= 0) continue
    const sig = show(r)
    if (!seen.has(sig)) { seen.add(sig); kept.push(r) }
  }
  for (const r of [...kept]) {
    const others = kept.filter(o => o !== r)
    const implied = solve([...given, ...others.map(lin => ({lin, label: ''})), negate({lin: r, label: ''})]).kind === 'refuted'
    if (implied) kept = others
  }
  return kept
}

// --- AST <-> Linear branch lowering ---------------------------------------------------------------------------------

type CellInfo = {id: string, map: string, key: E, label: string}
type Branch = {cs: Constraint[]}
type EvalResult = {lin: Lin, branch: Branch}

const exprKey = (e: E): string => JSON.stringify(e)

function renderE(e: E): string {
  switch (e.op) {
    case 'const': return String(e.value)
    case 'var': return e.name
    case 'add': return `${renderE(e.a)}.plus(${renderE(e.b)})`
    case 'sub': return `${renderE(e.a)}.minus(${renderE(e.b)})`
    case 'mul': return `${renderE(e.a)}.times(${e.k})`
    case 'min': return `min(${renderE(e.a)}, ${renderE(e.b)})`
    case 'max': return `max(${renderE(e.a)}, ${renderE(e.b)})`
    case 'get': return `${e.map}.at(${renderE(e.key)})`
    case 'if': return `when(${renderC(e.c)}, ${renderE(e.then)}, ${renderE(e.else)})`
    case 'prod': return `${renderE(e.a)}.mul(${renderE(e.b)})`
    case 'tup': return `[${renderE(e.a)}, ${renderE(e.b)}]`
    case 'proj': return `${renderE(e.a)}[${e.k}]`
  }
}

function renderC(c: C, boolVars: ReadonlySet<string> = new Set()): string {
  switch (c.op) {
    case 'flag': return c.name
    case 'not': return `${renderC(c.x, boolVars)}.not()`
    case 'and': {
      if (c.xs.length === 0) return 'yes'
      const [head, ...rest] = c.xs.map(x0 => renderC(x0, boolVars))
      return rest.length ? `${head}.and(${rest.join(', ')})` : head!
    }
    case 'or': {
      if (c.xs.length === 0) return 'no'
      const [head, ...rest] = c.xs.map(x0 => renderC(x0, boolVars))
      return rest.length ? `${head}.or(${rest.join(', ')})` : head!
    }
    case '<': return `${renderE(c.a)}.lt(${renderE(c.b)})`
    case '<=': {
      if (c.a.op === 'const' && c.a.value === 1 && c.b.op === 'var' && boolVars.has(c.b.name)) return c.b.name
      if (c.b.op === 'const' && c.b.value === 0 && c.a.op === 'var' && boolVars.has(c.a.name)) return `${c.a.name}.not()`
      return `${renderE(c.a)}.atMost(${renderE(c.b)})`
    }
    case '=': {
      if (c.b.op === 'const' && c.b.value === 1 && c.a.op === 'var' && boolVars.has(c.a.name)) return c.a.name
      if (c.b.op === 'const' && c.b.value === 0 && c.a.op === 'var' && boolVars.has(c.a.name)) return `${c.a.name}.not()`
      return `${renderE(c.a)}.eq(${renderE(c.b)})`
    }
    case 'all': return `forall(${c.key} => ${renderC(c.c, boolVars)})`
  }
}

function linToC(lin: Lin, cellExpr: ReadonlyMap<string, E>): C {
  // lin <= 0  <=>  posTerms <= negTerms
  const pos: E[] = [], neg: E[] = []
  let c = lin['1'] ?? 0
  const termOf = (name: string, coeff: number): E => {
    const base = cellExpr.get(name) ?? x(name)
    return coeff === 1 ? base : times(coeff, base)
  }
  for (const name of linVars(lin).sort()) {
    const coeff = lin[name]!
    if (coeff > 0) pos.push(termOf(name, coeff))
    else if (coeff < 0) neg.push(termOf(name, -coeff))
  }
  const sumEs = (es: E[], extra: number): E => {
    const allTerms = extra > 0 ? [...es, n(extra)] : es
    if (allTerms.length === 0) return ZERO
    return allTerms.slice(1).reduce<E>((acc, cur) => plus(acc, cur), allTerms[0]!)
  }
  // Prefer strict `<` when c === 1 and pos is non-empty: (pos + 1 <= neg) <=> (pos < neg)
  if (c === 1 && pos.length > 0 && neg.length > 0) return less(sumEs(pos, 0), sumEs(neg, 0))
  // Prefer `a >= k` written cleanly as `k <= a` or `a < b` when appropriate
  if (c > 0) return atMost(sumEs(pos, c), sumEs(neg, 0))
  if (c < 0) return atMost(sumEs(pos, 0), sumEs(neg, -c))
  return atMost(sumEs(pos, 0), sumEs(neg, 0))
}

function collectMapReads(m: Machine, laws: readonly Law[], stepLaws: readonly StepLaw[]): {
  cells: Map<string, CellInfo>
  byKey: Map<string, CellInfo>
  keysByMap: Map<string, E[]>
} {
  const cells = new Map<string, CellInfo>()
  const byKey = new Map<string, CellInfo>()
  const keysByMap = new Map<string, E[]>()
  const register = (map: string, key: E): CellInfo => {
    const sig = `${map}::${exprKey(key)}`
    const existing = byKey.get(sig)
    if (existing) return existing
    const id = `${map}@${cells.size}`
    const info: CellInfo = {id, map, key, label: `${map}[${renderE(key)}]`}
    cells.set(id, info)
    byKey.set(sig, info)
    const list = keysByMap.get(map) ?? []
    list.push(key)
    keysByMap.set(map, list)
    return info
  }
  const scan = (node: unknown, bound: ReadonlySet<string> = new Set()) => {
    if (!node || typeof node !== 'object') return
    if (Array.isArray(node)) { for (const item of node) scan(item, bound); return }
    const o = node as Record<string, unknown>
    if (o.op === 'all') {
      const next = new Set(bound)
      if (typeof o.key === 'string') next.add(o.key)
      if (Array.isArray(o.keys)) for (const k0 of o.keys) if (typeof k0 === 'string') next.add(k0)
      scan(o.c, next)
      return
    }
    if (o.op === 'get' && typeof o.map === 'string' && o.key && typeof o.key === 'object') {
      let usesBound = false
      walk(o.key, inner => { if (inner.op === 'var' && typeof inner.name === 'string' && bound.has(inner.name)) usesBound = true })
      if (!usesBound) register(o.map, o.key as E)
    }
    for (const val of Object.values(o)) scan(val, bound)
  }
  scan(m.step)
  scan(m.assume)
  for (const l of laws) if (!l.forall && !l.keys?.length) scan(l.holds)
  for (const sl of stepLaws) if (!sl.forall && !sl.keys?.length) { scan(sl.when); scan(sl.then) }
  for (const [map, upd] of Object.entries(m.step.maps ?? {})) {
    if ('key' in upd) register(map, upd.key)
  }
  return {cells, byKey, keysByMap}
}

function expandFlags(m: Machine, targetFlag: string): {
  expanded: Record<string, C>
  stateUpdates: Record<string, E>
  mapUpdates: Record<string, {key: E, value: E} | {each: string, value: E}>
  assume?: C
} {
  const expanded: Record<string, C> = {}
  for (const [name, cond] of Object.entries(m.step.flags ?? {})) {
    if (name === targetFlag) expanded[name] = TRUE_C
    else expanded[name] = substC(cond, {vars: {}, maps: {}, flags: expanded})
  }
  const s = {vars: {}, maps: {}, flags: expanded}
  const stateUpdates = Object.fromEntries(
    Object.entries(m.step.state ?? {}).map(([k0, e]) => [k0, substE(e, s)]),
  )
  const mapUpdates = Object.fromEntries(
    Object.entries(m.step.maps ?? {}).map(([k0, u]) => [
      k0,
      'each' in u ? {each: u.each, value: substE(u.value, s)} : {key: substE(u.key, s), value: substE(u.value, s)},
    ]),
  )
  const assume = m.assume ? substC(m.assume, s) : undefined
  return {expanded, stateUpdates, mapUpdates, assume}
}

function makeLowerer(
  byKey: ReadonlyMap<string, CellInfo>,
  maxBranches: number,
  baseConstraints: readonly Constraint[],
) {
  let unsupported: string | undefined
  const feasible = (cs: Constraint[]): boolean => solve([...baseConstraints, ...cs]).kind !== 'refuted'

  const evalLin = (e: E, branch: Branch): EvalResult[] => {
    if (unsupported) return []
    switch (e.op) {
      case 'const': return [{lin: k(e.value), branch}]
      case 'var': return [{lin: v(e.name), branch}]
      case 'get': {
        const info = byKey.get(`${e.map}::${exprKey(e.key)}`)
        if (!info) { unsupported = `untracked map read ${e.map}[${renderE(e.key)}]`; return [] }
        return [{lin: v(info.id), branch}]
      }
      case 'mul': {
        return evalLin(e.a, branch).map(r => ({lin: scaleLin(r.lin, e.k), branch: r.branch}))
      }
      case 'add': {
        const out: EvalResult[] = []
        for (const la of evalLin(e.a, branch)) {
          for (const lb of evalLin(e.b, la.branch)) {
            out.push({lin: add(la.lin, lb.lin), branch: lb.branch})
            if (out.length > maxBranches) { unsupported = 'branch limit exceeded during add'; return [] }
          }
        }
        return out
      }
      case 'sub': {
        const out: EvalResult[] = []
        for (const la of evalLin(e.a, branch)) {
          for (const lb of evalLin(e.b, la.branch)) {
            const leCs = [...lb.branch.cs, {lin: sub(lb.lin, la.lin), label: 'sub>=0'}]
            if (feasible(leCs)) out.push({lin: sub(la.lin, lb.lin), branch: {cs: leCs}})
            const ltCs = [...lb.branch.cs, {lin: add(sub(la.lin, lb.lin), k(1)), label: 'sub=0'}]
            if (feasible(ltCs)) out.push({lin: k(0), branch: {cs: ltCs}})
            if (out.length > maxBranches) { unsupported = 'branch limit exceeded during sub'; return [] }
          }
        }
        return out
      }
      case 'min': {
        const out: EvalResult[] = []
        for (const la of evalLin(e.a, branch)) {
          for (const lb of evalLin(e.b, la.branch)) {
            const aLeB = [...lb.branch.cs, {lin: sub(la.lin, lb.lin), label: 'min:a<=b'}]
            if (feasible(aLeB)) out.push({lin: la.lin, branch: {cs: aLeB}})
            const bLtA = [...lb.branch.cs, {lin: add(sub(lb.lin, la.lin), k(1)), label: 'min:b<a'}]
            if (feasible(bLtA)) out.push({lin: lb.lin, branch: {cs: bLtA}})
            if (out.length > maxBranches) { unsupported = 'branch limit exceeded during min'; return [] }
          }
        }
        return out
      }
      case 'max': {
        const out: EvalResult[] = []
        for (const la of evalLin(e.a, branch)) {
          for (const lb of evalLin(e.b, la.branch)) {
            const aLeB = [...lb.branch.cs, {lin: sub(la.lin, lb.lin), label: 'max:a<=b'}]
            if (feasible(aLeB)) out.push({lin: lb.lin, branch: {cs: aLeB}})
            const bLtA = [...lb.branch.cs, {lin: add(sub(lb.lin, la.lin), k(1)), label: 'max:b<a'}]
            if (feasible(bLtA)) out.push({lin: la.lin, branch: {cs: bLtA}})
            if (out.length > maxBranches) { unsupported = 'branch limit exceeded during max'; return [] }
          }
        }
        return out
      }
      case 'if': {
        const out: EvalResult[] = []
        for (const bTrue of splitCond(e.c, true, branch)) {
          for (const r of evalLin(e.then, bTrue)) {
            out.push(r)
            if (out.length > maxBranches) { unsupported = 'branch limit exceeded during if'; return [] }
          }
        }
        for (const bFalse of splitCond(e.c, false, branch)) {
          for (const r of evalLin(e.else, bFalse)) {
            out.push(r)
            if (out.length > maxBranches) { unsupported = 'branch limit exceeded during if'; return [] }
          }
        }
        return out
      }
      case 'prod': {
        if (e.a.op === 'const') return evalLin(times(e.a.value, e.b), branch)
        if (e.b.op === 'const') return evalLin(times(e.b.value, e.a), branch)
        unsupported = 'nonlinear product in step expression'
        return []
      }
      case 'tup':
      case 'proj': {
        unsupported = `tuple operation ${e.op} is outside linear guard synthesis`
        return []
      }
    }
  }

  const splitCond = (c: C, truth: boolean, branch: Branch): Branch[] => {
    if (unsupported) return []
    switch (c.op) {
      case 'not': return splitCond(c.x, !truth, branch)
      case 'and': {
        if (truth) {
          let cur: Branch[] = [branch]
          for (const item of c.xs) {
            const next: Branch[] = []
            for (const b of cur) {
              for (const b2 of splitCond(item, true, b)) {
                next.push(b2)
                if (next.length > maxBranches) { unsupported = 'branch limit exceeded during and'; return [] }
              }
            }
            cur = next
            if (cur.length === 0) break
          }
          return cur
        }
        const out: Branch[] = []
        for (const item of c.xs) {
          for (const b2 of splitCond(item, false, branch)) {
            out.push(b2)
            if (out.length > maxBranches) { unsupported = 'branch limit exceeded during negated and'; return [] }
          }
        }
        return out
      }
      case 'or': {
        if (!truth) return splitCond({op: 'and', xs: c.xs.map(not)}, true, branch)
        const out: Branch[] = []
        for (const item of c.xs) {
          for (const b2 of splitCond(item, true, branch)) {
            out.push(b2)
            if (out.length > maxBranches) { unsupported = 'branch limit exceeded during or'; return [] }
          }
        }
        return out
      }
      case '<=': {
        const out: Branch[] = []
        for (const la of evalLin(c.a, branch)) {
          for (const lb of evalLin(c.b, la.branch)) {
            const lin = truth ? sub(la.lin, lb.lin) : add(sub(lb.lin, la.lin), k(1))
            const cs = [...lb.branch.cs, {lin, label: truth ? '<=' : '>'}]
            if (feasible(cs)) out.push({cs})
          }
        }
        return out
      }
      case '<': {
        const out: Branch[] = []
        for (const la of evalLin(c.a, branch)) {
          for (const lb of evalLin(c.b, la.branch)) {
            const lin = truth ? add(sub(la.lin, lb.lin), k(1)) : sub(lb.lin, la.lin)
            const cs = [...lb.branch.cs, {lin, label: truth ? '<' : '>='}]
            if (feasible(cs)) out.push({cs})
          }
        }
        return out
      }
      case '=': {
        const out: Branch[] = []
        for (const la of evalLin(c.a, branch)) {
          for (const lb of evalLin(c.b, la.branch)) {
            if (truth) {
              const cs = [...lb.branch.cs, {lin: sub(la.lin, lb.lin), label: '=<='}, {lin: sub(lb.lin, la.lin), label: '=>='}]
              if (feasible(cs)) out.push({cs})
            } else {
              const ltCs = [...lb.branch.cs, {lin: add(sub(la.lin, lb.lin), k(1)), label: '!=<'}]
              if (feasible(ltCs)) out.push({cs: ltCs})
              const gtCs = [...lb.branch.cs, {lin: add(sub(lb.lin, la.lin), k(1)), label: '!=>'}]
              if (feasible(gtCs)) out.push({cs: gtCs})
            }
          }
        }
        return out
      }
      case 'flag': {
        unsupported = `unexpanded flag ${c.name}`
        return []
      }
      case 'all': {
        unsupported = `nested quantifier forall ${c.key} is outside linear guard synthesis`
        return []
      }
    }
  }

  return {evalLin, splitCond, getUnsupported: () => unsupported}
}

// Replace a single named flag on a Rule without changing its step, params, inputs, kinds or laws.
export function replaceFlag<R extends AnyRule>(r: R, flagName: string, guard: C): R {
  const m = r.machine
  if (!(flagName in (m.step.flags ?? {}))) {
    throw new Error(`${m.name}: no flag "${flagName}" to replace`)
  }
  return r.flags(() => ({[flagName]: new Cond(guard)})) as unknown as R
}

function collectUsedNames(c: C): string[] {
  const out = new Set<string>()
  walk(c, o => {
    if (o.op === 'var' && typeof o.name === 'string') out.add(o.name)
    if (o.op === 'get' && typeof o.map === 'string') out.add(o.map)
  })
  return [...out]
}

function detectBoolVars(r: AnyRule): Set<string> {
  const s = specOf(r)
  const out = new Set<string>()
  for (const [name, kind] of [...s.params, ...s.inputs, ...(s.kinded ?? [])]) {
    if (inspectKind(kind).kind === 'bool') out.add(name)
  }
  return out
}

function relaxAtom(c: C): C | undefined {
  if (c.op === '<') return atMost(c.a, c.b)
  if (c.op === '<=') return atMost(c.a, plus(c.b, n(1)))
  if (c.op === '=') return TRUE_C
  return undefined
}

function splitConjuncts(c: C): C[] {
  return c.op === 'and' ? c.xs.flatMap(splitConjuncts) : [c]
}

export type SynthesizeGuardOptions = {
  // Variables or map names the guard is allowed to read (e.g. ['s', 'b', 'm'] or ['ok', 'Acct', 'Day', 'd']).
  // Defaults to all params, state scalars, inputs, and map cells read in the rule.
  reads?: string[]
  stepLaws?: StepLaw[]
  extraLaws?: Law[]
  search?: ProveOptions['search']
  maxRows?: number
  maxBranches?: number
  checkTightness?: boolean
}

export type TightWitness = {
  conjunct: string
  relaxed: string
  witness?: Record<string, number>
  run?: {params: Record<string, number>, trace: Request[]}
}

export type SynthesizeGuardResult<R extends AnyRule = AnyRule> = {
  proven: boolean
  checked: boolean
  flag: string
  guard?: C
  guardSource?: string
  rule?: R
  verdict?: Verdict
  weakest?: boolean
  tightWitness?: TightWitness
  why?: string
}

// Synthesize the weakest guard for `flagName` on `r` so every law in `laws` (and optional `stepLaws`) holds,
// then verify the repaired rule through the trusted kernel (`proveSteps`).
export function synthesizeGuard<R extends AnyRule>(
  r: R,
  flagName: string,
  laws: Law[],
  opts: SynthesizeGuardOptions = {},
): SynthesizeGuardResult<R> {
  const m = r.machine
  if (!(flagName in (m.step.flags ?? {}))) {
    return {proven: false, checked: false, flag: flagName, why: `${m.name}: no flag "${flagName}"`}
  }
  if (laws.length === 0 && !(opts.stepLaws?.length)) {
    return {proven: false, checked: false, flag: flagName, why: `${m.name}: synthesizeGuard needs at least one law or stepLaw`}
  }
  if (m.history || m.bigint) {
    return {proven: false, checked: false, flag: flagName, why: `${m.name}: history and bigint rules are outside linear guard synthesis`}
  }

  const kindLaws = r.kindLaws().filter(kl => !laws.some(l => l.name === kl.name))
  const extraLaws = opts.extraLaws ?? []
  const stepLaws = opts.stepLaws ?? []
  const allProveLaws = [...kindLaws, ...extraLaws, ...laws]
  const boolVars = detectBoolVars(r)

  const formatGuardSource = (guard: C): string => {
    const names = collectUsedNames(guard)
    const body = renderC(guard, boolVars)
    return names.length ? `({${names.join(', ')}}) => ${body}` : `() => ${body}`
  }

  // Lower step with `flagName = true` and validate `reads` before fast-pathing.
  const maxRows = opts.maxRows ?? 512
  const maxBranches = opts.maxBranches ?? 256
  const {expanded, stateUpdates, mapUpdates, assume} = expandFlags(m, flagName)
  const {cells, byKey, keysByMap} = collectMapReads(m, allProveLaws, stepLaws)

  const cellExpr = new Map<string, E>()
  for (const info of cells.values()) cellExpr.set(info.id, {op: 'get', map: info.map, key: info.key})

  // Resolve allowed `reads` to linear variable names (scalars, params, inputs, or cell IDs).
  const allReadable = new Set<string>([
    ...m.params,
    ...m.inputs,
    ...Object.keys(m.state),
    ...cells.keys(),
  ])
  const keepVars: string[] = []
  if (!opts.reads) {
    keepVars.push(...allReadable)
  } else {
    for (const item of opts.reads) {
      if (allReadable.has(item)) {
        keepVars.push(item)
        continue
      }
      // Match map name (includes all tracked cells of that map) or explicit `Map[key]` label.
      let matched = false
      for (const info of cells.values()) {
        if (info.map === item || info.label === item) {
          keepVars.push(info.id)
          matched = true
        }
      }
      if (!matched) {
        return {proven: false, checked: false, flag: flagName, why: `unknown read "${item}" in ${m.name}`}
      }
    }
  }
  const uniqueKeep = [...new Set(keepVars)]
  const keepSet = new Set(uniqueKeep)

  // Fast path: if admitting unconditionally (`true`) already proves all laws, weakest guard is `true`.
  const alwaysOn = replaceFlag(r, flagName, TRUE_C)
  const trivial = proveSteps(alwaysOn, allProveLaws, stepLaws, {search: false})
  if (trivial.proven && trivial.checked) {
    return {
      proven: true, checked: true, flag: flagName,
      guard: TRUE_C, guardSource: '() => yes',
      rule: alwaysOn, verdict: trivial, weakest: true,
    }
  }

  // Instantiate laws before and after the step on all tracked map keys.
  type InstLaw = {name: string, before: C, after: C}
  const instLaws: InstLaw[] = []

  const primeVars: Record<string, E> = Object.fromEntries(
    Object.keys(m.state).map(s => [s, x(`${s}'`)]),
  )

  const primeCondition = (c: C, primedCellMap: ReadonlyMap<string, string>): C => {
    const rewriteE = (e: E): E => {
      switch (e.op) {
        case 'const': return e
        case 'var': return primeVars[e.name] ?? e
        case 'get': {
          const info = byKey.get(`${e.map}::${exprKey(e.key)}`)
          if (info && primedCellMap.has(info.id)) return x(primedCellMap.get(info.id)!)
          return {op: 'get', map: e.map, key: rewriteE(e.key)}
        }
        case 'mul': case 'proj': return {...e, a: rewriteE(e.a)}
        case 'add': case 'sub': case 'min': case 'max': case 'prod': case 'tup':
          return {...e, a: rewriteE(e.a), b: rewriteE(e.b)}
        case 'if': return {op: 'if', c: rewriteC(e.c), then: rewriteE(e.then), else: rewriteE(e.else)}
      }
    }
    const rewriteC = (cc: C): C => {
      switch (cc.op) {
        case 'flag': return cc
        case 'not': return {op: 'not', x: rewriteC(cc.x)}
        case 'and': case 'or': return {op: cc.op, xs: cc.xs.map(rewriteC)}
        case '<': case '<=': case '=': return {...cc, a: rewriteE(cc.a), b: rewriteE(cc.b)}
        case 'all': return {...cc, c: rewriteC(cc.c)}
      }
    }
    return rewriteC(c)
  }

  const primedCellMap = new Map<string, string>()
  for (const info of cells.values()) primedCellMap.set(info.id, `${info.id}'`)

  const instantiateLaw = (law: Law): InstLaw[] => {
    if (!law.forall && !law.keys?.length) {
      return [{name: law.name, before: law.holds, after: primeCondition(law.holds, primedCellMap)}]
    }
    if (law.keys && law.keys.length > 1) return []
    const binder = law.forall ?? law.keys![0]!
    const touchedMaps = new Set<string>()
    walk(law.holds, o => { if (o.op === 'get' && typeof o.map === 'string') touchedMaps.add(o.map) })
    const keys: E[] = []
    const seenK = new Set<string>()
    for (const mp of touchedMaps) {
      for (const k0 of keysByMap.get(mp) ?? []) {
        const sig = exprKey(k0)
        if (!seenK.has(sig)) { seenK.add(sig); keys.push(k0) }
      }
    }
    return keys.map(k0 => {
      const before = substC(law.holds, {vars: {[binder]: k0}, maps: {}, flags: {}})
      return {name: `${law.name}[${renderE(k0)}]`, before, after: primeCondition(before, primedCellMap)}
    })
  }

  const beforeConds: C[] = []
  for (const law of allProveLaws) {
    for (const inst of instantiateLaw(law)) {
      beforeConds.push(inst.before)
      if (laws.includes(law)) instLaws.push(inst)
    }
  }

  // Base non-negativity constraints for every linear variable (pre and post).
  const allLinearVars = new Set<string>([
    ...m.params,
    ...m.inputs,
    ...Object.keys(m.state),
    ...Object.keys(m.state).map(s => `${s}'`),
    ...cells.keys(),
    ...[...cells.keys()].map(id => `${id}'`),
  ])
  const domainCs: Constraint[] = [...allLinearVars].map(name => ({lin: scaleLin(v(name), -1), label: `${name} >= 0`}))
  const lower = makeLowerer(byKey, maxBranches, domainCs)

  // Build pre-state feasible branches: pre ∧ assume ∧ beforeLaws.
  const preConj = all(...[...(m.pre ? [m.pre] : []), ...(assume ? [assume] : []), ...beforeConds])
  const preBranches = lower.splitCond(preConj, true, {cs: []})
  if (lower.getUnsupported()) {
    return {proven: false, checked: false, flag: flagName, why: lower.getUnsupported()}
  }

  // Extend each pre-branch with step equations for every scalar and map cell.
  let stepBranches: Branch[] = preBranches
  const addEq = (lhsVar: string, rhsE: E) => {
    const next: Branch[] = []
    for (const br of stepBranches) {
      for (const res of lower.evalLin(rhsE, br)) {
        const eqCs: Constraint[] = [
          ...res.branch.cs,
          {lin: sub(v(lhsVar), res.lin), label: `${lhsVar}<=rhs`},
          {lin: sub(res.lin, v(lhsVar)), label: `${lhsVar}>=rhs`},
        ]
        if (solve([...domainCs, ...eqCs]).kind !== 'refuted') next.push({cs: eqCs})
        if (next.length > maxBranches) return
      }
    }
    stepBranches = next
  }

  for (const s of Object.keys(m.state)) {
    addEq(`${s}'`, stateUpdates[s] ?? x(s))
    if (lower.getUnsupported() || stepBranches.length > maxBranches) {
      return {proven: false, checked: false, flag: flagName, why: lower.getUnsupported() ?? 'step branch limit exceeded'}
    }
  }
  for (const info of cells.values()) {
    const upd = mapUpdates[info.map]
    if (!upd) {
      addEq(`${info.id}'`, {op: 'get', map: info.map, key: info.key})
    } else if ('each' in upd) {
      const body = substE(upd.value, {vars: {[upd.each]: info.key}, maps: {}, flags: {}})
      addEq(`${info.id}'`, body)
    } else if (exprKey(upd.key) === exprKey(info.key)) {
      addEq(`${info.id}'`, upd.value)
    } else {
      // Distinct symbolic key on same map: branch on key equality vs inequality.
      const next: Branch[] = []
      for (const br of stepBranches) {
        for (const eqBr of lower.splitCond(same(upd.key, info.key), true, br)) {
          for (const res of lower.evalLin(upd.value, eqBr)) {
            const cs = [...res.branch.cs, {lin: sub(v(`${info.id}'`), res.lin), label: 'mapEq1'}, {lin: sub(res.lin, v(`${info.id}'`)), label: 'mapEq2'}]
            if (solve([...domainCs, ...cs]).kind !== 'refuted') next.push({cs})
          }
        }
        for (const neBr of lower.splitCond(same(upd.key, info.key), false, br)) {
          const cs = [...neBr.cs, {lin: sub(v(`${info.id}'`), v(info.id)), label: 'mapKeep1'}, {lin: sub(v(info.id), v(`${info.id}'`)), label: 'mapKeep2'}]
          if (solve([...domainCs, ...cs]).kind !== 'refuted') next.push({cs})
        }
      }
      stepBranches = next
    }
    if (lower.getUnsupported() || stepBranches.length > maxBranches) {
      return {proven: false, checked: false, flag: flagName, why: lower.getUnsupported() ?? 'map branch limit exceeded'}
    }
  }

  // Context constraints that live purely on `keepVars` (for minimizing projected regions).
  const givenOnReads: Constraint[] = [
    ...domainCs.filter(c => linVars(c.lin).every(nm => keepSet.has(nm))),
  ]
  for (const br of preBranches.slice(0, 1)) {
    for (const c of br.cs) {
      if (preBranches.length === 1 && linVars(c.lin).every(nm => keepSet.has(nm))) givenOnReads.push(c)
    }
  }

  // Collect post-condition failure goals (each invariant + each 1-step law).
  const flagSubst = {vars: {}, maps: {}, flags: expanded}
  const postGoals: {when?: C, mustHold: C}[] = instLaws.map(l => ({mustHold: l.after}))
  for (const sl of stepLaws) {
    if (sl.steps && sl.steps > 1) {
      return {proven: false, checked: false, flag: flagName, why: `multi-step law "${sl.name}" is outside single-step guard synthesis`}
    }
    const rawWhen = sl.when ? (Array.isArray(sl.when) ? all(...sl.when) : sl.when) : undefined
    const whenC = rawWhen ? substC(rawWhen, flagSubst) : undefined
    const thenC = substC(sl.then, flagSubst)
    postGoals.push({when: whenC, mustHold: thenC})
  }

  // Project every feasible unsafe (stepBranch ∧ when ∧ ¬mustHold) onto `keepVars`.
  const unsafeRegions: Lin[][] = []
  const seenRegion = new Set<string>()
  for (const br of stepBranches) {
    for (const goal of postGoals) {
      const guardedBrs = goal.when ? lower.splitCond(goal.when, true, br) : [br]
      for (const gBr of guardedBrs) {
        const badBrs = lower.splitCond(goal.mustHold, false, gBr)
        for (const bad of badBrs) {
          const full = [...domainCs, ...bad.cs]
          if (solve(full).kind === 'refuted') continue
          const projected = projectLinear(full, uniqueKeep, maxRows)
          if (!projected) {
            return {proven: false, checked: false, flag: flagName, why: `Fourier-Motzkin projection exceeded ${maxRows} rows`}
          }
          const minimal = minimizeRows(projected, givenOnReads)
          // Empty conjunction means every state on `reads` is unsafe when acting.
          const sig = minimal.map(show).sort().join(' && ')
          if (!seenRegion.has(sig)) {
            seenRegion.add(sig)
            unsafeRegions.push(minimal)
          }
        }
      }
    }
  }
  if (lower.getUnsupported()) {
    return {proven: false, checked: false, flag: flagName, why: lower.getUnsupported()}
  }

  // Complement the unsafe regions: safe <=> ∀ region R, ∃ row ∈ R with ¬row.
  let guardC: C
  if (unsafeRegions.length === 0) {
    guardC = TRUE_C
  } else if (unsafeRegions.some(reg => reg.length === 0)) {
    guardC = FALSE_C
  } else {
    // Simplify singleton-row unsafe regions (pure conjunction of negated rows) and disjunctive regions.
    const singleLins: Lin[] = []
    const disjClauses: C[] = []
    for (const reg of unsafeRegions) {
      if (reg.length === 1) {
        singleLins.push(negate({lin: reg[0]!, label: ''}).lin)
      } else {
        const lits = reg.map(row => linToC(negate({lin: row, label: ''}).lin, cellExpr))
        disjClauses.push(lits.length === 1 ? lits[0]! : any(...lits))
      }
    }
    const minSingles = minimizeRows(singleLins, givenOnReads)
    const conjuncts: C[] = [...minSingles.map(lin => linToC(lin, cellExpr)), ...disjClauses]
    // Deduplicate conjuncts syntactically.
    const deduped: C[] = []
    const seenC = new Set<string>()
    for (const cj of conjuncts) {
      const s0 = JSON.stringify(cj)
      if (!seenC.has(s0)) { seenC.add(s0); deduped.push(cj) }
    }
    guardC = deduped.length === 0 ? TRUE_C : deduped.length === 1 ? deduped[0]! : all(...deduped)
  }

  // Verify the synthesized guard with the trusted kernel.
  const repaired = replaceFlag(r, flagName, guardC)
  const verdict = proveSteps(repaired, allProveLaws, stepLaws, {search: opts.search ?? false})
  const guardSource = formatGuardSource(guardC)
  if (!(verdict.proven && verdict.checked)) {
    return {
      proven: false, checked: false, flag: flagName,
      guard: guardC, guardSource, rule: repaired, verdict,
      why: verdict.why ?? `kernel did not accept synthesized guard (${verdict.goal ?? 'unknown'})`,
    }
  }

  // Tightness check: verify that relaxing each conjunct of the synthesized guard breaks the laws.
  let weakest: boolean | undefined
  let tightWitness: TightWitness | undefined
  if (opts.checkTightness !== false) {
    const parts = splitConjuncts(guardC)
    if (guardC === FALSE_C) {
      const relaxedRule = replaceFlag(r, flagName, TRUE_C)
      const rv = proveSteps(relaxedRule, allProveLaws, stepLaws, {search: false})
      weakest = !(rv.proven && rv.checked)
      if (weakest) {
        const foundRun = laws.length ? search(relaxedRule.machine, laws[0]!) : undefined
        tightWitness = {
          conjunct: 'no',
          relaxed: 'yes',
          ...(rv.witness ? {witness: rv.witness} : {}),
          ...(foundRun ? {run: foundRun} : {}),
        }
      }
    } else if (parts.length > 0 && guardC !== TRUE_C) {
      let allTight = true
      for (let i = 0; i < parts.length; i++) {
        const piece = parts[i]!
        const relaxedPiece = relaxAtom(piece)
        const nextParts = relaxedPiece
          ? parts.map((p, idx) => (idx === i ? relaxedPiece : p))
          : parts.filter((_, idx) => idx !== i)
        const relaxedGuard = nextParts.length === 0 ? TRUE_C : nextParts.length === 1 ? nextParts[0]! : all(...nextParts)
        const relaxedRule = replaceFlag(r, flagName, relaxedGuard)
        const rv = proveSteps(relaxedRule, allProveLaws, stepLaws, {search: false})
        if (rv.proven && rv.checked) {
          allTight = false
        } else if (!tightWitness) {
          let foundRun: {params: Record<string, number>, trace: Request[]} | undefined
          for (const law of laws) {
            const hit = search(relaxedRule.machine, law)
            if (hit) { foundRun = hit; break }
          }
          tightWitness = {
            conjunct: renderC(piece, boolVars),
            relaxed: renderC(relaxedPiece ?? TRUE_C, boolVars),
            ...(rv.witness ? {witness: rv.witness} : {}),
            ...(foundRun ? {run: foundRun} : {}),
          }
        }
      }
      weakest = allTight
    }
  }

  return {
    proven: true,
    checked: true,
    flag: flagName,
    guard: guardC,
    guardSource,
    rule: repaired,
    verdict,
    ...(weakest !== undefined ? {weakest} : {}),
    ...(tightWitness ? {tightWitness} : {}),
  }
}

// Convenience alias: synthesize a guard and return the repaired rule directly, throwing if unproven.
export function repairRule<R extends AnyRule>(
  r: R,
  flagName: string,
  laws: Law[],
  opts: SynthesizeGuardOptions = {},
): R {
  const res = synthesizeGuard(r, flagName, laws, opts)
  if (!(res.proven && res.checked && res.rule)) {
    throw new Error(`repairRule(${r.name}.${flagName}): ${res.why ?? 'could not synthesize a kernel-checked guard'}`)
  }
  return res.rule
}

// Machine-level entrypoint for data-only callers (such as `gdp-wired-agent-consult`).
export function synthesizeMachineGuard(
  m: Machine,
  flagName: string,
  laws: Law[],
  opts: SynthesizeGuardOptions = {},
): Omit<SynthesizeGuardResult, 'rule'> & {machine?: Machine} {
  const res = synthesizeGuard(asRule(m), flagName, laws, opts)
  const {rule: repaired, ...rest} = res
  return {...rest, ...(repaired ? {machine: repaired.machine} : {})}
}
