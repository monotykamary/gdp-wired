// Quantitative & diagnostic rule queries (`auditRule`, `auditMachine`, `boundsOf`, `boundsOfMachine`).
//
// Nothing here is trusted:
//   - `auditRule` uses the existing kernel (`proveStepLaws`) to prove dead flags, always-true flags, unsatisfiable
//     preconditions/assumptions, vacuous step-law triggers, and shadowed `if`-branches.
//   - `boundsOf` discovers tight linear upper/lower bounds over chosen basis terms, proves each bound via `proveLaws`
//     (checked by the kernel), and searches for a concrete reachable witness run that hits the bound (`tight: true`).
import {type C, type E, type Law, type Machine, type Request, all, atMost, evalC, evalE, interpret, less, n, not, plus, search, seeded, times, x} from './machine.ts'
import {type Rule, type StepLaw, type TermLike, Term} from './dsl.ts'
import {proveLaws, proveStepLaws} from '../kernel/prove.ts'
import {substC} from '../kernel/kernel.ts'

// eslint-disable-next-line @typescript-eslint/no-explicit-any
type AnyRule = Rule<any, any, any, any, any, any, any, any>
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type ParamsOfRule<R> = R extends Rule<infer P, any, any, any, any, any, any, any> ? P : Record<string, Term>
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type StateEnvOfRule<R> = R extends Rule<infer P, any, infer S, any, any, any, any, any> ? P & S : Record<string, Term>

const ZERO: E = n(0)
const FALSE_C: C = less(ZERO, ZERO)

const termOf = (t: TermLike): E => (t instanceof Term ? t.e : n(Number(t)))

function renderExpr(e: E): string {
  switch (e.op) {
    case 'const': return String(e.value)
    case 'var': return e.name
    case 'add': return `${renderExpr(e.a)} + ${renderExpr(e.b)}`
    case 'sub': return `${renderExpr(e.a)} - ${renderExpr(e.b)}`
    case 'mul': return `${e.k}*${renderExpr(e.a)}`
    case 'min': return `min(${renderExpr(e.a)}, ${renderExpr(e.b)})`
    case 'max': return `max(${renderExpr(e.a)}, ${renderExpr(e.b)})`
    case 'get': return `${e.map}[${renderExpr(e.key)}]`
    case 'if': return `if(..., ${renderExpr(e.then)}, ${renderExpr(e.else)})`
    case 'prod': return `${renderExpr(e.a)}*${renderExpr(e.b)}`
    case 'tup': return `(${renderExpr(e.a)}, ${renderExpr(e.b)})`
    case 'proj': return `${renderExpr(e.a)}.${e.k}`
  }
}

// --- Rule & Machine Hygiene Audit -----------------------------------------------------------------------------------

export type DeadFlagFinding = {
  readonly name: string
  readonly provenUnreachable: true
}

export type AlwaysTrueFlagFinding = {
  readonly name: string
  readonly provenAlwaysTrue: true
}

export type VacuousStepLawFinding = {
  readonly name: string
  readonly provenVacuous: true
}

export type ShadowedArmFinding = {
  readonly stateField: string
  readonly depth: number
  readonly provenUnreachable: true
}

export type AuditReport = {
  readonly clean: boolean
  readonly preUnsatisfiable: boolean
  readonly assumeUnsatisfiable: boolean
  readonly deadFlags: DeadFlagFinding[]
  readonly alwaysTrueFlags: AlwaysTrueFlagFinding[]
  readonly vacuousStepLaws: VacuousStepLawFinding[]
  readonly shadowedArms: ShadowedArmFinding[]
}

export type AuditOptions = {
  stepLaws?: StepLaw[]
  checkAlwaysTrue?: boolean
  checkShadowedArms?: boolean
}

function collectShadowedBranches(
  e: E,
  stateField: string,
  pathConds: C[],
  depth: number,
  out: {stateField: string, depth: number, cond: C}[],
) {
  if (e.op !== 'if') return
  if (depth > 0) {
    out.push({stateField, depth, cond: all(...pathConds, e.c)})
  }
  collectShadowedBranches(e.then, stateField, [...pathConds, e.c], depth + 1, out)
  collectShadowedBranches(e.else, stateField, [...pathConds, not(e.c)], depth + 1, out)
}

export function auditMachine(m: Machine, laws: Law[] = [], opts: AuditOptions = {}): AuditReport {
  const stepLaws = opts.stepLaws ?? []
  const deadFlags: DeadFlagFinding[] = []
  const alwaysTrueFlags: AlwaysTrueFlagFinding[] = []
  const vacuousStepLaws: VacuousStepLawFinding[] = []
  const shadowedArms: ShadowedArmFinding[] = []

  // Helper: prove that a 1-step condition `c` is impossible (i.e. `when: c, then: false`) under `laws`.
  const isStepImpossible = (name: string, c: C): boolean => {
    const sl: StepLaw = {name, when: c, then: FALSE_C}
    const v = proveStepLaws(m, laws, [sl])
    return v.proven === true && v.checked === true
  }

  // 1) Check whether `pre` is unsatisfiable (no valid params exist).
  let preUnsatisfiable = false
  if (m.pre) {
    const preMachine: Machine = {
      name: `${m.name}:pre-check`,
      params: m.params,
      inputs: [],
      state: {z: ZERO},
      step: {state: {z: ZERO}},
      pre: m.pre,
    }
    const v = proveLaws(preMachine, [{name: 'pre-false', holds: FALSE_C}])
    preUnsatisfiable = v.proven === true && v.checked === true
  }

  // 2) Check whether `assume` is unsatisfiable (no step can ever run).
  let assumeUnsatisfiable = false
  if (!preUnsatisfiable && m.assume) {
    const sl: StepLaw = {name: 'assume-false', then: FALSE_C}
    const v = proveStepLaws(m, laws, [sl])
    assumeUnsatisfiable = v.proven === true && v.checked === true
  }

  // 3) Check every declared flag for deadness (always false) and optionally always-true.
  const flagNames = Object.keys(m.step.flags ?? {})
  if (!preUnsatisfiable && !assumeUnsatisfiable) {
    for (const flag of flagNames) {
      if (isStepImpossible(`dead-flag:${flag}`, {op: 'flag', name: flag})) {
        deadFlags.push({name: flag, provenUnreachable: true})
      } else if (opts.checkAlwaysTrue !== false && isStepImpossible(`always-true-flag:${flag}`, not({op: 'flag', name: flag}))) {
        alwaysTrueFlags.push({name: flag, provenAlwaysTrue: true})
      }
    }

    // 4) Check every stepLaw's `when` trigger for vacuity.
    for (const sl of stepLaws) {
      if (!sl.when || (sl.steps && sl.steps > 1)) continue
      const whenC = Array.isArray(sl.when) ? all(...sl.when) : sl.when
      if (isStepImpossible(`vacuous-step:${sl.name}`, whenC)) {
        vacuousStepLaws.push({name: sl.name, provenVacuous: true})
      }
    }

    // 5) Check nested `if` chains in `m.step.state` for shadowed branches.
    if (opts.checkShadowedArms !== false) {
      const expandedFlags: Record<string, C> = {}
      for (const [nm, c] of Object.entries(m.step.flags ?? {})) {
        expandedFlags[nm] = substC(c, {vars: {}, maps: {}, flags: expandedFlags})
      }
      for (const [field, expr] of Object.entries(m.step.state ?? {})) {
        const candidates: {stateField: string, depth: number, cond: C}[] = []
        collectShadowedBranches(expr, field, [], 0, candidates)
        for (const cand of candidates) {
          const cond = substC(cand.cond, {vars: {}, maps: {}, flags: expandedFlags})
          if (isStepImpossible(`shadowed:${field}@${cand.depth}`, cond)) {
            shadowedArms.push({stateField: field, depth: cand.depth, provenUnreachable: true})
          }
        }
      }
    }
  }

  const clean = !preUnsatisfiable && !assumeUnsatisfiable && deadFlags.length === 0 && vacuousStepLaws.length === 0 && shadowedArms.length === 0
  return {clean, preUnsatisfiable, assumeUnsatisfiable, deadFlags, alwaysTrueFlags, vacuousStepLaws, shadowedArms}
}

export function auditRule(r: AnyRule, laws: Law[] = [], opts: AuditOptions = {}): AuditReport {
  const kindLaws = r.kindLaws().filter(kl => !laws.some(l => l.name === kl.name))
  return auditMachine(r.machine, [...kindLaws, ...laws], opts)
}

// --- Tight Extremal Bound Synthesis (`boundsOf`, `boundsOfMachine`) -------------------------------------------------

export type BoundWitness = {
  readonly params: Record<string, number>
  readonly trace: Request[]
  readonly value: number
  readonly boundValue: number
}

export type BoundResult = {
  readonly expr: E
  readonly text: string
  readonly proven: boolean
  readonly checked: boolean
  readonly tight: boolean
  readonly tightWitness?: BoundWitness
}

export type BoundsReport = {
  readonly target: string
  readonly upper?: BoundResult
  readonly lower?: BoundResult
}

export type BoundsOptions<P = Record<string, Term>> = {
  // Optional basis terms (e.g. `({b, m}) => [b, m]`). Defaults to the machine's params.
  over?(env: P): TermLike[]
  // Optional helper invariants assumed alongside the bound.
  laws?: Law[]
  // Which direction(s) to solve (default 'upper').
  direction?: 'upper' | 'lower' | 'both'
  // Max constant offset & coefficient search range (defaults: maxCoeff = 3, maxConst = 16).
  maxCoeff?: number
  maxConst?: number
  // Depth/value bound for concrete tightness witness search (defaults: depth = 5, bound = 6).
  witnessDepth?: number
  witnessBound?: number
}

type SamplePoint = {
  params: Record<string, number>
  basisVals: number[]
  targetVal: number
}

function sampleMachine(m: Machine, target: E, basis: readonly E[], runs = 48, steps = 12): SamplePoint[] {
  const rand = seeded(1337)
  const run = interpret(m)
  const pts: SamplePoint[] = []
  for (let r = 0; r < runs; r++) {
    const ps: Record<string, number> = {}
    for (const p of m.params) ps[p] = r === 0 ? 0 : rand(9)
    if (m.pre && !evalC(m.pre, ps, {scalars: {}, maps: {}}, m)) continue
    let st = run.init(ps)
    const record = () => {
      const env = {...ps, ...st.scalars}
      try {
        const targetVal = evalE(target, env, st, m)
        const basisVals = basis.map(b => evalE(b, env, st, m))
        pts.push({params: ps, basisVals, targetVal})
      } catch { /* ignore out-of-range sample */ }
    }
    record()
    for (let s = 0; s < steps; s++) {
      const inp: Record<string, number> = {}
      for (const i of m.inputs) inp[i] = rand(9)
      if (m.assume && !evalC(m.assume, {...ps, ...st.scalars, ...inp}, st, m)) continue
      try {
        st = run.step(ps, st, inp)
        record()
      } catch { break }
    }
  }
  return pts
}

function linearExpr(basis: readonly E[], coeffs: readonly number[], offset: number): E {
  const parts: E[] = []
  for (let i = 0; i < basis.length; i++) {
    const c = coeffs[i]!
    if (c === 0) continue
    parts.push(c === 1 ? basis[i]! : times(c, basis[i]!))
  }
  if (offset > 0 || parts.length === 0) parts.push(n(offset))
  return parts.slice(1).reduce<E>((acc, cur) => plus(acc, cur), parts[0]!)
}

function generateCandidates(basisLen: number, maxCoeff: number, maxConst: number): {coeffs: number[], offset: number}[] {
  const out: {coeffs: number[], offset: number}[] = []
  const coeffs = Array.from({length: basisLen}, () => 0)
  // Enumerate combinations with at most 3 nonzero basis terms to stay compact and readable.
  const rec = (idx: number, nonZero: number) => {
    if (idx === basisLen) {
      const offsets = nonZero === 0
        ? Array.from({length: maxConst + 1}, (_, i) => i)
        : [0, 1, 2, 4]
      for (const offset of offsets) out.push({coeffs: [...coeffs], offset})
      return
    }
    coeffs[idx] = 0
    rec(idx + 1, nonZero)
    if (nonZero < 3) {
      for (let c = 1; c <= maxCoeff; c++) {
        coeffs[idx] = c
        rec(idx + 1, nonZero + 1)
      }
      coeffs[idx] = 0
    }
  }
  rec(0, 0)
  return out
}

export function boundsOfMachine(
  m: Machine,
  target: E,
  basis: readonly E[],
  opts: Omit<BoundsOptions, 'over'> = {},
): BoundsReport {
  const direction = opts.direction ?? 'upper'
  const laws = opts.laws ?? []
  const maxCoeff = opts.maxCoeff ?? 3
  const maxConst = opts.maxConst ?? 16
  const witnessDepth = opts.witnessDepth ?? 5
  const witnessBound = opts.witnessBound ?? 6
  const samples = sampleMachine(m, target, basis)
  const rawCandidates = generateCandidates(basis.length, maxCoeff, maxConst)

  const evalCand = (cand: {coeffs: number[], offset: number}, pt: SamplePoint): number => {
    let sum = cand.offset
    for (let i = 0; i < cand.coeffs.length; i++) sum += cand.coeffs[i]! * pt.basisVals[i]!
    return sum
  }

  let upper: BoundResult | undefined
  if (direction === 'upper' || direction === 'both') {
    const feasible = rawCandidates
      .filter(cand => samples.every(pt => pt.targetVal <= evalCand(cand, pt)))
      .map(cand => {
        const slack = samples.reduce((acc, pt) => acc + (evalCand(cand, pt) - pt.targetVal), 0)
        const terms = cand.coeffs.filter(c => c > 0).length + (cand.offset > 0 ? 1 : 0)
        return {cand, slack, terms}
      })
      .sort((a, b) => a.slack - b.slack || a.terms - b.terms)

    for (const {cand} of feasible.slice(0, 40)) {
      const boundE = linearExpr(basis, cand.coeffs, cand.offset)
      const law: Law = {name: `upper-bound:${renderExpr(target)} <= ${renderExpr(boundE)}`, holds: atMost(target, boundE)}
      const v = proveLaws(m, [...laws, law])
      if (v.proven && v.checked) {
        // Check tightness: try to find a reachable run where `target >= boundE` (violating `target < boundE`).
        const strictLaw: Law = {name: 'strict-upper', holds: less(target, boundE)}
        const hit = search(m, strictLaw, witnessDepth, witnessBound)
        let tightWitness: BoundWitness | undefined
        if (hit) {
          const run = interpret(m)
          let st = run.init(hit.params)
          for (const inp of hit.trace) st = run.step(hit.params, st, inp)
          const env = {...hit.params, ...st.scalars}
          const val = evalE(target, env, st, m)
          const bVal = evalE(boundE, env, st, m)
          if (val === bVal) {
            tightWitness = {params: hit.params, trace: hit.trace, value: val, boundValue: bVal}
          }
        }
        upper = {
          expr: boundE,
          text: renderExpr(boundE),
          proven: true,
          checked: true,
          tight: tightWitness !== undefined,
          ...(tightWitness ? {tightWitness} : {}),
        }
        break
      }
    }
  }

  let lower: BoundResult | undefined
  if (direction === 'lower' || direction === 'both') {
    const feasible = rawCandidates
      .filter(cand => samples.every(pt => pt.targetVal >= evalCand(cand, pt)))
      .map(cand => {
        const slack = samples.reduce((acc, pt) => acc + (pt.targetVal - evalCand(cand, pt)), 0)
        const terms = cand.coeffs.filter(c => c > 0).length + (cand.offset > 0 ? 1 : 0)
        return {cand, slack, terms}
      })
      .sort((a, b) => a.slack - b.slack || a.terms - b.terms)

    for (const {cand} of feasible.slice(0, 40)) {
      const boundE = linearExpr(basis, cand.coeffs, cand.offset)
      const law: Law = {name: `lower-bound:${renderExpr(boundE)} <= ${renderExpr(target)}`, holds: atMost(boundE, target)}
      const v = proveLaws(m, [...laws, law])
      if (v.proven && v.checked) {
        const strictLaw: Law = {name: 'strict-lower', holds: less(boundE, target)}
        const hit = search(m, strictLaw, witnessDepth, witnessBound)
        let tightWitness: BoundWitness | undefined
        if (hit) {
          const run = interpret(m)
          let st = run.init(hit.params)
          for (const inp of hit.trace) st = run.step(hit.params, st, inp)
          const env = {...hit.params, ...st.scalars}
          const val = evalE(target, env, st, m)
          const bVal = evalE(boundE, env, st, m)
          if (val === bVal) {
            tightWitness = {params: hit.params, trace: hit.trace, value: val, boundValue: bVal}
          }
        }
        lower = {
          expr: boundE,
          text: renderExpr(boundE),
          proven: true,
          checked: true,
          tight: tightWitness !== undefined,
          ...(tightWitness ? {tightWitness} : {}),
        }
        break
      }
    }
  }

  return {
    target: renderExpr(target),
    ...(upper ? {upper} : {}),
    ...(lower ? {lower} : {}),
  }
}

export function boundsOf<R extends AnyRule>(
  r: R,
  expr: (env: StateEnvOfRule<R>) => TermLike,
  opts: BoundsOptions<ParamsOfRule<R>> = {},
): BoundsReport {
  const m = r.machine
  const env: Record<string, Term> = Object.fromEntries(
    [...m.params, ...Object.keys(m.state)].map(nm => [nm, new Term(x(nm))]),
  )
  const target = termOf(expr(env as StateEnvOfRule<R>))
  const basis = opts.over
    ? opts.over(env as ParamsOfRule<R>).map(termOf)
    : m.params.map(p => x(p))
  const kindLaws = r.kindLaws().filter(kl => !(opts.laws ?? []).some(l => l.name === kl.name))
  return boundsOfMachine(m, target, basis, {...opts, laws: [...kindLaws, ...(opts.laws ?? [])]})
}
