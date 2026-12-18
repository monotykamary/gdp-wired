// Codebase-wide multi-rule conflict detection (`checkConflicts`, `checkMachineConflicts`).
//
// Detects five classes of conflicts across a set of TypeScript rules sharing state, tables, or policies—without
// flattening all N rules into one monolithic machine and with zero new trusted code:
//   1. Schema / kind / initial-state mismatches on shared parameters, scalars, or maps.
//   2. Contradictory preconditions (`pre_1 ∧ ... ∧ pre_N => false`) or contradictory invariants (`L_1 ∧ ... ∧ L_N => false`).
//   3. Owicki-Gries pairwise cross-rule step interference (supports mutual writers on shared mutable state!).
//      When all pairs pass (and schema + init agree), the conjunction of all laws holds across every interleaving.
//   4. Cross-rule decision disagreements on shared flag names (via `diffRules`).
//   5. Cross-rule disabled transitions: another rule's invariants permanently killing a live flag.
import {type C, type E, type Law, type Machine, type MapUpdate, type Request, all, less, n, search, walk, x} from './machine.ts'
import {type Rule, type StepLaw, Term, inspectRuleMeta} from './dsl.ts'
import {proveLaws, proveStepLaws} from '../kernel/prove.ts'
import {diffRules, type DiffRulesResult} from './evolve.ts'
import {system} from './system.ts'

// eslint-disable-next-line @typescript-eslint/no-explicit-any
type AnyRule = Rule<any, any, any, any, any, any, any, any>

const ZERO: E = n(0)
const FALSE_C: C = less(ZERO, ZERO)

export type RuleEntry = {
  // Optional label; defaults to `rule.name`.
  readonly name?: string
  readonly rule: AnyRule
  readonly laws?: readonly Law[]
  readonly stepLaws?: readonly StepLaw[]
  // Optional alias map `{localName: canonicalSharedName}` for linking rules that name the same store differently.
  readonly bindings?: Record<string, string>
}

export type MachineEntry = {
  readonly name: string
  readonly machine: Machine
  readonly laws?: readonly Law[]
  readonly stepLaws?: readonly StepLaw[]
  readonly bindings?: Record<string, string>
}

export type SchemaConflict = {
  readonly kind: 'kind-mismatch' | 'init-mismatch' | 'scalar-map-collision'
  readonly symbol: string
  readonly rules: [string, string]
  readonly detail: string
}

export type SatisfiabilityConflict = {
  readonly kind: 'unsatisfiable-pre' | 'contradictory-laws'
  readonly rules: string[]
  readonly proven: true
  readonly checked: true
  readonly detail: string
}

export type InterferenceConflict = {
  readonly writer: string
  readonly target: string
  readonly law: string
  readonly sharedSymbols: string[]
  readonly witness?: Record<string, number>
  readonly interleavedRun?: {params: Record<string, number>, trace: Request[]}
  readonly detail: string
}

export type DecisionConflict = {
  readonly flag: string
  readonly rules: [string, string]
  readonly diff: DiffRulesResult
}

export type CrossDeadFlagConflict = {
  readonly flag: string
  readonly disabledRule: string
  readonly disabledBy: string
  readonly provenUnreachable: true
}

export type CheckConflictsOptions = {
  compareFlags?: string[]
  checkSchema?: boolean
  checkSatisfiability?: boolean
  checkInterference?: boolean
  checkDecisions?: boolean
  checkCrossDeadFlags?: boolean
}

export type ConflictReport = {
  readonly conflictFree: boolean
  // True iff schema, satisfiability, and all pairwise Owicki-Gries interference obligations were kernel-proven.
  readonly provenConflictFree: boolean
  readonly checked: boolean
  readonly schemaConflicts: SchemaConflict[]
  readonly satisfiabilityConflicts: SatisfiabilityConflict[]
  readonly interferenceConflicts: InterferenceConflict[]
  readonly decisionConflicts: DecisionConflict[]
  readonly deadTransitionConflicts: CrossDeadFlagConflict[]
}

// --- Renaming helpers for explicit `bindings` -----------------------------------------------------------------------

function renameE(e: E, map: Readonly<Record<string, string>>): E {
  const rn = (nm: string): string => {
    if (nm.endsWith("'")) {
      const base = nm.slice(0, -1)
      return base in map ? `${map[base]}'` : nm
    }
    return map[nm] ?? nm
  }
  switch (e.op) {
    case 'const': return e
    case 'var': return {op: 'var', name: rn(e.name)}
    case 'get': return {op: 'get', map: rn(e.map), key: renameE(e.key, map)}
    case 'mul': case 'proj': return {...e, a: renameE(e.a, map)}
    case 'add': case 'sub': case 'min': case 'max': case 'prod': case 'tup':
      return {...e, a: renameE(e.a, map), b: renameE(e.b, map)}
    case 'if': return {op: 'if', c: renameC(e.c, map), then: renameE(e.then, map), else: renameE(e.else, map)}
  }
}

function renameC(c: C, map: Readonly<Record<string, string>>): C {
  switch (c.op) {
    case 'flag': return c
    case 'not': return {op: 'not', x: renameC(c.x, map)}
    case 'and': case 'or': return {op: c.op, xs: c.xs.map(item => renameC(item, map))}
    case '<': case '<=': case '=': return {...c, a: renameE(c.a, map), b: renameE(c.b, map)}
    case 'all': return {...c, c: renameC(c.c, map), ...(c.witness ? {witness: renameE(c.witness, map)} : {})}
  }
}

function renameLaw(law: Law, map: Readonly<Record<string, string>>): Law {
  if (Object.keys(map).length === 0) return law
  return {...law, holds: renameC(law.holds, map)}
}

function renameStepLaw(sl: StepLaw, map: Readonly<Record<string, string>>): StepLaw {
  if (Object.keys(map).length === 0) return sl
  return {
    ...sl,
    ...(sl.when ? {when: Array.isArray(sl.when) ? sl.when.map(w => renameC(w, map)) : renameC(sl.when, map)} : {}),
    then: renameC(sl.then, map),
  }
}

function renameMachine(m: Machine, map: Readonly<Record<string, string>>): Machine {
  if (Object.keys(map).length === 0) return m
  const rn = (nm: string) => map[nm] ?? nm
  const state: Record<string, E> = {}
  for (const [k0, e] of Object.entries(m.state)) state[rn(k0)] = renameE(e, map)
  const maps: Record<string, number> = {}
  for (const [k0, v0] of Object.entries(m.maps ?? {})) maps[rn(k0)] = v0
  const stepState: Record<string, E> = {}
  for (const [k0, e] of Object.entries(m.step.state ?? {})) stepState[rn(k0)] = renameE(e, map)
  const stepMaps: Record<string, MapUpdate> = {}
  for (const [k0, u] of Object.entries(m.step.maps ?? {})) {
    stepMaps[rn(k0)] = 'each' in u
      ? {each: u.each, value: renameE(u.value, map)}
      : {key: renameE(u.key, map), value: renameE(u.value, map)}
  }
  const stepFlags: Record<string, C> = {}
  for (const [k0, c] of Object.entries(m.step.flags ?? {})) stepFlags[k0] = renameC(c, map)
  return {
    ...m,
    params: m.params.map(rn),
    inputs: m.inputs.map(rn),
    state,
    ...(Object.keys(maps).length ? {maps} : {}),
    step: {
      ...(Object.keys(stepFlags).length ? {flags: stepFlags} : {}),
      state: stepState,
      ...(Object.keys(stepMaps).length ? {maps: stepMaps} : {}),
    },
    ...(m.pre ? {pre: renameC(m.pre, map)} : {}),
    ...(m.assume ? {assume: renameC(m.assume, map)} : {}),
  }
}

function symbolsInLaw(law: Law): {scalars: Set<string>, maps: Set<string>} {
  const scalars = new Set<string>(), maps = new Set<string>()
  const bound = new Set([...(law.forall ? [law.forall] : []), ...(law.keys ?? [])])
  walk(law.holds, o => {
    if (o.op === 'var' && typeof o.name === 'string' && !bound.has(o.name)) scalars.add(o.name)
    if (o.op === 'get' && typeof o.map === 'string') maps.add(o.map)
  })
  return {scalars, maps}
}

function mutatedSymbols(m: Machine): {scalars: Set<string>, maps: Set<string>} {
  const scalars = new Set<string>(), maps = new Set<string>()
  for (const [s, e] of Object.entries(m.step.state ?? {})) {
    if (!(e.op === 'var' && e.name === s)) scalars.add(s)
  }
  for (const mp of Object.keys(m.step.maps ?? {})) maps.add(mp)
  return {scalars, maps}
}

function primeLawForStep(law: Law, stateNames: ReadonlySet<string>, mapNames: ReadonlySet<string>): StepLaw {
  const rwE = (e: E): E => {
    switch (e.op) {
      case 'const': return e
      case 'var': return stateNames.has(e.name) ? {op: 'var', name: `${e.name}'`} : e
      case 'get': return {op: 'get', map: mapNames.has(e.map) ? `${e.map}'` : e.map, key: rwE(e.key)}
      case 'mul': case 'proj': return {...e, a: rwE(e.a)}
      case 'add': case 'sub': case 'min': case 'max': case 'prod': case 'tup':
        return {...e, a: rwE(e.a), b: rwE(e.b)}
      case 'if': return {op: 'if', c: rwC(e.c), then: rwE(e.then), else: rwE(e.else)}
    }
  }
  const rwC = (c: C): C => {
    switch (c.op) {
      case 'flag': return c
      case 'not': return {op: 'not', x: rwC(c.x)}
      case 'and': case 'or': return {op: c.op, xs: c.xs.map(rwC)}
      case '<': case '<=': case '=': return {...c, a: rwE(c.a), b: rwE(c.b)}
      case 'all': return {...c, c: rwC(c.c)}
    }
  }
  return {
    name: `preserve:${law.name}`,
    ...(law.forall ? {forall: law.forall} : {}),
    ...(law.keys ? {keys: law.keys} : {}),
    then: rwC(law.holds),
  }
}

function lawToUniversalCond(law: Law): C {
  if (law.forall) return {op: 'all', key: law.forall, c: law.holds}
  if (law.keys?.length) return {op: 'all', key: law.keys[0]!, keys: law.keys, c: law.holds}
  return law.holds
}

// --- Core conflict checker over normalized MachineEntry[] -----------------------------------------------------------

type NormEntry = {
  name: string
  machine: Machine
  laws: Law[]
  stepLaws: StepLaw[]
  rule?: AnyRule
  kinds?: Map<string, string>
}

function runConflictChecks(
  entries: readonly NormEntry[],
  opts: CheckConflictsOptions = {},
): ConflictReport {
  const schemaConflicts: SchemaConflict[] = []
  const satisfiabilityConflicts: SatisfiabilityConflict[] = []
  const interferenceConflicts: InterferenceConflict[] = []
  const decisionConflicts: DecisionConflict[] = []
  const deadTransitionConflicts: CrossDeadFlagConflict[] = []
  let allInterferenceProved = true

  // --- Pass 1: Schema, kind, and initial-state compatibility ---
  if (opts.checkSchema !== false) {
    const scalarOwner = new Map<string, {rule: string, init: string}>()
    const mapOwner = new Map<string, {rule: string, init: number}>()
    const kindOwner = new Map<string, {rule: string, kind: string}>()

    for (const e of entries) {
      for (const [s, initE] of Object.entries(e.machine.state)) {
        const mapHit = mapOwner.get(s)
        if (mapHit) {
          schemaConflicts.push({
            kind: 'scalar-map-collision',
            symbol: s,
            rules: [mapHit.rule, e.name],
            detail: `"${s}" is a map in ${mapHit.rule} and a scalar state field in ${e.name}`,
          })
        }
        const initSig = JSON.stringify(initE)
        const prev = scalarOwner.get(s)
        if (prev && prev.init !== initSig) {
          schemaConflicts.push({
            kind: 'init-mismatch',
            symbol: s,
            rules: [prev.rule, e.name],
            detail: `shared scalar "${s}" starts at ${prev.init} in ${prev.rule} vs ${initSig} in ${e.name}`,
          })
        } else if (!prev) {
          scalarOwner.set(s, {rule: e.name, init: initSig})
        }
      }

      for (const [mp, initV] of Object.entries(e.machine.maps ?? {})) {
        const scalarHit = scalarOwner.get(mp)
        if (scalarHit) {
          schemaConflicts.push({
            kind: 'scalar-map-collision',
            symbol: mp,
            rules: [scalarHit.rule, e.name],
            detail: `"${mp}" is a scalar in ${scalarHit.rule} and a map in ${e.name}`,
          })
        }
        const prev = mapOwner.get(mp)
        if (prev && prev.init !== initV) {
          schemaConflicts.push({
            kind: 'init-mismatch',
            symbol: mp,
            rules: [prev.rule, e.name],
            detail: `shared map "${mp}" starts at default ${prev.init} in ${prev.rule} vs ${initV} in ${e.name}`,
          })
        } else if (!prev) {
          mapOwner.set(mp, {rule: e.name, init: initV})
        }
      }

      if (e.kinds) {
        for (const [sym, kSig] of e.kinds.entries()) {
          const prev = kindOwner.get(sym)
          if (prev && prev.kind !== kSig) {
            schemaConflicts.push({
              kind: 'kind-mismatch',
              symbol: sym,
              rules: [prev.rule, e.name],
              detail: `shared symbol "${sym}" has kind ${prev.kind} in ${prev.rule} vs ${kSig} in ${e.name}`,
            })
          } else if (!prev) {
            kindOwner.set(sym, {rule: e.name, kind: kSig})
          }
        }
      }
    }
  }

  // --- Pass 2: Joint precondition & invariant satisfiability ---
  if (opts.checkSatisfiability !== false && schemaConflicts.length === 0) {
    const allParams = [...new Set(entries.flatMap(e => e.machine.params))]
    const pres = entries.map(e => e.machine.pre).filter((p): p is C => p !== undefined)
    if (pres.length >= 2) {
      const preMachine: Machine = {
        name: 'joint-pre-check',
        params: allParams,
        inputs: [],
        state: {z: ZERO},
        step: {state: {z: ZERO}},
        pre: all(...pres),
      }
      const v = proveLaws(preMachine, [{name: 'joint-pre-unsat', holds: FALSE_C}])
      if (v.proven && v.checked) {
        satisfiabilityConflicts.push({
          kind: 'unsatisfiable-pre',
          rules: entries.filter(e => e.machine.pre).map(e => e.name),
          proven: true,
          checked: true,
          detail: 'combined parameter preconditions across rules are unsatisfiable',
        })
      }
    }

    // Check whether all stated laws across rules are jointly contradictory over any state/maps.
    const scalarLaws = entries.flatMap(e => e.laws.map(l => ({rule: e.name, law: l})))
    if (scalarLaws.length >= 2 && satisfiabilityConflicts.length === 0) {
      const allStateNames = [...new Set(entries.flatMap(e => Object.keys(e.machine.state)))]
      const allMapNames = [...new Set(entries.flatMap(e => Object.keys(e.machine.maps ?? {})))]
      const satMachine: Machine = {
        name: 'joint-laws-sat-check',
        params: allParams,
        inputs: allStateNames,
        ...(allMapNames.length ? {inputMaps: allMapNames} : {}),
        state: {z: ZERO},
        step: {state: {z: ZERO}},
        ...(pres.length ? {pre: all(...pres)} : {}),
        assume: all(...scalarLaws.map(item => lawToUniversalCond(item.law))),
      }
      const v = proveStepLaws(satMachine, [], [{name: 'joint-laws-unsat', then: FALSE_C}])
      if (v.proven && v.checked) {
        satisfiabilityConflicts.push({
          kind: 'contradictory-laws',
          rules: [...new Set(scalarLaws.map(x0 => x0.rule))],
          proven: true,
          checked: true,
          detail: 'combined invariants across rules are mutually contradictory (no state can satisfy all laws)',
        })
      }
    }
  }

  // --- Pass 3: Owicki-Gries pairwise cross-rule step interference ---
  if (opts.checkInterference !== false && schemaConflicts.length === 0 && satisfiabilityConflicts.length === 0) {
    for (let i = 0; i < entries.length; i++) {
      const writer = entries[i]!
      const mutated = mutatedSymbols(writer.machine)
      if (mutated.scalars.size === 0 && mutated.maps.size === 0) continue

      for (let j = 0; j < entries.length; j++) {
        if (i === j) continue
        const target = entries[j]!
        if (target.laws.length === 0) continue

        const overlappingLaws: {law: Law, shared: string[]}[] = []
        for (const law of target.laws) {
          const syms = symbolsInLaw(law)
          const shared = [
            ...[...syms.scalars].filter(s => mutated.scalars.has(s)),
            ...[...syms.maps].filter(mp => mutated.maps.has(mp)),
          ]
          if (shared.length > 0) overlappingLaws.push({law, shared})
        }
        if (overlappingLaws.length === 0) continue

        // Extend `writer.machine` with any extra read-only params, state, or maps mentioned in `target.laws`
        // (left unchanged by `writer`'s step) so Owicki-Gries interference checks ONLY `writer` against `target.laws`.
        const extParams = [...new Set([...writer.machine.params, ...target.machine.params])]
        const extState: Record<string, E> = {...target.machine.state, ...writer.machine.state}
        const extMaps: Record<string, number> = {...(target.machine.maps ?? {}), ...(writer.machine.maps ?? {})}
        const extStepState: Record<string, E> = {...(writer.machine.step.state ?? {})}
        for (const s of Object.keys(extState)) {
          if (!(s in extStepState)) extStepState[s] = x(s)
        }
        const preList = [
          ...(writer.machine.pre ? [writer.machine.pre] : []),
          ...(target.machine.pre ? [target.machine.pre] : []),
        ]
        const ogMachine: Machine = {
          ...writer.machine,
          name: `${writer.name} -> ${target.name}`,
          params: extParams,
          state: extState,
          ...(Object.keys(extMaps).length ? {maps: extMaps} : {}),
          step: {
            ...(writer.machine.step.flags ? {flags: writer.machine.step.flags} : {}),
            state: extStepState,
            ...(writer.machine.step.maps ? {maps: writer.machine.step.maps} : {}),
          },
          ...(preList.length ? {pre: all(...preList)} : {}),
        }

        // Deduplicate laws by name to avoid kernel collisions.
        const combinedLaws: Law[] = [
          ...writer.laws.map(l => ({...l, name: `w:${l.name}`})),
          ...target.laws.map(l => ({...l, name: `t:${l.name}`})),
        ]

        // Fast path: prove all target laws preserved jointly in one kernel call.
        const jointCheck = proveLaws(ogMachine, combinedLaws)
        if (jointCheck.proven && jointCheck.checked) continue

        // Pinpoint exactly which overlapping target law(s) `writer` breaks.
        allInterferenceProved = false
        const extStateSet = new Set(Object.keys(extState))
        const extMapSet = new Set(Object.keys(extMaps))
        for (const {law, shared} of overlappingLaws) {
          const singleStep = primeLawForStep(law, extStateSet, extMapSet)
          const perLaw = proveStepLaws(ogMachine, combinedLaws, [singleStep])
          if (perLaw.proven && perLaw.checked) continue

          // Try to reproduce a concrete interleaved breaking trace on `system(writer, target)`.
          let interleavedRun: {params: Record<string, number>, trace: Request[]} | undefined
          try {
            const sysRule = system(`${writer.name}+${target.name}`, {
              [writer.name]: writer.machine,
              [target.name]: target.machine,
            })
            interleavedRun = search(sysRule.machine, law, 3, 2)
          } catch { /* non-searchable machine (e.g. carried maps); keep kernel witness */ }

          interferenceConflicts.push({
            writer: writer.name,
            target: target.name,
            law: law.name,
            sharedSymbols: shared,
            ...(perLaw.failed?.witness ? {witness: perLaw.failed.witness} : jointCheck.failed?.witness ? {witness: jointCheck.failed.witness} : {}),
            ...(interleavedRun ? {interleavedRun} : {}),
            detail: `${writer.name}'s step can break ${target.name}'s law "${law.name}" via shared ${shared.join(', ')}`,
          })
        }
      }
    }
  }

  // --- Pass 4: Cross-rule decision consistency on shared flags ---
  if (opts.checkDecisions !== false && schemaConflicts.length === 0) {
    const rulesWithFlag = new Map<string, NormEntry[]>()
    for (const e of entries) {
      if (!e.rule) continue
      for (const flag of Object.keys(e.machine.step.flags ?? {})) {
        if (opts.compareFlags && !opts.compareFlags.includes(flag)) continue
        const list = rulesWithFlag.get(flag) ?? []
        list.push(e)
        rulesWithFlag.set(flag, list)
      }
    }
    for (const [flag, list] of rulesWithFlag.entries()) {
      if (list.length < 2) continue
      for (let i = 0; i < list.length; i++) {
        for (let j = i + 1; j < list.length; j++) {
          const a = list[i]!, b = list[j]!
          try {
            const aStates = Object.keys(a.machine.state).sort()
            const bStates = Object.keys(b.machine.state).sort()
            const sameScalars = aStates.length === bStates.length && aStates.every((s, idx) => s === bStates[idx])
            const noMaps = Object.keys(a.machine.maps ?? {}).length === 0 && Object.keys(b.machine.maps ?? {}).length === 0
            const diff = diffRules(a.rule!, b.rule!, {
              compare: flag,
              oldLaws: a.laws,
              newLaws: b.laws,
              ...(sameScalars && noMaps
                ? {stateMap: env => Object.fromEntries(aStates.map(s => [s, env[s] ?? new Term(x(s))]))}
                : {}),
            })
            if (diff.relation !== 'equivalent') {
              decisionConflicts.push({flag, rules: [a.name, b.name], diff})
            }
          } catch { /* incompatible input signatures for flag comparison; skip cleanly */ }
        }
      }
    }
  }

  // --- Pass 5: Cross-rule dead-flag / disabled-transition audit ---
  if (opts.checkCrossDeadFlags !== false && schemaConflicts.length === 0 && satisfiabilityConflicts.length === 0) {
    for (let i = 0; i < entries.length; i++) {
      const other = entries[i]!
      if (other.laws.length === 0) continue
      for (let j = 0; j < entries.length; j++) {
        if (i === j) continue
        const target = entries[j]!
        const flags = Object.keys(target.machine.step.flags ?? {})
        if (flags.length === 0) continue

        // Filter `other.laws` to those whose symbols are all present on `target.machine`.
        const tParams = new Set(target.machine.params)
        const tScalars = new Set(Object.keys(target.machine.state))
        const tMaps = new Set(Object.keys(target.machine.maps ?? {}))
        const applicableOtherLaws = other.laws.filter(law => {
          const syms = symbolsInLaw(law)
          return [...syms.scalars].every(s => tParams.has(s) || tScalars.has(s)) &&
            [...syms.maps].every(mp => tMaps.has(mp))
        })
        if (applicableOtherLaws.length === 0) continue

        for (const flag of flags) {
          // Only report a *cross-rule* conflict if `flag` is alive under `target`'s own laws,
          // yet becomes proven unreachable once `other`'s invariants are added.
          const ownDead = proveStepLaws(target.machine, target.laws, [{
            name: `own-dead:${flag}`,
            when: {op: 'flag', name: flag},
            then: FALSE_C,
          }])
          if (ownDead.proven && ownDead.checked) continue

          // Check whether `other`'s invariants alone disable `flag` in any state satisfying `targetLaws ∧ otherLaws`.
          const extAssumes: C[] = [
            ...(target.machine.assume ? [target.machine.assume] : []),
            ...applicableOtherLaws.map(lawToUniversalCond),
          ]
          const constrained: Machine = {
            ...target.machine,
            assume: all(...extAssumes),
          }
          const crossDead = proveStepLaws(constrained, target.laws, [{
            name: `cross-dead:${flag}`,
            when: {op: 'flag', name: flag},
            then: FALSE_C,
          }])
          if (crossDead.proven && crossDead.checked) {
            deadTransitionConflicts.push({
              flag,
              disabledRule: target.name,
              disabledBy: other.name,
              provenUnreachable: true,
            })
          }
        }
      }
    }
  }

  const conflictFree =
    schemaConflicts.length === 0 &&
    satisfiabilityConflicts.length === 0 &&
    interferenceConflicts.length === 0 &&
    decisionConflicts.length === 0 &&
    deadTransitionConflicts.length === 0

  const provenConflictFree = conflictFree && allInterferenceProved
  return {
    conflictFree,
    provenConflictFree,
    checked: provenConflictFree,
    schemaConflicts,
    satisfiabilityConflicts,
    interferenceConflicts,
    decisionConflicts,
    deadTransitionConflicts,
  }
}

// Check a set of typed TypeScript `RuleEntry` items across a codebase for all 5 conflict classes.
export function checkConflicts(entries: readonly RuleEntry[], opts: CheckConflictsOptions = {}): ConflictReport {
  const usedNames = new Map<string, number>()
  const uniqueName = (raw: string): string => {
    const count = usedNames.get(raw) ?? 0
    usedNames.set(raw, count + 1)
    return count === 0 ? raw : `${raw}#${count + 1}`
  }
  const normalized: NormEntry[] = entries.map(e => {
    const name = uniqueName(e.name ?? e.rule.name)
    const bindings = e.bindings ?? {}
    const rn = (nm: string) => bindings[nm] ?? nm
    const m = renameMachine(e.rule.machine, bindings)
    const kindLaws = e.rule.kindLaws().filter(kl => !(e.laws ?? []).some(l => l.name === kl.name))
    const allLaws = [...kindLaws, ...(e.laws ?? [])].map(l => renameLaw(l, bindings))
    const stepLaws = (e.stepLaws ?? []).map(sl => renameStepLaw(sl, bindings))

    // Capture KindInfo signatures per canonical symbol for Pass 1 schema checking.
    const meta = inspectRuleMeta(e.rule)
    const kinds = new Map<string, string>()
    for (const [nm, , info] of meta.params) kinds.set(rn(nm), JSON.stringify(info))
    for (const [nm, info] of meta.state) kinds.set(rn(nm), JSON.stringify(info))
    for (const [nm, , info] of meta.maps) if (info) kinds.set(rn(nm), JSON.stringify(info))

    return {
      name,
      machine: m,
      laws: allLaws,
      stepLaws,
      ...(Object.keys(bindings).length === 0 ? {rule: e.rule} : {}),
      kinds,
    }
  })
  return runConflictChecks(normalized, opts)
}

// Machine-level entrypoint for data-only callers (such as `gdp-wired-agent-consult`).
export function checkMachineConflicts(entries: readonly MachineEntry[], opts: CheckConflictsOptions = {}): ConflictReport {
  const normalized: NormEntry[] = entries.map(e => {
    const bindings = e.bindings ?? {}
    return {
      name: e.name,
      machine: renameMachine(e.machine, bindings),
      laws: (e.laws ?? []).map(l => renameLaw(l, bindings)),
      stepLaws: (e.stepLaws ?? []).map(sl => renameStepLaw(sl, bindings)),
    }
  })
  return runConflictChecks(normalized, {...opts, checkDecisions: false})
}
