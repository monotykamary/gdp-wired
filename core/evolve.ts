// Rule evolution: semantic rule diffing (`diffRules`) and live-state migration safety (`proveMigration`).
//
// Nothing here is trusted: every equivalence, tightening/loosening classification, and migration obligation compiles
// to plain `Machine`, `Law`, and `StepLaw` obligations checked by the existing kernel (`proveRule`, `proveSteps`,
// `proveStepLaws`), and every reported behavioral difference is backed by a concrete witness or executable run.
import {type C, type E, type Law, type Machine, type Request, all, interpret, n, not, search, x} from './machine.ts'
import {type Cond, type ProveOptions, type Rule, type StepLaw, type TermLike, type Verdict, Term, proveRule, proveSteps} from './dsl.ts'
import {proveStepLaws} from '../kernel/prove.ts'
import {substC} from '../kernel/kernel.ts'
import {lift, twoRuns} from './relational.ts'

// eslint-disable-next-line @typescript-eslint/no-explicit-any
type AnyRule = Rule<any, any, any, any, any, any, any, any>
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type ParamsOf<R> = R extends Rule<infer P, any, any, any, any, any, any, any> ? P : Record<string, Term>
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type StateOf<R> = R extends Rule<any, any, infer S, any, any, any, any, any> ? S : Record<string, Term>
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type FlagsOf<R> = R extends Rule<any, any, any, any, infer F, any, any, any> ? (keyof F & string) : string

const termOf = (t: TermLike): E => (t instanceof Term ? t.e : n(Number(t)))

function expandFlag(m: Machine, flagName: string): C {
  const fs = m.step.flags ?? {}
  if (!(flagName in fs)) throw new Error(`${m.name}: no flag "${flagName}"`)
  const expanded: Record<string, C> = {}
  for (const [name, cond] of Object.entries(fs)) {
    expanded[name] = substC(cond, {vars: {}, maps: {}, flags: expanded})
  }
  return expanded[flagName]!
}

function buildTermEnv(names: readonly string[]): Record<string, Term> {
  return Object.fromEntries(names.map(nm => [nm, new Term(x(nm))]))
}

function renameVarsC(c: C, varsMap: Record<string, E>): C {
  return substC(c, {vars: varsMap, maps: {}, flags: {}})
}

// Find a concrete witness (params + state + input) for a 1-step condition `target` on a single-step probe machine
// where `state` starts at free params (or reachable states of `oldRule`).
function findReachableFlagWitness(
  oldRule: AnyRule,
  targetCondOnOld: C,
  extraParams: readonly string[],
  extraPre: C | undefined,
  depth = 6,
  bound = 6,
): {params: Record<string, number>, state: Record<string, number>, input: Record<string, number>, trace: Request[]} | undefined {
  const m = oldRule.machine
  // Build a probe machine: same dynamics as `oldRule`, plus extraParams and a latch scalar `$hit` set to 1
  // whenever `targetCondOnOld` holds on a valid step. Then `search` for `$hit == 0` finds a real reachable trace!
  const hitVar = 'diff$hit'
  const hitFlag = 'diff$trigger'
  const probe: Machine = {
    ...m,
    name: `${m.name}:diff-probe`,
    params: [...new Set([...m.params, ...extraParams])],
    state: {...m.state, [hitVar]: n(0)},
    step: {
      flags: {...(m.step.flags ?? {}), [hitFlag]: targetCondOnOld},
      state: {
        ...(m.step.state ?? {}),
        [hitVar]: {op: 'if', c: {op: 'flag', name: hitFlag}, then: n(1), else: x(hitVar)},
      },
      ...(m.step.maps ? {maps: m.step.maps} : {}),
    },
    ...(m.pre || extraPre ? {pre: all(...[...(m.pre ? [m.pre] : []), ...(extraPre ? [extraPre] : [])])} : {}),
  }
  const neverHit: Law = {name: 'diff$never-hit', holds: {op: '=', a: x(hitVar), b: n(0)}}
  const found = search(probe, neverHit, depth, bound)
  if (!found || found.trace.length === 0) return undefined
  const run = interpret(m)
  const oldParams: Record<string, number> = {}
  for (const p of m.params) oldParams[p] = found.params[p] ?? 0
  let st = run.init(oldParams)
  for (let i = 0; i < found.trace.length - 1; i++) {
    st = run.step(oldParams, st, found.trace[i]!)
  }
  return {
    params: found.params,
    state: {...st.scalars},
    input: found.trace[found.trace.length - 1]!,
    trace: found.trace,
  }
}

export type DiffDirectionVerdict = {
  possible: boolean
  proven: boolean
  checked: boolean
  witness?: {
    params: Record<string, number>
    state: Record<string, number>
    input: Record<string, number>
    trace?: Request[]
  }
  verdict?: Verdict
}

export type DiffRelation = 'equivalent' | 'strictly_tighter' | 'strictly_looser' | 'incomparable' | 'unknown'

export type DiffRulesOptionsFor<P1, S1, F1 extends string, P2, F2 extends string> = {
  // Flag name to compare (same name on both rules, or `[oldFlag, newFlag]`).
  compare: (F1 & F2) | [F1, F2] | string | [string, string]
  // Optional state mapping from `oldRule`'s state + combined params to `newRule`'s state (for schema refactors like used -> remaining).
  stateMap?(env: P1 & P2 & S1): Record<string, TermLike>
  // Optional invariants of `oldRule` (and `newRule` when synchronized) assumed to hold.
  oldLaws?: Law[]
  newLaws?: Law[]
  // Optional extra relation on params of both rules.
  paramsRelation?(params: P1 & P2): Cond
  refusals?: 'same' | 'assumed'
  prove?: ProveOptions
}

export type DiffRulesOptions<R1 extends AnyRule = AnyRule, R2 extends AnyRule = AnyRule> =
  DiffRulesOptionsFor<ParamsOf<R1>, StateOf<R1>, FlagsOf<R1>, ParamsOf<R2>, FlagsOf<R2>>

export type DiffRulesResult = {
  relation: DiffRelation
  compare: [string, string]
  // Whether `newRule` can allow something `oldRule` denied.
  newlyAllowed: DiffDirectionVerdict
  // Whether `newRule` can deny something `oldRule` allowed.
  newlyDenied: DiffDirectionVerdict
}

// Semantically compare a decision flag across two revisions of a Rule (`oldRule` vs `newRule`),
// classifying their relationship as equivalent, strictly_tighter, strictly_looser, or incomparable.
export function diffRules<R1 extends AnyRule, R2 extends AnyRule>(
  oldRule: R1,
  newRule: R2,
  opts: DiffRulesOptions<R1, R2>,
): DiffRulesResult {
  const [oldFlag, newFlag] = Array.isArray(opts.compare) ? opts.compare : [opts.compare, opts.compare]
  const mOld = oldRule.machine
  const mNew = newRule.machine

  // Path A: explicit stateMap (supports refactored state schemas and extra params on newRule).
  if (opts.stateMap) {
    const oldFlagC = expandFlag(mOld, oldFlag)
    const rawNewFlagC = expandFlag(mNew, newFlag)
    const allParamNames = [...new Set([...mOld.params, ...mNew.params])]
    const envTerms = buildTermEnv([...allParamNames, ...Object.keys(mOld.state)])
    const mapped = opts.stateMap(envTerms as ParamsOf<R1> & ParamsOf<R2> & StateOf<R1>)
    const stateSubst: Record<string, E> = {}
    for (const [k0, val] of Object.entries(mapped)) stateSubst[k0] = termOf(val)
    const newFlagOnOld = renameVarsC(rawNewFlagC, stateSubst)

    const extraParams = mNew.params.filter(p => !mOld.params.includes(p))
    const paramsRel = opts.paramsRelation ? opts.paramsRelation(buildTermEnv(allParamNames) as ParamsOf<R1> & ParamsOf<R2>).c : undefined
    const preList = [...(mOld.pre ? [mOld.pre] : []), ...(mNew.pre ? [mNew.pre] : []), ...(paramsRel ? [paramsRel] : [])]
    const combinedPre = preList.length ? all(...preList) : undefined
    const assumeList = [
      ...(mOld.assume ? [mOld.assume] : []),
      ...(mNew.assume ? [renameVarsC(mNew.assume, stateSubst)] : []),
    ]
    const combinedAssume = assumeList.length ? all(...assumeList) : undefined

    const combinedMachine: Machine = {
      ...mOld,
      name: `${mOld.name} vs ${mNew.name}`,
      params: allParamNames,
      inputs: [...new Set([...mOld.inputs, ...mNew.inputs])],
      step: {
        ...mOld.step,
        flags: {
          ...(mOld.step.flags ?? {}),
          diff$old: oldFlagC,
          diff$new: newFlagOnOld,
        },
      },
      ...(combinedPre ? {pre: combinedPre} : {}),
      ...(combinedAssume ? {assume: combinedAssume} : {}),
    }

    const oldLaws = [...oldRule.kindLaws(), ...(opts.oldLaws ?? [])]
    // Direction 1: newlyAllowed impossible <=> (new => old)
    const noNewAllow: StepLaw = {
      name: `no newly allowed (${newFlag} => ${oldFlag})`,
      when: {op: 'flag', name: 'diff$new'},
      then: {op: 'flag', name: 'diff$old'},
    }
    const vAllowRaw = proveStepLaws(combinedMachine, oldLaws, [noNewAllow])
    const noNewAllowProven = vAllowRaw.proven === true && vAllowRaw.checked === true
    let newlyAllowed: DiffDirectionVerdict
    if (noNewAllowProven) {
      newlyAllowed = {possible: false, proven: true, checked: true}
    } else {
      const target = all(newFlagOnOld, not(oldFlagC))
      const hit = findReachableFlagWitness(oldRule, target, extraParams, combinedPre)
      if (hit) {
        newlyAllowed = {possible: true, proven: false, checked: false, witness: hit}
      } else {
        newlyAllowed = {possible: false, proven: false, checked: false}
      }
    }

    // Direction 2: newlyDenied impossible <=> (old => new)
    const noNewDeny: StepLaw = {
      name: `no newly denied (${oldFlag} => ${newFlag})`,
      when: {op: 'flag', name: 'diff$old'},
      then: {op: 'flag', name: 'diff$new'},
    }
    const vDenyRaw = proveStepLaws(combinedMachine, oldLaws, [noNewDeny])
    const noNewDenyProven = vDenyRaw.proven === true && vDenyRaw.checked === true
    let newlyDenied: DiffDirectionVerdict
    if (noNewDenyProven) {
      newlyDenied = {possible: false, proven: true, checked: true}
    } else {
      const target = all(oldFlagC, not(newFlagOnOld))
      const hit = findReachableFlagWitness(oldRule, target, extraParams, combinedPre)
      if (hit) {
        newlyDenied = {possible: true, proven: false, checked: false, witness: hit}
      } else {
        newlyDenied = {possible: false, proven: false, checked: false}
      }
    }

    const relation: DiffRelation =
      newlyAllowed.proven && newlyDenied.proven ? 'equivalent'
        : newlyAllowed.proven && newlyDenied.possible ? 'strictly_tighter'
          : newlyAllowed.possible && newlyDenied.proven ? 'strictly_looser'
            : newlyAllowed.possible && newlyDenied.possible ? 'incomparable'
              : 'unknown'

    return {relation, compare: [oldFlag, newFlag], newlyAllowed, newlyDenied}
  }

  // Path B: synchronized two-run comparison when no stateMap is given.
  const pair = twoRuns(oldRule, newRule, {
    name: `${mOld.name} diff ${mNew.name}`,
    refusals: opts.refusals ?? 'assumed',
  })
  const shared = [...new Set([...mOld.params, ...mOld.inputs].filter(nm => mNew.params.includes(nm) || mNew.inputs.includes(nm)))]
  const liftedOld = (opts.oldLaws ?? []).map(l => lift(l, oldRule, 'a_', shared))
  const liftedNew = (opts.newLaws ?? []).map(l => lift(l, newRule, 'b_', shared))
  const commonState = Object.keys(mOld.state).filter(s => s in mNew.state)
  const eqHelpers: Law[] = commonState.map(s => ({
    name: `same ${s}`,
    holds: {op: '=', a: x(`a_${s}`), b: x(`b_${s}`)},
  }))

  // Keep only Houdini-inductive state equality helpers.
  let helpers = [...eqHelpers]
  for (let round = 0; helpers.length && round <= eqHelpers.length; round++) {
    const v = proveSteps(pair, [...liftedOld, ...liftedNew, ...helpers], [], {search: false})
    if (v.proven && v.checked) break
    const drop = helpers.find(h => v.goal?.startsWith(h.name))
    if (!drop) { helpers = []; break }
    helpers = helpers.filter(h => h !== drop)
  }

  const baseLaws = [...liftedOld, ...liftedNew, ...helpers]
  const aFlag: C = {op: 'flag', name: `a_${oldFlag}`}
  const bFlag: C = {op: 'flag', name: `b_${newFlag}`}

  const checkDir = (name: string, whenC: C, thenC: C): DiffDirectionVerdict => {
    const sl: StepLaw = {name, when: whenC, then: thenC}
    const v = proveSteps(pair, baseLaws, [sl], opts.prove ?? {search: false})
    if (v.proven && v.checked) {
      return {possible: false, proven: true, checked: true, verdict: v}
    }
    const pairM = pair.machine
    const probeFlag = all(expandFlag(pairM, (whenC as {name: string}).name), not(expandFlag(pairM, (thenC as {name: string}).name)))
    const hit = findReachableFlagWitness(pair, probeFlag, [], pairM.pre)
    if (hit) {
      return {possible: true, proven: false, checked: false, witness: hit, verdict: v}
    }
    return {possible: false, proven: false, checked: false, verdict: v}
  }

  const newlyAllowed = checkDir(`no newly allowed (${newFlag} => ${oldFlag})`, bFlag, aFlag)
  const newlyDenied = checkDir(`no newly denied (${oldFlag} => ${newFlag})`, aFlag, bFlag)

  const relation: DiffRelation =
    newlyAllowed.proven && newlyDenied.proven ? 'equivalent'
      : newlyAllowed.proven && newlyDenied.possible ? 'strictly_tighter'
        : newlyAllowed.possible && newlyDenied.proven ? 'strictly_looser'
          : newlyAllowed.possible && newlyDenied.possible ? 'incomparable'
            : 'unknown'

  return {relation, compare: [oldFlag, newFlag], newlyAllowed, newlyDenied}
}

// --- Live-state migration verification ------------------------------------------------------------------------------

export type ProveMigrationOptions<R1 extends AnyRule = AnyRule, R2 extends AnyRule = AnyRule> = {
  v1Laws: Law[]
  v2Laws: Law[]
  // Pure state transformation mapping v1's state + combined params into v2's state variables.
  migrate: (v1Env: ParamsOf<R1> & ParamsOf<R2> & StateOf<R1>) => Record<string, TermLike>
  // Optional preservation condition relating v1's pre-migration state and v2's post-migration state.
  preserves?: (v1Env: ParamsOf<R1> & ParamsOf<R2> & StateOf<R1>, v2Next: ParamsOf<R1> & ParamsOf<R2> & StateOf<R2>) => Cond
  // Optional relation between v1 and v2 params.
  paramsRelation?: (params: ParamsOf<R1> & ParamsOf<R2>) => Cond
  prove?: ProveOptions
}

export type ProveMigrationResult = {
  proven: boolean
  checked: boolean
  v1Inductive: Verdict
  migrationLands: {proven: boolean, checked: boolean, goal?: string, witness?: Record<string, number>, why?: string}
  v2Inductive: Verdict
  why?: string
}

// Prove that migrating ANY reachable state of `v1` via `migrate` lands inside `v2`'s inductive invariants
// (and optionally satisfies `preserves`), and that `v2`'s invariants stay inductive from every such migrated state.
export function proveMigration<R1 extends AnyRule, R2 extends AnyRule>(
  v1: R1,
  v2: R2,
  opts: ProveMigrationOptions<R1, R2>,
): ProveMigrationResult {
  const m1 = v1.machine
  const m2 = v2.machine
  const v1KindLaws = v1.kindLaws().filter(kl => !opts.v1Laws.some(l => l.name === kl.name))
  const v2KindLaws = v2.kindLaws().filter(kl => !opts.v2Laws.some(l => l.name === kl.name))
  const v1All = [...v1KindLaws, ...opts.v1Laws]
  const v2All = [...v2KindLaws, ...opts.v2Laws]

  // 1) Prove v1's invariants hold on all reachable states of v1.
  const v1Inductive = proveRule(v1, v1All, opts.prove ?? {search: false})

  // 2) Prove v2's invariants are inductive from ANY state satisfying v2All (`{from: 'any'}`).
  const v2Inductive = proveSteps(v2, v2All, [], {...(opts.prove ?? {search: false}), from: 'any'})

  // 3) Prove that for every state satisfying v1All (and pre/paramsRelation), `migrate(s)` satisfies v2All ∧ preserves.
  const allParams = [...new Set([...m1.params, ...m2.params])]
  const v1StateNames = Object.keys(m1.state)
  const v2StateNames = Object.keys(m2.state)

  // Prefix v1 state as `v1_<name>` and v2 state as `v2_<name>` inside a 1-step migration machine so namespaces never collide.
  const v1EnvTerms: Record<string, Term> = {}
  for (const p of allParams) v1EnvTerms[p] = new Term(x(p))
  for (const s of v1StateNames) v1EnvTerms[s] = new Term(x(`v1_${s}`))
  const v2NextTerms: Record<string, Term> = {}
  for (const p of allParams) v2NextTerms[p] = new Term(x(p))
  for (const s of v2StateNames) v2NextTerms[s] = new Term(x(`v2_${s}'`))

  const migratedRaw = opts.migrate(v1EnvTerms as ParamsOf<R1> & ParamsOf<R2> & StateOf<R1>)
  const missingV2 = v2StateNames.filter(s => !(s in migratedRaw))
  if (missingV2.length) {
    return {
      proven: false,
      checked: false,
      v1Inductive,
      migrationLands: {proven: false, checked: false, why: `migrate() did not provide v2 state field(s): ${missingV2.join(', ')}`},
      v2Inductive,
      why: `migrate() missing v2 state field(s): ${missingV2.join(', ')}`,
    }
  }

  const v1Rename: Record<string, E> = Object.fromEntries(v1StateNames.map(s => [s, x(`v1_${s}`)]))
  const v2PrimeRename: Record<string, E> = Object.fromEntries(v2StateNames.map(s => [s, x(`v2_${s}'`)]))
  const paramsRel = opts.paramsRelation ? opts.paramsRelation(buildTermEnv(allParams) as ParamsOf<R1> & ParamsOf<R2>).c : undefined
  const preList = [...(m1.pre ? [m1.pre] : []), ...(m2.pre ? [m2.pre] : []), ...(paramsRel ? [paramsRel] : [])]

  const migrationMachine: Machine = {
    name: `${m1.name} -> ${m2.name} migration`,
    params: allParams,
    inputs: [],
    state: {
      ...Object.fromEntries(v1StateNames.map(s => [`v1_${s}`, m1.state[s]!])),
      ...Object.fromEntries(v2StateNames.map(s => [`v2_${s}`, m2.state[s]!])),
    },
    step: {
      state: {
        ...Object.fromEntries(v1StateNames.map(s => [`v1_${s}`, x(`v1_${s}`)])),
        ...Object.fromEntries(v2StateNames.map(s => [`v2_${s}`, termOf(migratedRaw[s]!)])),
      },
    },
    ...(preList.length ? {pre: all(...preList)} : {}),
  }

  // Only assume v1All in the pre-state (never assume v2All before migration!).
  const v1PreLaws: Law[] = v1All.map(l => ({
    name: `v1:${l.name}`,
    holds: substC(l.holds, {vars: v1Rename, maps: {}, flags: {}}),
    ...(l.forall ? {forall: l.forall} : {}),
    ...(l.keys ? {keys: l.keys} : {}),
  }))

  const landingStepLaws: StepLaw[] = v2All.map(l => ({
    name: `lands:${l.name}`,
    then: substC(l.holds, {vars: v2PrimeRename, maps: {}, flags: {}}),
    ...(l.forall ? {forall: l.forall} : {}),
    ...(l.keys ? {keys: l.keys} : {}),
  }))
  if (opts.preserves) {
    landingStepLaws.push({
      name: 'migration preserves relation',
      then: opts.preserves(
        v1EnvTerms as ParamsOf<R1> & ParamsOf<R2> & StateOf<R1>,
        v2NextTerms as ParamsOf<R1> & ParamsOf<R2> & StateOf<R2>,
      ).c,
    })
  }

  // Note: proveStepLaws checks both base+step of `v1PreLaws` on `migrationMachine` (v1 state doesn't change,
  // and starts at m1.init which satisfies v1All!) AND every `landingStepLaw` from any state satisfying v1PreLaws!
  const landsRaw = proveStepLaws(migrationMachine, v1PreLaws, landingStepLaws)
  const migrationLands = {
    proven: landsRaw.proven === true,
    checked: landsRaw.checked === true,
    ...(landsRaw.failed?.goal ? {goal: landsRaw.failed.goal} : {}),
    ...(landsRaw.failed?.witness ? {witness: landsRaw.failed.witness} : {}),
    ...(landsRaw.failed?.why ? {why: landsRaw.failed.why} : {}),
  }

  const proven = v1Inductive.proven && migrationLands.proven && v2Inductive.proven
  const checked = v1Inductive.checked && migrationLands.checked && v2Inductive.checked
  const why = !v1Inductive.proven
    ? `v1 invariants not proven (${v1Inductive.goal ?? v1Inductive.why ?? 'failed'})`
    : !migrationLands.proven
      ? `migration does not land in v2 invariants (${migrationLands.goal ?? migrationLands.why ?? 'failed'})`
      : !v2Inductive.proven
        ? `v2 invariants not inductive from arbitrary migrated state (${v2Inductive.goal ?? v2Inductive.why ?? 'failed'})`
        : undefined

  return {
    proven,
    checked,
    v1Inductive,
    migrationLands,
    v2Inductive,
    ...(why ? {why} : {}),
  }
}
