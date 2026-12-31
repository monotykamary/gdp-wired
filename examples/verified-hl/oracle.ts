// Millisecond `gdp-wired` Safety & Invariant Oracle for Closed-Loop Heuristic Learning.
//
// Given any untrusted `ControllerPolicy`:
//   1. Runs `proveSteps` + `kernel/kernel.ts` proof verification.
//   2. If unproven, runs `search` + `minimizeRun` to produce a 1-minimal, replay-verified
//      counterexample trace with exact pre/post state diagnostics for the heuristic learner.
//   3. If kernel-proven (`proven && checked`), verifies `redTeam` has 0 attacks and computes
//      workload throughput so the HL loop can safely optimize utility without sacrificing safety.
import {proveRule, proveSteps} from '../../core/dsl.ts'
import {evalC, interpret, search} from '../../core/machine.ts'
import {findBoundedRun} from '../../core/bmc.ts'
import {minimizeRunDetailed} from '../../core/minimize.ts'
import {redTeam} from '../../core/shield.ts'
import {work as solverWork} from '../../core/solver.ts'
import {
  type ControllerPolicy,
  type WorkloadResult,
  buildInterlockRule,
  buildSafetySpec,
  evaluateWorkload,
} from './spec.ts'

export type MinimizedCounterexample = Readonly<{
  law: string
  params: Record<string, number>
  originalLength: number
  minimizedLength: number
  replayedViolation: boolean
  steps: readonly {
    op: string
    batch: number
    before: Record<string, number>
    after: Record<string, number>
  }[]
  finalState: Record<string, number>
  violatingStep?: {
    op: string
    batch: number
    before: Record<string, number>
    after: Record<string, number>
  }
}>

export type OracleResponse = Readonly<{
  policyName: string
  proven: boolean
  checked: boolean
  redTeamSafe: boolean
  oracleMs: number
  workDelta: number
  failingLaw?: string
  counterexample?: MinimizedCounterexample
  workload?: WorkloadResult
}>

const OP_NAMES = ['admit', 'complete', 'cool'] as const

export function evaluatePolicyOracle(policy: ControllerPolicy): OracleResponse {
  const t0 = performance.now()
  const w0 = solverWork.n
  const r = buildInterlockRule(policy)
  const {laws, stepLaws} = buildSafetySpec(r)

  const verdict = proveSteps(r, laws, stepLaws, {search: {ms: 2000}})
  if (verdict.proven && verdict.checked) {
    const rt = redTeam(r, laws, stepLaws, {search: false})
    const workload = evaluateWorkload(policy)
    return {
      policyName: policy.name,
      proven: true,
      checked: true,
      redTeamSafe: rt.safe && rt.attacks.length === 0,
      oracleMs: Math.round((performance.now() - t0) * 10) / 10,
      workDelta: Math.max(0, solverWork.n - w0),
      workload,
    }
  }

  // Extract a 1-minimal, eval-replayed counterexample trace for the first broken law.
  // Check individual laws first so we NEVER waste time searching for counterexamples to a law that holds!
  let counterexample: MinimizedCounterexample | undefined
  let failingLaw: string | undefined

  const goalPrefix = verdict.goal?.replace(/ @[^@]*$/, '')
  const orderedLaws = goalPrefix
    ? [...laws.filter(l => l.name === goalPrefix), ...laws.filter(l => l.name !== goalPrefix)]
    : laws

  for (const law of orderedLaws) {
    const single = proveRule(r, [law], {search: false})
    if (single.proven && single.checked) continue
    let hit = single.run
      ? {params: single.run.params, trace: single.run.trace}
      : undefined
    if (!hit) {
      const bmc = findBoundedRun(r.machine, [law], {depth: 4, ms: 400})
      if (bmc) hit = {params: bmc.params, trace: bmc.trace}
    }
    if (!hit) {
      const found = search(r.machine, law, 3, 6)
      if (found) hit = {params: found.params, trace: found.trace}
    }
    if (!hit) continue
    failingLaw = law.name
    const shrunk = minimizeRunDetailed(r, law, hit, {ms: 300})
    const it = interpret(r.machine)
    const ps = shrunk.run.params
    let st = it.init(ps)
    const steps: {
      op: string
      batch: number
      before: Record<string, number>
      after: Record<string, number>
    }[] = []

    for (const rawReq of shrunk.run.trace) {
      const opIdx = Number(rawReq.op ?? 0)
      const batch = Number(rawReq.batch ?? 1)
      const before = {...st.scalars}
      const next = it.step(ps, st, {op: opIdx, batch})
      const after = {...next.scalars}
      steps.push({op: OP_NAMES[opIdx] ?? String(opIdx), batch, before, after})
      st = next
    }

    const replayedViolation = !evalC(law.holds, {...ps, ...st.scalars}, st, r.machine)
    counterexample = {
      law: law.name,
      params: ps,
      originalLength: shrunk.from,
      minimizedLength: shrunk.to,
      replayedViolation,
      steps,
      finalState: {...st.scalars},
      ...(steps.length ? {violatingStep: steps[steps.length - 1]!} : {}),
    }
    break
  }

  return {
    policyName: policy.name,
    proven: false,
    checked: false,
    redTeamSafe: false,
    oracleMs: Math.round((performance.now() - t0) * 10) / 10,
    workDelta: Math.max(0, solverWork.n - w0),
    ...(failingLaw ? {failingLaw} : verdict.goal ? {failingLaw: verdict.goal} : {}),
    ...(counterexample ? {counterexample} : {}),
  }
}
