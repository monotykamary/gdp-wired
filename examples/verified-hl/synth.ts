// Closed-Loop Counterexample-Guided Heuristic Learning (CEGHL) Synthesizer + `PolicyShield` Deployment.
//
// Demonstrates Weng-style Heuristic Learning coupled with `gdp-wired` as a millisecond safety oracle:
//   Phase 1 (CEGHL Repair): starts from an unsafe aggressive policy, inspects minimized
//     `search` + `minimizeRun` counterexample traces replayed by `eval`, and surgically repairs
//     the offending guard/margin until `kernel/kernel.ts` accepts the proof.
//   Phase 2 (Verified Utility Optimization): explores tighter high-throughput heuristics, accepting
//     ONLY policies that remain 100% kernel-proven and strictly improve workload throughput.
//   Phase 3 (Fail-Closed Deployment): wraps the winning zero-NN policy in `createShield` (`core/shield.ts`),
//     executes live bursty traffic, and outputs a verifiable JSONL audit trace.
import {type PolicyShield, createShield} from '../../core/shield.ts'
import {
  type ControllerPolicy,
  DEFAULT_DEPLOYMENT_PARAMS,
  INITIAL_UNSAFE_POLICY,
  type InterlockRule,
  WORKLOAD_TRACE,
  buildInterlockRule,
  buildSafetySpec,
} from './spec.ts'
import {type MinimizedCounterexample, type OracleResponse, evaluatePolicyOracle} from './oracle.ts'

export type SynthesisStepLog = Readonly<{
  iteration: number
  phase: 'repair' | 'optimize'
  policy: ControllerPolicy
  oracle: OracleResponse
  diagnosis: string
}>

export type SynthesisResult = Readonly<{
  policy: ControllerPolicy
  oracle: OracleResponse
  history: readonly SynthesisStepLog[]
  shield: PolicyShield<InterlockRule>
  shieldSummary: Readonly<{
    allowedCount: number
    deniedCount: number
    finalState: Record<string, unknown>
    traceLines: number
  }>
}>

/** Pure code-level counterexample diagnosis -> targeted heuristic repair (zero neural nets). */
export function repairFromCounterexample(
  cur: ControllerPolicy,
  cex: MinimizedCounterexample | undefined,
  stepIdx: number,
): {next: ControllerPolicy, diagnosis: string} {
  if (!cex) {
    return {
      next: {
        ...cur,
        name: `ceghl-fallback-v${stepIdx}`,
        capacityGuard: true,
        thermalGuard: true,
        thermalPerJob: Math.max(cur.thermalPerJob + 1, 3),
        accountShedOnDeny: true,
      },
      diagnosis: 'no concrete trace; applied conservative guard tightening',
    }
  }

  if (cex.law === 'withinCapacity') {
    const next: ControllerPolicy = !cur.capacityGuard
      ? {...cur, name: `ceghl-cap-guard-v${stepIdx}`, capacityGuard: true, capacityMargin: 2}
      : {...cur, name: `ceghl-cap-margin-v${stepIdx}`, capacityMargin: cur.capacityMargin + 1}
    return {
      next,
      diagnosis: `withinCapacity breached in ${cex.minimizedLength} step(s) (inflight=${cex.finalState.inflight ?? 0} > capacity=${cex.params.capacity ?? 0}); enabled capacityGuard with margin=${next.capacityMargin}`,
    }
  }

  if (cex.law === 'noThermalRunaway') {
    const vs = cex.violatingStep
    const observedDelta = vs ? Math.max(1, (vs.after.temp ?? 0) - (vs.before.temp ?? 0)) : 3
    const observedBatch = Math.max(1, vs?.batch ?? 1)
    const empiricalHeatPerJob = Math.ceil(observedDelta / observedBatch)
    const nextSlope = Math.max(cur.thermalPerJob + 1, empiricalHeatPerJob)
    const next: ControllerPolicy = {
      ...cur,
      name: `ceghl-thermal-v${stepIdx}`,
      thermalGuard: true,
      thermalPerJob: nextSlope,
      thermalReserve: Math.max(cur.thermalReserve, 3),
    }
    return {
      next,
      diagnosis: `noThermalRunaway breached in ${cex.minimizedLength} step(s) (Δtemp=${observedDelta} for batch=${observedBatch} => ${empiricalHeatPerJob}/job); set thermalPerJob=${nextSlope}, thermalReserve=${next.thermalReserve}`,
    }
  }

  if (cex.law === 'requestConservation') {
    const next: ControllerPolicy = {
      ...cur,
      name: `ceghl-conservation-v${stepIdx}`,
      accountShedOnDeny: true,
    }
    return {
      next,
      diagnosis: `requestConservation breached in ${cex.minimizedLength} step(s) (arrivals=${cex.finalState.arrivals ?? 0}, shed=${cex.finalState.shed ?? 0}); enabled accountShedOnDeny=true`,
    }
  }

  return {
    next: {...cur, name: `ceghl-tighten-v${stepIdx}`, thermalReserve: cur.thermalReserve + 1},
    diagnosis: `law ${cex.law} failed; increased thermalReserve`,
  }
}

/** Runs the full closed-loop CEGHL synthesizer and deploys a kernel-proven `PolicyShield`. */
export function runVerifiedHL(initial: ControllerPolicy = INITIAL_UNSAFE_POLICY): SynthesisResult {
  const history: SynthesisStepLog[] = []
  let current = initial
  let currentOracle = evaluatePolicyOracle(current)
  let iter = 0

  // Phase 1: Counterexample-guided safety repair until kernel-accepted.
  while (!(currentOracle.proven && currentOracle.checked) && iter < 8) {
    const {next, diagnosis} = repairFromCounterexample(current, currentOracle.counterexample, iter + 1)
    history.push({iteration: iter, phase: 'repair', policy: current, oracle: currentOracle, diagnosis})
    current = next
    currentOracle = evaluatePolicyOracle(current)
    iter++
  }

  if (!(currentOracle.proven && currentOracle.checked)) {
    throw new Error(`CEGHL failed to reach a kernel-proven policy within ${iter} iterations`)
  }
  history.push({
    iteration: iter,
    phase: 'repair',
    policy: current,
    oracle: currentOracle,
    diagnosis: `kernel-proven (${currentOracle.oracleMs} ms, work=${currentOracle.workDelta}); initial admitRate=${currentOracle.workload?.admitRate ?? 0}`,
  })

  // Phase 2: Verified throughput optimization — tighten headroom while staying 100% kernel-proven.
  let champion = current
  let championOracle = currentOracle
  const candidates: {label: string, mutate: (p: ControllerPolicy) => ControllerPolicy}[] = [
    {label: 'zero-capacity-margin', mutate: p => ({...p, name: 'ceghl-opt-cap0', capacityMargin: 0})},
    {label: 'zero-thermal-reserve', mutate: p => ({...p, name: 'ceghl-opt-therm0', thermalReserve: 0})},
    // Deliberate unsafe probe to prove the oracle blocks aggressive over-relaxation!
    {label: 'unsafe-thermal-slope-probe', mutate: p => ({...p, name: 'ceghl-probe-unsafe', thermalPerJob: Math.max(1, p.thermalPerJob - 1)})},
  ]

  for (const cand of candidates) {
    iter++
    const trial = cand.mutate(champion)
    const trialOracle = evaluatePolicyOracle(trial)
    const curRate = championOracle.workload?.admitRate ?? 0
    const trialRate = trialOracle.workload?.admitRate ?? 0
    let diagnosis: string
    if (trialOracle.proven && trialOracle.checked && trialOracle.redTeamSafe && trialRate >= curRate) {
      champion = trial
      championOracle = trialOracle
      diagnosis = `PROMOTED ${cand.label}: kernel-proven, admitRate ${curRate} -> ${trialRate}`
    } else if (!trialOracle.proven) {
      diagnosis = `REJECTED ${cand.label}: refuted by kernel oracle (${trialOracle.failingLaw}, minTrace=${trialOracle.counterexample?.minimizedLength ?? '?'})`
    } else {
      diagnosis = `SKIPPED ${cand.label}: no throughput gain (${trialRate} < ${curRate})`
    }
    history.push({iteration: iter, phase: 'optimize', policy: trial, oracle: trialOracle, diagnosis})
  }

  // Phase 3: Deploy the winning zero-NN policy inside a fail-closed `PolicyShield`.
  const finalRule = buildInterlockRule(champion)
  const {laws, stepLaws} = buildSafetySpec(finalRule)
  const shield = createShield(finalRule, {
    laws,
    stepLaws,
    params: DEFAULT_DEPLOYMENT_PARAMS,
  })

  let allowedCount = 0
  let deniedCount = 0
  for (const req of WORKLOAD_TRACE) {
    const decision = req.op === 'admit'
      ? shield.evaluate(req, 'admitOk')
      : shield.evaluate(req)
    if (decision.allowed) allowedCount++
    else deniedCount++
  }

  const traceLines = shield.toTraceJsonl().split('\n').filter(Boolean).length

  return {
    policy: champion,
    oracle: championOracle,
    history,
    shield,
    shieldSummary: {
      allowedCount,
      deniedCount,
      finalState: shield.values(),
      traceLines,
    },
  }
}

if (import.meta.main) {
  const res = runVerifiedHL()
  console.log('=== Verified Heuristic Learning (CEGHL) Trace ===')
  for (const h of res.history) {
    console.log(
      `[iter ${h.iteration} ${h.phase.padEnd(8)}] ${h.policy.name.padEnd(24)} proven=${String(h.oracle.proven && h.oracle.checked).padEnd(5)} ms=${String(h.oracle.oracleMs).padEnd(5)} | ${h.diagnosis}`,
    )
  }
  console.log('\n=== Deployed Zero-NN Kernel-Proven Policy ===')
  console.log(JSON.stringify(res.policy, null, 2))
  console.log('\n=== Live PolicyShield Runtime Summary ===')
  console.log(JSON.stringify(res.shieldSummary, null, 2))
}
