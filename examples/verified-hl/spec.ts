// Parametric Thermal & Concurrency Interlock Plant + Safety Specification for Verified Heuristic Learning.
//
// Zero-solver-trust: every candidate policy is compiled into an exact `gdp-wired` Rule and
// audited by `kernel/kernel.ts` (never trusting the heuristic synthesizer).
import {type StepLaw, nat, oneOf, rule, when} from '../../core/dsl.ts'
import type {Law} from '../../core/machine.ts'

export const HEAT_PER_JOB = 3
export const MAX_BATCH = 4

export type ControllerPolicy = Readonly<{
  name: string
  /** Enforce concurrency headroom: `inflight + batch + capacityMargin <= capacity`. */
  capacityGuard: boolean
  capacityMargin: number
  /** Enforce thermal headroom: `temp + thermalPerJob * batch + thermalReserve <= maxTemp`. */
  thermalGuard: boolean
  thermalPerJob: number
  thermalReserve: number
  /** Account denied admissions in `shed` so `completed + inflight + shed == arrivals`. */
  accountShedOnDeny: boolean
}>

export const INITIAL_UNSAFE_POLICY: ControllerPolicy = {
  name: 'naive-aggressive-v0',
  capacityGuard: false,
  capacityMargin: 0,
  thermalGuard: true,
  thermalPerJob: 1, // underestimates true heat (3/job) -> thermal runaway!
  thermalReserve: 0,
  accountShedOnDeny: false, // drops denied arrivals silently -> breaks conservation!
}

export function buildInterlockRule(policy: ControllerPolicy) {
  const capMargin = Math.max(0, Math.floor(policy.capacityMargin))
  const thermSlope = Math.max(0, Math.floor(policy.thermalPerJob))
  const thermRes = Math.max(0, Math.floor(policy.thermalReserve))

  return rule(`interlock:${policy.name}`)
    .params({capacity: nat, maxTemp: nat, coolStep: nat})
    .pre(({capacity, maxTemp, coolStep}) =>
      capacity.atLeast(MAX_BATCH).and(maxTemp.atLeast(12)).and(coolStep.atLeast(1)).and(coolStep.atMost(maxTemp)),
    )
    .inputs({op: oneOf('admit', 'complete', 'cool'), batch: nat})
    .assume(({batch}) => batch.atLeast(1).and(batch.atMost(MAX_BATCH)))
    .state({inflight: 0, temp: 0, arrivals: 0, completed: 0, shed: 0})
    .flags(({op, batch, inflight, temp, capacity, maxTemp}) => {
      const capOk = policy.capacityGuard
        ? inflight.plus(batch).plus(capMargin).atMost(capacity)
        : batch.atLeast(0)
      const heatEst = thermSlope === 0 ? temp.plus(thermRes) : temp.plus(batch.times(thermSlope)).plus(thermRes)
      const thermOk = policy.thermalGuard ? heatEst.atMost(maxTemp) : batch.atLeast(0)
      const admitOk = op.is('admit').and(capOk).and(thermOk)
      const shedIt = op.is('admit').and(admitOk.not())
      const finish = op.is('complete').and(inflight.gt(0))
      const cooling = op.is('cool')
      return {admitOk, shedIt, finish, cooling}
    })
    .step(({batch, inflight, temp, arrivals, completed, shed, coolStep, admitOk, shedIt, finish, cooling}) => {
      const done = when(batch.atMost(inflight), batch, inflight)
      const nextTemp = when(
        admitOk,
        temp.plus(batch.times(HEAT_PER_JOB)),
        when(cooling, temp.minus(coolStep), temp),
      )
      return {
        inflight: when(admitOk, inflight.plus(batch), when(finish, inflight.minus(done), inflight)),
        temp: nextTemp,
        arrivals: when(admitOk.or(shedIt), arrivals.plus(batch), arrivals),
        completed: when(finish, completed.plus(done), completed),
        shed: when(policy.accountShedOnDeny ? shedIt : shedIt.and(batch.eq(0)), shed.plus(batch), shed),
      }
    })
}

export type InterlockRule = ReturnType<typeof buildInterlockRule>

export function buildSafetySpec(r: InterlockRule): {laws: Law[], stepLaws: StepLaw[]} {
  const laws: Law[] = [
    r.law('withinCapacity', ({inflight, capacity}) => inflight.atMost(capacity)),
    r.law('noThermalRunaway', ({temp, maxTemp}) => temp.atMost(maxTemp)),
    r.law('requestConservation', ({completed, inflight, shed, arrivals}) =>
      completed.plus(inflight).plus(shed).eq(arrivals),
    ),
  ]
  const stepLaws: StepLaw[] = [
    r.stepLaw(
      'admitRespectsInterlock',
      ({capacity, maxTemp}, after) => after.inflight.atMost(capacity).and(after.temp.atMost(maxTemp)),
      ({admitOk}) => admitOk,
    ),
  ]
  return {laws, stepLaws}
}

export type WorkloadResult = Readonly<{
  admittedJobs: number
  shedJobs: number
  completedJobs: number
  totalArrived: number
  admitRate: number
  peakTemp: number
  peakInflight: number
}>

export const DEFAULT_DEPLOYMENT_PARAMS = {capacity: 12, maxTemp: 24, coolStep: 5} as const

export const WORKLOAD_TRACE: readonly {op: 'admit' | 'complete' | 'cool', batch: number}[] = [
  {op: 'admit', batch: 4},
  {op: 'admit', batch: 4},
  {op: 'admit', batch: 3},
  {op: 'cool', batch: 1},
  {op: 'complete', batch: 3},
  {op: 'admit', batch: 4},
  {op: 'admit', batch: 2},
  {op: 'cool', batch: 1},
  {op: 'cool', batch: 1},
  {op: 'admit', batch: 4},
  {op: 'complete', batch: 4},
  {op: 'admit', batch: 3},
  {op: 'cool', batch: 1},
  {op: 'admit', batch: 2},
  {op: 'complete', batch: 4},
  {op: 'admit', batch: 4},
]

/** Deterministic workload simulation measuring throughput of a policy (never used for safety claims!). */
export function evaluateWorkload(
  policy: ControllerPolicy,
  params: {capacity: number, maxTemp: number, coolStep: number} = DEFAULT_DEPLOYMENT_PARAMS,
): WorkloadResult {
  const r = buildInterlockRule(policy)
  const g = r.compiled()
  const ps = r.encodeParams(params)
  let st = g.init(ps)
  let admittedJobs = 0
  let peakTemp = 0
  let peakInflight = 0

  for (const step of WORKLOAD_TRACE) {
    const before = r.decode(st) as {inflight: number, temp: number, arrivals: number, completed: number, shed: number}
    const next = g.step(ps, st, r.encodeInput(step))
    const after = r.decode(next) as {inflight: number, temp: number, arrivals: number, completed: number, shed: number}
    if (step.op === 'admit' && after.inflight > before.inflight) {
      admittedJobs += after.inflight - before.inflight
    }
    if (after.temp > peakTemp) peakTemp = after.temp
    if (after.inflight > peakInflight) peakInflight = after.inflight
    st = next
  }

  const fin = r.decode(st) as {inflight: number, temp: number, arrivals: number, completed: number, shed: number}
  return {
    admittedJobs,
    shedJobs: fin.shed,
    completedJobs: fin.completed,
    totalArrived: fin.arrivals,
    admitRate: fin.arrivals > 0 ? Math.round((admittedJobs / fin.arrivals) * 1000) / 1000 : 0,
    peakTemp,
    peakInflight,
  }
}
