import {expect, test} from 'bun:test'
import {spawnSync} from 'node:child_process'
import {resolve} from 'node:path'
import {INITIAL_UNSAFE_POLICY, evaluateWorkload} from './spec.ts'
import {evaluatePolicyOracle} from './oracle.ts'
import {runVerifiedHL} from './synth.ts'

test('naive aggressive policy is refuted with a 1-minimal eval-replayed counterexample', () => {
  const res = evaluatePolicyOracle(INITIAL_UNSAFE_POLICY)
  expect(res.proven).toBe(false)
  expect(res.checked).toBe(false)
  expect(res.counterexample).toBeDefined()
  expect(res.counterexample!.replayedViolation).toBe(true)
  expect(res.counterexample!.minimizedLength).toBeGreaterThanOrEqual(1)
  expect(res.counterexample!.minimizedLength).toBeLessThanOrEqual(res.counterexample!.originalLength)
})

test('closed-loop CEGHL synthesizer converges to a high-throughput, kernel-proven policy + PolicyShield', () => {
  const res = runVerifiedHL(INITIAL_UNSAFE_POLICY)

  // Converged to kernel-proven, red-team-safe zero-NN policy
  expect(res.oracle.proven).toBe(true)
  expect(res.oracle.checked).toBe(true)
  expect(res.oracle.redTeamSafe).toBe(true)
  expect(res.policy.capacityGuard).toBe(true)
  expect(res.policy.capacityMargin).toBe(0)
  expect(res.policy.thermalGuard).toBe(true)
  expect(res.policy.thermalPerJob).toBe(3)
  expect(res.policy.thermalReserve).toBe(0)
  expect(res.policy.accountShedOnDeny).toBe(true)

  // Optimization rejected the unsafe slope relaxation probe
  const unsafeProbe = res.history.find(h => h.policy.name === 'ceghl-probe-unsafe')
  expect(unsafeProbe).toBeDefined()
  expect(unsafeProbe!.oracle.proven).toBe(false)
  expect(unsafeProbe!.oracle.counterexample?.replayedViolation).toBe(true)

  // Throughput is non-trivial (exact optimum on 16-step burst workload is 14 jobs; never a trivial deny-all policy!)
  const wk = evaluateWorkload(res.policy)
  expect(wk.admittedJobs).toBeGreaterThanOrEqual(14)
  expect(wk.admitRate).toBeGreaterThan(0.4)
  expect(wk.peakTemp).toBeLessThanOrEqual(24)
  expect(wk.peakInflight).toBeLessThanOrEqual(12)

  // Live PolicyShield executed workload cleanly with JSONL audit trace
  expect(res.shieldSummary.allowedCount).toBeGreaterThan(0)
  expect(res.shieldSummary.traceLines).toBeGreaterThan(1)
  const finalVals = res.shieldSummary.finalState as {inflight: number, temp: number, arrivals: number, completed: number, shed: number}
  expect(finalVals.inflight).toBeLessThanOrEqual(12)
  expect(finalVals.temp).toBeLessThanOrEqual(24)
  expect(finalVals.completed + finalVals.inflight + finalVals.shed).toBe(finalVals.arrivals)
}, 30_000)

test('Python closed-loop CEGHL script converges via oracle-cli.ts to kernel-proven policy', () => {
  const script = resolve(import.meta.dir, 'synth.py')
  const proc = spawnSync('python3', [script], {encoding: 'utf8', timeout: 30_000})
  expect(proc.status).toBe(0)
  const parsed = JSON.parse(proc.stdout) as {
    proven: boolean
    policy: {capacityGuard: boolean, capacityMargin: number, thermalPerJob: number, thermalReserve: number, accountShedOnDeny: boolean}
    workload: {admittedJobs: number, admitRate: number}
    iterations: number
  }
  expect(parsed.proven).toBe(true)
  expect(parsed.policy.capacityGuard).toBe(true)
  expect(parsed.policy.capacityMargin).toBe(0)
  expect(parsed.policy.thermalPerJob).toBe(3)
  expect(parsed.policy.thermalReserve).toBe(0)
  expect(parsed.policy.accountShedOnDeny).toBe(true)
  expect(parsed.workload.admittedJobs).toBeGreaterThanOrEqual(14)
  expect(parsed.iterations).toBeGreaterThanOrEqual(4)
}, 30_000)
