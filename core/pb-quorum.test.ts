import {describe, expect, test} from 'bun:test'
import {checkRefutation, checkWitness} from './check.ts'
import {
  proveParametricPbQuorum,
  provePbQuorumAgreement,
  provePbQuorumIntersection,
} from './pb-quorum.ts'
import {proveQuorumCuttingPlanes, proveQuorumPigeonhole, quorum} from './quorum.ts'

describe('core/pb-quorum: polynomial-size cutting-planes quorum intersection & safety proofs', () => {
  test('proves strict majority intersection with GCD cut (even n tight overlap >= 2 impossible over Q)', () => {
    // For n = 4, 2*|Q| >= 5 => GCD cut by g=2 yields |Q| >= 3 => |Q1 ∩ Q2| >= 2!
    const v4 = provePbQuorumIntersection({kind: 'majority', n: 4, minOverlap: 2})
    expect(v4.kind).toBe('proved')
    if (v4.kind !== 'proved') throw new Error('expected proved')
    expect(v4.checked).toBe(true)
    expect(v4.cutsUsed).toBe(2)
    expect(v4.guaranteedOverlap).toBe(2)
    // Integral checker accepts; rational LP checker (integral=false) MUST reject because cuts are required!
    expect(checkRefutation(v4.constraints, v4.steps, true)).toBe(true)
    expect(checkRefutation(v4.constraints, v4.steps, false)).toBe(false)

    // Polynomial O(n) scaling at n = 100 (whereas CNF pigeonhole is 2^Omega(n))!
    const v100 = provePbQuorumIntersection({kind: 'majority', n: 100})
    expect(v100.kind).toBe('proved')
    if (v100.kind !== 'proved') throw new Error('expected proved')
    expect(v100.checked).toBe(true)
    expect(v100.steps.length).toBeLessThan(3 * 100 + 20)
    expect(checkRefutation(v100.constraints, v100.steps, true)).toBe(true)
  })

  test('proves Flexible Paxos (q1 + q2 > n) intersection & agreement safety in O(n) steps', () => {
    // Asymmetric Flexible Paxos: n = 50, phase-1 quorum q1 = 15, phase-2 quorum q2 = 36 (15 + 36 = 51 > 50).
    const inter = provePbQuorumIntersection({kind: 'flexible', n: 50, q1: 15, q2: 36})
    expect(inter.kind).toBe('proved')
    if (inter.kind !== 'proved') throw new Error('expected proved')
    expect(inter.checked).toBe(true)
    expect(inter.guaranteedOverlap).toBe(1)
    expect(inter.steps.length).toBeLessThan(3 * 50 + 20)

    const agree = provePbQuorumAgreement({kind: 'flexible', n: 50, q1: 15, q2: 36})
    expect(agree.kind).toBe('proved')
    if (agree.kind !== 'proved') throw new Error('expected proved')
    expect(agree.checked).toBe(true)
    expect(agree.steps.length).toBeLessThan(6 * 50 + 20)
    expect(checkRefutation(agree.constraints, agree.steps, true)).toBe(true)
  })

  test('proves BFT (q1 + q2 > n + f) and 3|Q| > 2n supermajority honest overlap & safety with GCD cuts', () => {
    // Standard PBFT n = 3f + 1 = 10, f = 3, q1 = q2 = 2f + 1 = 7 (7 + 7 = 14 > 10 + 3 = 13).
    const bft = provePbQuorumAgreement({kind: 'byzantine', n: 10, f: 3})
    expect(bft.kind).toBe('proved')
    if (bft.kind !== 'proved') throw new Error('expected proved')
    expect(bft.checked).toBe(true)
    expect(bft.guaranteedOverlap).toBe(1)
    expect(checkRefutation(bft.constraints, bft.steps, true)).toBe(true)

    // Flexible BFT: n = 10, f = 2, q1 = 5, q2 = 8 (5 + 8 = 13 > 10 + 2 = 12).
    const flexBft = provePbQuorumIntersection({kind: 'byzantine', n: 10, f: 2, q1: 5, q2: 8})
    expect(flexBft.kind).toBe('proved')
    if (flexBft.kind !== 'proved') throw new Error('expected proved')
    expect(flexBft.checked).toBe(true)

    // Tendermint / HotStuff supermajority: n = 5, f = 1, 3*|Q| >= 2*5 + 1 = 11 => GCD cut g=3 gives |Q| >= 4 => honest overlap >= 2!
    const sup = provePbQuorumIntersection({kind: 'supermajority', n: 5, scale: 3, rhs1: 11, f: 1, minOverlap: 2})
    expect(sup.kind).toBe('proved')
    if (sup.kind !== 'proved') throw new Error('expected proved')
    expect(sup.checked).toBe(true)
    expect(sup.cutsUsed).toBe(2)
    expect(sup.guaranteedOverlap).toBe(2)
    expect(checkRefutation(sup.constraints, sup.steps, false)).toBe(false)
  })

  test('proves weighted PB quorums using GCD cuts on common weight factors', () => {
    // Node weights all even [2, 2, 4, 4] (total = 12, gcd = 2), w1 = 7, w2 = 5:
    // Without GCD cut: 7 + 5 = 12 <= 12 (NOT provable by LP!).
    // With GCD cut g = 2: ceil(7/2)=4, ceil(5/2)=3 => 4 + 3 = 7 > 6 = 12/2 => PROVED!
    const w = provePbQuorumIntersection({kind: 'weighted', weights: [2, 2, 4, 4], w1: 7, w2: 5})
    expect(w.kind).toBe('proved')
    if (w.kind !== 'proved') throw new Error('expected proved')
    expect(w.checked).toBe(true)
    expect(w.cutsUsed).toBe(2)
    expect(checkRefutation(w.constraints, w.steps, true)).toBe(true)
    expect(checkRefutation(w.constraints, w.steps, false)).toBe(false)
  })

  test('REFUTES insufficient quorums (q1 + q2 <= n, q1 + q2 <= n + f, 2k <= n) with kernel-checked counterexamples', () => {
    // Flexible Paxos boundary violation: q1 + q2 = 10 <= n = 10.
    const badFlex = provePbQuorumIntersection({kind: 'flexible', n: 10, q1: 4, q2: 6})
    expect(badFlex.kind).toBe('refuted')
    if (badFlex.kind !== 'refuted') throw new Error('expected refuted')
    expect(badFlex.checked).toBe(true)
    expect(checkWitness(badFlex.constraints, badFlex.witness)).toBe(true)
    expect(badFlex.counterexample.q1Members.length).toBe(4)
    expect(badFlex.counterexample.q2Members.length).toBe(6)
    expect(badFlex.counterexample.totalOverlap.length).toBe(0)

    // BFT boundary violation: n = 10, f = 3, q1 = 6, q2 = 7 => 6 + 7 = 13 <= 10 + 3 = 13 (Byzantine equivocation!).
    const badBft = provePbQuorumAgreement({kind: 'byzantine', n: 10, f: 3, q1: 6, q2: 7})
    expect(badBft.kind).toBe('refuted')
    if (badBft.kind !== 'refuted') throw new Error('expected refuted')
    expect(badBft.checked).toBe(true)
    expect(checkWitness(badBft.constraints, badBft.witness)).toBe(true)
    expect(badBft.counterexample.honestOverlap.length).toBe(0)
    expect(badBft.counterexample.byzantineMembers?.length).toBe(3)

    // Threshold 2k <= n: k = 3, n = 6.
    const badThr = provePbQuorumIntersection({kind: 'threshold', n: 6, k: 3})
    expect(badThr.kind).toBe('refuted')
    if (badThr.kind !== 'refuted') throw new Error('expected refuted')
    expect(badThr.checked).toBe(true)
    expect(badThr.counterexample.totalOverlap.length).toBe(0)

    // Too-high requested overlap: n = 5, majority guarantees 1, NOT 2!
    const badOver = provePbQuorumIntersection({kind: 'majority', n: 5, minOverlap: 2})
    expect(badOver.kind).toBe('refuted')
    if (badOver.kind !== 'refuted') throw new Error('expected refuted')
    expect(badOver.checked).toBe(true)
    expect(badOver.counterexample.totalOverlap.length).toBe(1)
  })

  test('proves parametric unbounded-n theorems and refutes invalid parametric specs via core/check.ts', () => {
    for (const kind of ['majority', 'threshold', 'flexible', 'byzantine', 'flexible-byzantine'] as const) {
      const v = proveParametricPbQuorum({kind})
      expect(v.kind).toBe('proved')
      if (v.kind !== 'proved') throw new Error(`expected proved for ${kind}`)
      expect(v.checked).toBe(true)
      expect(checkRefutation(v.constraints, v.steps, true)).toBe(true)
    }

    for (const kind of ['invalid-flexible-le', 'invalid-bft-le'] as const) {
      const v = proveParametricPbQuorum({kind})
      expect(v.kind).toBe('refuted')
      if (v.kind !== 'refuted') throw new Error(`expected refuted for ${kind}`)
      expect(v.checked).toBe(true)
      expect(checkWitness(v.constraints, v.witness)).toBe(true)
    }
  })

  test('tamper resistance: core/check.ts refuses every corrupted cutting-planes proof', () => {
    const v = provePbQuorumIntersection({kind: 'majority', n: 6, minOverlap: 2})
    expect(v.kind).toBe('proved')
    if (v.kind !== 'proved') throw new Error('expected proved')
    expect(checkRefutation(v.constraints, v.steps, true)).toBe(true)

    // 1. Tamper cut divisor g to non-divisor (3 instead of 2)
    const badDivisor = v.steps.map(s => (s.kind === 'cut' ? {...s, g: 3} : s))
    expect(checkRefutation(v.constraints, badDivisor, true)).toBe(false)

    // 2. Tamper combine multiplier to 0 (non-positive multiplier forbidden)
    const badMult = v.steps.map((s, i) => (s.kind === 'combine' && i === v.steps.length - 1 ? {...s, mb: 0} : s))
    expect(checkRefutation(v.constraints, badMult, true)).toBe(false)

    // 3. Truncate final step (does not reach positive <= 0 contradiction)
    expect(checkRefutation(v.constraints, v.steps.slice(0, -1), true)).toBe(false)

    // 4. Out-of-bounds input index
    const badInput = v.steps.map((s, i) => (i === 0 ? {kind: 'input' as const, index: 9999} : s))
    expect(checkRefutation(v.constraints, badInput, true)).toBe(false)

    // 5. Try to replay valid n=6 majority steps against weakened constraints (q1=3, q2=3 disjoint at n=6)
    const weak = provePbQuorumIntersection({kind: 'flexible', n: 6, q1: 3, q2: 3})
    expect(weak.kind).toBe('refuted')
    expect(checkRefutation(weak.constraints, v.steps, true)).toBe(false)
  })

  test('core/quorum.ts integration: flexible quorum spec and cutting-planes bridge', () => {
    const flexSpec = quorum.flexible('n', 'q1', 'q2')
    const vPigeon = proveQuorumPigeonhole(flexSpec)
    expect(vPigeon.proven).toBe(true)
    expect(vPigeon.checked).toBe(true)

    for (const spec of [
      quorum.majority('n'),
      quorum.threshold('n', 'k'),
      quorum.flexible('n', 'q1', 'q2'),
      quorum.byzantine('n', 'f'),
    ]) {
      const cp = proveQuorumCuttingPlanes(spec)
      expect(cp.kind).toBe('proved')
      expect(cp.checked).toBe(true)
    }
  })
})
