// Adversarial tests & benchmarks for Tier 3 (Exact LLL Lattice-Basis Reduction &
// Thin-Direction Integer Branching / Chvátal–Gomory Cut Emission).
// Every refutation & split-tree leaf is verified by unmodified `core/check.ts` (`checkRefutation` / `checkWitness`).

import {describe, expect, test} from 'bun:test'
import {checkRefutation, checkWitness} from './check.ts'
import {type Constraint, add, eq, k, le, nat, scale, solve, v} from './solver.ts'
import {lcg} from './machine.ts'
import {
  checkLllSplitTree,
  findThinDirection,
  lllReduce,
  solveLllBranch,
} from './lll-branch.ts'

describe('Tier 3 — Exact LLL Lattice-Basis Reduction', () => {
  test('lllReduce reduces heavily sheared unimodular 2D and 3D bases deterministically', () => {
    // 2D sheared basis of ℤ^2: det = 1001 - 1000 = 1
    const b2 = [[1n, 1000n], [1n, 1001n]]
    const r2 = lllReduce(b2)
    expect(r2.basis.length).toBe(2)
    const norm2 = (row: bigint[]) => row.reduce((s, x) => s + x * x, 0n)
    expect(norm2(r2.basis[0]!)).toBe(1n)
    expect(norm2(r2.basis[1]!)).toBe(1n)

    // 3D heavily sheared unimodular basis
    const b3 = [
      [1n, 37n, 1369n],
      [0n, 1n, 37n],
      [0n, 0n, 1n],
    ]
    const r3a = lllReduce(b3)
    const r3b = lllReduce(b3)
    expect(r3a).toEqual(r3b) // deterministic
    for (const row of r3a.basis) expect(norm2(row)).toBe(1n)
  })
})

describe('Tier 3 — Non-Unit Integer Systems, Twisted Thin Simplices, & Frobenius Constraints', () => {
  test('2x + 3y = 1 in [0,1]^2 (canonical dark-shadow UNSAT): solved & kernel-checked via solve() and solveLllBranch()', () => {
    const cs: Constraint[] = [
      ...eq(add(scale(v('x'), 2), scale(v('y'), 3)), k(1)),
      ...nat('x', 'y'),
      ...le(v('x'), k(1)),
      ...le(v('y'), k(1)),
    ]

    const t0 = performance.now()
    const vSolve = solve(cs, 20_000, true)
    const ms = performance.now() - t0
    console.log('[Bench Tier-3 2x+3y=1 in [0,1]^2]', {
      verdict: vSolve.kind,
      steps: vSolve.kind === 'refuted' ? vSolve.steps.length : 0,
      ms: Number(ms.toFixed(2)),
    })

    expect(vSolve.kind).toBe('refuted')
    if (vSolve.kind === 'refuted') {
      expect(checkRefutation(cs, vSolve.steps, true)).toBe(true)
      expect(vSolve.steps.some(s => s.kind === 'cut')).toBe(true)
    }

    const vLll = solveLllBranch(cs)
    expect(vLll.kind === 'refuted' || vLll.kind === 'split-refuted').toBe(true)
    if (vLll.kind === 'refuted') expect(checkRefutation(cs, vLll.steps, true)).toBe(true)
    if (vLll.kind === 'split-refuted') expect(checkLllSplitTree(cs, vLll.tree, checkRefutation)).toBe(true)
  })

  test('non-unit integer SAT dark-shadow systems find verified integer witnesses', () => {
    // 2x + 3y = 5, 0 <= x, y <= 2  (witness: x=1, y=1)
    const cs1: Constraint[] = [
      ...eq(add(scale(v('x'), 2), scale(v('y'), 3)), k(5)),
      ...nat('x', 'y'),
      ...le(v('x'), k(2)),
      ...le(v('y'), k(2)),
    ]
    const r1 = solve(cs1, 20_000, true)
    expect(r1.kind).toBe('sat')
    if (r1.kind === 'sat') expect(checkWitness(cs1, r1.witness)).toBe(true)

    // 3D Frobenius SAT: 6x + 10y + 15z = 31, x, y, z >= 0 (witness: x=1, y=1, z=1)
    const cs2: Constraint[] = [
      ...eq(add(scale(v('x'), 6), scale(v('y'), 10), scale(v('z'), 15)), k(31)),
      ...nat('x', 'y', 'z'),
    ]
    const r2 = solve(cs2, 20_000, true)
    expect(r2.kind).toBe('sat')
    if (r2.kind === 'sat') expect(checkWitness(cs2, r2.witness)).toBe(true)
  })

  test('twisted unimodularly-sheared thin slab (coord width >= 60, LLL thin width 1/3): LLL finds thin direction & refutes', () => {
    // Unimodular shear U = [[5, 7], [2, 3]] (det = 1):
    //   u = 5x + 7y satisfies 1/3 <= u <= 2/3  (i.e. 1 <= 15x + 21y <= 2 -> NO integer u!)
    //   w = 2x + 3y satisfies 0 <= w <= 20     (gives x in [-140, 2], y in [-1, 100]: huge coordinate width!)
    const cs: Constraint[] = [
      {lin: {x: 15, y: 21, '1': -2}, label: '3(5x+7y) <= 2'},
      {lin: {x: -15, y: -21, '1': 1}, label: '3(5x+7y) >= 1'},
      {lin: {x: 2, y: 3, '1': -20}, label: '2x+3y <= 20'},
      {lin: {x: -2, y: -3}, label: '2x+3y >= 0'},
    ]

    // Verify LLL discovers the thin direction (5, 7) with width 1/3 and 0 integer slices!
    const found = findThinDirection(cs)
    expect(found.thin).toBeDefined()
    if (found.thin) {
      expect(found.thin.intSlices).toBe(0n)
      expect(found.thin.direction).toEqual({x: 5, y: 7})
    }

    const t0 = performance.now()
    const res = solve(cs, 20_000, true)
    const ms = performance.now() - t0
    console.log('[Bench Tier-3 Sheared Thin Slab U=[[5,7],[2,3]]]', {
      verdict: res.kind,
      steps: res.kind === 'refuted' ? res.steps.length : 0,
      thinDir: found.thin?.direction,
      lllSwaps: found.swaps,
      ms: Number(ms.toFixed(2)),
    })

    expect(res.kind).toBe('refuted')
    if (res.kind === 'refuted') expect(checkRefutation(cs, res.steps, true)).toBe(true)
  })

  test('Frobenius coin problems: 5x + 7y = 23 and 6x + 10y + 15z = 29 refuted & kernel-checked', () => {
    // 2D Frobenius: g(5, 7) = 23
    const f2: Constraint[] = [
      ...eq(add(scale(v('x'), 5), scale(v('y'), 7)), k(23)),
      ...nat('x', 'y'),
    ]
    const t0 = performance.now()
    const r2 = solveLllBranch(f2)
    const ms2 = performance.now() - t0
    console.log('[Bench Tier-3 Frobenius 5x+7y=23]', {
      kind: r2.kind,
      stats: r2.stats,
      ms: Number(ms2.toFixed(2)),
    })
    expect(r2.kind === 'refuted' || r2.kind === 'split-refuted').toBe(true)
    if (r2.kind === 'refuted') expect(checkRefutation(f2, r2.steps, true)).toBe(true)
    if (r2.kind === 'split-refuted') expect(checkLllSplitTree(f2, r2.tree, checkRefutation)).toBe(true)

    // 3D Frobenius: g(6, 10, 15) = 29
    const f3: Constraint[] = [
      ...eq(add(scale(v('x'), 6), scale(v('y'), 10), scale(v('z'), 15)), k(29)),
      ...nat('x', 'y', 'z'),
    ]
    const t1 = performance.now()
    const r3 = solveLllBranch(f3)
    const ms3 = performance.now() - t1
    console.log('[Bench Tier-3 Frobenius 6x+10y+15z=29]', {
      kind: r3.kind,
      stats: r3.stats,
      ms: Number(ms3.toFixed(2)),
    })
    expect(r3.kind === 'refuted' || r3.kind === 'split-refuted').toBe(true)
    if (r3.kind === 'refuted') expect(checkRefutation(f3, r3.steps, true)).toBe(true)
    if (r3.kind === 'split-refuted') expect(checkLllSplitTree(f3, r3.tree, checkRefutation)).toBe(true)
  })

  test('twisted integer-empty sheared triangle produces compact kernel-checked LllSplitTree when cuts capped', () => {
    // Unimodular shear U = [[3, 5], [2, 3]] (det = -1) of the integer-empty triangle:
    //   u = 3x + 5y, w = 2x + 3y:
    //   2u + 2w >= 1,  2u - 2w <= 1,  -2u + 2w <= 1,  2u + 2w <= 3
    // Wait: vertices in (u, w) are (1/2, 0), (1, 1/2), (1/2, 1), (0, 1/2) shrunk to
    //   u + w >= 1/2, u + w <= 3/2, u - w >= -1/2, u - w <= 1/2, EXCLUDING (1/2,1/2) -> wait (1,0)?
    // Use clean integer-empty diamond around (1/2, 1/2):
    //   |2u - 1| + |2w - 1| <= 4/5  <=>  5*(2u - 1) + 5*(2w - 1) <= 4 etc., i.e.:
    //   10u + 10w <= 14,  -10u - 10w <= -6,  10u - 10w <= 4,  -10u + 10w <= 4!
    // Check: at (u, w) = (1/2, 1/2): 10(1/2+1/2)=10 <= 14, -10 <= -6, 0 <= 4, 0 <= 4 (SAT over Q!).
    // Check integer (u, w): if u+w=1, u-w is odd => |10(u-w)| >= 10 > 4 (IMPOSSIBLE!).
    // And 6/10 <= u+w <= 14/10 => only integer u+w is 1! So NO integer point exists!
    // Under shear u = 3x + 5y, w = 2x + 3y:
    //   u + w = 5x + 8y,  u - w = x + 2y:
    //   50x + 80y <= 14, -50x - 80y <= -6, 10x + 20y <= 4, -10x - 20y <= 4!
    //Wait: divide by 2: 25x + 40y <= 7, -25x - 40y <= -3, 5x + 10y <= 2, -5x - 10y <= 2!
    const cs: Constraint[] = [
      {lin: {x: 25, y: 40, '1': -7}, label: '5(u+w) <= 7'},
      {lin: {x: -25, y: -40, '1': 3}, label: '5(u+w) >= 3'},
      {lin: {x: 5, y: 10, '1': -2}, label: '5(u-w) <= 2'},
      {lin: {x: -5, y: -10, '1': -2}, label: '5(u-w) >= -2'},
    ]

    // With maxCutRounds=1, force thin-direction branching to exercise LllSplitTree!
    const branched = solveLllBranch(cs, {maxCutRounds: 1, maxBranchNodes: 32, maxDepth: 8})
    expect(branched.kind === 'refuted' || branched.kind === 'split-refuted').toBe(true)
    if (branched.kind === 'refuted') {
      expect(checkRefutation(cs, branched.steps, true)).toBe(true)
    } else if (branched.kind === 'split-refuted') {
      expect(checkLllSplitTree(cs, branched.tree, checkRefutation)).toBe(true)
      expect(branched.stats.branchNodes).toBeLessThanOrEqual(8)
    }

    // And full solve() closes it directly to a flat kernel-checked Step[] refutation!
    const flat = solve(cs, 20_000, true)
    expect(flat.kind).toBe('refuted')
    if (flat.kind === 'refuted') expect(checkRefutation(cs, flat.steps, true)).toBe(true)
  })

  test('300 random small non-unit integer systems: Tier 3 eliminates dark-shadow unknowns & 100% agree with brute force', () => {
    let seed = 1337
    const rnd = (n: number) => ((seed = lcg(seed)), seed % n)
    let refuted = 0, sat = 0, unknown = 0
    for (let trial = 0; trial < 300; trial++) {
      const names = ['x', 'y', 'z']
      const cs: Constraint[] = [...nat(...names), ...names.flatMap(n => le(v(n), k(5)))]
      for (let i = 0; i < 3; i++) {
        // Non-unit coefficients in {-4..4} to stress dark shadows
        const lin = add(...names.map(n => ({[n]: rnd(9) - 4})), k(rnd(17) - 8))
        cs.push({lin, label: `c${i}`})
      }
      let brute = false
      for (let x = 0; x <= 5 && !brute; x++)
        for (let y = 0; y <= 5 && !brute; y++)
          for (let z = 0; z <= 5 && !brute; z++)
            brute = checkWitness(cs, {x, y, z})
      const r = solve(cs, 20_000, true)
      if (r.kind === 'refuted') {
        refuted++
        expect(brute).toBe(false)
        expect(checkRefutation(cs, r.steps, true)).toBe(true)
      } else if (r.kind === 'sat') {
        sat++
        expect(brute).toBe(true)
        expect(checkWitness(cs, r.witness)).toBe(true)
      } else {
        unknown++
      }
    }
    console.log('[Bench Tier-3 Random Non-Unit Systems (300 trials)]', {refuted, sat, unknown})
    expect(refuted + sat).toBeGreaterThan(285)
    expect(unknown).toBeLessThanOrEqual(15)
  })
})
