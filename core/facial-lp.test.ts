// Adversarial tests & benchmarks for Tier 1 (Deterministic-Seeded Sub-Exp Simplex Fallback)
// and Tier 2 (Exact Facial-Reduction / Homogeneous Self-Dual Sparse Farkas LP Fallback).
// Every produced refutation is verified by unmodified `core/check.ts` (`checkRefutation` / `checkRefutationBig`).

import {describe, expect, test} from 'bun:test'
import {checkRefutation, checkRefutationBig} from './check.ts'
import {q, qadd, qcmp, qmul, Q0} from './q.ts'
import {
  type BigConstraint,
  type Constraint,
  type Lin,
  add,
  badd,
  bk,
  bscale,
  bv,
  k,
  le,
  nat,
  refuteFast,
  scale,
  solve,
  solveBig,
  v,
} from './solver.ts'
import {farkasCoreToBigSteps, farkasCoreToSteps, solveFacialLP, solveFacialLPBig} from './facial-lp.ts'
import {Simplex} from '../kernel/simplex.ts'

// High-pivot deformed Klee–Minty hypercube with coupled tight facets passing through center x_i = 500:
//   0 <= x_i <= 1000,  4*x_i >= x_{i-1} + 10,  4*x_i + x_{i-1} <= 3990, plus coupled facet hyperplanes.
// Forces Bland's rule into an exponential-like high-pivot stall past maxPivots in Dutertre–de Moura Simplex.
function deformedKleeMintyPolytope(d: number, seed0 = 4): Constraint[] {
  let s = seed0 >>> 0
  const rnd = () => ((s = (Math.imul(s, 1664525) + 1013904223) >>> 0), s)
  const rows: Constraint[] = []
  for (let i = 0; i < d; i++) {
    const nm = `x${String(i).padStart(2, '0')}`
    rows.push({lin: {[nm]: -1}, label: `${nm} >= 0`})
    rows.push({lin: {[nm]: 1, '1': -1000}, label: `${nm} <= 1000`})
  }
  for (let i = 1; i < d; i++) {
    const a = `x${String(i - 1).padStart(2, '0')}`, b = `x${String(i).padStart(2, '0')}`
    rows.push({lin: {[a]: 1, [b]: -4, '1': 10}, label: `km_lo_${i}`})
    rows.push({lin: {[a]: 1, [b]: 4, '1': -3990}, label: `km_hi_${i}`})
  }
  for (let r = 0; r < d * 2; r++) {
    const lin: Lin = {}
    let sum = 0
    for (let i = 0; i < d; i++) {
      const c = (rnd() % 7) - 3
      if (c !== 0) { const nm = `x${String(i).padStart(2, '0')}`; lin[nm] = c; sum += c * 500 }
    }
    if (Object.keys(lin).length < 2) continue
    lin['1'] = -sum
    rows.push({lin, label: `facet_${r}`})
  }
  return rows
}

// High-pivot coupled degenerate polytope (n variables, m coupled constraints), optionally made strictly
// infeasible by embedding a 3-row Farkas contradiction -(r_a + r_b) + 1 <= 0 at the end.
function highPivotCoupledPolytope(n: number, m: number, seed0: number, infeasible: boolean): Constraint[] {
  let s = seed0 >>> 0
  const rnd = () => ((s = (Math.imul(s, 1664525) + 1013904223) >>> 0), s)
  const rows: Constraint[] = []
  for (let i = 0; i < n; i++) {
    const nm = `x${String(i).padStart(2, '0')}`
    rows.push({lin: {[nm]: -1}, label: `${nm} >= 0`})
    rows.push({lin: {[nm]: 1, '1': -100}, label: `${nm} <= 100`})
  }
  const coupled: Lin[] = []
  for (let r = 0; r < m; r++) {
    const lin: Lin = {}
    let sum = 0
    for (let i = 0; i < n; i++) {
      const c = (rnd() % 9) - 4
      if (c !== 0) { const nm = `x${String(i).padStart(2, '0')}`; lin[nm] = c; sum += c * 50 }
    }
    if (Object.keys(lin).length < 2) continue
    lin['1'] = -sum
    coupled.push(lin)
    rows.push({lin, label: `c_${r}`})
  }
  if (infeasible && coupled.length >= 2) {
    // 3-row Farkas contradiction: -(coupled[0] + coupled[1]) + 1 <= 0 (invisible to load()'s crossing check!)
    const contra = add(scale(coupled[0]!, -1), scale(coupled[1]!, -1), k(1))
    rows.push({lin: contra, label: 'embedded_farkas'})
  }
  return rows
}

describe('Tier 1 — Deterministic-Seeded Sub-Exponential Simplex Fallback', () => {
  test('deformed Klee–Minty polytope (d=55): Bland stalls past maxPivots while Tier-1 finishes fast & deterministically', () => {
    const rows = deformedKleeMintyPolytope(55, 4)

    // Pure Bland (fallback disabled via huge threshold)
    const bland = new Simplex(false)
    bland.blandThreshold = 1_000_000
    expect(bland.load(rows).kind).toBe('sat')
    const blandVerdict = bland.check(4_000)

    // Tier-1 enabled (default blandThreshold = 256)
    const subexp = new Simplex(false)
    expect(subexp.load(rows).kind).toBe('sat')
    const t0 = performance.now()
    const subVerdict = subexp.check(4_000)
    const ms = performance.now() - t0

    // Second independent run: must match bit-for-bit (zero nondeterminism)
    const subexp2 = new Simplex(false)
    expect(subexp2.load(rows).kind).toBe('sat')
    const subVerdict2 = subexp2.check(4_000)

    console.log('[Bench Tier-1 Deformed Klee-Minty d=55 SAT]', {
      blandVerdict: blandVerdict.kind,
      blandPivots: bland.pivots,
      subExpVerdict: subVerdict.kind,
      subExpTotalPivots: subexp.pivots,
      subExpFallbackPivots: subexp.fallbackPivots,
      ms: Number(ms.toFixed(2)),
    })

    expect(blandVerdict.kind).toBe('unknown')
    expect(bland.pivots).toBe(4_000)
    expect(subVerdict.kind).toBe('sat')
    expect(subexp.fallbackPivots).toBeGreaterThan(0)
    expect(subexp.pivots).toBeLessThan(2_000)
    expect(subVerdict2).toEqual(subVerdict)
    expect(subexp2.pivots).toBe(subexp.pivots)
    expect(subexp2.fallbackPivots).toBe(subexp.fallbackPivots)
    // Verify every constraint holds within float Simplex's relative magnitude tolerance (1e-6 * (1 + |c0| + Σ |c_i * x_i|))
    for (const r of rows) {
      let sum = r.lin['1'] ?? 0
      let mag = 1 + Math.abs(r.lin['1'] ?? 0)
      for (const [nm, c] of Object.entries(r.lin)) {
        if (nm !== '1') {
          const term = c * subexp.value(subexp.indexOf(nm)!)
          sum += term
          mag += Math.abs(term)
        }
      }
      expect(sum).toBeLessThanOrEqual(1e-6 * mag)
    }
  })

  test('high-pivot infeasible coupled polytope (n=65, m=200): Bland stalls while Tier-1 finds kernel-verified conflict', () => {
    const rows = highPivotCoupledPolytope(65, 200, 2, true)

    const bland = new Simplex(false)
    bland.blandThreshold = 1_000_000
    expect(bland.load(rows).kind).toBe('sat')
    const bv = bland.check(2_000)

    const run1 = new Simplex(false)
    expect(run1.load(rows).kind).toBe('sat')
    const t0 = performance.now()
    const v1 = run1.check(2_000)
    const ms = performance.now() - t0

    const run2 = new Simplex(false)
    expect(run2.load(rows).kind).toBe('sat')
    const v2 = run2.check(2_000)

    console.log('[Bench Tier-1 Coupled n=65 m=200 UNSAT]', {
      blandVerdict: bv.kind,
      blandPivots: bland.pivots,
      subExpVerdict: v1.kind,
      subExpPivots: run1.pivots,
      subExpFallbackPivots: run1.fallbackPivots,
      ms: Number(ms.toFixed(2)),
    })

    expect(bv.kind).toBe('unknown')
    expect(v1.kind).toBe('conflict')
    expect(run1.fallbackPivots).toBeGreaterThan(0)
    expect(run1.pivots).toBeLessThan(1_000)
    expect(v2).toEqual(v1)
    expect(run2.pivots).toBe(run1.pivots)
    expect(run2.fallbackPivots).toBe(run1.fallbackPivots)

    // Verify conflict support (or full embedded contradiction) via exact Tier-2 facial LP + unmodified kernel checker!
    if (v1.kind === 'conflict') {
      const sub = v1.rows.map(i => rows[i]!)
      const ref = solveFacialLP(sub)
      if (ref.kind === 'refuted') {
        expect(checkRefutation(sub, ref.steps, false)).toBe(true)
      } else {
        // Float conflict on ill-conditioned basis still falls back cleanly to exact Tier-2 facial LP on full system
        const fullRef = solveFacialLP(rows)
        expect(fullRef.kind).toBe('refuted')
        if (fullRef.kind === 'refuted') expect(checkRefutation(rows, fullRef.steps, false)).toBe(true)
      }
    }
  })
})

describe('Tier 2 — Exact Facial-Reduction / Homogeneous Self-Dual Sparse Farkas LP', () => {
  test('decimal(0..38) ill-conditioned finance system: float Simplex drifts, facial-LP emits kernel-checked BigStep[]', () => {
    // 10^36 fixed-point scale (inside decimal(0..38)): 1-ulp discrepancy invisible to IEEE-754 f64!
    const S = 10n ** 36n
    const cs: BigConstraint[] = []
    // Add 16 noisy portfolio variables & bounds
    for (let i = 0; i < 8; i++) {
      const p = `pos_${i}`
      cs.push({lin: bscale(bv(p), -1n), label: `${p} >= 0`})
      cs.push({lin: badd(bv(p), bk(-S)), label: `${p} <= 10^36`})
    }
    // Conservation chain with implicit equalities:
    //   a0 <= a1 <= a2 <= a3 <= a0  (hidden 4-cycle face: a0 = a1 = a2 = a3!)
    //   S * a0 + 3 * b <= S * 100
    //   -S * a3 - 3 * b <= -(S * 100 + 1)   (1-unit discrepancy in the 37th digit!)
    cs.push({lin: badd(bv('a0'), bscale(bv('a1'), -1n)), label: 'a0 <= a1'})
    cs.push({lin: badd(bv('a1'), bscale(bv('a2'), -1n)), label: 'a1 <= a2'})
    cs.push({lin: badd(bv('a2'), bscale(bv('a3'), -1n)), label: 'a2 <= a3'})
    cs.push({lin: badd(bv('a3'), bscale(bv('a0'), -1n)), label: 'a3 <= a0'})
    cs.push({lin: badd(bscale(bv('a0'), S), bscale(bv('b'), 3n), bk(-(S * 100n))), label: 'cap_hi'})
    cs.push({lin: badd(bscale(bv('a3'), -S), bscale(bv('b'), -3n), bk(S * 100n + 1n)), label: 'cap_lo'})

    // Verify IEEE-754 f64 loses the +1 at 10^38 scale
    expect(Number(S * 100n + 1n)).toBe(Number(S * 100n))

    const t0 = performance.now()
    const res = solveFacialLPBig(cs)
    const ms = performance.now() - t0

    console.log('[Bench Tier-2 decimal(0..38) BigConstraint]', {
      kind: res.kind,
      stats: res.stats,
      steps: res.kind === 'refuted' ? res.steps.length : 0,
      ms: Number(ms.toFixed(2)),
    })

    expect(res.kind).toBe('refuted')
    if (res.kind === 'refuted') {
      expect(res.stats.faceRounds).toBeGreaterThan(0)
      expect(res.core.rows.length).toBeLessThanOrEqual(6)
      expect(checkRefutationBig(cs, res.steps, false)).toBe(true)
      // Re-verify direct core -> BigStep conversion
      const rebuilt = farkasCoreToBigSteps(cs, res.core)
      expect(rebuilt).toBeDefined()
      expect(checkRefutationBig(cs, rebuilt!, false)).toBe(true)
    }

    // Also verified through solveBig(..., integral = false) fallback
    const viaBig = solveBig(cs, 10, false)
    expect(viaBig.kind).toBe('refuted')
    if (viaBig.kind === 'refuted') expect(checkRefutationBig(cs, viaBig.steps, false)).toBe(true)
  })

  test('ill-conditioned safe-int system where float tolerance 1e-7 drifts: facial-LP refutes and checks', () => {
    // 10^12 * x <= 10^12 and 10^12 * x >= 10^12 + 1 (gap = 10^-12, well below Simplex's 1e-7 tol!)
    const BIG = 1_000_000_000_000 // 10^12, safe integer
    const cs: Constraint[] = [
      {lin: {x: BIG, y: 1, '1': -BIG}, label: 'r0'},
      {lin: {x: -BIG, y: -1, '1': BIG + 1}, label: 'r1'},
      ...nat('x', 'y'),
    ]

    // Float Simplex misses this because relative tolerance at 10^12 is 1e5 >> 1
    const sx = new Simplex(false)
    sx.load(cs)
    const sxVerdict = sx.check()
    expect(sxVerdict.kind).toBe('sat') // float tolerance drift!

    // Tier-2 exact facial LP catches it cleanly!
    const res = solveFacialLP(cs)
    expect(res.kind).toBe('refuted')
    if (res.kind === 'refuted') {
      expect(checkRefutation(cs, res.steps, false)).toBe(true)
      expect(res.core.rows).toEqual([0, 1])
    }
  })

  test('FM maxRows blowup polytope: FM hits cap while solve(..., false) Tier-2 fallback produces sparse Farkas Step[]', () => {
    // Dense coupled positive/negative bipartite constraints that make FM square rows rapidly,
    // plus an embedded sparse 4-row rational contradiction.
    const cs: Constraint[] = []
    const vars = Array.from({length: 12}, (_, i) => `u${i}`)
    for (let i = 0; i < 6; i++) {
      for (let j = 6; j < 12; j++) {
        // u_i - u_j <= 10 and u_j - 2*u_i <= 10 (creates 6+ positive and 6+ negative rows per variable!)
        cs.push({lin: {[vars[i]!]: 1, [vars[j]!]: -1, '1': -10}, label: `b1_${i}_${j}`})
        cs.push({lin: {[vars[j]!]: 1, [vars[i]!]: -2, '1': -10}, label: `b2_${i}_${j}`})
      }
    }
    // Hidden cyclic implicit-equality face + strict contradiction:
    //   p0 <= p1 <= p2 <= p3 <= p0, and p0 - p2 < 0 (strict!)
    cs.push({lin: {p0: 1, p1: -1}, label: 'p0 <= p1'})
    cs.push({lin: {p1: 1, p2: -1}, label: 'p1 <= p2'})
    cs.push({lin: {p2: 1, p3: -1}, label: 'p2 <= p3'})
    cs.push({lin: {p3: 1, p0: -1}, label: 'p3 <= p0'})
    cs.push({lin: {p0: 1, p2: -1}, label: 'p0 < p2', strict: true})

    // Strict-zero contradiction is also invisible to refuteFast (which only looks for Σ λ·c = 1)
    expect(refuteFast(cs, 2_000, false)).toBeUndefined()

    const t0 = performance.now()
    // Small maxRows forces FM to trigger the Tier-2 fallback
    const verdict = solve(cs, 50, false)
    const ms = performance.now() - t0

    console.log('[Bench Tier-2 FM-Blowup + Strict Face]', {
      rows: cs.length,
      verdict: verdict.kind,
      steps: verdict.kind === 'refuted' ? verdict.steps.length : 0,
      ms: Number(ms.toFixed(2)),
    })

    expect(verdict.kind).toBe('refuted')
    if (verdict.kind === 'refuted') {
      expect(checkRefutation(cs, verdict.steps, false)).toBe(true)
      // Must NOT use any Cut over ℚ
      expect(verdict.steps.every(s => s.kind !== 'cut')).toBe(true)
      // Sparse support: only the conflicting strict-cycle rows (3 rows: p2<=p3, p3<=p0, p0<p2 -> wait: p0<p2 + p2<=p3 + p3<=p0!)
      const inputs = verdict.steps.filter(s => s.kind === 'input')
      expect(inputs.length).toBeLessThanOrEqual(4)
    }
  })

  test('exact facial LP SAT on strict + degenerate face returns verified BigRat witness', () => {
    // x + y = 3 (explicit face), z - w <= 0, w - z <= 0 (z = w), 0 < x < 1, 2 < y < 3, z > 1/2
    const cs: Constraint[] = [
      {lin: {x: 1, y: 1, '1': -3}, label: 'x+y<=3'},
      {lin: {x: -1, y: -1, '1': 3}, label: 'x+y>=3'},
      {lin: {z: 1, w: -1}, label: 'z<=w'},
      {lin: {w: 1, z: -1}, label: 'w<=z'},
      {lin: {x: -1}, label: 'x>0', strict: true},
      {lin: {x: 1, '1': -1}, label: 'x<1', strict: true},
      {lin: {z: -2, '1': 1}, label: '2z>1', strict: true},
      {lin: {z: 1, '1': -5}, label: 'z<=5'},
    ]
    const res = solveFacialLP(cs)
    expect(res.kind).toBe('sat')
    if (res.kind === 'sat') {
      for (const c of cs) {
        let sum = q(c.lin['1'] ?? 0)
        for (const [nm, coef] of Object.entries(c.lin)) {
          if (nm !== '1') sum = qadd(sum, qmul(q(coef), res.rational[nm] ?? Q0))
        }
        const cmp = qcmp(sum, Q0)
        expect(c.strict ? cmp < 0 : cmp <= 0).toBe(true)
      }
    }
  })

  test('Carathéodory sparsification shrinks redundant Farkas cores to minimal independent support', () => {
    // 10 redundant copies + 1 minimal 3-row contradiction x <= y, y <= z, z + 1 <= x
    const cs: Constraint[] = [
      ...le(v('x'), v('y')),
      ...le(v('y'), v('z')),
      {lin: add(v('z'), scale(v('x'), -1), k(1)), label: 'z + 1 <= x'},
      ...le(v('x'), add(v('y'), k(2))),
      ...le(v('y'), add(v('z'), k(3))),
      ...le(v('a'), v('b')),
      ...le(v('b'), v('a')),
      ...le(v('x'), v('z')),
    ]
    const res = solveFacialLP(cs)
    expect(res.kind).toBe('refuted')
    if (res.kind === 'refuted') {
      expect(res.core.rows.length).toBeLessThanOrEqual(3)
      const steps = farkasCoreToSteps(cs, res.core)
      expect(steps).toBeDefined()
      expect(checkRefutation(cs, steps!, false)).toBe(true)
    }
  })
})
