import {describe, expect, test} from 'bun:test'
import {readFileSync} from 'node:fs'
import {
  type QuadImpliesCert,
  type QuadPoly,
  type SosCert,
  type SosTree,
  checkQuadImplies,
  checkSos,
  checkSosGoal,
  checkSosRefute,
  evalQuad,
} from './sos-leaf.ts'
import type {Goal} from './kernel.ts'
import {proveQuadImplies, proveSos, proveSosGoal, proveSosRefute, quadSpace} from '../core/sos-prove.ts'

describe('kernel/sos-leaf.ts TCB hygiene', () => {
  test('contains zero solver imports', () => {
    const src = readFileSync(new URL('./sos-leaf.ts', import.meta.url), 'utf8')
    const importLines = src
      .split('\n')
      .filter(line => /^\s*import\b/.test(line))
    for (const line of importLines) {
      expect(line).not.toMatch(/prove\.ts|cdcl\.ts|simplex\.ts|sos-prove\.ts|facial-lp\.ts|lll-branch\.ts|epr\.ts/)
      if (line.includes('solver.ts')) {
        expect(line).toMatch(/^\s*import\s+type\b/)
      }
    }
  })
})

describe('SOS & S-procedure synthesis and kernel checking', () => {
  test('proves PSD quadratic Lyapunov descent over arbitrary Int', () => {
    const {vars: {x, y}} = quadSpace(['x', 'y'] as const)

    // V(x,y) = 2x^2 + 2y^2; linear contraction 2x' = x + y, 2y' = x - y
    // 4 V(x,y) - 4 V(x',y') = 8(x^2 + y^2) - 2((x+y)^2 + (x-y)^2) = 4x^2 + 4y^2 >= 0
    const contractionDrop = x.sq().add(y.sq()).scale(8).sub(
      x.add(y).sq().add(x.sub(y).sq()).scale(2),
    ).toPoly()
    const r1 = proveSos(contractionDrop)
    expect(r1.proven).toBe(true)
    expect(r1.checked).toBe(true)
    if (r1.proven) expect(checkSos(contractionDrop, r1.cert)).toBe(true)

    // Coupled non-diagonal Lyapunov descent: 3x^2 - 2xy + 2y^2 >= 0
    const coupledDrop = x.sq().scale(3).sub(x.mul(y).scale(2)).add(y.sq().scale(2)).toPoly()
    const r2 = proveSos(coupledDrop)
    expect(r2.proven).toBe(true)
    expect(r2.checked).toBe(true)
    if (r2.proven) expect(checkSos(coupledDrop, r2.cert)).toBe(true)

    // Shifted / inhomogeneous PSD quadratic: 2x^2 - 4xy + 5y^2 - 4x + 2y + 5 >= 0
    const shifted = x.sq().scale(2)
      .sub(x.mul(y).scale(4))
      .add(y.sq().scale(5))
      .sub(x.scale(4))
      .add(y.scale(2))
      .add(5)
      .toPoly()
    const r3 = proveSos(shifted)
    expect(r3.proven).toBe(true)
    expect(r3.checked).toBe(true)
    if (r3.proven) expect(checkSos(shifted, r3.cert)).toBe(true)
  })

  test('proves empirical variance and Cauchy-Schwarz margin invariants', () => {
    const {vars: {a, b, c, d}} = quadSpace(['a', 'b', 'c', 'd'] as const)

    // 3-var variance: 3(a^2 + b^2 + c^2) - (a + b + c)^2 >= 0
    const var3 = a.sq().add(b.sq()).add(c.sq()).scale(3).sub(a.add(b).add(c).sq()).toPoly()
    const r3 = proveSos(var3)
    expect(r3.proven).toBe(true)
    expect(r3.checked).toBe(true)
    if (r3.proven) expect(checkSos(var3, r3.cert)).toBe(true)

    // 4-var variance: 4(a^2 + b^2 + c^2 + d^2) - (a + b + c + d)^2 >= 0
    const var4 = a.sq().add(b.sq()).add(c.sq()).add(d.sq()).scale(4)
      .sub(a.add(b).add(c).add(d).sq())
      .toPoly()
    const r4 = proveSos(var4)
    expect(r4.proven).toBe(true)
    expect(r4.checked).toBe(true)
    if (r4.proven) expect(checkSos(var4, r4.cert)).toBe(true)

    // Portfolio weighted margin bound: 14(a^2 + b^2 + c^2) - (a + 2b + 3c)^2 >= 0
    const margin = a.sq().add(b.sq()).add(c.sq()).scale(14)
      .sub(a.add(b.scale(2)).add(c.scale(3)).sq())
      .toPoly()
    const rm = proveSos(margin)
    expect(rm.proven).toBe(true)
    expect(rm.checked).toBe(true)
    if (rm.proven) expect(checkSos(margin, rm.cert)).toBe(true)
  })

  test('proves AMM constant-product swap & swap fee conservation (0%, 0.3%, 0.05%)', () => {
    const {vars: {x, y, dx, dy}} = quadSpace(['x', 'y', 'dx', 'dy'] as const)
    const postMinusPre = x.add(dx).mul(y.sub(dy)).sub(x.mul(y)).toPoly()

    // 1. 0% fee constant-product: dx*y >= (x + dx)*dy  =>  (x + dx)*(y - dy) >= x*y
    const hZeroFee = dx.mul(y).sub(x.add(dx).mul(dy)).toPoly()
    const r0 = proveQuadImplies([hZeroFee], postMinusPre)
    expect(r0.proven).toBe(true)
    expect(r0.checked).toBe(true)
    if (r0.proven) expect(checkQuadImplies([hZeroFee], postMinusPre, r0.cert)).toBe(true)

    // 2. 0.3% Uniswap v2 fee (997/1000) + dx*(y - dy) >= 0
    const hFee30bps = dx.mul(y).scale(997).sub(x.mul(dy).scale(1000)).sub(dx.mul(dy).scale(997)).toPoly()
    const hDomain = dx.mul(y.sub(dy)).toPoly()
    const r30 = proveQuadImplies([hFee30bps, hDomain], postMinusPre)
    expect(r30.proven).toBe(true)
    expect(r30.checked).toBe(true)
    if (r30.proven) expect(checkQuadImplies([hFee30bps, hDomain], postMinusPre, r30.cert)).toBe(true)

    // 3. 0.05% fee (9995/10000) + dx*(y - dy) >= 0
    const hFee5bps = dx.mul(y).scale(9995).sub(x.mul(dy).scale(10000)).sub(dx.mul(dy).scale(9995)).toPoly()
    const r5 = proveQuadImplies([hFee5bps, hDomain], postMinusPre)
    expect(r5.proven).toBe(true)
    expect(r5.checked).toBe(true)
    if (r5.proven) expect(checkQuadImplies([hFee5bps, hDomain], postMinusPre, r5.cert)).toBe(true)

    // 4. AMM AM-GM reserve floor: x*y >= 250  =>  (x + y)^2 >= 1000
    const hReserve = x.mul(y).sub(250).toPoly()
    const gSumSq = x.add(y).sq().sub(1000).toPoly()
    const ramgm = proveQuadImplies([hReserve], gSumSq)
    expect(ramgm.proven).toBe(true)
    expect(ramgm.checked).toBe(true)
    if (ramgm.proven) expect(checkQuadImplies([hReserve], gSumSq, ramgm.cert)).toBe(true)
  })

  test('proves multi-hypothesis S-procedure margin invariant and integer-gap refutation', () => {
    const {vars: {x, y}} = quadSpace(['x', 'y'] as const)

    // Multi-hypothesis S-procedure:
    //   H0: 10 - x^2 >= 0  (|x| <= sqrt(10))
    //   H1: 10 - y^2 >= 0  (|y| <= sqrt(10))
    //   Goal: 25 - x^2 - y^2 + x*y - x*y = 25 - x^2 - y^2 >= 0 (plus slack 5)
    //   Also non-trivial cross-term: H0 = 16 - x^2 >= 0, H1 = 9 - y^2 >= 0 => 50 - (x + y)^2 >= 0
    //   Proof: 50 - (x+y)^2 = 2*(16 - x^2) + 2*(9 - y^2) + (x - y)^2!
    const h0 = x.sq().neg().add(16).toPoly()
    const h1 = y.sq().neg().add(9).toPoly()
    const g = x.add(y).sq().neg().add(50).toPoly()
    const res = proveQuadImplies([h0, h1], g)
    expect(res.proven).toBe(true)
    expect(res.checked).toBe(true)
    if (res.proven) expect(checkQuadImplies([h0, h1], g, res.cert)).toBe(true)

    // Integer-gap refutation over Int: x^2 - x >= 0  <=>  refute (x - x^2 - 1 >= 0)
    const intGapHyp: QuadPoly = {quad: [[0, 0, -1n]], lin: [[0, 1n]], const: -1n}
    const rGap = proveSosRefute([intGapHyp])
    expect(rGap.proven).toBe(true)
    expect(rGap.checked).toBe(true)
    if (rGap.proven) expect(checkSosRefute([intGapHyp], rGap.cert)).toBe(true)
  })

  test('proves AMM fee conservation and variance invariants as full Kern.Goal via proveSosGoal', () => {
    const v = (name: string) => ({op: 'var' as const, name})

    // 1. AMM 0.3% fee swap goal with truncated subtraction (y - dy):
    //    dy <= y, 1000*(x*dy) + 997*(dx*dy) <= 997*(dx*y), (x + dx)*(y - dy) < x*y  (UNSAT!)
    const ammFeeGoal: Goal = {
      name: 'amm-fee-swap-goal',
      hyps: [
        {op: '<=', a: v('dy'), b: v('y')},
        {
          op: '<=',
          a: {
            op: 'add',
            a: {op: 'mul', k: 1000, a: {op: 'prod', a: v('x'), b: v('dy')}},
            b: {op: 'mul', k: 997, a: {op: 'prod', a: v('dx'), b: v('dy')}},
          },
          b: {op: 'mul', k: 997, a: {op: 'prod', a: v('dx'), b: v('y')}},
        },
        {
          op: '<',
          a: {
            op: 'prod',
            a: {op: 'add', a: v('x'), b: v('dx')},
            b: {op: 'sub', a: v('y'), b: v('dy')},
          },
          b: {op: 'prod', a: v('x'), b: v('y')},
        },
      ],
    }
    const rAmm = proveSosGoal(ammFeeGoal)
    expect(rAmm.proven).toBe(true)
    expect(rAmm.checked).toBe(true)
    if (rAmm.proven) expect(checkSosGoal(ammFeeGoal, rAmm.tree)).toBe(true)

    // 2. Variance / Cauchy-Schwarz Kern.Goal: refute 2*(a^2 + b^2) < (a + b)^2
    const varGoal: Goal = {
      name: 'variance-goal',
      hyps: [
        {
          op: '<',
          a: {
            op: 'add',
            a: {op: 'mul', k: 2, a: {op: 'prod', a: v('a'), b: v('a')}},
            b: {op: 'mul', k: 2, a: {op: 'prod', a: v('b'), b: v('b')}},
          },
          b: {
            op: 'prod',
            a: {op: 'add', a: v('a'), b: v('b')},
            b: {op: 'add', a: v('a'), b: v('b')},
          },
        },
      ],
    }
    const rVar = proveSosGoal(varGoal)
    expect(rVar.proven).toBe(true)
    expect(rVar.checked).toBe(true)
    if (rVar.proven) expect(checkSosGoal(varGoal, rVar.tree)).toBe(true)
  })

  test('supports exact bigint coefficients beyond 2^53 without precision loss', () => {
    const big = (1n << 60n) + 7n
    // (big * x - y)^2 = big^2 x^2 - 2*big x*y + y^2 >= 0
    const p: QuadPoly = {
      quad: [[0, 0, big * big], [0, 1, -2n * big], [1, 1, 1n]],
      lin: [],
      const: 0n,
    }
    const cert: SosCert = {
      scale: 1n,
      terms: [{weight: 1n, form: {coefs: [[0, big], [1, -1n]], const: 0n}}],
    }
    expect(checkSos(p, cert)).toBe(true)
    // Tampering by +1n on a 120-bit coefficient must be detected!
    const badP: QuadPoly = {
      quad: [[0, 0, big * big + 1n], [0, 1, -2n * big], [1, 1, 1n]],
      lin: [],
      const: 0n,
    }
    expect(checkSos(badP, cert)).toBe(false)
  })

  test('rejects false quadratic claims with verified integer counterexamples', () => {
    const {vars: {x, y}} = quadSpace(['x', 'y'] as const)
    const indefinite = x.sq().sub(y.sq()).toPoly()
    const res1 = proveSos(indefinite)
    expect(res1.proven).toBe(false)
    expect(res1.checked).toBe(false)
    if (!res1.proven) {
      expect(res1.counterexample).toBeDefined()
      expect(evalQuad(indefinite, res1.counterexample!) < 0n).toBe(true)
    }

    // False AMM claim (negative fee / attacker extracts extra dy)
    const {vars: {rx, ry, dx, dy}} = quadSpace(['rx', 'ry', 'dx', 'dy'] as const)
    const badFeeGuard = dx.mul(ry).scale(1003).sub(rx.mul(dy).scale(1000)).sub(dx.mul(dy).scale(1003)).toPoly()
    const goal = rx.add(dx).mul(ry.sub(dy)).sub(rx.mul(ry)).toPoly()
    const res2 = proveQuadImplies([badFeeGuard], goal)
    expect(res2.proven).toBe(false)
    expect(res2.checked).toBe(false)
  })

  test('rejects tampered weights, scales, multipliers, residuals, and malformed inputs fail-closed', () => {
    const p: QuadPoly = {quad: [[0, 0, 3n], [0, 1, -2n], [1, 1, 2n]], lin: [], const: 0n}
    const validCert: SosCert = {
      scale: 3n,
      terms: [
        {weight: 1n, form: {coefs: [[0, 3n], [1, -1n]], const: 0n}},
        {weight: 5n, form: {coefs: [[1, 1n]], const: 0n}},
      ],
    }
    expect(checkSos(p, validCert)).toBe(true)

    // 1. Negative SOS weight
    expect(checkSos(p, {
      scale: 3n,
      terms: [
        {weight: 1n, form: {coefs: [[0, 3n], [1, -1n]], const: 0n}},
        {weight: -5n, form: {coefs: [[1, 1n]], const: 0n}},
      ],
    })).toBe(false)

    // 2. Zero / negative scale
    expect(checkSos(p, {scale: 0n, terms: []})).toBe(false)
    expect(checkSos(p, {scale: -3n, terms: validCert.terms})).toBe(false)

    // 3. Residual mismatch (flipped sign or altered constant)
    expect(checkSos(p, {
      scale: 3n,
      terms: [
        {weight: 1n, form: {coefs: [[0, 3n], [1, 1n]], const: 0n}},
        {weight: 5n, form: {coefs: [[1, 1n]], const: 0n}},
      ],
    })).toBe(false)
    expect(checkSos(p, {
      scale: 3n,
      terms: [
        {weight: 1n, form: {coefs: [[0, 3n], [1, -1n]], const: 1n}},
        {weight: 5n, form: {coefs: [[1, 1n]], const: 0n}},
      ],
    })).toBe(false)

    // 4. Non-integer / NaN / Infinity / unsafe JS numbers
    expect(checkSos(p, {scale: 3.5, terms: validCert.terms})).toBe(false)
    expect(checkSos(p, {scale: Number.NaN, terms: validCert.terms})).toBe(false)
    expect(checkSos(p, {scale: Number.POSITIVE_INFINITY, terms: validCert.terms})).toBe(false)
    expect(checkSos(p, {scale: Number.MAX_SAFE_INTEGER + 2, terms: validCert.terms})).toBe(false)

    // 5. Negative S-procedure multiplier
    const h: QuadPoly = {quad: [[0, 1, 1n]], lin: [], const: -10n}
    const g: QuadPoly = {quad: [[0, 0, 1n], [0, 1, 2n], [1, 1, 1n]], lin: [], const: -40n}
    const badMultCert: QuadImpliesCert = {
      scale: 1n,
      mults: [-4n],
      sos: [{weight: 1n, form: {coefs: [[0, 1n], [1, -1n]], const: 0n}}],
    }
    expect(checkQuadImplies([h], g, badMultCert)).toBe(false)

    // 6. Malformed SosTree leafSos attacks (OOB row, degree-2 rowProd, invalid varOrder)
    const v = (name: string) => ({op: 'var' as const, name})
    const varGoal: Goal = {
      name: 'tamper-goal',
      hyps: [
        {
          op: '<',
          a: {op: 'add', a: {op: 'mul', k: 2, a: {op: 'prod', a: v('a'), b: v('a')}}, b: {op: 'mul', k: 2, a: {op: 'prod', a: v('b'), b: v('b')}}},
          b: {op: 'prod', a: {op: 'add', a: v('a'), b: v('b')}, b: {op: 'add', a: v('a'), b: v('b')}},
        },
      ],
    }
    const oobTree: SosTree = {
      leafSos: {
        rows: [999],
        varOrder: ['a', 'b'],
        cert: {scale: 1n, mults: [1n], sos: []},
      },
    }
    expect(checkSosGoal(varGoal, oobTree)).toBe(false)

    const deg2ProdTree: SosTree = {
      leafSos: {
        rows: [0],
        rowProds: [[0, 0]],
        varOrder: ['a', 'b'],
        cert: {scale: 1n, mults: [1n, 0n], sos: [{weight: 1n, form: {coefs: [[0, 1n], [1, -1n]], const: 0n}}]},
      },
    }
    expect(checkSosGoal(varGoal, deg2ProdTree)).toBe(false)

    const badVarOrderTree: SosTree = {
      leafSos: {
        rows: [0],
        varOrder: ['a', 'b', 'a*b'],
        cert: {scale: 1n, mults: [1n], sos: [{weight: 1n, form: {coefs: [[0, 1n], [1, -1n]], const: 0n}}]},
      },
    }
    expect(checkSosGoal(varGoal, badVarOrderTree)).toBe(false)

    const dupVarOrderTree: SosTree = {
      leafSos: {
        rows: [0],
        varOrder: ['a', 'a', 'b'],
        cert: {scale: 1n, mults: [1n], sos: [{weight: 1n, form: {coefs: [[0, 1n], [1, -1n]], const: 0n}}]},
      },
    }
    expect(checkSosGoal(varGoal, dupVarOrderTree)).toBe(false)
  })
})
