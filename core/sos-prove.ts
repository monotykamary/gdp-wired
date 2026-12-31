// Untrusted SOS / S-procedure synthesizer for degree-2 polynomial invariants and `Kern.Goal`s.
//
// Nothing here is trusted: every certificate produced by this module is checked by
// `kernel/sos-leaf.ts` (`checkSos`, `checkQuadImplies`, `checkSosRefute`, `checkSosGoal`)
// before being returned as `{proven: true, checked: true}`.
//
// Algorithms:
//   1. Exact rational pivoted LDL^T decomposition over homogeneous Gram matrices (solves any
//      unconstrained PSD quadratic: Lyapunov descent, variance/Cauchy-Schwarz, margin bounds).
//   2. Multi-stage S-procedure multiplier search:
//        - Stage 1: Direct SOS (`mults = 0`).
//        - Stage 2A: Exact nonnegative conic combination (`G = sum_i lambda_i H_i`) via exact
//          rational simplex / reduced-basis solve (solves AMM swaps, swap fee conservation,
//          linear quadratic identities in milliseconds).
//        - Stage 2B: Exact zero-diagonal cross-term elimination + single-hypothesis Yakubovich
//          S-lemma 2x2 minor interval & boundary root search (solves AMM product-sum bounds,
//          integer-gap refutations like `x^2 - x >= 0`).
//        - Stage 3: Multi-hypothesis SDP feasibility via symmetric Jacobi eigendecomposition +
//          Polyak half-space projection + continued-fraction rational snapping + exact LDL^T.
//   3. `proveSosGoal`: builds a `SosTree` for a `Goal`, splits open choices when needed, adds
//      candidate affine row products (`rowProds`), synthesizes a compacted `QuadImpliesCert`,
//      and validates the resulting tree with `checkSosGoal`.
import {
  type AffineForm,
  type BigQuadPoly,
  type IntLike,
  NEG_ONE_POLY,
  type QuadImpliesCert,
  type QuadPoly,
  type SosCert,
  type SosTree,
  canonPoly,
  checkQuadImplies,
  checkSos,
  checkSosGoal,
  checkSosRefute,
  evalQuad,
  mulAffine,
} from '../kernel/sos-leaf.ts'
import {type Goal, type Path, canon, canonFlip, factorsOf, leafConstraints} from '../kernel/kernel.ts'
import type {C, E} from './machine.ts'
import {type Lin, add, k, scale, sub} from './solver.ts'

// --- Exact BigInt Rational Arithmetic ---------------------------------------------------------------

type Q = {readonly num: bigint, readonly den: bigint}

const Q_ZERO: Q = {num: 0n, den: 1n}
const Q_ONE: Q = {num: 1n, den: 1n}
const Q_HALF: Q = {num: 1n, den: 2n}

function absBig(a: bigint): bigint {
  return a < 0n ? -a : a
}

function gcdBig(a: bigint, b: bigint): bigint {
  let x = absBig(a)
  let y = absBig(b)
  while (y !== 0n) {
    const t = x % y
    x = y
    y = t
  }
  return x
}

function lcmBig(a: bigint, b: bigint): bigint {
  if (a === 0n || b === 0n) return 0n
  return absBig((a / gcdBig(a, b)) * b)
}

function qMake(num: bigint, den: bigint): Q {
  if (den === 0n) throw new RangeError('division by zero in rational arithmetic')
  if (num === 0n) return Q_ZERO
  const sign = den < 0n ? -1n : 1n
  const n = num * sign
  const d = den * sign
  const g = gcdBig(n, d)
  return {num: n / g, den: d / g}
}

const qInt = (n: bigint): Q => (n === 0n ? Q_ZERO : {num: n, den: 1n})
const qAdd = (a: Q, b: Q): Q => qMake(a.num * b.den + b.num * a.den, a.den * b.den)
const qSub = (a: Q, b: Q): Q => qMake(a.num * b.den - b.num * a.den, a.den * b.den)
const qMul = (a: Q, b: Q): Q => qMake(a.num * b.num, a.den * b.den)
const qDiv = (a: Q, b: Q): Q => qMake(a.num * b.den, a.den * b.num)
const qNeg = (a: Q): Q => (a.num === 0n ? Q_ZERO : {num: -a.num, den: a.den})
const qCmp = (a: Q, b: Q): number => {
  const lhs = a.num * b.den
  const rhs = b.num * a.den
  return lhs < rhs ? -1 : lhs > rhs ? 1 : 0
}
const qToFloat = (a: Q): number => Number(a.num) / Number(a.den)

// Continued-fraction rational approximation of a nonnegative float with denominator <= maxDen.
function approxRational(x: number, maxDen: number): Q {
  if (!Number.isFinite(x) || x <= 1e-12) return Q_ZERO
  let p0 = 0n, q0 = 1n
  let p1 = 1n, q1 = 0n
  let rem = x
  for (let iter = 0; iter < 32; iter++) {
    const a = BigInt(Math.floor(rem))
    const p2 = a * p1 + p0
    const q2 = a * q1 + q0
    if (q2 > BigInt(maxDen)) {
      const kMax = (BigInt(maxDen) - q0) / q1
      if (kMax > 0n) {
        const candP = kMax * p1 + p0
        const candQ = kMax * q1 + q0
        const err1 = Math.abs(Number(p1) / Number(q1) - x)
        const err2 = Math.abs(Number(candP) / Number(candQ) - x)
        return err2 < err1 ? qMake(candP, candQ) : qMake(p1, q1)
      }
      return qMake(p1, q1)
    }
    p0 = p1; q0 = q1
    p1 = p2; q1 = q2
    const frac = rem - Number(a)
    if (frac <= 1e-12) break
    rem = 1 / frac
  }
  return qMake(p1, q1)
}

// --- Ergonomic Named-Variable Quadratic Builder -----------------------------------------------------

export class QuadExpr {
  constructor(
    readonly poly: BigQuadPoly,
    readonly degree: 0 | 1 | 2,
  ) {}

  add(other: QuadExpr | IntLike): QuadExpr {
    const b = other instanceof QuadExpr ? other : QuadExpr.const(other)
    const merged = canonPoly({
      quad: [...this.poly.quad, ...b.poly.quad],
      lin: [...this.poly.lin, ...b.poly.lin],
      const: this.poly.const + b.poly.const,
    })!
    const deg: 0 | 1 | 2 = merged.quad.length > 0 ? 2 : merged.lin.length > 0 ? 1 : 0
    return new QuadExpr(merged, deg)
  }

  sub(other: QuadExpr | IntLike): QuadExpr {
    const b = other instanceof QuadExpr ? other : QuadExpr.const(other)
    return this.add(b.scale(-1n))
  }

  neg(): QuadExpr {
    return this.scale(-1n)
  }

  scale(s: IntLike): QuadExpr {
    const sb = BigInt(s)
    if (sb === 0n) return QuadExpr.const(0n)
    const merged = canonPoly({
      quad: this.poly.quad.map(([i, j, c]) => [i, j, sb * c] as const),
      lin: this.poly.lin.map(([i, c]) => [i, sb * c] as const),
      const: sb * this.poly.const,
    })!
    const deg: 0 | 1 | 2 = merged.quad.length > 0 ? 2 : merged.lin.length > 0 ? 1 : 0
    return new QuadExpr(merged, deg)
  }

  mul(other: QuadExpr | IntLike): QuadExpr {
    const b = other instanceof QuadExpr ? other : QuadExpr.const(other)
    if (this.degree === 0) return b.scale(this.poly.const)
    if (b.degree === 0) return this.scale(b.poly.const)
    if (this.degree + b.degree > 2) {
      throw new RangeError(`QuadExpr.mul: product degree ${this.degree + b.degree} exceeds 2`)
    }
    const fa = {coefs: this.poly.lin, const: this.poly.const}
    const fb = {coefs: b.poly.lin, const: b.poly.const}
    const prod = canonPoly(mulAffine(fa, fb))!
    const deg: 0 | 1 | 2 = prod.quad.length > 0 ? 2 : prod.lin.length > 0 ? 1 : 0
    return new QuadExpr(prod, deg)
  }

  sq(): QuadExpr {
    return this.mul(this)
  }

  toPoly(): QuadPoly {
    return this.poly
  }

  static const(c: IntLike): QuadExpr {
    return new QuadExpr({quad: [], lin: [], const: BigInt(c)}, 0)
  }

  static var(idx: number): QuadExpr {
    return new QuadExpr({quad: [], lin: [[idx, 1n]], const: 0n}, 1)
  }
}

export function quadSpace<const Names extends readonly string[]>(names: Names): {
  readonly names: Names
  readonly vars: {readonly [K in Names[number]]: QuadExpr}
  readonly const: (c: IntLike) => QuadExpr
} {
  const vars = Object.create(null) as Record<string, QuadExpr>
  for (let i = 0; i < names.length; i++) {
    vars[names[i]!] = QuadExpr.var(i)
  }
  return {
    names,
    vars: vars as {readonly [K in Names[number]]: QuadExpr},
    const: (c: IntLike) => QuadExpr.const(c),
  }
}

// --- Homogeneous Gram Matrix Representation ---------------------------------------------------------

function maxVarCount(polys: readonly BigQuadPoly[]): number {
  let n = 0
  for (const p of polys) {
    for (const [i, j] of p.quad) {
      if (i + 1 > n) n = i + 1
      if (j + 1 > n) n = j + 1
    }
    for (const [i] of p.lin) {
      if (i + 1 > n) n = i + 1
    }
  }
  return n
}

function polyToGramQ(p: BigQuadPoly, nVars: number): Q[][] {
  const d = nVars + 1
  const G: Q[][] = Array.from({length: d}, () => Array.from({length: d}, () => Q_ZERO))
  for (const [i, j, c] of p.quad) {
    if (i === j) {
      G[i]![i] = qAdd(G[i]![i]!, qInt(c))
    } else {
      const half = qMul(qInt(c), Q_HALF)
      G[i]![j] = qAdd(G[i]![j]!, half)
      G[j]![i] = qAdd(G[j]![i]!, half)
    }
  }
  for (const [i, c] of p.lin) {
    const half = qMul(qInt(c), Q_HALF)
    G[i]![nVars] = qAdd(G[i]![nVars]!, half)
    G[nVars]![i] = qAdd(G[nVars]![i]!, half)
  }
  G[nVars]![nVars] = qInt(p.const)
  return G
}

function combineGramQ(goalG: Q[][], hypGs: readonly Q[][][], lambdas: readonly Q[]): Q[][] {
  const d = goalG.length
  const R: Q[][] = Array.from({length: d}, (_, i) => goalG[i]!.slice())
  for (let k = 0; k < lambdas.length; k++) {
    const lam = lambdas[k]!
    if (lam.num === 0n) continue
    const H = hypGs[k]!
    for (let i = 0; i < d; i++) {
      for (let j = 0; j < d; j++) {
        const h = H[i]![j]!
        if (h.num !== 0n) {
          R[i]![j] = qSub(R[i]![j]!, qMul(lam, h))
        }
      }
    }
  }
  return R
}

type RationalSosTerm = {readonly weight: Q, readonly form: AffineForm}

// Exact rational pivoted LDL^T decomposition of symmetric homogeneous Gram matrix R.
// Returns `null` iff R is not positive semidefinite (i.e. not SOS over the reals).
function ldlDecomposeQ(R0: readonly (readonly Q[])[], nVars: number): RationalSosTerm[] | null {
  const d = nVars + 1
  const R: Q[][] = R0.map(row => row.slice())
  const terms: RationalSosTerm[] = []

  for (let step = 0; step < d; step++) {
    // Fail if any diagonal entry is strictly negative.
    let pivot = -1
    let bestScore = -1n
    for (let i = 0; i < d; i++) {
      const diag = R[i]![i]!
      if (diag.num < 0n) return null
      if (diag.num > 0n) {
        // Prefer variable pivots before constant pivot, with smallest rational complexity.
        const score = (i === nVars ? 1_000_000n : 0n) + absBig(diag.num) + diag.den
        if (pivot === -1 || score < bestScore) {
          pivot = i
          bestScore = score
        }
      }
    }
    if (pivot === -1) {
      // All diagonals are zero: PSD iff all off-diagonals are also zero.
      for (let i = 0; i < d; i++) {
        for (let j = i + 1; j < d; j++) {
          if (R[i]![j]!.num !== 0n) return null
        }
      }
      return terms
    }

    const diag = R[pivot]![pivot]!
    const row = R[pivot]!.slice()

    // Subtract (1 / diag) * row * row^T from R.
    for (let i = 0; i < d; i++) {
      const ri = row[i]!
      if (ri.num === 0n) continue
      const riOverD = qDiv(ri, diag)
      for (let j = i; j < d; j++) {
        const rj = row[j]!
        if (rj.num === 0n) continue
        const updated = qSub(R[i]![j]!, qMul(riOverD, rj))
        R[i]![j] = updated
        R[j]![i] = updated
      }
    }

    // Clear denominators of `row` to primitive integer vector `v`: row = (g / denLcm) * v.
    let denLcm = 1n
    for (let j = 0; j < d; j++) {
      if (row[j]!.num !== 0n) denLcm = lcmBig(denLcm, row[j]!.den)
    }
    const intVec: bigint[] = row.map(q => q.num * (denLcm / q.den))
    let g = 0n
    for (const v of intVec) {
      if (v !== 0n) g = g === 0n ? absBig(v) : gcdBig(g, v)
    }
    if (g === 0n) continue
    const prim = intVec.map(v => v / g)
    // Normalize sign of first nonzero coordinate for canonical readability.
    for (const v of prim) {
      if (v !== 0n) {
        if (v < 0n) {
          for (let j = 0; j < prim.length; j++) prim[j] = -prim[j]!
        }
        break
      }
    }

    // Term is (1 / diag) * (row · z)^2 = (g^2 / (diag * denLcm^2)) * (prim · z)^2.
    const weight = qDiv(qMake(g * g, denLcm * denLcm), diag)
    const coefs: [number, bigint][] = []
    for (let j = 0; j < nVars; j++) {
      if (prim[j]! !== 0n) coefs.push([j, prim[j]!])
    }
    terms.push({weight, form: {coefs, const: prim[nVars]!}})
  }

  // Final zero check
  for (let i = 0; i < d; i++) {
    for (let j = 0; j < d; j++) {
      if (R[i]![j]!.num !== 0n) return null
    }
  }
  return terms
}

function finalizeSosCert(terms: readonly RationalSosTerm[]): SosCert {
  let denLcm = 1n
  for (const t of terms) denLcm = lcmBig(denLcm, t.weight.den)
  let scaleVal = denLcm
  let weights = terms.map(t => t.weight.num * (denLcm / t.weight.den))
  let g = scaleVal
  for (const w of weights) {
    if (w !== 0n) g = gcdBig(g, w)
  }
  if (g > 1n) {
    scaleVal /= g
    weights = weights.map(w => w / g)
  }
  return {
    scale: scaleVal,
    terms: terms.map((t, idx) => ({weight: weights[idx]!, form: t.form})),
  }
}

function finalizeImpliesCert(
  lambdas: readonly Q[],
  terms: readonly RationalSosTerm[],
): QuadImpliesCert {
  let denLcm = 1n
  for (const lam of lambdas) denLcm = lcmBig(denLcm, lam.den)
  for (const t of terms) denLcm = lcmBig(denLcm, t.weight.den)
  let scaleVal = denLcm
  let mults = lambdas.map(lam => lam.num * (denLcm / lam.den))
  let weights = terms.map(t => t.weight.num * (denLcm / t.weight.den))
  let g = scaleVal
  for (const m of mults) if (m !== 0n) g = gcdBig(g, m)
  for (const w of weights) if (w !== 0n) g = gcdBig(g, w)
  if (g > 1n) {
    scaleVal /= g
    mults = mults.map(m => m / g)
    weights = weights.map(w => w / g)
  }
  return {
    scale: scaleVal,
    mults,
    sos: terms.map((t, idx) => ({weight: weights[idx]!, form: t.form})),
  }
}

// --- Symmetric Jacobi Eigendecomposition (for counterexamples & Stage 3 SDP) -----------------------

function minEigenpair(M0: readonly (readonly number[])[]): {eig: number, vec: number[]} {
  const n = M0.length
  const A = M0.map(r => r.slice())
  const V: number[][] = Array.from({length: n}, (_, i) =>
    Array.from({length: n}, (_, j) => (i === j ? 1 : 0)),
  )

  for (let sweep = 0; sweep < 60; sweep++) {
    let maxOff = 0
    let p = 0, q = 1
    for (let i = 0; i < n; i++) {
      for (let j = i + 1; j < n; j++) {
        const v = Math.abs(A[i]![j]!)
        if (v > maxOff) {
          maxOff = v
          p = i
          q = j
        }
      }
    }
    if (maxOff <= 1e-13) break
    const app = A[p]![p]!
    const aqq = A[q]![q]!
    const apq = A[p]![q]!
    const tau = (aqq - app) / (2 * apq)
    const t = tau >= 0 ? 1 / (tau + Math.sqrt(1 + tau * tau)) : -1 / (-tau + Math.sqrt(1 + tau * tau))
    const c = 1 / Math.sqrt(1 + t * t)
    const s = t * c

    A[p]![p] = app - t * apq
    A[q]![q] = aqq + t * apq
    A[p]![q] = 0
    A[q]![p] = 0
    for (let k = 0; k < n; k++) {
      if (k === p || k === q) continue
      const akp = A[k]![p]!
      const akq = A[k]![q]!
      A[k]![p] = c * akp - s * akq
      A[p]![k] = A[k]![p]!
      A[k]![q] = s * akp + c * akq
      A[q]![k] = A[k]![q]!
    }
    for (let k = 0; k < n; k++) {
      const vkp = V[k]![p]!
      const vkq = V[k]![q]!
      V[k]![p] = c * vkp - s * vkq
      V[k]![q] = s * vkp + c * vkq
    }
  }

  let bestIdx = 0
  let bestEig = A[0]![0]!
  for (let i = 1; i < n; i++) {
    if (A[i]![i]! < bestEig) {
      bestEig = A[i]![i]!
      bestIdx = i
    }
  }
  const vec = V.map(row => row[bestIdx]!)
  return {eig: bestEig, vec}
}

// Try to find a concrete integer point `x` where `evalQuad(poly, x) < 0` (and optionally all hyps >= 0).
function findCounterexample(
  poly: BigQuadPoly,
  hyps: readonly BigQuadPoly[],
  nVars: number,
): bigint[] | undefined {
  const satisfies = (x: bigint[]): boolean => {
    if (evalQuad(poly, x) >= 0n) return false
    for (const h of hyps) {
      if (evalQuad(h, x) < 0n) return false
    }
    return true
  }

  // 1. Try zero vector and small signed basis / pair points.
  const zero = Array.from({length: nVars}, () => 0n)
  if (satisfies(zero)) return zero
  for (let i = 0; i < nVars; i++) {
    for (const v of [1n, -1n, 2n, -2n, 5n, -5n]) {
      const pt = zero.slice()
      pt[i] = v
      if (satisfies(pt)) return pt
    }
  }
  for (let i = 0; i < nVars; i++) {
    for (let j = i + 1; j < nVars; j++) {
      for (const vi of [1n, -1n, 2n]) {
        for (const vj of [1n, -1n, 2n]) {
          const pt = zero.slice()
          pt[i] = vi
          pt[j] = vj
          if (satisfies(pt)) return pt
        }
      }
    }
  }

  // 2. Use the minimum eigenvector of the homogeneous Gram matrix.
  if (nVars > 0) {
    const G = polyToGramQ(poly, nVars).map(r => r.map(qToFloat))
    const {eig, vec} = minEigenpair(G)
    if (eig < -1e-12) {
      const zLast = vec[nVars]!
      for (const scaleFactor of [1, 2, 4, 10, 25, 100]) {
        const pt: bigint[] = []
        if (Math.abs(zLast) > 1e-6) {
          for (let i = 0; i < nVars; i++) {
            pt.push(BigInt(Math.round((vec[i]! / zLast) * scaleFactor)))
          }
        } else {
          for (let i = 0; i < nVars; i++) {
            pt.push(BigInt(Math.round(vec[i]! * scaleFactor)))
          }
        }
        if (satisfies(pt)) return pt
      }
    }
  }
  return undefined
}

// --- Stage 2A: Exact Rational Linear / Conic Solver (`A * lambda = b`, `lambda >= 0`) ---------------

// Exact rational Gaussian elimination with full row-echelon reduction.
// Returns `{particular, nullBasis}` for `A x = b`, or `null` if inconsistent.
function solveLinearSystemQ(
  A0: readonly (readonly Q[])[],
  b0: readonly Q[],
): {particular: Q[], nullBasis: Q[][]} | null {
  const m = A0.length
  const n = m > 0 ? A0[0]!.length : 0
  const M: Q[][] = A0.map((row, i) => [...row, b0[i]!])
  const pivotCols: number[] = []
  let r = 0
  for (let c = 0; c < n && r < m; c++) {
    let piv = -1
    for (let i = r; i < m; i++) {
      if (M[i]![c]!.num !== 0n) {
        piv = i
        break
      }
    }
    if (piv === -1) continue
    if (piv !== r) {
      const tmp = M[r]!
      M[r] = M[piv]!
      M[piv] = tmp
    }
    const pv = M[r]![c]!
    for (let j = c; j <= n; j++) M[r]![j] = qDiv(M[r]![j]!, pv)
    for (let i = 0; i < m; i++) {
      if (i === r) continue
      const f = M[i]![c]!
      if (f.num === 0n) continue
      for (let j = c; j <= n; j++) {
        M[i]![j] = qSub(M[i]![j]!, qMul(f, M[r]![j]!))
      }
    }
    pivotCols.push(c)
    r++
  }
  for (let i = r; i < m; i++) {
    if (M[i]![n]!.num !== 0n) return null
  }

  const pivotSet = new Set(pivotCols)
  const freeCols: number[] = []
  for (let c = 0; c < n; c++) {
    if (!pivotSet.has(c)) freeCols.push(c)
  }

  const particular = Array.from({length: n}, () => Q_ZERO)
  for (let i = 0; i < pivotCols.length; i++) {
    particular[pivotCols[i]!] = M[i]![n]!
  }

  const nullBasis: Q[][] = []
  for (const fc of freeCols) {
    const vec = Array.from({length: n}, () => Q_ZERO)
    vec[fc] = Q_ONE
    for (let i = 0; i < pivotCols.length; i++) {
      vec[pivotCols[i]!] = qNeg(M[i]![fc]!)
    }
    nullBasis.push(vec)
  }

  return {particular, nullBasis}
}

// Phase-I exact rational simplex finding `x >= 0` with `A x = b`.
function solveNonnegLinearQ(A0: readonly (readonly Q[])[], b0: readonly Q[]): Q[] | null {
  const sol = solveLinearSystemQ(A0, b0)
  if (!sol) return null
  if (sol.particular.every(v => v.num >= 0n)) return sol.particular
  if (sol.nullBasis.length === 0) return null

  // Exact Phase-I Simplex on `A x + s = b, x >= 0, s >= 0`, minimizing sum(s).
  const mRaw = A0.length
  const n = mRaw > 0 ? A0[0]!.length : 0
  if (mRaw === 0) return Array.from({length: n}, () => Q_ZERO)

  // Drop duplicate / all-zero rows after orienting b_i >= 0.
  const rowsA: Q[][] = []
  const rhsB: Q[] = []
  for (let i = 0; i < mRaw; i++) {
    const row = A0[i]!
    const bi = b0[i]!
    if (row.every(v => v.num === 0n)) {
      if (bi.num !== 0n) return null
      continue
    }
    if (bi.num < 0n) {
      rowsA.push(row.map(qNeg))
      rhsB.push(qNeg(bi))
    } else {
      rowsA.push(row.slice())
      rhsB.push(bi)
    }
  }
  const m = rowsA.length
  if (m === 0) return Array.from({length: n}, () => Q_ZERO)

  // Tableau: m rows, (n + m) variables (x_0..x_{n-1}, a_0..a_{m-1}) + RHS column.
  // Objective row m minimizes sum(a_i) <=> maximizes -sum(a_i).
  const totalVars = n + m
  const T: Q[][] = Array.from({length: m + 1}, () => Array.from({length: totalVars + 1}, () => Q_ZERO))
  const basis: number[] = []
  for (let i = 0; i < m; i++) {
    for (let j = 0; j < n; j++) T[i]![j] = rowsA[i]![j]!
    T[i]![n + i] = Q_ONE
    T[i]![totalVars] = rhsB[i]!
    basis.push(n + i)
  }
  // Reduced costs for minimizing sum(a_i): row_obj = -sum_{i=0..m-1} row_i (so a_i have 0 cost).
  for (let j = 0; j < n; j++) {
    let s = Q_ZERO
    for (let i = 0; i < m; i++) s = qSub(s, T[i]![j]!)
    T[m]![j] = s
  }
  {
    let s = Q_ZERO
    for (let i = 0; i < m; i++) s = qSub(s, T[i]![totalVars]!)
    T[m]![totalVars] = s
  }

  const maxIters = Math.min(2000, (m + n + 4) * 30)
  for (let iter = 0; iter < maxIters; iter++) {
    // Bland's rule: first entering column with strictly negative reduced cost.
    let enter = -1
    for (let j = 0; j < totalVars; j++) {
      if (T[m]![j]!.num < 0n) {
        enter = j
        break
      }
    }
    if (enter === -1) break

    let leave = -1
    let bestRatio: Q | null = null
    for (let i = 0; i < m; i++) {
      const a = T[i]![enter]!
      if (a.num <= 0n) continue
      const ratio = qDiv(T[i]![totalVars]!, a)
      if (
        bestRatio === null ||
        qCmp(ratio, bestRatio) < 0 ||
        (qCmp(ratio, bestRatio) === 0 && basis[i]! < basis[leave]!)
      ) {
        bestRatio = ratio
        leave = i
      }
    }
    if (leave === -1) return null

    const pv = T[leave]![enter]!
    for (let j = 0; j <= totalVars; j++) T[leave]![j] = qDiv(T[leave]![j]!, pv)
    for (let i = 0; i <= m; i++) {
      if (i === leave) continue
      const f = T[i]![enter]!
      if (f.num === 0n) continue
      for (let j = 0; j <= totalVars; j++) {
        T[i]![j] = qSub(T[i]![j]!, qMul(f, T[leave]![j]!))
      }
    }
    basis[leave] = enter
  }

  if (T[m]![totalVars]!.num !== 0n) return null
  const x = Array.from({length: n}, () => Q_ZERO)
  for (let i = 0; i < m; i++) {
    const col = basis[i]!
    if (col < n) x[col] = T[i]![totalVars]!
    else if (T[i]![totalVars]!.num !== 0n) return null
  }
  return x
}

// Try pure nonnegative conic combination `goal = sum_i lambda_i * hyps[i]` (sos = []).
function tryExactConicMatch(
  hyps: readonly BigQuadPoly[],
  goal: BigQuadPoly,
): Q[] | null {
  if (hyps.length === 0) return null
  const monoKeys = new Set<string>()
  const addKeys = (p: BigQuadPoly) => {
    for (const [i, j] of p.quad) monoKeys.add(`q:${i}:${j}`)
    for (const [i] of p.lin) monoKeys.add(`l:${i}`)
    if (p.const !== 0n) monoKeys.add('c')
  }
  addKeys(goal)
  for (const h of hyps) addKeys(h)

  const keys = [...monoKeys]
  const keyIndex = new Map<string, number>()
  keys.forEach((key, idx) => keyIndex.set(key, idx))

  const rows = keys.length
  const cols = hyps.length
  const A: Q[][] = Array.from({length: rows}, () => Array.from({length: cols}, () => Q_ZERO))
  const b: Q[] = Array.from({length: rows}, () => Q_ZERO)

  const fillVec = (p: BigQuadPoly, setCell: (row: number, val: bigint) => void) => {
    for (const [i, j, c] of p.quad) setCell(keyIndex.get(`q:${i}:${j}`)!, c)
    for (const [i, c] of p.lin) setCell(keyIndex.get(`l:${i}`)!, c)
    if (p.const !== 0n) setCell(keyIndex.get('c')!, p.const)
  }

  fillVec(goal, (r, v) => { b[r] = qInt(v) })
  for (let c = 0; c < cols; c++) {
    fillVec(hyps[c]!, (r, v) => { A[r]![c] = qInt(v) })
  }

  return solveNonnegLinearQ(A, b)
}

// --- Stage 2B: Single-Hypothesis Yakubovich S-Lemma & Zero-Diagonal Elimination ---------------------

function tryCandidateLambdas(
  goalG: Q[][],
  hypGs: readonly Q[][][],
  nVars: number,
  lambdas: readonly Q[],
): QuadImpliesCert | null {
  for (const lam of lambdas) {
    if (lam.num < 0n) return null
  }
  const R = combineGramQ(goalG, hypGs, lambdas)
  const terms = ldlDecomposeQ(R, nVars)
  if (!terms) return null
  return finalizeImpliesCert(lambdas, terms)
}

// Exact single-hypothesis search: tests diagonal/off-diagonal ratios, 2x2 minor roots & interval midpoint.
function trySingleHypSProcedure(
  goalG: Q[][],
  hypG: Q[][],
  nVars: number,
): QuadImpliesCert | null {
  const d = nVars + 1
  const candidates: Q[] = [Q_ZERO, Q_ONE, qInt(2n), qInt(4n), Q_HALF]
  let lo = 0
  let hi = Infinity

  for (let i = 0; i < d; i++) {
    const gii = qToFloat(goalG[i]![i]!)
    const hii = qToFloat(hypG[i]![i]!)
    if (hypG[i]![i]!.num !== 0n) {
      const ratio = qDiv(goalG[i]![i]!, hypG[i]![i]!)
      if (ratio.num >= 0n) candidates.push(ratio)
      const rFloat = gii / hii
      if (hii > 0) hi = Math.min(hi, rFloat)
      else lo = Math.max(lo, rFloat)
    } else if (goalG[i]![i]!.num < 0n) {
      return null
    }
    for (let j = i + 1; j < d; j++) {
      if (hypG[i]![j]!.num !== 0n) {
        const ratio = qDiv(goalG[i]![j]!, hypG[i]![j]!)
        if (ratio.num >= 0n) candidates.push(ratio)
      }
      // 2x2 minor: (gii - lam*hii)*(gjj - lam*hjj) - (gij - lam*hij)^2 >= 0
      const gjj = qToFloat(goalG[j]![j]!)
      const hjj = qToFloat(hypG[j]![j]!)
      const gij = qToFloat(goalG[i]![j]!)
      const hij = qToFloat(hypG[i]![j]!)
      const qa = hii * hjj - hij * hij
      const qb = -(gii * hjj + gjj * hii - 2 * gij * hij)
      const qc = gii * gjj - gij * gij
      if (Math.abs(qa) > 1e-12) {
        const disc = qb * qb - 4 * qa * qc
        if (disc >= -1e-10) {
          const sq = Math.sqrt(Math.max(0, disc))
          const r1 = (-qb - sq) / (2 * qa)
          const r2 = (-qb + sq) / (2 * qa)
          const rMin = Math.min(r1, r2)
          const rMax = Math.max(r1, r2)
          if (rMin >= 0) candidates.push(approxRational(rMin, 1000))
          if (rMax >= 0) candidates.push(approxRational(rMax, 1000))
          if (qa < 0) {
            lo = Math.max(lo, rMin)
            hi = Math.min(hi, rMax)
          } else {
            // Convex quadratic >= 0 outside (rMin, rMax)
            if (rMax >= 0) candidates.push(approxRational(rMax + 1, 100))
          }
        }
      } else if (Math.abs(qb) > 1e-12) {
        const root = -qc / qb
        if (root >= 0) candidates.push(approxRational(root, 1000))
        if (qb > 0) lo = Math.max(lo, root)
        else hi = Math.min(hi, root)
      }
    }
  }

  if (lo <= hi + 1e-9 && Number.isFinite(lo)) {
    const mid = Number.isFinite(hi) ? 0.5 * (lo + hi) : lo + 1
    if (mid >= 0) {
      candidates.push(approxRational(lo, 1000))
      candidates.push(approxRational(mid, 100))
      if (Number.isFinite(hi) && hi >= 0) candidates.push(approxRational(hi, 1000))
    }
  }

  const seen = new Set<string>()
  for (const lam of candidates) {
    if (lam.num < 0n) continue
    const key = `${lam.num}/${lam.den}`
    if (seen.has(key)) continue
    seen.add(key)
    const cert = tryCandidateLambdas(goalG, [hypG], nVars, [lam])
    if (cert) return cert
  }
  return null
}

// Forced zero-diagonal equations: whenever every H_k[i][i] == 0 and G[i][i] == 0,
// PSD requires R[i][j](lambda) = 0 for all j (eliminates indefinite bilinear cross-terms).
function tryZeroDiagElimination(
  goalG: Q[][],
  hypGs: readonly Q[][][],
  nVars: number,
): QuadImpliesCert | null {
  const d = nVars + 1
  const m = hypGs.length
  const eqA: Q[][] = []
  const eqB: Q[] = []
  for (let i = 0; i < d; i++) {
    if (goalG[i]![i]!.num !== 0n) continue
    let allDiagZero = true
    for (let k = 0; k < m; k++) {
      if (hypGs[k]![i]![i]!.num !== 0n) {
        allDiagZero = false
        break
      }
    }
    if (!allDiagZero) continue
    for (let j = 0; j < d; j++) {
      if (j === i) continue
      const row = hypGs.map(H => H[i]![j]!)
      const rhs = goalG[i]![j]!
      if (rhs.num === 0n && row.every(v => v.num === 0n)) continue
      eqA.push(row)
      eqB.push(rhs)
    }
  }
  if (eqA.length === 0) return null
  const lam = solveNonnegLinearQ(eqA, eqB)
  if (!lam) return null
  return tryCandidateLambdas(goalG, hypGs, nVars, lam)
}

// --- Stage 3: Multi-Hypothesis Polyak SDP Feasibility + Rational Snapping ---------------------------

function tryPolyakSdpFeasibility(
  goalG: Q[][],
  hypGs: readonly Q[][][],
  nVars: number,
): QuadImpliesCert | null {
  const d = nVars + 1
  const m = hypGs.length
  if (m === 0) return null

  const Gf = goalG.map(r => r.map(qToFloat))
  const Hfs = hypGs.map(H => H.map(r => r.map(qToFloat)))
  const evalM = (lam: readonly number[]): number[][] => {
    const M = Gf.map(r => r.slice())
    for (let k = 0; k < m; k++) {
      const lk = lam[k]!
      if (lk === 0) continue
      const H = Hfs[k]!
      for (let i = 0; i < d; i++) {
        for (let j = 0; j < d; j++) M[i]![j]! -= lk * H[i]![j]!
      }
    }
    return M
  }

  const quadEvalF = (M: readonly (readonly number[])[], v: readonly number[]): number => {
    let total = 0
    for (let i = 0; i < d; i++) {
      const vi = v[i]!
      let rowSum = 0
      const row = M[i]!
      for (let j = 0; j < d; j++) rowSum += row[j]! * v[j]!
      total += vi * rowSum
    }
    return total
  }

  const trySnap = (lam: readonly number[]): QuadImpliesCert | null => {
    for (const maxDen of [1, 4, 12, 60, 1000, 10000]) {
      const qLam = lam.map(v => approxRational(v, maxDen))
      const cert = tryCandidateLambdas(goalG, hypGs, nVars, qLam)
      if (cert) return cert
    }
    return null
  }

  for (const margin of [0, 1e-3, 1e-2]) {
    const lam = Array.from({length: m}, () => 0)
    for (let iter = 0; iter < 500; iter++) {
      const M = evalM(lam)
      const {eig, vec} = minEigenpair(M)
      if (eig >= -1e-9) {
        const cert = trySnap(lam)
        if (cert) return cert
        if (margin === 0 && eig >= -1e-12) break
      }
      if (eig >= margin - 1e-12) {
        const cert = trySnap(lam)
        if (cert) return cert
        break
      }
      // Half-space gradient g_k = -(vec^T H_k vec)
      let normSq = 0
      const g: number[] = []
      for (let k = 0; k < m; k++) {
        const gk = -quadEvalF(Hfs[k]!, vec)
        g.push(gk)
        normSq += gk * gk
      }
      if (normSq <= 1e-18) break
      const step = (margin - eig) / normSq
      for (let k = 0; k < m; k++) {
        lam[k] = Math.max(0, lam[k]! + step * g[k]!)
      }
      if (iter % 25 === 24) {
        const cert = trySnap(lam)
        if (cert) return cert
      }
    }
    const cert = trySnap(lam)
    if (cert) return cert
  }
  return null
}

// --- Public Untrusted Prover API (every proven result is kernel-checked!) ---------------------------

export type SosProveResult =
  | {readonly proven: true, readonly checked: true, readonly cert: SosCert}
  | {readonly proven: false, readonly checked: false, readonly counterexample?: readonly bigint[]}

export type QuadImpliesProveResult =
  | {readonly proven: true, readonly checked: true, readonly cert: QuadImpliesCert}
  | {readonly proven: false, readonly checked: false, readonly counterexample?: readonly bigint[]}

export type SosGoalProveResult =
  | {readonly proven: true, readonly checked: true, readonly tree: SosTree}
  | {readonly proven: false, readonly checked: false}

/**
 * Automatically synthesizes an integer SOS certificate proving `0 <= poly(x)` for all `x : Nat -> Int`,
 * and checks it with the trusted `checkSos` kernel.
 */
export function proveSos(poly: QuadPoly): SosProveResult {
  const cPoly = canonPoly(poly)
  if (!cPoly) return {proven: false, checked: false}
  const nVars = maxVarCount([cPoly])
  const G = polyToGramQ(cPoly, nVars)
  const terms = ldlDecomposeQ(G, nVars)
  if (terms) {
    const cert = finalizeSosCert(terms)
    if (checkSos(poly, cert)) {
      return {proven: true, checked: true, cert}
    }
  }
  return {proven: false, checked: false, counterexample: findCounterexample(cPoly, [], nVars)}
}

/**
 * Automatically synthesizes an S-procedure + SOS certificate proving
 * `(∀ H ∈ hyps, 0 <= H(x)) -> 0 <= goal(x)` for all `x : Nat -> Int`,
 * and checks it with the trusted `checkQuadImplies` kernel.
 */
export function proveQuadImplies(
  hyps: readonly QuadPoly[],
  goal: QuadPoly,
): QuadImpliesProveResult {
  const cGoal = canonPoly(goal)
  if (!cGoal) return {proven: false, checked: false}
  const cHyps: BigQuadPoly[] = []
  for (const h of hyps) {
    const ch = canonPoly(h)
    if (!ch) return {proven: false, checked: false}
    cHyps.push(ch)
  }

  const nVars = maxVarCount([cGoal, ...cHyps])
  const goalG = polyToGramQ(cGoal, nVars)
  const hypGs = cHyps.map(h => polyToGramQ(h, nVars))

  const verify = (cert: QuadImpliesCert | null): QuadImpliesProveResult | null => {
    if (cert && checkQuadImplies(hyps, goal, cert)) {
      return {proven: true, checked: true, cert}
    }
    return null
  }

  // Stage 1: direct SOS (`mults = 0`).
  const direct = ldlDecomposeQ(goalG, nVars)
  if (direct) {
    const cert = finalizeImpliesCert(cHyps.map(() => Q_ZERO), direct)
    const ok = verify(cert)
    if (ok) return ok
  }

  if (cHyps.length > 0) {
    // Stage 2A: exact nonnegative conic combination (`sos = []`).
    const conicLam = tryExactConicMatch(cHyps, cGoal)
    if (conicLam) {
      const cert = finalizeImpliesCert(conicLam, [])
      const ok = verify(cert)
      if (ok) return ok
    }

    // Stage 2B: single-hypothesis Yakubovich S-lemma or individual hypothesis reduction.
    if (cHyps.length === 1) {
      const ok = verify(trySingleHypSProcedure(goalG, hypGs[0]!, nVars))
      if (ok) return ok
    } else {
      // Try each individual hypothesis first (fast O(m) check).
      for (let i = 0; i < cHyps.length; i++) {
        const single = trySingleHypSProcedure(goalG, hypGs[i]!, nVars)
        if (single) {
          const mults = cHyps.map((_, idx) => (idx === i ? single.mults[0]! : 0n))
          const ok = verify({scale: single.scale, mults, sos: single.sos})
          if (ok) return ok
        }
      }
      // Forced zero-diagonal cross-term elimination.
      const ok = verify(tryZeroDiagElimination(goalG, hypGs, nVars))
      if (ok) return ok
    }

    // Stage 3: general multi-hypothesis Polyak SDP projection + exact rational snapping.
    const ok = verify(tryPolyakSdpFeasibility(goalG, hypGs, nVars))
    if (ok) return ok
  }

  return {proven: false, checked: false, counterexample: findCounterexample(cGoal, cHyps, nVars)}
}

/**
 * Automatically synthesizes an S-procedure + SOS refutation proving `¬ ∀ H ∈ hyps, 0 <= H(x)`,
 * checked by the trusted `checkSosRefute` kernel.
 */
export function proveSosRefute(hyps: readonly QuadPoly[]): QuadImpliesProveResult {
  const res = proveQuadImplies(hyps, NEG_ONE_POLY)
  if (res.proven && checkSosRefute(hyps, res.cert)) return res
  return {proven: false, checked: false}
}

// --- `Kern.Goal` Integration (`proveSosGoal`) -------------------------------------------------------

function collectVarOrder(lins: readonly Lin[]): string[] {
  const set = new Set<string>()
  for (const lin of lins) {
    for (const key of Object.keys(lin)) {
      if (key === '1' || lin[key] === 0) continue
      const fs = factorsOf(key)
      if (fs.length === 1) set.add(fs[0]!)
      else if (fs.length === 2) {
        set.add(fs[0]!)
        set.add(fs[1]!)
      } else {
        set.add(key)
      }
    }
  }
  return [...set].sort()
}

function linToNegQuadUntrusted(lin: Lin, varIndex: ReadonlyMap<string, number>): BigQuadPoly | null {
  const quad: [number, number, bigint][] = []
  const linear: [number, bigint][] = []
  let constant = 0n
  for (const key of Object.keys(lin)) {
    const c = lin[key]
    if (typeof c !== 'number' || !Number.isSafeInteger(c)) return null
    if (c === 0) continue
    const negC = -BigInt(c)
    if (key === '1') {
      constant += negC
      continue
    }
    const fs = factorsOf(key)
    if (fs.length === 1) {
      const idx = varIndex.get(fs[0]!)
      if (idx === undefined) return null
      linear.push([idx, negC])
    } else if (fs.length === 2) {
      const u = varIndex.get(fs[0]!)
      const v = varIndex.get(fs[1]!)
      if (u === undefined || v === undefined) return null
      quad.push([u, v, negC])
    } else {
      const idx = varIndex.get(key)
      if (idx === undefined) return null
      linear.push([idx, negC])
    }
  }
  return canonPoly({quad, lin: linear, const: constant}) ?? null
}

function linToNegAffineUntrusted(
  lin: Lin,
  varIndex: ReadonlyMap<string, number>,
): {coefs: [number, bigint][], const: bigint} | null {
  const coefs: [number, bigint][] = []
  let constant = 0n
  for (const key of Object.keys(lin)) {
    const c = lin[key]
    if (typeof c !== 'number' || !Number.isSafeInteger(c)) return null
    if (c === 0) continue
    const negC = -BigInt(c)
    if (key === '1') {
      constant += negC
      continue
    }
    const fs = factorsOf(key)
    if (fs.length !== 1) return null
    const idx = varIndex.get(fs[0]!)
    if (idx === undefined) return null
    coefs.push([idx, negC])
  }
  return {coefs, const: constant}
}

function tryCloseLeafSos(goal: Goal, path: Path): SosTree | null {
  const baseRows = leafConstraints(goal, path)
  if (baseRows.length === 0) return null
  const lins = baseRows.map(r => r.lin)
  const varOrder = collectVarOrder(lins)
  const varIndex = new Map<string, number>()
  varOrder.forEach((name, idx) => varIndex.set(name, idx))

  const rowQuads: BigQuadPoly[] = []
  const rowAffines: ({coefs: [number, bigint][], const: bigint} | null)[] = []
  for (const lin of lins) {
    const qp = linToNegQuadUntrusted(lin, varIndex)
    if (!qp) return null
    rowQuads.push(qp)
    rowAffines.push(linToNegAffineUntrusted(lin, varIndex))
  }

  // Attempt 1: direct SOS refutation on leaf rows without row products.
  const tryWithProds = (prodPairs: [number, number][]): SosTree | null => {
    const allQuads = rowQuads.slice()
    for (const [a, b] of prodPairs) {
      const fa = rowAffines[a]!
      const fb = rowAffines[b]!
      allQuads.push(canonPoly(mulAffine(fa, fb))!)
    }
    const res = proveSosRefute(allQuads)
    if (!res.proven) return null

    // Compact: keep only rows referenced by nonzero multipliers or active row products.
    const usedRowSet = new Set<number>()
    const usedProds: [number, number, bigint][] = []
    for (let i = 0; i < rowQuads.length; i++) {
      const m = BigInt(res.cert.mults[i] ?? 0n)
      if (m > 0n) usedRowSet.add(i)
    }
    for (let k = 0; k < prodPairs.length; k++) {
      const m = BigInt(res.cert.mults[rowQuads.length + k] ?? 0n)
      if (m > 0n) {
        const [a, b] = prodPairs[k]!
        usedRowSet.add(a)
        usedRowSet.add(b)
        usedProds.push([a, b, m])
      }
    }
    const usedRows = [...usedRowSet].sort((a, b) => a - b)
    const remap = new Map<number, number>()
    usedRows.forEach((oldIdx, newIdx) => remap.set(oldIdx, newIdx))

    const compactMults: bigint[] = usedRows.map(oldIdx => BigInt(res.cert.mults[oldIdx] ?? 0n))
    const compactProds: [number, number][] = []
    for (const [a, b, m] of usedProds) {
      compactProds.push([remap.get(a)!, remap.get(b)!])
      compactMults.push(m)
    }

    const tree: SosTree = {
      leafSos: {
        rows: usedRows,
        ...(compactProds.length > 0 ? {rowProds: compactProds} : {}),
        varOrder,
        cert: {scale: res.cert.scale, mults: compactMults, sos: res.cert.sos},
      },
    }
    return checkSosGoal(goal, tree, path) ? tree : null
  }

  const direct = tryWithProds([])
  if (direct) return direct

  // Attempt 2: add candidate products of affine rows (up to 16 affine rows -> <= 120 pairs).
  const affineIndices: number[] = []
  for (let i = 0; i < rowAffines.length; i++) {
    if (rowAffines[i] !== null) affineIndices.push(i)
  }
  if (affineIndices.length >= 2 && affineIndices.length <= 24) {
    const prodPairs: [number, number][] = []
    for (let ii = 0; ii < affineIndices.length; ii++) {
      for (let jj = ii; jj < affineIndices.length; jj++) {
        const a = affineIndices[ii]!
        const b = affineIndices[jj]!
        if (a === b && rowAffines[a]!.coefs.length <= 1 && rowAffines[a]!.const === 0n) continue
        prodPairs.push([a, b])
      }
    }
    const withProds = tryWithProds(prodPairs)
    if (withProds) return withProds
  }

  return null
}

function linearOfSimpleE(e: E): Lin | null {
  switch (e.op) {
    case 'var': return {[e.name]: 1}
    case 'const': return k(e.value)
    case 'add': {
      const a = linearOfSimpleE(e.a), b = linearOfSimpleE(e.b)
      return a && b ? add(a, b) : null
    }
    case 'mul': {
      const a = linearOfSimpleE(e.a)
      return a ? scale(a, e.k) : null
    }
    case 'sub':
    case 'min':
    case 'max':
    case 'prod':
    case 'if':
    case 'get':
    case 'tup':
    case 'proj':
      return null
  }
}

function isUndecidedSplit(diff: Lin, path: Path): boolean {
  return !path.has(canon(diff)) && !path.has(canonFlip(diff)) && Object.keys(diff).some(x => x !== '1')
}

function findSplitAtomInE(e: E, path: Path): Lin | null {
  switch (e.op) {
    case 'sub': {
      const a = linearOfSimpleE(e.a), b = linearOfSimpleE(e.b)
      if (a && b) {
        const diff = sub(b, a)
        if (isUndecidedSplit(diff, path)) return diff
      }
      return findSplitAtomInE(e.a, path) ?? findSplitAtomInE(e.b, path)
    }
    case 'min':
    case 'max': {
      const a = linearOfSimpleE(e.a), b = linearOfSimpleE(e.b)
      if (a && b) {
        const diff = sub(a, b)
        if (isUndecidedSplit(diff, path)) return diff
      }
      return findSplitAtomInE(e.a, path) ?? findSplitAtomInE(e.b, path)
    }
    case 'if':
      return findSplitAtomInC(e.c, path) ?? findSplitAtomInE(e.then, path) ?? findSplitAtomInE(e.else, path)
    case 'add':
    case 'prod':
    case 'tup':
      return findSplitAtomInE(e.a, path) ?? findSplitAtomInE(e.b, path)
    case 'mul':
    case 'proj':
      return findSplitAtomInE(e.a, path)
    case 'get':
      return findSplitAtomInE(e.key, path)
    case 'var':
    case 'const':
      return null
  }
}

function findSplitAtomInC(c: C, path: Path): Lin | null {
  switch (c.op) {
    case '<=': {
      const inner = findSplitAtomInE(c.a, path) ?? findSplitAtomInE(c.b, path)
      if (inner) return inner
      const a = linearOfSimpleE(c.a), b = linearOfSimpleE(c.b)
      if (a && b) {
        const d = sub(a, b)
        if (isUndecidedSplit(d, path)) return d
      }
      return null
    }
    case '<': {
      const inner = findSplitAtomInE(c.a, path) ?? findSplitAtomInE(c.b, path)
      if (inner) return inner
      const a = linearOfSimpleE(c.a), b = linearOfSimpleE(c.b)
      if (a && b) {
        const d = add(sub(a, b), k(1))
        if (isUndecidedSplit(d, path)) return d
      }
      return null
    }
    case '=': {
      const inner = findSplitAtomInE(c.a, path) ?? findSplitAtomInE(c.b, path)
      if (inner) return inner
      const a = linearOfSimpleE(c.a), b = linearOfSimpleE(c.b)
      if (a && b) {
        const d1 = sub(a, b)
        if (isUndecidedSplit(d1, path)) return d1
        const d2 = sub(b, a)
        if (isUndecidedSplit(d2, path)) return d2
      }
      return null
    }
    case 'and':
    case 'or': {
      for (const p of c.xs) {
        const found = findSplitAtomInC(p, path)
        if (found) return found
      }
      return null
    }
    case 'not':
      return findSplitAtomInC(c.x, path)
    case 'flag':
    case 'all':
      return null
  }
}

function growSosTree(goal: Goal, path: Path, maxDepth: number): SosTree | null {
  const leaf = tryCloseLeafSos(goal, path)
  if (leaf) return leaf
  if (maxDepth <= 0) return null

  let splitAtom: Lin | null = null
  for (const h of goal.hyps) {
    splitAtom = findSplitAtomInC(h, path)
    if (splitAtom) break
  }
  if (!splitAtom) return null

  const id = canon(splitAtom)
  if (path.has(id)) return null
  const yes = growSosTree(goal, new Map(path).set(id, {lin: splitAtom, holds: true}), maxDepth - 1)
  if (!yes) return null
  const no = growSosTree(goal, new Map(path).set(id, {lin: splitAtom, holds: false}), maxDepth - 1)
  if (!no) return null
  return {split: splitAtom, yes, no}
}

/**
 * Automatically proves a `Kern.Goal` using SOS / S-procedure quadratic leaves (and case splits
 * when needed), verifying the final `SosTree` through the trusted `checkSosGoal` kernel.
 */
export function proveSosGoal(goal: Goal, opts?: {maxSplitDepth?: number}): SosGoalProveResult {
  const maxDepth = opts?.maxSplitDepth ?? 6
  const tree = growSosTree(goal, new Map(), maxDepth)
  if (tree && checkSosGoal(goal, tree)) {
    return {proven: true, checked: true, tree}
  }
  return {proven: false, checked: false}
}
