// Tier 3 — Deterministic Exact LLL Lattice-Basis Reduction & Thin-Direction Integer Branching.
//
// When Fourier–Motzkin hits an inexact integer shadow (non-unit coefficients, returning `unknown`
// with a fractional rational point), Tier 3:
//   1. Runs deterministic exact-BigRat LLL lattice basis reduction (`lllReduce`) on the polytope's
//      chord/shape lattice to find flat/thin integer directions d ∈ ℤ^n (Lenstra / Kannan / Reis–Rothvoss).
//   2. Emits kernel-checked Chvátal–Gomory & exact Gomory fractional cuts (`input` / `combine` / `cut`)
//      directly along thin directions and active simplex bases, closing many non-unit integer systems
//      (e.g. 2x + 3y = 1, sheared thin simplices, Frobenius coin constraints) into flat Step[] proofs!
//   3. Searches for verified integer witnesses via LLL-guided rounding and thin-direction branching.
//   4. Produces compact kernel-checked split-tree proofs (`LllSplitTree`) branching along
//      d · x <= floor(d · x*) vs d · x >= ceil(d · x*) when pure flat cuts do not close within budget.
//
// Zero TCB expansion: every flat Step[] proof and every LllSplitTree leaf replays cleanly through
// unmodified `core/check.ts`'s `checkRefutation`, and every witness checks via `checkWitness`.

import {type Rat, Q0, Q1, bgcd, q, qadd, qcmp, qdiv, qmul, qneg, qsub} from './q.ts'
import {optimizeLinearExact, solveFacialLP} from './facial-lp.ts'
import type {Constraint, Lin, Step, Verdict} from './solver.ts'

export type LllSplitTree =
  | {kind: 'leaf', steps: Step[]}
  | {kind: 'split', atom: Lin, yes: LllSplitTree, no: LllSplitTree}

export type ThinDirection = {
  direction: Record<string, number>
  minVal: Rat
  maxVal: Rat
  intSlices: bigint
  splitAt: number
}

export type LllStats = {
  lllSwaps: number
  cutRounds: number
  cutsEmitted: number
  branchNodes: number
  thinDirection?: Record<string, number>
}

export type LllBranchOptions = {
  maxCutRounds?: number
  maxBranchNodes?: number
  maxDepth?: number
  maxOptPivots?: number
  more?: () => boolean
}

export type LllBranchVerdict =
  | {kind: 'refuted', steps: Step[], stats: LllStats}
  | {kind: 'split-refuted', tree: LllSplitTree, stats: LllStats}
  | {kind: 'sat', witness: Record<string, number>, stats: LllStats}
  | {kind: 'unknown', thinDirection?: ThinDirection, point?: Record<string, number>, stats: LllStats}

const SAFE_MAX_BIG = BigInt(Number.MAX_SAFE_INTEGER)
const Q_DELTA: Rat = {num: 3n, den: 4n}

function babs(x: bigint): bigint { return x < 0n ? -x : x }
function blcm(a: bigint, b: bigint): bigint {
  a = babs(a); b = babs(b)
  if (a === 0n || b === 0n) return 0n
  return (a / bgcd(a, b)) * b
}
function qfloor(a: Rat): bigint {
  return a.num >= 0n ? a.num / a.den : -((-a.num + a.den - 1n) / a.den)
}
function qceil(a: Rat): bigint {
  return a.num >= 0n ? (a.num + a.den - 1n) / a.den : -((-a.num) / a.den)
}
// Deterministic nearest-integer rounding: floor((2*num + den) / (2*den)).
function qround(a: Rat): bigint {
  return qfloor({num: 2n * a.num + a.den, den: 2n * a.den})
}

function dotBig(a: bigint[], b: bigint[]): bigint {
  let s = 0n
  for (let i = 0; i < a.length; i++) s += a[i]! * b[i]!
  return s
}

function dotRat(a: Rat[], b: Rat[]): Rat {
  let s = Q0
  for (let i = 0; i < a.length; i++) {
    const ai = a[i]!, bi = b[i]!
    if (ai.num !== 0n && bi.num !== 0n) s = qadd(s, qmul(ai, bi))
  }
  return s
}

// --- 1. Deterministic Exact-BigRat LLL Lattice Basis Reduction ------------------------------------

export function lllReduce(
  basisInput: bigint[][],
  delta: Rat = Q_DELTA,
  maxSwaps = 2_000,
): {basis: bigint[][], swaps: number} {
  const B: bigint[][] = []
  for (const row of basisInput) {
    if (row.some(v => v !== 0n)) B.push([...row])
  }
  const m = B.length
  if (m <= 1) return {basis: B, swaps: 0}
  const d = B[0]!.length

  const bStar: Rat[][] = Array.from({length: m}, () => Array.from({length: d}, () => Q0))
  const mu: Rat[][] = Array.from({length: m}, () => Array.from({length: m}, () => Q0))
  const norm2: Rat[] = Array.from({length: m}, () => Q0)

  const recomputeGS = (from: number) => {
    for (let i = from; i < m; i++) {
      const bi = B[i]!
      const bs: Rat[] = bi.map(v => q(v))
      for (let j = 0; j < i; j++) {
        if (norm2[j]!.num === 0n) {
          mu[i]![j] = Q0
          continue
        }
        let ip = Q0
        const bsj = bStar[j]!
        for (let c = 0; c < d; c++) {
          if (bi[c] !== 0n && bsj[c]!.num !== 0n) ip = qadd(ip, qmul(q(bi[c]!), bsj[c]!))
        }
        const mij = qdiv(ip, norm2[j]!)
        mu[i]![j] = mij
        if (mij.num !== 0n) {
          for (let c = 0; c < d; c++) {
            if (bsj[c]!.num !== 0n) bs[c] = qsub(bs[c]!, qmul(mij, bsj[c]!))
          }
        }
      }
      bStar[i] = bs
      norm2[i] = dotRat(bs, bs)
    }
  }

  recomputeGS(0)
  let k = 1, swaps = 0
  while (k < m && swaps < maxSwaps) {
    // Size reduction of B[k] against B[k-1 .. 0]
    for (let j = k - 1; j >= 0; j--) {
      const qInt = qround(mu[k]![j]!)
      if (qInt !== 0n) {
        const bk = B[k]!, bj = B[j]!
        for (let c = 0; c < d; c++) bk[c] = bk[c]! - qInt * bj[c]!
        const qRat = q(qInt)
        for (let l = 0; l < j; l++) mu[k]![l] = qsub(mu[k]![l]!, qmul(qRat, mu[j]![l]!))
        mu[k]![j] = qsub(mu[k]![j]!, qRat)
      }
    }
    // Lovász condition: norm2[k] >= (delta - mu[k][k-1]^2) * norm2[k-1]
    const lhs = norm2[k]!
    const muPrev = mu[k]![k - 1]!
    const factor = qsub(delta, qmul(muPrev, muPrev))
    const rhs = qmul(factor, norm2[k - 1]!)
    if (qcmp(lhs, rhs) < 0) {
      const tmp = B[k]!
      B[k] = B[k - 1]!
      B[k - 1] = tmp
      recomputeGS(k - 1)
      k = Math.max(k - 1, 1)
      swaps++
    } else {
      k++
    }
  }

  const nonZero = B.filter(r => r.some(v => v !== 0n))
  nonZero.sort((a, b) => {
    const na = dotBig(a, a), nb = dotBig(b, b)
    return na < nb ? -1 : na > nb ? 1 : 0
  })
  return {basis: nonZero, swaps}
}

// --- 2. Pure internal verification (avoids metering side effects of core/check.ts) ----------------

function verifyWitnessSafe(constraints: Constraint[], witness: Record<string, number>): boolean {
  for (const c of constraints) {
    let sum = 0
    for (const [key, a] of Object.entries(c.lin)) {
      const val = key === '1' ? 1 : Object.hasOwn(witness, key) ? witness[key]! : undefined
      if (val === undefined || !Number.isSafeInteger(a) || !Number.isSafeInteger(val)) return false
      const term = a * val
      if (!Number.isSafeInteger(term) || !Number.isSafeInteger(sum + term)) return false
      sum += term
    }
    if (sum > 0) return false
  }
  return true
}

function verifyRefutationSafe(constraints: Constraint[], steps: Step[]): boolean {
  const rows: Lin[] = []
  for (let i = 0; i < steps.length; i++) {
    const s = steps[i]!
    if (s.kind === 'input') {
      if (!(Number.isInteger(s.index) && s.index >= 0 && s.index < constraints.length)) return false
      const lin = constraints[s.index]!.lin
      if (!Object.values(lin).every(c => Number.isSafeInteger(c))) return false
      rows.push(lin)
    } else if (s.kind === 'combine') {
      if (!(s.a < i && s.b < i && Number.isSafeInteger(s.ma) && Number.isSafeInteger(s.mb) && s.ma > 0 && s.mb > 0)) return false
      const out: Lin = Object.create(null)
      for (const [lin, m] of [[rows[s.a]!, s.ma], [rows[s.b]!, s.mb]] as const) {
        for (const [key, c] of Object.entries(lin)) {
          const prod = m * c
          if (!Number.isSafeInteger(prod)) return false
          const next = (out[key] ?? 0) + prod
          if (!Number.isSafeInteger(next)) return false
          out[key] = next
        }
      }
      rows.push(out)
    } else {
      const row = rows[s.of]
      if (!(row !== undefined && s.of < i && Number.isSafeInteger(s.g) && s.g > 0)) return false
      const out: Lin = Object.create(null)
      for (const [key, c] of Object.entries(row)) {
        if (key === '1') continue
        if (c % s.g !== 0) return false
        if (c !== 0) out[key] = c / s.g
      }
      out['1'] = Math.ceil((row['1'] ?? 0) / s.g)
      rows.push(out)
    }
  }
  const last = rows.at(-1)
  if (!last) return false
  for (const [key, c] of Object.entries(last)) if (key !== '1' && c !== 0) return false
  return (last['1'] ?? 0) > 0
}

function pruneSteps(steps: Step[], last: number): Step[] {
  const keep = new Set<number>()
  const stack = [last]
  while (stack.length > 0) {
    const i = stack.pop()!
    if (keep.has(i)) continue
    keep.add(i)
    const s = steps[i]!
    if (s.kind === 'combine') { stack.push(s.a, s.b) }
    else if (s.kind === 'cut') stack.push(s.of)
  }
  const order = [...keep].sort((a, b) => a - b)
  const at = new Map(order.map((old, idx) => [old, idx]))
  return order.map(old => {
    const s = steps[old]!
    if (s.kind === 'combine') return {kind: 'combine', a: at.get(s.a)!, b: at.get(s.b)!, ma: s.ma, mb: s.mb}
    if (s.kind === 'cut') return {kind: 'cut', of: at.get(s.of)!, g: s.g}
    return s
  })
}

// --- 3. Kernel-checkable StepBuilder (tracks derived rows & emits Chvátal–Gomory cuts) ------------

function linSig(lin: Lin): string {
  const ks = Object.keys(lin).filter(k => k !== '1' && lin[k] !== 0).sort()
  return ks.map(k => `${k}:${lin[k]}`).join(',')
}

function isContraLin(lin: Lin): boolean {
  for (const [k, c] of Object.entries(lin)) if (k !== '1' && c !== 0) return false
  return (lin['1'] ?? 0) > 0
}

class StepBuilder {
  steps: Step[] = []
  rows: Lin[] = []
  // Active row indices (deduplicated by variable signature, keeping largest constant)
  active: number[] = []
  private bySig = new Map<string, number>()
  contradiction = -1

  constructor(constraints: Constraint[]) {
    for (let i = 0; i < constraints.length; i++) {
      const clean: Lin = Object.create(null)
      for (const [k, c] of Object.entries(constraints[i]!.lin)) if (c !== 0) clean[k] = c
      const idx = this.pushStep({kind: 'input', index: i}, clean)
      const cutIdx = this.maybeCut(idx)
      this.registerActive(cutIdx)
      if (this.contradiction >= 0) break
    }
  }

  private pushStep(step: Step, lin: Lin): number {
    const idx = this.steps.length
    this.steps.push(step)
    this.rows.push(lin)
    if (this.contradiction < 0 && isContraLin(lin)) this.contradiction = idx
    return idx
  }

  private maybeCut(rowIdx: number): number {
    const lin = this.rows[rowIdx]!
    let g = 0n
    for (const [k, c] of Object.entries(lin)) if (k !== '1' && c !== 0) g = bgcd(g, BigInt(c))
    if (g <= 1n) return rowIdx
    const gn = Number(g)
    const cut: Lin = Object.create(null)
    for (const [k, c] of Object.entries(lin)) if (k !== '1' && c !== 0) cut[k] = c / gn
    const c0 = Math.ceil((lin['1'] ?? 0) / gn)
    if (c0 !== 0) cut['1'] = c0
    return this.pushStep({kind: 'cut', of: rowIdx, g: gn}, cut)
  }

  private registerActive(rowIdx: number): boolean {
    const lin = this.rows[rowIdx]!
    if (isContraLin(lin)) { this.contradiction = rowIdx; return true }
    const sig = linSig(lin)
    if (sig === '') return false // tautology c <= 0
    const prev = this.bySig.get(sig)
    if (prev !== undefined) {
      if ((lin['1'] ?? 0) <= (this.rows[prev]!['1'] ?? 0)) return false
      const pos = this.active.indexOf(prev)
      if (pos >= 0) this.active[pos] = rowIdx
      else this.active.push(rowIdx)
      this.bySig.set(sig, rowIdx)
      return true
    }
    this.bySig.set(sig, rowIdx)
    this.active.push(rowIdx)
    return true
  }

  activeConstraints(): Constraint[] {
    return this.active.map(r => ({lin: this.rows[r]!, label: ''}))
  }

  // Emits a valid Combine + Cut derivation from positive rational multipliers over `this.active`.
  // Returns true if a strictly stronger row or contradiction was added.
  addWeightedActiveCut(activeMults: [number, Rat][]): boolean {
    const raw: [number, Rat][] = []
    for (const [activePos, lam] of activeMults) {
      if (lam.num > 0n && activePos >= 0 && activePos < this.active.length) {
        raw.push([this.active[activePos]!, lam])
      }
    }
    return this.addWeightedRowCut(raw)
  }

  addWeightedRowCut(rowMults: [number, Rat][]): boolean {
    if (rowMults.length === 0) return false
    // Merge duplicate row indices
    const merged = new Map<number, Rat>()
    for (const [r, lam] of rowMults) {
      if (lam.num <= 0n) continue
      const prev = merged.get(r)
      merged.set(r, prev ? qadd(prev, lam) : lam)
    }
    const entries = [...merged.entries()].sort((a, b) => a[0] - b[0])
    if (entries.length === 0) return false

    let lcmDen = 1n
    for (const [, lam] of entries) lcmDen = blcm(lcmDen, lam.den)
    let weights: [number, bigint][] = entries.map(([r, lam]) => [r, lam.num * (lcmDen / lam.den)])
    let g = 0n
    for (const [, w] of weights) g = bgcd(g, w)
    if (g > 1n) weights = weights.map(([r, w]) => [r, w / g])

    for (const [r, w] of weights) {
      if (w <= 0n || w > SAFE_MAX_BIG) return false
      for (const c of Object.values(this.rows[r]!)) {
        if (babs(w * BigInt(c)) > SAFE_MAX_BIG) return false
      }
    }

    if (weights.length === 1) {
      const cutIdx = this.maybeCut(weights[0]![0])
      return this.registerActive(cutIdx)
    }

    // Greedy-cancellation accumulation order to keep all intermediate coefficients safe.
    const weighted: Map<string, bigint>[] = weights.map(([r, w]) => {
      const m = new Map<string, bigint>()
      for (const [k, c] of Object.entries(this.rows[r]!)) {
        const v = BigInt(c) * w
        if (v !== 0n) m.set(k, v)
      }
      return m
    })
    const peakOf = (m: Map<string, bigint>) => {
      let p = 0n
      for (const v of m.values()) { const a = babs(v); if (a > p) p = a }
      return p
    }
    const used = new Uint8Array(weights.length)
    let first = 0, firstPeak = -1n
    for (let i = 0; i < weights.length; i++) {
      const p = peakOf(weighted[i]!)
      if (p > firstPeak) { firstPeak = p; first = i }
    }
    const order = [first]
    used[first] = 1
    const acc = new Map<string, bigint>(weighted[first]!)
    for (let step = 1; step < weights.length; step++) {
      let bestIdx = -1, bestPeak = -1n
      for (let i = 0; i < weights.length; i++) {
        if (used[i]) continue
        let pk = 0n
        for (const [k, v] of acc) {
          const a = babs(v + (weighted[i]!.get(k) ?? 0n))
          if (a > pk) pk = a
        }
        for (const [k, v] of weighted[i]!) {
          if (acc.has(k)) continue
          const a = babs(v)
          if (a > pk) pk = a
        }
        if (bestIdx < 0 || pk < bestPeak) { bestIdx = i; bestPeak = pk }
      }
      if (bestIdx < 0 || bestPeak > SAFE_MAX_BIG) return false
      used[bestIdx] = 1
      order.push(bestIdx)
      for (const [k, v] of weighted[bestIdx]!) {
        const s = (acc.get(k) ?? 0n) + v
        if (s === 0n) acc.delete(k)
        else acc.set(k, s)
      }
    }

    // Check if the resulting cut would actually be new/tighter or a contradiction before emitting steps!
    let gVar = 0n
    for (const [k, v] of acc) if (k !== '1' && v !== 0n) gVar = bgcd(gVar, v)
    const finalLin: Lin = Object.create(null)
    if (gVar > 1n) {
      for (const [k, v] of acc) if (k !== '1' && v !== 0n) finalLin[k] = Number(v / gVar)
      const c0 = acc.get('1') ?? 0n
      const cutC = c0 >= 0n ? (c0 + gVar - 1n) / gVar : -((-c0) / gVar)
      if (cutC !== 0n) finalLin['1'] = Number(cutC)
    } else {
      for (const [k, v] of acc) if (v !== 0n) finalLin[k] = Number(v)
    }
    if (!isContraLin(finalLin)) {
      const sig = linSig(finalLin)
      if (sig === '') return false
      const prev = this.bySig.get(sig)
      if (prev !== undefined && (finalLin['1'] ?? 0) <= (this.rows[prev]!['1'] ?? 0)) return false
    }

    // Emit Combine steps and final Cut
    const combineTwo = (a: number, ma: number, b: number, mb: number): number => {
      const out: Lin = Object.create(null)
      for (const [k, c] of Object.entries(this.rows[a]!)) {
        const v = c * ma
        if (v !== 0) out[k] = v
      }
      for (const [k, c] of Object.entries(this.rows[b]!)) {
        const v = (out[k] ?? 0) + c * mb
        if (v === 0) delete out[k]
        else out[k] = v
      }
      return this.pushStep({kind: 'combine', a, b, ma, mb}, out)
    }

    const [r0, w0] = weights[order[0]!]!
    const [r1, w1] = weights[order[1]!]!
    let cur = combineTwo(r0, Number(w0), r1, Number(w1))
    for (let t = 2; t < order.length; t++) {
      const [rt, wt] = weights[order[t]!]!
      cur = combineTwo(cur, 1, rt, Number(wt))
    }
    const cutIdx = this.maybeCut(cur)
    return this.registerActive(cutIdx)
  }

  // Modular sub-row cuts: when all variable coeffs except one share gcd g > 1 and that variable has
  // a single-variable bound in `this.active`, combining them makes every variable divisible by g!
  addModularCuts(): number {
    // Collect tightest single-variable lower and upper bounds in active rows.
    const loBound = new Map<string, number>() // rowIdx of -x + L <= 0
    const hiBound = new Map<string, number>() // rowIdx of +x - U <= 0
    for (const r of this.active) {
      const lin = this.rows[r]!
      const ks = Object.keys(lin).filter(k => k !== '1' && lin[k] !== 0)
      if (ks.length !== 1) continue
      const x = ks[0]!, c = lin[x]!
      if (c === -1) loBound.set(x, r)
      else if (c === 1) hiBound.set(x, r)
    }
    let added = 0
    const snapshot = [...this.active]
    for (const r of snapshot) {
      if (this.contradiction >= 0) break
      const lin = this.rows[r]!
      const entries = Object.entries(lin).filter(([k, c]) => k !== '1' && c !== 0)
      if (entries.length < 2 || entries.length > 8) continue
      for (let skip = 0; skip < entries.length; skip++) {
        let g = 0n
        for (let j = 0; j < entries.length; j++) if (j !== skip) g = bgcd(g, BigInt(entries[j]![1]))
        if (g <= 1n) continue
        const [v, cv] = entries[skip]!
        const rem = ((BigInt(cv) % g) + g) % g
        if (rem === 0n) continue
        const loR = loBound.get(v)
        if (loR !== undefined) {
          if (this.addWeightedRowCut([[r, Q1], [loR, q(rem)]])) added++
          if (this.contradiction >= 0) return added
        }
        const hiR = hiBound.get(v)
        if (hiR !== undefined) {
          if (this.addWeightedRowCut([[r, Q1], [hiR, q(g - rem)]])) added++
          if (this.contradiction >= 0) return added
        }
      }
    }
    return added
  }

  // Exact Gomory fractional cuts from a fractional LP vertex x*:
  // Finds n linearly independent tight rows A_B x* = -c_B, inverts A_B in exact BigRat, and for each
  // fractional coordinate x*_i emits the fractional-part Chvátal cut Σ {u_t} (a_{B_t}·x + c_{B_t}) <= 0.
  addGomoryVertexCuts(varNames: string[], xStar: Record<string, Rat>): number {
    const n = varNames.length
    if (n === 0 || n > 24) return 0
    const getRat = (m: Record<string, Rat>, nm: string): Rat => (Object.hasOwn(m, nm) ? m[nm]! : Q0)
    const getNum = (m: Lin, nm: string): number => (Object.hasOwn(m, nm) ? m[nm]! : 0)
    const anyFrac = varNames.some(nm => getRat(xStar, nm).den !== 1n)
    if (!anyFrac) return 0

    // Collect active rows tight at x*
    const tight: number[] = []
    for (const r of this.active) {
      const lin = this.rows[r]!
      let val = q(getNum(lin, '1'))
      for (const [k, c] of Object.entries(lin)) if (k !== '1' && c !== 0) val = qadd(val, qmul(q(c), getRat(xStar, k)))
      if (val.num === 0n) tight.push(r)
    }
    if (tight.length < n) return 0

    // Select n linearly independent tight rows and invert A_B simultaneously via Gauss–Jordan.
    const basisRows: number[] = []
    const aug: Rat[][] = [] // each row has n entries of A_B + n entries of identity (filled once basis chosen)
    // First select n independent rows by incremental elimination
    const ech: Rat[][] = []
    const pivCol: number[] = []
    for (const r of tight) {
      if (basisRows.length === n) break
      const lin = this.rows[r]!
      const vec: Rat[] = varNames.map(nm => q(getNum(lin, nm)))
      const work = [...vec]
      for (let i = 0; i < ech.length; i++) {
        const pc = pivCol[i]!, f = work[pc]!
        if (f.num === 0n) continue
        for (let j = pc; j < n; j++) work[j] = qsub(work[j]!, qmul(f, ech[i]![j]!))
      }
      const p = work.findIndex(v => v.num !== 0n)
      if (p < 0) continue
      const pv = work[p]!
      for (let j = p; j < n; j++) work[j] = qdiv(work[j]!, pv)
      ech.push(work); pivCol.push(p); basisRows.push(r)
    }
    if (basisRows.length < n) return 0

    // Invert A_B (n x n) in exact BigRat
    for (let i = 0; i < n; i++) {
      const lin = this.rows[basisRows[i]!]!
      const row: Rat[] = Array.from({length: 2 * n}, () => Q0)
      for (let j = 0; j < n; j++) row[j] = q(getNum(lin, varNames[j]!))
      row[n + i] = Q1
      aug.push(row)
    }
    for (let c = 0; c < n; c++) {
      let piv = -1
      for (let i = c; i < n; i++) if (aug[i]![c]!.num !== 0n) { piv = i; break }
      if (piv < 0) return 0
      if (piv !== c) { const tmp = aug[c]!; aug[c] = aug[piv]!; aug[piv] = tmp }
      const pv = aug[c]![c]!
      for (let j = c; j < 2 * n; j++) aug[c]![j] = qdiv(aug[c]![j]!, pv)
      for (let i = 0; i < n; i++) {
        if (i === c) continue
        const f = aug[i]![c]!
        if (f.num === 0n) continue
        for (let j = c; j < 2 * n; j++) aug[i]![j] = qsub(aug[i]![j]!, qmul(f, aug[c]![j]!))
      }
    }

    // Row i of A_B^{-1} is aug[i][n .. 2n-1]. Wait: A_B^{-1} * A_B = I, so row i of A_B^{-1} satisfies
    // Σ_t u_t * a_{B_t} = e_i!
    let added = 0
    for (let i = 0; i < n; i++) {
      if (this.contradiction >= 0) break
      const xi = getRat(xStar, varNames[i]!)
      if (xi.den === 1n) continue
      // Try both +u and -u (for multiplier k=1) to generate fractional cuts from both sides.
      for (const sign of [1n, -1n] as const) {
        const mults: [number, Rat][] = []
        for (let t = 0; t < n; t++) {
          const u = sign === 1n ? aug[i]![n + t]! : qneg(aug[i]![n + t]!)
          const frac = qsub(u, q(qfloor(u)))
          if (frac.num > 0n) mults.push([basisRows[t]!, frac])
        }
        if (mults.length > 0 && this.addWeightedRowCut(mults)) added++
        if (this.contradiction >= 0) return added
      }
    }
    return added
  }

  prunedRefutation(): Step[] | undefined {
    if (this.contradiction < 0) return undefined
    return pruneSteps(this.steps, this.contradiction)
  }
}

// --- 4. Candidate Witness Rounding (nearest-integer + 1-step & LLL-direction rounding) ------------

function tryRoundWitness(
  constraints: Constraint[],
  varNames: string[],
  points: Record<string, Rat>[],
  directions: bigint[][],
): Record<string, number> | undefined {
  const toSafe = (x: bigint): number | undefined => (babs(x) <= SAFE_MAX_BIG ? Number(x) : undefined)
  const testCandidate = (pt: Record<string, number>): Record<string, number> | undefined =>
    verifyWitnessSafe(constraints, pt) ? pt : undefined

  for (const rpt of points) {
    // 1. Exact integer check, nearest-round, floor, ceil
    for (const mode of [0, 1, 2] as const) {
      const cand: Record<string, number> = Object.create(null)
      let ok = true
      for (const nm of varNames) {
        const v = Object.hasOwn(rpt, nm) ? rpt[nm]! : Q0
        const iv = mode === 0 ? qround(v) : mode === 1 ? qfloor(v) : qceil(v)
        const sv = toSafe(iv)
        if (sv === undefined) { ok = false; break }
        cand[nm] = sv
      }
      if (ok && testCandidate(cand)) return cand
    }

    // 2. For small dimension, try +/- 1 perturbations around nearest-rounded point
    if (varNames.length <= 12) {
      const base: Record<string, number> = Object.create(null)
      let ok = true
      for (const nm of varNames) {
        const sv = toSafe(qround(Object.hasOwn(rpt, nm) ? rpt[nm]! : Q0))
        if (sv === undefined) { ok = false; break }
        base[nm] = sv
      }
      if (ok) {
        for (const nm of varNames) {
          for (const d of [-1, 1]) {
            const c: Record<string, number> = Object.assign(Object.create(null), base)
            c[nm] = base[nm]! + d
            if (testCandidate(c)) return c
          }
        }
        // Try shifting along small LLL lattice vectors
        for (const dir of directions.slice(0, 6)) {
          for (const step of [-1, 1]) {
            const c: Record<string, number> = Object.assign(Object.create(null), base)
            let safe = true
            for (let j = 0; j < varNames.length; j++) {
              const nv = BigInt(c[varNames[j]!]!) + BigInt(step) * dir[j]!
              const sv = toSafe(nv)
              if (sv === undefined) { safe = false; break }
              c[varNames[j]!] = sv
            }
            if (safe && testCandidate(c)) return c
          }
        }
      }
    }
  }
  return undefined
}

// --- 5. Polytope Thin-Direction Discovery via Exact LLL Reduction ---------------------------------

function normalizeDirVec(v: bigint[]): bigint[] | undefined {
  let g = 0n
  for (const x of v) g = bgcd(g, x)
  if (g === 0n) return undefined
  const out = v.map(x => x / g)
  // Canonicalize sign so first nonzero entry is positive
  for (const x of out) {
    if (x < 0n) return out.map(y => -y)
    if (x > 0n) return out
  }
  return undefined
}

function buildLllCandidateDirections(
  varNames: string[],
  constraints: Constraint[],
  basePoint: Record<string, Rat>,
  samplePoints: Record<string, Rat>[],
): {dirs: bigint[][], swaps: number} {
  const n = varNames.length
  const seen = new Set<string>()
  const dirs: bigint[][] = []
  const pushDir = (raw: bigint[]) => {
    const norm = normalizeDirVec(raw)
    if (!norm) return
    if (norm.some(x => babs(x) > 1_000_000n)) return
    const key = norm.join(',')
    if (!seen.has(key)) { seen.add(key); dirs.push(norm) }
  }

  // Construct chord vectors v_s = p_s - basePoint for LLL shape lattice.
  const chords: bigint[][] = []
  const SCALE = 256n
  for (const pt of samplePoints) {
    const ch: bigint[] = []
    let any = false
    for (const nm of varNames) {
      const diff = qsub(pt[nm] ?? Q0, basePoint[nm] ?? Q0)
      const scaled = qround(qmul(diff, q(SCALE)))
      if (scaled !== 0n) any = true
      ch.push(scaled)
    }
    if (any) chords.push(ch)
  }

  let swaps = 0
  if (n >= 2 && n <= 20 && chords.length > 0) {
    // Dual shape lattice: row i = [chord_0[i], ..., chord_{s-1}[i], e_i]
    // Any integer combination Σ d_i * row_i has norm^2 = Σ_s (chord_s · d)^2 + ||d||^2.
    const s = chords.length
    const lattice: bigint[][] = Array.from({length: n}, (_, i) => {
      const row: bigint[] = Array.from({length: s + n}, () => 0n)
      for (let t = 0; t < s; t++) row[t] = chords[t]![i]!
      row[s + i] = 1n
      return row
    })
    const red = lllReduce(lattice)
    swaps += red.swaps
    for (const row of red.basis) {
      pushDir(row.slice(s))
    }
  }

  // Also include constraint normals (especially non-unit / equality normals) and unit directions!
  for (const c of constraints) {
    const vec = varNames.map(nm => BigInt(c.lin[nm] ?? 0))
    if (vec.some(v => v !== 0n)) pushDir(vec)
  }
  for (let i = 0; i < n; i++) {
    const u = Array.from({length: n}, (_, j) => (i === j ? 1n : 0n))
    pushDir(u)
  }

  return {dirs, swaps}
}

export function findThinDirection(
  constraints: Constraint[],
  pointHint?: Record<string, Rat>,
  maxOptPivots = 2_000,
): {thin?: ThinDirection, witness?: Record<string, number>, swaps: number} {
  const varSet = new Set<string>()
  for (const c of constraints) for (const [k, v] of Object.entries(c.lin)) if (k !== '1' && v !== 0) varSet.add(k)
  const varNames = [...varSet].sort()
  const n = varNames.length
  if (n === 0) return {swaps: 0}

  let basePt = pointHint
  if (!basePt) {
    const lp = solveFacialLP(constraints)
    if (lp.kind !== 'sat') return {swaps: 0}
    basePt = lp.rational
  }

  const samples: Record<string, Rat>[] = [basePt]
  for (const nm of varNames) {
    for (const sign of [1n, -1n] as const) {
      const opt = optimizeLinearExact(constraints, {[nm]: sign}, maxOptPivots)
      if (opt.kind === 'optimal') samples.push(opt.primal)
    }
  }

  const {dirs, swaps} = buildLllCandidateDirections(varNames, constraints, basePt, samples)
  const w = tryRoundWitness(constraints, varNames, samples, dirs)
  if (w) return {witness: w, swaps}

  let best: ThinDirection | undefined
  let bestNorm1 = Infinity
  let bestFrac = false

  for (const dir of dirs) {
    const objPos: Record<string, bigint> = Object.create(null)
    const objNeg: Record<string, bigint> = Object.create(null)
    const dirMap: Record<string, number> = Object.create(null)
    let norm1 = 0
    for (let j = 0; j < n; j++) {
      const dj = dir[j]!
      if (dj !== 0n) {
        const nm = varNames[j]!
        objPos[nm] = dj
        objNeg[nm] = -dj
        dirMap[nm] = Number(dj)
        norm1 += Number(babs(dj))
      }
    }
    const maxOpt = optimizeLinearExact(constraints, objPos, maxOptPivots)
    const minOpt = optimizeLinearExact(constraints, objNeg, maxOptPivots)
    if (maxOpt.kind !== 'optimal' || minOpt.kind !== 'optimal') continue
    const maxVal = maxOpt.value
    const minVal = qneg(minOpt.value)
    const loInt = qceil(minVal), hiInt = qfloor(maxVal)
    const slices = hiInt - loInt + 1n
    // Skip exact integer equality hyperplanes (width 0 and already integer)
    if (qcmp(minVal, maxVal) === 0 && minVal.den === 1n) continue
    let dotPt = Q0
    for (const [nm, c] of Object.entries(dirMap)) dotPt = qadd(dotPt, qmul(q(c), Object.hasOwn(basePt, nm) ? basePt[nm]! : Q0))
    const isFrac = dotPt.den !== 1n
    const splitBig = isFrac ? qfloor(dotPt) : (loInt + hiInt >= 0n ? (loInt + hiInt) / 2n : -((-(loInt + hiInt) + 1n) / 2n))
    const clamped = splitBig < loInt ? loInt : (splitBig >= hiInt && hiInt > loInt ? hiInt - 1n : splitBig)
    if (babs(clamped) > SAFE_MAX_BIG) continue
    const cand: ThinDirection = {direction: dirMap, minVal, maxVal, intSlices: slices, splitAt: Number(clamped)}
    const better = !best
      || slices < best.intSlices
      || (slices === best.intSlices && isFrac && !bestFrac)
      || (slices === best.intSlices && isFrac === bestFrac && norm1 < bestNorm1)
    if (better) { best = cand; bestNorm1 = norm1; bestFrac = isFrac }
  }

  return {thin: best, swaps}
}

// --- 6. Cutting-Plane Closure + Thin-Direction Branch-and-Cut Solver ------------------------------

type CutClosureResult =
  | {kind: 'refuted', steps: Step[]}
  | {kind: 'sat', witness: Record<string, number>}
  | {kind: 'open', builder: StepBuilder, basePt: Record<string, Rat>, thin?: ThinDirection}

function runLllCutClosure(
  constraints: Constraint[],
  varNames: string[],
  opts: {maxCutRounds: number, maxOptPivots: number, more?: () => boolean},
  stats: LllStats,
): CutClosureResult {
  const builder = new StepBuilder(constraints)
  if (builder.contradiction >= 0) {
    const steps = builder.prunedRefutation()!
    if (verifyRefutationSafe(constraints, steps)) return {kind: 'refuted', steps}
  }

  let lastBasePt: Record<string, Rat> | undefined
  let lastThin: ThinDirection | undefined

  for (let round = 0; round < opts.maxCutRounds; round++) {
    if (opts.more && !opts.more()) break
    stats.cutRounds++
    const activeCs = builder.activeConstraints()
    const lp = solveFacialLP(activeCs, {maxPivots: opts.maxOptPivots * 2, more: opts.more})
    if (lp.kind === 'refuted') {
      // Lift active Farkas core directly into builder steps!
      builder.addWeightedActiveCut(lp.core.multipliers)
      if (builder.contradiction >= 0) {
        const steps = builder.prunedRefutation()!
        if (verifyRefutationSafe(constraints, steps)) return {kind: 'refuted', steps}
      }
      break
    }
    if (lp.kind !== 'sat') break
    lastBasePt = lp.rational

    let cutsAdded = 0
    const samples: Record<string, Rat>[] = [lp.rational]

    // Step A: Optimize unit directions ±e_i -> collect extreme points + emit bound cuts!
    for (const nm of varNames) {
      if (opts.more && !opts.more()) break
      for (const sign of [1n, -1n] as const) {
        const unitObj: Record<string, bigint> = Object.create(null)
        unitObj[nm] = sign
        const opt = optimizeLinearExact(activeCs, unitObj, opts.maxOptPivots)
        if (opt.kind === 'infeasible') {
          builder.addWeightedActiveCut(opt.core.multipliers)
          if (builder.contradiction >= 0) {
            const steps = builder.prunedRefutation()!
            if (verifyRefutationSafe(constraints, steps)) return {kind: 'refuted', steps}
          }
          continue
        }
        if (opt.kind === 'optimal') {
          samples.push(opt.primal)
          if (opt.value.den !== 1n || opt.dual.length > 0) {
            if (builder.addWeightedActiveCut(opt.dual)) { cutsAdded++; stats.cutsEmitted++ }
            if (builder.contradiction >= 0) {
              const steps = builder.prunedRefutation()!
              if (verifyRefutationSafe(constraints, steps)) return {kind: 'refuted', steps}
            }
          }
        }
      }
    }

    // Step B: Build LLL shape lattice from chords & find thin integer directions!
    const {dirs, swaps} = buildLllCandidateDirections(varNames, activeCs, lp.rational, samples)
    stats.lllSwaps += swaps

    // Quick witness check on all collected extreme points + LLL-guided rounding!
    const w = tryRoundWitness(constraints, varNames, samples, dirs)
    if (w) return {kind: 'sat', witness: w}

    // Step C: Evaluate LLL thin directions (emit Chvátal cuts & check for empty slab!)
    let bestThin: ThinDirection | undefined
    let bestNorm1 = Infinity
    let bestFrac = false
    const maxEvalDirs = Math.min(dirs.length, Math.max(12, varNames.length * 3))
    for (let di = 0; di < maxEvalDirs; di++) {
      if (opts.more && !opts.more()) break
      const dir = dirs[di]!
      const objPos: Record<string, bigint> = Object.create(null)
      const objNeg: Record<string, bigint> = Object.create(null)
      const dirMap: Record<string, number> = Object.create(null)
      let norm1 = 0
      for (let j = 0; j < varNames.length; j++) {
        const dj = dir[j]!
        if (dj !== 0n) {
          const nm = varNames[j]!
          objPos[nm] = dj; objNeg[nm] = -dj; dirMap[nm] = Number(dj)
          norm1 += Number(babs(dj))
        }
      }
      const maxOpt = optimizeLinearExact(activeCs, objPos, opts.maxOptPivots)
      if (maxOpt.kind === 'infeasible') {
        builder.addWeightedActiveCut(maxOpt.core.multipliers)
        if (builder.contradiction >= 0) {
          const steps = builder.prunedRefutation()!
          if (verifyRefutationSafe(constraints, steps)) return {kind: 'refuted', steps}
        }
        continue
      }
      const minOpt = optimizeLinearExact(activeCs, objNeg, opts.maxOptPivots)
      if (minOpt.kind === 'infeasible') {
        builder.addWeightedActiveCut(minOpt.core.multipliers)
        if (builder.contradiction >= 0) {
          const steps = builder.prunedRefutation()!
          if (verifyRefutationSafe(constraints, steps)) return {kind: 'refuted', steps}
        }
        continue
      }
      if (maxOpt.kind !== 'optimal' || minOpt.kind !== 'optimal') continue
      samples.push(maxOpt.primal, minOpt.primal)
      const w2 = tryRoundWitness(constraints, varNames, [maxOpt.primal, minOpt.primal], [])
      if (w2) return {kind: 'sat', witness: w2}

      const maxVal = maxOpt.value, minVal = qneg(minOpt.value)
      const loInt = qceil(minVal), hiInt = qfloor(maxVal)
      // Emit Chvátal cuts for fractional bounds (and ALWAYS when slab is empty: loInt > hiInt!)
      if (maxVal.den !== 1n || loInt > hiInt) {
        if (builder.addWeightedActiveCut(maxOpt.dual)) { cutsAdded++; stats.cutsEmitted++ }
      }
      if (minVal.den !== 1n || loInt > hiInt) {
        if (builder.addWeightedActiveCut(minOpt.dual)) { cutsAdded++; stats.cutsEmitted++ }
      }
      // If empty slab loInt > hiInt, combine the two derived opposite rows directly!
      if (loInt > hiInt) {
        const posSig = linSig(dirMap)
        const negMap: Lin = Object.create(null)
        for (const [nm, c] of Object.entries(dirMap)) negMap[nm] = -c
        const negSig = linSig(negMap)
        const rPos = builder.active.find(r => linSig(builder.rows[r]!) === posSig)
        const rNeg = builder.active.find(r => linSig(builder.rows[r]!) === negSig)
        if (rPos !== undefined && rNeg !== undefined) {
          builder.addWeightedRowCut([[rPos, Q1], [rNeg, Q1]])
        }
      }
      if (builder.contradiction >= 0) {
        const steps = builder.prunedRefutation()!
        if (verifyRefutationSafe(constraints, steps)) return {kind: 'refuted', steps}
      }

      if (qcmp(minVal, maxVal) === 0 && minVal.den === 1n) continue
      const slices = hiInt - loInt + 1n
      let dotPt = Q0
      for (const [nm, c] of Object.entries(dirMap)) dotPt = qadd(dotPt, qmul(q(c), Object.hasOwn(lp.rational, nm) ? lp.rational[nm]! : Q0))
      const isFrac = dotPt.den !== 1n
      const splitBig = isFrac ? qfloor(dotPt) : (loInt + hiInt >= 0n ? (loInt + hiInt) / 2n : -((-(loInt + hiInt) + 1n) / 2n))
      const clamped = splitBig < loInt ? loInt : (splitBig >= hiInt && hiInt > loInt ? hiInt - 1n : splitBig)
      if (babs(clamped) <= SAFE_MAX_BIG) {
        const cand: ThinDirection = {direction: dirMap, minVal, maxVal, intSlices: slices, splitAt: Number(clamped)}
        const better = !bestThin
          || slices < bestThin.intSlices
          || (slices === bestThin.intSlices && isFrac && !bestFrac)
          || (slices === bestThin.intSlices && isFrac === bestFrac && norm1 < bestNorm1)
        if (better) { bestThin = cand; bestNorm1 = norm1; bestFrac = isFrac }
      }
    }
    lastThin = bestThin

    // Step D: Modular sub-row cuts + exact Gomory fractional cuts on collected fractional vertices!
    const modAdded = builder.addModularCuts()
    cutsAdded += modAdded; stats.cutsEmitted += modAdded
    if (builder.contradiction >= 0) {
      const steps = builder.prunedRefutation()!
      if (verifyRefutationSafe(constraints, steps)) return {kind: 'refuted', steps}
    }

    for (const pt of samples.slice(0, 6)) {
      const gAdded = builder.addGomoryVertexCuts(varNames, pt)
      cutsAdded += gAdded; stats.cutsEmitted += gAdded
      if (builder.contradiction >= 0) {
        const steps = builder.prunedRefutation()!
        if (verifyRefutationSafe(constraints, steps)) return {kind: 'refuted', steps}
      }
    }

    if (cutsAdded === 0) break
  }

  return {kind: 'open', builder, basePt: lastBasePt ?? Object.create(null), thin: lastThin}
}

function makeSplitAtom(thin: ThinDirection): Lin {
  const atom: Lin = Object.create(null)
  for (const [k, c] of Object.entries(thin.direction)) if (c !== 0) atom[k] = c
  if (thin.splitAt !== 0) atom['1'] = -thin.splitAt
  return atom
}

function negateAtom(atom: Lin): Lin {
  // not (atom <= 0) over ℤ is 1 - atom <= 0
  const out: Lin = Object.create(null)
  for (const [k, c] of Object.entries(atom)) if (k !== '1' && c !== 0) out[k] = -c
  const c0 = 1 - (atom['1'] ?? 0)
  if (c0 !== 0) out['1'] = c0
  return out
}

// Full Tier-3 LLL thin-direction Branch-and-Cut solver (returns flat Step[], split-tree proof, or SAT witness).
export function solveLllBranch(constraints: Constraint[], opts: LllBranchOptions = {}): LllBranchVerdict {
  const maxCutRounds = opts.maxCutRounds ?? 8
  const maxBranchNodes = opts.maxBranchNodes ?? 64
  const maxDepth = opts.maxDepth ?? 16
  const maxOptPivots = opts.maxOptPivots ?? 2_000
  const stats: LllStats = {lllSwaps: 0, cutRounds: 0, cutsEmitted: 0, branchNodes: 0}

  const varSet = new Set<string>()
  for (const c of constraints) {
    for (const [k, v] of Object.entries(c.lin)) {
      if (!Number.isSafeInteger(v)) return {kind: 'unknown', stats}
      if (k !== '1' && v !== 0) varSet.add(k)
    }
  }
  const varNames = [...varSet].sort()

  const go = (
    curConstraints: Constraint[],
    depth: number,
  ): {kind: 'refuted', tree: LllSplitTree} | {kind: 'sat', witness: Record<string, number>} | {kind: 'unknown', thin?: ThinDirection, pt?: Record<string, Rat>} => {
    if (opts.more && !opts.more()) return {kind: 'unknown'}
    if (++stats.branchNodes > maxBranchNodes) return {kind: 'unknown'}

    const cutBudget = depth === 0 ? maxCutRounds : Math.min(4, maxCutRounds)
    const closed = runLllCutClosure(curConstraints, varNames, {maxCutRounds: cutBudget, maxOptPivots, more: opts.more}, stats)
    if (closed.kind === 'refuted') return {kind: 'refuted', tree: {kind: 'leaf', steps: closed.steps}}
    if (closed.kind === 'sat') {
      if (verifyWitnessSafe(constraints, closed.witness)) return {kind: 'sat', witness: closed.witness}
      return {kind: 'unknown'}
    }

    if (depth >= maxDepth) return {kind: 'unknown', thin: closed.thin, pt: closed.basePt}
    const thin = closed.thin
    if (!thin) return {kind: 'unknown', pt: closed.basePt}
    if (depth === 0 && !stats.thinDirection) stats.thinDirection = thin.direction

    const atom = makeSplitAtom(thin)
    const neg = negateAtom(atom)

    const yesCs: Constraint[] = [...curConstraints, {lin: atom, label: 'lll-yes'}]
    const yesRes = go(yesCs, depth + 1)
    if (yesRes.kind === 'sat') return yesRes
    if (yesRes.kind === 'unknown') return {kind: 'unknown', thin, pt: closed.basePt}

    const noCs: Constraint[] = [...curConstraints, {lin: neg, label: 'lll-no'}]
    const noRes = go(noCs, depth + 1)
    if (noRes.kind === 'sat') return noRes
    if (noRes.kind === 'unknown') return {kind: 'unknown', thin, pt: closed.basePt}

    return {kind: 'refuted', tree: {kind: 'split', atom, yes: yesRes.tree, no: noRes.tree}}
  }

  const res = go(constraints, 0)
  if (res.kind === 'sat') return {kind: 'sat', witness: res.witness, stats}
  if (res.kind === 'refuted') {
    if (res.tree.kind === 'leaf') return {kind: 'refuted', steps: res.tree.steps, stats}
    return {kind: 'split-refuted', tree: res.tree, stats}
  }
  const ptNum: Record<string, number> | undefined = res.pt
    ? Object.fromEntries(Object.entries(res.pt).map(([k, r]) => [k, Number(r.num) / Number(r.den)]))
    : undefined
  return {kind: 'unknown', thinDirection: res.thin, point: ptNum, stats}
}

// Independently verifies an LllSplitTree using the exact safe-int refutation checker on every leaf!
export function checkLllSplitTree(
  constraints: Constraint[],
  tree: LllSplitTree,
  checker: (cs: Constraint[], steps: Step[], integral: boolean) => boolean,
): boolean {
  if (tree.kind === 'leaf') return checker(constraints, tree.steps, true)
  const atom = tree.atom
  if (!Object.values(atom).every(c => Number.isSafeInteger(c))) return false
  const neg = negateAtom(atom)
  if (!Object.values(neg).every(c => Number.isSafeInteger(c))) return false
  const yesOk = checkLllSplitTree([...constraints, {lin: atom, label: ''}], tree.yes, checker)
  if (!yesOk) return false
  return checkLllSplitTree([...constraints, {lin: neg, label: ''}], tree.no, checker)
}

// Surgical fallback hook for core/solver.ts `solve(..., integral = true)` on inexact integer shadows.
// Returns a flat kernel-checked `refuted` (`Step[]`) or verified `sat` witness, or `undefined` to stay `unknown`.
export function lllFallbackSolve(
  constraints: Constraint[],
  more?: () => boolean,
): Extract<Verdict, {kind: 'refuted' | 'sat'}> | undefined {
  if (more && !more()) return undefined
  // Keep surgical fallback tightly bounded so solve() stays fast on large/polynomial CDCL leaves.
  // Note: solve() can only accept flat Step[] refutations (depth 0 cuts) or verified sat witnesses,
  // never split-refuted trees — so deep branching here wastes exact-BigRat LP pivots.
  const varSet = new Set<string>()
  let maxAbs = 0
  for (const c of constraints) {
    for (const [k, v] of Object.entries(c.lin)) {
      if (!Number.isSafeInteger(v)) return undefined
      const av = Math.abs(v)
      if (av > maxAbs) maxAbs = av
      if (k !== '1' && v !== 0) {
        if (k.includes('*') || k.includes('[')) return undefined
        varSet.add(k)
      }
    }
  }
  if (varSet.size === 0 || varSet.size > 8 || constraints.length > 48 || maxAbs > 100_000) return undefined

  const res = solveLllBranch(constraints, {
    maxCutRounds: 4,
    maxBranchNodes: 6,
    maxDepth: 3,
    maxOptPivots: 400,
    more,
  })
  if (res.kind === 'refuted' && verifyRefutationSafe(constraints, res.steps)) {
    return {kind: 'refuted', steps: res.steps}
  }
  if (res.kind === 'sat' && verifyWitnessSafe(constraints, res.witness)) {
    return {kind: 'sat', witness: res.witness}
  }
  return undefined
}
