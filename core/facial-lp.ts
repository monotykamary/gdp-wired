// Tier 2 — Exact Facial-Reduction / Homogeneous Self-Dual Sparse Farkas LP Fallback.
//
// Untrusted rational LP & sparse Farkas infeasibility engine over exact BigRat / QDelta:
//   1. Exact GCD content normalization & extremal-price pivot scoring (controlled rational bit-length).
//   2. Iterative exact facial reduction: explicit opposite-pair detection + strict-interior probe
//      (homogeneous self-dual exposing face detection) + Gaussian face elimination preserving
//      exact non-negative provenance multipliers back to the original input rows.
//   3. Exact BigRat + infinitesimal QDelta dual Simplex with Tier-1 deterministic-seeded
//      Random-Facet / Random-Edge pivot fallback for cycling/stall resistance.
//   4. Exact Carathéodory sparsification to minimal linearly-independent Farkas support (<= n + 1).
//   5. Direct emission of kernel-verifiable Step[] (safe-int) and BigStep[] (arbitrary-precision,
//      e.g. decimal(0..38) finance/trading systems) checked by unmodified core/check.ts.
//   6. Exact rational LP optimizer (`optimizeLinearExact`) returning exact optimum, primal vertex,
//      and sparse dual Farkas/Chvátal–Gomory multipliers (reused by Tier 3 LLL branching).

import {type Rat, Q0, Q1, bgcd, q, qadd, qcmp, qdiv, qmul, qneg, qnum, qsub} from './q.ts'
import type {BigConstraint, BigStep, Constraint, Lin, Step} from './solver.ts'

export type FarkasCore = {
  rows: number[]
  multipliers: [number, Rat][]
}

export type FacialLpStats = {
  faceRounds: number
  pivots: number
  eliminatedVars: number
  supportSize: number
  maxMultiplierBits: number
}

export type FacialLpOptions = {
  maxPivots?: number
  maxFaceRounds?: number
  blandThreshold?: number
  more?: () => boolean
}

export type FacialLpVerdict =
  | {kind: 'refuted', steps: Step[], core: FarkasCore, stats: FacialLpStats}
  | {kind: 'sat', witness: Record<string, number>, rational: Record<string, Rat>, stats: FacialLpStats}
  | {kind: 'unknown', core?: FarkasCore, stats: FacialLpStats}

export type BigFacialLpVerdict =
  | {kind: 'refuted', steps: BigStep[], core: FarkasCore, stats: FacialLpStats}
  | {kind: 'sat', witness: Record<string, bigint>, rational: Record<string, Rat>, stats: FacialLpStats}
  | {kind: 'unknown', core?: FarkasCore, stats: FacialLpStats}

export type ExactOptResult =
  | {kind: 'optimal', value: Rat, dual: [number, Rat][], primal: Record<string, Rat>, pivots: number}
  | {kind: 'infeasible', core: FarkasCore, pivots: number}
  | {kind: 'unbounded', pivots: number}
  | {kind: 'unknown', pivots: number}

const SAFE_MAX_BIG = BigInt(Number.MAX_SAFE_INTEGER)
const Q_NEG1: Rat = {num: -1n, den: 1n}
const Q2: Rat = {num: 2n, den: 1n}

function babs(x: bigint): bigint { return x < 0n ? -x : x }
function blcm(a: bigint, b: bigint): bigint {
  a = babs(a); b = babs(b)
  if (a === 0n || b === 0n) return 0n
  return (a / bgcd(a, b)) * b
}
function bitLen(x: bigint): number {
  const a = babs(x)
  return a === 0n ? 0 : a.toString(2).length
}
function qabs(a: Rat): Rat { return a.num < 0n ? {num: -a.num, den: a.den} : a }
function qfloor(a: Rat): bigint {
  return a.num >= 0n ? a.num / a.den : -((-a.num + a.den - 1n) / a.den)
}
function mix32(h: number, x: number): number {
  h ^= x | 0
  h = Math.imul(h, 0x9e3779b1)
  return (h ^ (h >>> 15)) >>> 0
}
function nextRand(rng: {s: number}): number {
  let x = rng.s | 0
  x ^= x << 13
  x ^= x >>> 17
  x ^= x << 5
  rng.s = x === 0 ? 0x6d2b79f5 : x >>> 0
  return rng.s
}

// --- Exact infinitesimal rational QDelta = val + eps * δ (δ > 0 arbitrarily small) ----------------

type QDelta = {val: Rat, eps: Rat}
const QD0: QDelta = {val: Q0, eps: Q0}
const qdAdd = (a: QDelta, b: QDelta): QDelta => ({val: qadd(a.val, b.val), eps: qadd(a.eps, b.eps)})
const qdSub = (a: QDelta, b: QDelta): QDelta => ({val: qsub(a.val, b.val), eps: qsub(a.eps, b.eps)})
const qdScale = (a: QDelta, f: Rat): QDelta => ({val: qmul(a.val, f), eps: qmul(a.eps, f)})
const qdCmp = (a: QDelta, b: QDelta): number => {
  const c = qcmp(a.val, b.val)
  return c !== 0 ? c : qcmp(a.eps, b.eps)
}

// --- Exact BigRat + QDelta Dual Simplex with Tier-1 Random-Facet fallback -------------------------

type BoundInfo = {b: QDelta, id: number, scale: Rat}

class ExactQSimplex {
  pivots = 0
  blandThreshold: number
  private lo: (BoundInfo | undefined)[] = []
  private hi: (BoundInfo | undefined)[] = []
  private val: QDelta[] = []
  private rowOf: number[] = []
  private rows: {basic: number, coef: Map<number, Rat>}[] = []
  private colOf: Set<number>[] = []
  private isSlack: boolean[] = []
  private slackByKey = new Map<string, number>()

  constructor(nVars: number, blandThreshold = 128) {
    this.blandThreshold = blandThreshold
    for (let j = 0; j < nVars; j++) this.allocVar(false)
  }

  private allocVar(slack: boolean): number {
    const j = this.val.length
    this.lo.push(undefined); this.hi.push(undefined)
    this.val.push(QD0); this.rowOf.push(-1)
    this.colOf.push(new Set()); this.isSlack.push(slack)
    return j
  }

  private slackOf(terms: [number, bigint][]): number {
    const key = terms.map(([j, c]) => `${j}:${c}`).join(',')
    const had = this.slackByKey.get(key)
    if (had !== undefined) return had
    const coef = new Map<number, Rat>()
    const addTo = (j: number, c: Rat) => {
      const prev = coef.get(j)
      const next = prev ? qadd(prev, c) : c
      if (next.num === 0n) coef.delete(j)
      else coef.set(j, next)
    }
    for (const [j, ci] of terms) {
      const c = q(ci)
      const r = this.rowOf[j]!
      if (r < 0) addTo(j, c)
      else for (const [k, a] of this.rows[r]!.coef) addTo(k, qmul(c, a))
    }
    const s = this.allocVar(true)
    const r = this.rows.length
    let value = QD0
    for (const [j, c] of coef) {
      this.colOf[j]!.add(r)
      value = qdAdd(value, qdScale(this.val[j]!, c))
    }
    this.rows.push({basic: s, coef})
    this.rowOf[s] = r
    this.val[s] = value
    this.slackByKey.set(key, s)
    return s
  }

  // Adds constraint Σ coef[j] x_j + konst (<= | <) 0 with row identifier `id`.
  // Returns immediate Farkas conflict multipliers if a direct contradiction occurs.
  addRow(id: number, coef: Map<number, bigint>, konst: bigint, strict: boolean): [number, Rat][] | undefined {
    const entries: [number, bigint][] = []
    for (const [j, c] of coef) if (c !== 0n) entries.push([j, c])
    entries.sort((a, b) => a[0] - b[0])
    if (entries.length === 0) {
      if (konst > 0n || (strict && konst >= 0n)) return [[id, Q1]]
      return undefined
    }
    let j: number, scaleSigned: bigint
    if (entries.length === 1) {
      j = entries[0]![0]
      scaleSigned = entries[0]![1]
    } else {
      let g = 0n
      for (const [, c] of entries) g = bgcd(g, c)
      if (entries[0]![1] < 0n) g = -g
      const normTerms: [number, bigint][] = entries.map(([v, c]) => [v, c / g])
      j = this.slackOf(normTerms)
      scaleSigned = g
    }
    const upper = scaleSigned > 0n
    const absScale = babs(scaleSigned)
    const scaleRat = q(absScale)
    const bVal = upper ? q(-konst, absScale) : q(konst, absScale)
    const bEps = !strict ? Q0 : upper ? Q_NEG1 : Q1
    const bound: BoundInfo = {b: {val: bVal, eps: bEps}, id, scale: scaleRat}
    if (upper) {
      if (!this.hi[j] || qdCmp(bound.b, this.hi[j]!.b) < 0) this.hi[j] = bound
    } else {
      if (!this.lo[j] || qdCmp(bound.b, this.lo[j]!.b) > 0) this.lo[j] = bound
    }
    const lo = this.lo[j], hi = this.hi[j]
    if (lo && hi && qdCmp(lo.b, hi.b) > 0) {
      const m = new Map<number, Rat>()
      const addM = (rid: number, lam: Rat) => {
        const cur = m.get(rid)
        m.set(rid, cur ? qadd(cur, lam) : lam)
      }
      addM(lo.id, qdiv(Q1, lo.scale))
      addM(hi.id, qdiv(Q1, hi.scale))
      return [...m.entries()].sort((a, b) => a[0] - b[0])
    }
    return undefined
  }

  private shift(j: number, d: QDelta): void {
    this.val[j] = qdAdd(this.val[j]!, d)
    for (const r of this.colOf[j]!) {
      const row = this.rows[r]!
      this.val[row.basic] = qdAdd(this.val[row.basic]!, qdScale(d, row.coef.get(j)!))
    }
  }

  private pivot(b: number, e: number, target: QDelta): void {
    const r = this.rowOf[b]!, row = this.rows[r]!
    const a = row.coef.get(e)!, invA = qdiv(Q1, a)
    const theta = qdScale(qdSub(target, this.val[b]!), invA)
    this.shift(e, theta)
    this.val[b] = target

    const ecoef = new Map<number, Rat>()
    for (const [j, c] of row.coef) if (j !== e) ecoef.set(j, qdiv(qneg(c), a))
    ecoef.set(b, invA)

    for (const j of row.coef.keys()) this.colOf[j]!.delete(r)
    row.basic = e
    row.coef = ecoef
    this.rowOf[e] = r
    this.rowOf[b] = -1
    for (const j of ecoef.keys()) this.colOf[j]!.add(r)

    const others = [...this.colOf[e]!]
    for (const qIdx of others) {
      if (qIdx === r) continue
      const other = this.rows[qIdx]!
      const c = other.coef.get(e)
      if (!c) continue
      other.coef.delete(e)
      this.colOf[e]!.delete(qIdx)
      for (const [j, d] of ecoef) {
        const prod = qmul(c, d)
        const prev = other.coef.get(j)
        const next = prev ? qadd(prev, prod) : prod
        if (next.num === 0n) {
          if (other.coef.delete(j)) this.colOf[j]!.delete(qIdx)
        } else {
          if (!other.coef.has(j)) this.colOf[j]!.add(qIdx)
          other.coef.set(j, next)
        }
      }
    }
    this.colOf[e]!.delete(r)
    for (const j of ecoef.keys()) this.colOf[j]!.add(r)
  }

  private buildConflict(b: number, r: number, below: boolean): [number, Rat][] {
    const m = new Map<number, Rat>()
    const addM = (id: number, lam: Rat) => {
      const prev = m.get(id)
      m.set(id, prev ? qadd(prev, lam) : lam)
    }
    const bInfo = below ? this.lo[b]! : this.hi[b]!
    addM(bInfo.id, qdiv(Q1, bInfo.scale))
    for (const [j, a] of this.rows[r]!.coef) {
      const info = (below === (a.num > 0n)) ? this.hi[j]! : this.lo[j]!
      addM(info.id, qdiv(qabs(a), info.scale))
    }
    return [...m.entries()].sort((a, b) => a[0] - b[0])
  }

  private seed(): number {
    let h = 0x811c9dc5
    h = mix32(h, this.rows.length)
    h = mix32(h, this.val.length)
    for (let r = 0; r < this.rows.length; r++) {
      const row = this.rows[r]!, b = row.basic
      h = mix32(h, b)
      h = mix32(h, row.coef.size)
      let seen = 0
      for (const [j, a] of row.coef) {
        h = mix32(h, (j << 1) | (a.num > 0n ? 1 : 0))
        if (++seen >= 4) break
      }
    }
    return h === 0 ? 0x6d2b79f5 : h
  }

  solve(maxPivots: number, more?: () => boolean): {kind: 'sat', point: Rat[]} | {kind: 'conflict', multipliers: [number, Rat][]} | {kind: 'unknown'} {
    // Move all nonbasic variables into their bounds and recompute basics.
    for (let j = 0; j < this.val.length; j++) {
      if (this.rowOf[j]! >= 0) continue
      const lo = this.lo[j], hi = this.hi[j]
      if (lo && qdCmp(this.val[j]!, lo.b) < 0) this.val[j] = lo.b
      else if (hi && qdCmp(this.val[j]!, hi.b) > 0) this.val[j] = hi.b
    }
    for (const row of this.rows) {
      let value = QD0
      for (const [j, c] of row.coef) value = qdAdd(value, qdScale(this.val[j]!, c))
      this.val[row.basic] = value
    }

    const blandCap = Math.min(maxPivots, this.blandThreshold)
    for (let step = 0; step < blandCap; step++) {
      if (more && !more()) return {kind: 'unknown'}
      let b = -1, below = false
      for (const row of this.rows) {
        const j = row.basic
        const lo = this.lo[j], hi = this.hi[j]
        const isBelow = lo !== undefined && qdCmp(this.val[j]!, lo.b) < 0
        const isAbove = !isBelow && hi !== undefined && qdCmp(this.val[j]!, hi.b) > 0
        if ((isBelow || isAbove) && (b < 0 || j < b)) { b = j; below = isBelow }
      }
      if (b < 0) return {kind: 'sat', point: this.extractModel()}
      const r = this.rowOf[b]!
      let e = -1
      for (const [j, a] of this.rows[r]!.coef) {
        if (e >= 0 && j > e) continue
        const up = below === (a.num > 0n)
        const ok = up ? (!this.hi[j] || qdCmp(this.val[j]!, this.hi[j]!.b) < 0) : (!this.lo[j] || qdCmp(this.val[j]!, this.lo[j]!.b) > 0)
        if (ok) e = j
      }
      if (e < 0) return {kind: 'conflict', multipliers: this.buildConflict(b, r, below)}
      const target = below ? this.lo[b]!.b : this.hi[b]!.b
      this.pivot(b, e, target)
      this.pivots++
    }

    if (blandCap >= maxPivots) return {kind: 'unknown'}

    // Tier-1 deterministic-seeded Two-Phase Sub-Exp Random-Facet / Randomized-Edge fallback.
    const remaining = maxPivots - blandCap
    const nVars = this.val.length
    const rng = {s: this.seed()}
    const order = new Int32Array(nVars), rank = new Int32Array(nVars)
    for (let j = 0; j < nVars; j++) { order[j] = j; rank[j] = j }
    const shuffleAll = () => {
      for (let i = nVars - 1; i > 0; i--) {
        const k = nextRand(rng) % (i + 1)
        const tmp = order[i]!; order[i] = order[k]!; order[k] = tmp
      }
      for (let i = 0; i < nVars; i++) rank[order[i]!] = i
    }
    shuffleAll()
    const burstLen = Math.max(128, Math.min(512, this.rows.length * 4))
    const degenLimit = Math.max(12, this.rows.length >> 1)
    let blandEpochLen = Math.max(64, this.rows.length * 2)
    let inRandomEdge = true, phaseLeft = burstLen, degenStreak = 0
    const bestPool: number[] = []

    for (let step = 0; step < remaining; step++) {
      if (more && !more()) return {kind: 'unknown'}
      if (phaseLeft === 0) {
        inRandomEdge = !inRandomEdge
        shuffleAll()
        if (inRandomEdge) { phaseLeft = burstLen; degenStreak = 0 }
        else { phaseLeft = blandEpochLen; blandEpochLen = Math.min(remaining, blandEpochLen * 2) }
      }
      phaseLeft--
      let b = -1, bestRank = nVars + 1, below = false
      for (const row of this.rows) {
        const j = row.basic
        const lo = this.lo[j], hi = this.hi[j]
        const isBelow = lo !== undefined && qdCmp(this.val[j]!, lo.b) < 0
        const isAbove = !isBelow && hi !== undefined && qdCmp(this.val[j]!, hi.b) > 0
        if (isBelow || isAbove) {
          const rj = rank[j]!
          if (rj < bestRank) { bestRank = rj; b = j; below = isBelow }
        }
      }
      if (b < 0) return {kind: 'sat', point: this.extractModel()}
      const r = this.rowOf[b]!, target = below ? this.lo[b]!.b : this.hi[b]!.b
      const deltaB = qdSub(target, this.val[b]!)
      let e = -1
      if (!inRandomEdge) {
        let minRankVal = nVars + 1
        for (const [j, a] of this.rows[r]!.coef) {
          const up = below === (a.num > 0n)
          const ok = up ? (!this.hi[j] || qdCmp(this.val[j]!, this.hi[j]!.b) < 0) : (!this.lo[j] || qdCmp(this.val[j]!, this.lo[j]!.b) > 0)
          if (ok && rank[j]! < minRankVal) { minRankVal = rank[j]!; e = j }
        }
        if (e < 0) return {kind: 'conflict', multipliers: this.buildConflict(b, r, below)}
      } else {
        let minDeg = Infinity
        bestPool.length = 0
        for (const [j, a] of this.rows[r]!.coef) {
          const up = below === (a.num > 0n)
          const ok = up ? (!this.hi[j] || qdCmp(this.val[j]!, this.hi[j]!.b) < 0) : (!this.lo[j] || qdCmp(this.val[j]!, this.lo[j]!.b) > 0)
          if (!ok) continue
          const deg = this.colOf[j]!.size
          if (deg < minDeg) { minDeg = deg; bestPool.length = 0; bestPool.push(j) }
          else if (deg === minDeg) bestPool.push(j)
        }
        if (bestPool.length === 0) return {kind: 'conflict', multipliers: this.buildConflict(b, r, below)}
        e = bestPool.length === 1 ? bestPool[0]! : bestPool[nextRand(rng) % bestPool.length]!
      }
      const degen = deltaB.val.num === 0n && deltaB.eps.num === 0n
      this.pivot(b, e, target)
      this.pivots++
      if (inRandomEdge) {
        if (degen) { if (++degenStreak >= degenLimit) phaseLeft = 0 }
        else degenStreak = 0
      }
    }
    return {kind: 'unknown'}
  }

  private extractModel(): Rat[] {
    let delta = Q1
    for (let j = 0; j < this.val.length; j++) {
      const v = this.val[j]!
      const hi = this.hi[j], lo = this.lo[j]
      if (hi && qcmp(v.val, hi.b.val) < 0 && v.eps.num > 0n) {
        const cand = qdiv(qsub(hi.b.val, v.val), qmul(Q2, v.eps))
        if (qcmp(cand, delta) < 0) delta = cand
      }
      if (lo && qcmp(v.val, lo.b.val) > 0 && v.eps.num < 0n) {
        const cand = qdiv(qsub(v.val, lo.b.val), qmul(Q2, qneg(v.eps)))
        if (qcmp(cand, delta) < 0) delta = cand
      }
    }
    const out: Rat[] = []
    for (let j = 0; j < this.val.length; j++) {
      if (this.isSlack[j]) continue
      const v = this.val[j]!
      out.push(qadd(v.val, qmul(v.eps, delta)))
    }
    return out
  }
}

// --- Provenance-tracked primitive-integer row & Facial Reduction engine ---------------------------

type OrigRow = {coef: Map<number, bigint>, konst: bigint, strict: boolean}
type ProvRow = {coef: Map<number, bigint>, konst: bigint, strict: boolean, prov: Map<number, Rat>}
type ElimRec = {varId: number, terms: [number, Rat][], konst: Rat}

function normalizeProvRow(row: ProvRow): void {
  let g = babs(row.konst)
  for (const [k, c] of row.coef) {
    if (c === 0n) row.coef.delete(k)
    else g = bgcd(g, c)
  }
  if (g > 1n) {
    const invG = q(1n, g)
    row.konst /= g
    for (const [k, c] of row.coef) row.coef.set(k, c / g)
    for (const [id, lam] of row.prov) row.prov.set(id, qmul(lam, invG))
  }
}

function addProvMaps(a: Map<number, Rat>, ma: Rat, b: Map<number, Rat>, mb: Rat): Map<number, Rat> {
  const out = new Map<number, Rat>()
  for (const [id, lam] of a) {
    const v = qmul(lam, ma)
    if (v.num !== 0n) out.set(id, v)
  }
  for (const [id, lam] of b) {
    const v = qmul(lam, mb)
    if (v.num === 0n) continue
    const prev = out.get(id)
    const next = prev ? qadd(prev, v) : v
    if (next.num === 0n) out.delete(id)
    else out.set(id, next)
  }
  return out
}

function combineProvRows(a: ProvRow, ma: bigint, b: ProvRow, mb: bigint): ProvRow {
  const coef = new Map<number, bigint>()
  for (const [k, c] of a.coef) {
    const v = c * ma
    if (v !== 0n) coef.set(k, v)
  }
  for (const [k, c] of b.coef) {
    const v = (coef.get(k) ?? 0n) + c * mb
    if (v === 0n) coef.delete(k)
    else coef.set(k, v)
  }
  const out: ProvRow = {
    coef,
    konst: a.konst * ma + b.konst * mb,
    strict: a.strict || b.strict,
    prov: addProvMaps(a.prov, q(ma), b.prov, q(mb)),
  }
  normalizeProvRow(out)
  return out
}

// --- Exact Carathéodory Sparsification (reduces support to <= rank + 1 <= n + 1) ------------------

function sparsifyFarkas(orig: OrigRow[], rawMultipliers: Map<number, Rat>): FarkasCore {
  const active: {idx: number, lam: Rat}[] = []
  for (const [idx, lam] of rawMultipliers) if (lam.num > 0n) active.push({idx, lam})
  active.sort((a, b) => a.idx - b.idx)
  if (active.length <= 1) {
    return {rows: active.map(x => x.idx), multipliers: active.map(x => [x.idx, x.lam])}
  }

  // Compute constant sum K = Σ lam_i * c_i
  let constSum = Q0
  for (const {idx, lam} of active) constSum = qadd(constSum, qmul(lam, q(orig[idx]!.konst)))
  const strictZero = constSum.num === 0n

  // Collect variables appearing in support.
  const varSet = new Set<number>()
  for (const {idx} of active) for (const v of orig[idx]!.coef.keys()) varSet.add(v)
  const varList = [...varSet].sort((a, b) => a - b)
  const varRow = new Map<number, number>()
  varList.forEach((v, i) => varRow.set(v, i))

  for (let guard = 0; guard < active.length + 4; guard++) {
    const k = active.length
    if (k <= 1) break
    const nRows = varList.length + 1
    // Build nRows x k matrix M: variable rows + constant row
    const M: Rat[][] = Array.from({length: nRows}, () => Array.from({length: k}, () => Q0))
    for (let col = 0; col < k; col++) {
      const row = orig[active[col]!.idx]!
      for (const [v, c] of row.coef) M[varRow.get(v)!]![col] = q(c)
      M[varList.length]![col] = q(row.konst)
    }

    // Exact RREF
    const pivotCols: number[] = []
    const isPivotCol = new Uint8Array(k)
    let r = 0
    for (let c = 0; c < k && r < nRows; c++) {
      let piv = -1
      for (let i = r; i < nRows; i++) if (M[i]![c]!.num !== 0n) { piv = i; break }
      if (piv < 0) continue
      if (piv !== r) { const tmp = M[r]!; M[r] = M[piv]!; M[piv] = tmp }
      const pv = M[r]![c]!
      for (let j = c; j < k; j++) M[r]![j] = qdiv(M[r]![j]!, pv)
      for (let i = 0; i < nRows; i++) {
        if (i === r) continue
        const f = M[i]![c]!
        if (f.num === 0n) continue
        for (let j = c; j < k; j++) M[i]![j] = qsub(M[i]![j]!, qmul(f, M[r]![j]!))
      }
      pivotCols.push(c)
      isPivotCol[c] = 1
      r++
    }

    const freeCols: number[] = []
    for (let c = 0; c < k; c++) if (!isPivotCol[c]) freeCols.push(c)
    if (freeCols.length === 0 || (strictZero && freeCols.length <= 1)) break

    // Construct a nullspace vector d for free column f: d[f] = 1, d[pivotCols[i]] = -M[i][f].
    const f = freeCols[0]!
    const d: Rat[] = Array.from({length: k}, () => Q0)
    d[f] = Q1
    for (let i = 0; i < pivotCols.length; i++) d[pivotCols[i]!] = qneg(M[i]![f]!)

    const tryDir = (sign: 1 | -1): boolean => {
      let minT: Rat | undefined
      for (let c = 0; c < k; c++) {
        const dc = sign === 1 ? d[c]! : qneg(d[c]!)
        if (dc.num > 0n) {
          const ratio = qdiv(active[c]!.lam, dc)
          if (!minT || qcmp(ratio, minT) < 0) minT = ratio
        }
      }
      if (!minT) return false
      const nextLam: Rat[] = []
      let hasStrict = false
      let nonZero = 0
      for (let c = 0; c < k; c++) {
        const dc = sign === 1 ? d[c]! : qneg(d[c]!)
        const nl = qsub(active[c]!.lam, qmul(minT, dc))
        if (nl.num < 0n) return false
        if (nl.num > 0n) {
          nonZero++
          if (orig[active[c]!.idx]!.strict) hasStrict = true
        }
        nextLam.push(nl)
      }
      if (nonZero === 0 || (strictZero && !hasStrict)) return false
      // Apply update and drop zeroed columns
      const kept: {idx: number, lam: Rat}[] = []
      for (let c = 0; c < k; c++) if (nextLam[c]!.num > 0n) kept.push({idx: active[c]!.idx, lam: nextLam[c]!})
      if (kept.length >= k) return false
      active.length = 0
      for (const item of kept) active.push(item)
      return true
    }

    if (!tryDir(1) && !tryDir(-1)) break
  }

  return {rows: active.map(x => x.idx), multipliers: active.map(x => [x.idx, x.lam])}
}

// --- Convert FarkasCore to exact kernel-checked BigStep[] or Step[] -------------------------------

function clearCoreDenominators(core: FarkasCore): {pairs: [number, bigint][], maxBits: number} {
  let lcmDen = 1n
  for (const [, lam] of core.multipliers) lcmDen = blcm(lcmDen, lam.den)
  const weights: [number, bigint][] = core.multipliers.map(([idx, lam]) => [idx, lam.num * (lcmDen / lam.den)])
  let g = 0n
  for (const [, w] of weights) g = bgcd(g, w)
  let maxBits = 0
  const reduced: [number, bigint][] = weights.map(([idx, w]) => {
    const rw = g > 1n ? w / g : w
    const bl = bitLen(rw)
    if (bl > maxBits) maxBits = bl
    return [idx, rw]
  })
  return {pairs: reduced, maxBits}
}

function verifyFarkasWeightsBig(constraints: BigConstraint[], pairs: [number, bigint][]): boolean {
  if (pairs.length === 0) return false
  const sums = new Map<string, bigint>()
  let konst = 0n
  let anyStrict = false
  for (const [idx, w] of pairs) {
    if (idx < 0 || idx >= constraints.length || w <= 0n) return false
    const c = constraints[idx]!
    if (c.strict) anyStrict = true
    for (const [k, a] of Object.entries(c.lin)) {
      if (k === '1') konst += a * w
      else {
        const next = (sums.get(k) ?? 0n) + a * w
        if (next === 0n) sums.delete(k)
        else sums.set(k, next)
      }
    }
  }
  return sums.size === 0 && (konst > 0n || (anyStrict && konst >= 0n))
}

export function farkasCoreToBigSteps(constraints: BigConstraint[], core: FarkasCore): BigStep[] | undefined {
  const {pairs} = clearCoreDenominators(core)
  if (!verifyFarkasWeightsBig(constraints, pairs)) return undefined
  if (pairs.length === 1) return [{kind: 'input', index: pairs[0]![0]}]
  const steps: BigStep[] = []
  steps.push({kind: 'input', index: pairs[0]![0]})
  steps.push({kind: 'input', index: pairs[1]![0]})
  steps.push({kind: 'combine', a: 0, b: 1, ma: pairs[0]![1], mb: pairs[1]![1]})
  let acc = 2
  for (let i = 2; i < pairs.length; i++) {
    const inp = steps.length
    steps.push({kind: 'input', index: pairs[i]![0]})
    steps.push({kind: 'combine', a: acc, b: inp, ma: 1n, mb: pairs[i]![1]})
    acc = steps.length - 1
  }
  return steps
}

// Emits safe-int Step[] using greedy-cancellation accumulation order so intermediate coefficients
// stay well within Number.MAX_SAFE_INTEGER (2^53 - 1). Verifies every intermediate stays safe.
export function farkasCoreToSteps(constraints: Constraint[], core: FarkasCore): Step[] | undefined {
  const {pairs} = clearCoreDenominators(core)
  if (pairs.length === 0) return undefined
  for (const [idx, w] of pairs) {
    if (idx < 0 || idx >= constraints.length || w <= 0n || w > SAFE_MAX_BIG) return undefined
    const lin = constraints[idx]!.lin
    for (const c of Object.values(lin)) {
      if (!Number.isSafeInteger(c)) return undefined
      if (babs(w * BigInt(c)) > SAFE_MAX_BIG) return undefined
    }
  }
  if (pairs.length === 1) {
    const c = constraints[pairs[0]![0]]!
    const k = c.lin['1'] ?? 0
    const noVars = Object.keys(c.lin).every(key => key === '1' || c.lin[key] === 0)
    if (noVars && (k > 0 || (c.strict && k >= 0))) return [{kind: 'input', index: pairs[0]![0]}]
    return undefined
  }

  // Greedy cancellation order: start with the row having largest weighted peak, then repeatedly
  // pick the unused row minimizing max |acc + w * lin| (and never exceeding SAFE_MAX).
  const weighted: Map<string, bigint>[] = pairs.map(([idx, w]) => {
    const m = new Map<string, bigint>()
    for (const [k, c] of Object.entries(constraints[idx]!.lin)) {
      const v = BigInt(c) * w
      if (v !== 0n) m.set(k, v)
    }
    return m
  })
  const peakOf = (m: Map<string, bigint>): bigint => {
    let best = 0n
    for (const v of m.values()) { const a = babs(v); if (a > best) best = a }
    return best
  }
  const used = new Uint8Array(pairs.length)
  let first = 0, firstPeak = -1n
  for (let i = 0; i < pairs.length; i++) {
    const p = peakOf(weighted[i]!)
    if (p > firstPeak) { firstPeak = p; first = i }
  }
  const order: number[] = [first]
  used[first] = 1
  const acc = new Map<string, bigint>(weighted[first]!)
  for (let step = 1; step < pairs.length; step++) {
    let bestIdx = -1, bestPeak = -1n
    for (let i = 0; i < pairs.length; i++) {
      if (used[i]) continue
      let pk = 0n
      for (const [k, v] of acc) {
        const s = v + (weighted[i]!.get(k) ?? 0n)
        const a = babs(s)
        if (a > pk) pk = a
      }
      for (const [k, v] of weighted[i]!) {
        if (acc.has(k)) continue
        const a = babs(v)
        if (a > pk) pk = a
      }
      if (bestIdx < 0 || pk < bestPeak) { bestIdx = i; bestPeak = pk }
    }
    if (bestIdx < 0 || bestPeak > SAFE_MAX_BIG) return undefined
    used[bestIdx] = 1
    order.push(bestIdx)
    for (const [k, v] of weighted[bestIdx]!) {
      const s = (acc.get(k) ?? 0n) + v
      if (s === 0n) acc.delete(k)
      else acc.set(k, s)
    }
  }

  // Final check: all vars 0 and constant > 0 (or >= 0 with strict)
  let anyStrict = false
  for (const [idx] of pairs) if (constraints[idx]!.strict) anyStrict = true
  const finalConst = acc.get('1') ?? 0n
  for (const [k, v] of acc) if (k !== '1' && v !== 0n) return undefined
  if (!(finalConst > 0n || (anyStrict && finalConst >= 0n))) return undefined

  const steps: Step[] = []
  const [i0, w0] = pairs[order[0]!]!
  const [i1, w1] = pairs[order[1]!]!
  steps.push({kind: 'input', index: i0})
  steps.push({kind: 'input', index: i1})
  steps.push({kind: 'combine', a: 0, b: 1, ma: Number(w0), mb: Number(w1)})
  let accIdx = 2
  for (let t = 2; t < order.length; t++) {
    const [it, wt] = pairs[order[t]!]!
    const inpIdx = steps.length
    steps.push({kind: 'input', index: it})
    steps.push({kind: 'combine', a: accIdx, b: inpIdx, ma: 1, mb: Number(wt)})
    accIdx = steps.length - 1
  }
  return steps
}

// --- Core Exact Facial-Reduction Solver (shared by safe-int and BigInt entry points) --------------

type CoreFacialResult =
  | {kind: 'refuted', core: FarkasCore, stats: FacialLpStats}
  | {kind: 'sat', rational: Record<string, Rat>, stats: FacialLpStats}
  | {kind: 'unknown', stats: FacialLpStats}

function solveFacialCore(
  varNames: string[],
  orig: OrigRow[],
  opts: FacialLpOptions,
): CoreFacialResult {
  const maxPivots = opts.maxPivots ?? 20_000
  const maxFaceRounds = opts.maxFaceRounds ?? 128
  const blandThreshold = opts.blandThreshold ?? 128
  const more = opts.more
  const stats: FacialLpStats = {faceRounds: 0, pivots: 0, eliminatedVars: 0, supportSize: 0, maxMultiplierBits: 0}

  const finishRefuted = (rawProv: Map<number, Rat>): CoreFacialResult => {
    const core = sparsifyFarkas(orig, rawProv)
    const {maxBits} = clearCoreDenominators(core)
    stats.supportSize = core.rows.length
    stats.maxMultiplierBits = maxBits
    return {kind: 'refuted', core, stats}
  }

  let active: ProvRow[] = []
  for (let i = 0; i < orig.length; i++) {
    const o = orig[i]!
    if (o.coef.size === 0) {
      if (o.konst > 0n || (o.strict && o.konst >= 0n)) {
        return finishRefuted(new Map([[i, Q1]]))
      }
      continue
    }
    const row: ProvRow = {
      coef: new Map(o.coef),
      konst: o.konst,
      strict: o.strict,
      prov: new Map([[i, Q1]]),
    }
    normalizeProvRow(row)
    active.push(row)
  }

  const eliminations: ElimRec[] = []
  const eliminatedSet = new Set<number>()

  const buildFullRational = (reducedPoint: Map<number, Rat>): Record<string, Rat> => {
    const vals = new Map<number, Rat>(reducedPoint)
    for (let j = 0; j < varNames.length; j++) if (!eliminatedSet.has(j) && !vals.has(j)) vals.set(j, Q0)
    for (let i = eliminations.length - 1; i >= 0; i--) {
      const e = eliminations[i]!
      let v = e.konst
      for (const [j, c] of e.terms) v = qadd(v, qmul(c, vals.get(j) ?? Q0))
      vals.set(e.varId, v)
    }
    const out: Record<string, Rat> = Object.create(null)
    for (let j = 0; j < varNames.length; j++) out[varNames[j]!] = vals.get(j) ?? Q0
    return out
  }

  const verifyOriginalSat = (at: Record<string, Rat>): boolean => {
    for (const o of orig) {
      let s = q(o.konst)
      for (const [v, c] of o.coef) {
        const nm = varNames[v]!
        s = qadd(s, qmul(q(c), Object.hasOwn(at, nm) ? at[nm]! : Q0))
      }
      if (o.strict ? s.num >= 0n : s.num > 0n) return false
    }
    return true
  }

  const eliminateEquality = (posRow: ProvRow, negRow: ProvRow): CoreFacialResult | undefined => {
    // Pick pivot variable minimizing bit-length + column fill-in (extremal-price & Markowitz score).
    const colDeg = new Map<number, number>()
    for (const r of active) for (const v of r.coef.keys()) colDeg.set(v, (colDeg.get(v) ?? 0) + 1)
    let pivotVar = -1, bestScore = Infinity
    for (const [v, c] of posRow.coef) {
      const bl = bitLen(c)
      const deg = colDeg.get(v) ?? 0
      const score = bl * 4 + deg * 2 + (babs(c) === 1n ? 0 : 10)
      if (pivotVar < 0 || score < bestScore || (score === bestScore && v < pivotVar)) {
        pivotVar = v; bestScore = score
      }
    }
    if (pivotVar < 0) return undefined
    const ap = posRow.coef.get(pivotVar)!
    // posRow: ap * x_p + Σ_{j≠p} a_j x_j + k = 0  =>  x_p = (-k - Σ a_j x_j) / ap
    const terms: [number, Rat][] = []
    for (const [j, c] of posRow.coef) if (j !== pivotVar) terms.push([j, q(-c, ap)])
    eliminations.push({varId: pivotVar, terms, konst: q(-posRow.konst, ap)})
    eliminatedSet.add(pivotVar)
    stats.eliminatedVars++

    // Substitute into every active row
    const nextActive: ProvRow[] = []
    const absAp = babs(ap)
    for (const row of active) {
      const c = row.coef.get(pivotVar)
      if (c === undefined || c === 0n) {
        nextActive.push(row)
        continue
      }
      // Choose eqRow with opposite sign on pivotVar relative to c
      const eqRow = (c > 0n) === (ap > 0n) ? negRow : posRow
      const g = bgcd(c, absAp)
      const combined = combineProvRows(row, absAp / g, eqRow, babs(c) / g)
      if (combined.coef.size === 0) {
        if (combined.konst > 0n || (combined.strict && combined.konst >= 0n)) {
          return finishRefuted(combined.prov)
        }
        continue // tautology on this face
      }
      nextActive.push(combined)
    }
    active = nextActive
    return undefined
  }

  for (let round = 0; round < maxFaceRounds; round++) {
    if (more && !more()) return {kind: 'unknown', stats}

    // Phase 1: Parallel-row deduplication + explicit opposite-pair face elimination.
    let eqEliminated = true
    while (eqEliminated) {
      if (more && !more()) return {kind: 'unknown', stats}
      eqEliminated = false
      if (active.length === 0) break

      // Group rows by canonical primitive variable direction (first nonzero variable coeff > 0).
      type DirSlot = {pos?: {row: ProvRow, gVar: bigint, normK: Rat}, neg?: {row: ProvRow, gVar: bigint, normK: Rat}}
      const groups = new Map<string, DirSlot>()
      for (const row of active) {
        const entries = [...row.coef.entries()].sort((a, b) => a[0] - b[0])
        if (entries.length === 0) {
          if (row.konst > 0n || (row.strict && row.konst >= 0n)) return finishRefuted(row.prov)
          continue
        }
        let gVar = 0n
        for (const [, c] of entries) gVar = bgcd(gVar, c)
        const isPos = entries[0]![1] > 0n
        const sign = isPos ? 1n : -1n
        const key = entries.map(([v, c]) => `${v}:${(c / gVar) * sign}`).join(',')
        const normK = q(row.konst, gVar)
        let slot = groups.get(key)
        if (!slot) groups.set(key, (slot = {}))
        const cur = isPos ? slot.pos : slot.neg
        if (!cur || qcmp(normK, cur.normK) > 0 || (qcmp(normK, cur.normK) === 0 && row.strict && !cur.row.strict)) {
          if (isPos) slot.pos = {row, gVar, normK}
          else slot.neg = {row, gVar, normK}
        }
      }

      // Rebuild deduplicated active rows and scan for opposite-pair contradictions or equalities.
      const deduped: ProvRow[] = []
      let eqPair: [ProvRow, ProvRow] | undefined
      for (const slot of groups.values()) {
        if (slot.pos) deduped.push(slot.pos.row)
        if (slot.neg) deduped.push(slot.neg.row)
        if (slot.pos && slot.neg) {
          const sumK = qadd(slot.pos.normK, slot.neg.normK)
          const eitherStrict = slot.pos.row.strict || slot.neg.row.strict
          if (sumK.num > 0n || (sumK.num === 0n && eitherStrict)) {
            const prov = addProvMaps(slot.pos.row.prov, q(1n, slot.pos.gVar), slot.neg.row.prov, q(1n, slot.neg.gVar))
            return finishRefuted(prov)
          }
          if (sumK.num === 0n && !eitherStrict && !eqPair) {
            eqPair = [slot.pos.row, slot.neg.row]
          }
        }
      }
      active = deduped
      if (eqPair) {
        stats.faceRounds++
        const res = eliminateEquality(eqPair[0], eqPair[1])
        if (res) return res
        eqEliminated = true
      }
    }

    if (active.length === 0) {
      const full = buildFullRational(new Map())
      return verifyOriginalSat(full) ? {kind: 'sat', rational: full, stats} : {kind: 'unknown', stats}
    }

    // Phase 2: Strict-Interior Probe (Homogeneous Self-Dual Facial Reduction via ExactQSimplex).
    // Remap remaining uneliminated variables to dense 0..d-1.
    const remVars: number[] = []
    const remVarSet = new Set<number>()
    for (const r of active) for (const v of r.coef.keys()) if (!remVarSet.has(v)) { remVarSet.add(v); remVars.push(v) }
    remVars.sort((a, b) => a - b)
    const denseOf = new Map<number, number>()
    remVars.forEach((v, i) => denseOf.set(v, i))

    const sx = new ExactQSimplex(remVars.length, blandThreshold)
    let conflict: [number, Rat][] | undefined
    for (let i = 0; i < active.length; i++) {
      const r = active[i]!
      const dCoef = new Map<number, bigint>()
      for (const [v, c] of r.coef) dCoef.set(denseOf.get(v)!, c)
      // Strictify EVERY row in the probe to detect either strict interior (SAT) or an exposing face / contradiction!
      const imm = sx.addRow(i, dCoef, r.konst, true)
      if (imm) { conflict = imm; break }
    }

    if (!conflict) {
      const remBudget = Math.max(0, maxPivots - stats.pivots)
      const res = sx.solve(remBudget, more)
      stats.pivots += sx.pivots
      if (res.kind === 'unknown') return {kind: 'unknown', stats}
      if (res.kind === 'sat') {
        const reducedPt = new Map<number, Rat>()
        for (let i = 0; i < remVars.length; i++) reducedPt.set(remVars[i]!, res.point[i] ?? Q0)
        const full = buildFullRational(reducedPt)
        return verifyOriginalSat(full) ? {kind: 'sat', rational: full, stats} : {kind: 'unknown', stats}
      }
      conflict = res.multipliers
    }

    // Analyze exact Farkas ray μ on the reduced active rows:
    //   Σ μ_i a_i = 0,  K = Σ μ_i c_i >= 0.
    let kSum = Q0
    let anyStrict = false
    for (const [rIdx, mu] of conflict) {
      const row = active[rIdx]!
      kSum = qadd(kSum, qmul(mu, q(row.konst)))
      if (row.strict) anyStrict = true
    }

    if (kSum.num > 0n || (kSum.num === 0n && anyStrict)) {
      // Exact Farkas infeasibility certificate for the original system!
      const lifted = new Map<number, Rat>()
      for (const [rIdx, mu] of conflict) {
        const row = active[rIdx]!
        for (const [origId, pLam] of row.prov) {
          const term = qmul(mu, pLam)
          if (term.num === 0n) continue
          const prev = lifted.get(origId)
          const next = prev ? qadd(prev, term) : term
          if (next.num === 0n) lifted.delete(origId)
          else lifted.set(origId, next)
        }
      }
      return finishRefuted(lifted)
    }

    // Exposing face! kSum == 0 and all rows in conflict support are non-strict => EVERY row in
    // supp(μ) is an implicit equality. Pick the sparsest / smallest-bit-length row r*, form
    // -row_{r*} = Σ_{q != r*} (μ_q / μ_{r*}) * row_q with exact non-negative provenance, and eliminate!
    let bestRowIdx = -1, bestScore = Infinity
    for (const [rIdx] of conflict) {
      const row = active[rIdx]!
      let maxB = bitLen(row.konst)
      for (const c of row.coef.values()) { const bl = bitLen(c); if (bl > maxB) maxB = bl }
      const score = row.coef.size * 16 + maxB
      if (bestRowIdx < 0 || score < bestScore) { bestRowIdx = rIdx; bestScore = score }
    }
    if (bestRowIdx < 0) return {kind: 'unknown', stats}
    const posRow = active[bestRowIdx]!
    const muStar = conflict.find(([idx]) => idx === bestRowIdx)![1]
    const negCoef = new Map<number, bigint>()
    for (const [v, c] of posRow.coef) negCoef.set(v, -c)
    const negProv = new Map<number, Rat>()
    for (const [rIdx, mu] of conflict) {
      if (rIdx === bestRowIdx) continue
      const factor = qdiv(mu, muStar)
      for (const [origId, pLam] of active[rIdx]!.prov) {
        const term = qmul(factor, pLam)
        if (term.num === 0n) continue
        const prev = negProv.get(origId)
        const next = prev ? qadd(prev, term) : term
        if (next.num === 0n) negProv.delete(origId)
        else negProv.set(origId, next)
      }
    }
    const negRow: ProvRow = {coef: negCoef, konst: -posRow.konst, strict: false, prov: negProv}
    stats.faceRounds++
    const elimRes = eliminateEquality(posRow, negRow)
    if (elimRes) return elimRes
  }

  return {kind: 'unknown', stats}
}

// --- Public Tier-2 Entry Points (Safe-Int and BigInt) ---------------------------------------------

export function solveFacialLP(constraints: Constraint[], opts: FacialLpOptions = {}): FacialLpVerdict {
  const varSet = new Set<string>()
  for (const c of constraints) {
    for (const [k, v] of Object.entries(c.lin)) {
      if (!Number.isSafeInteger(v)) {
        return {kind: 'unknown', stats: {faceRounds: 0, pivots: 0, eliminatedVars: 0, supportSize: 0, maxMultiplierBits: 0}}
      }
      if (k !== '1' && v !== 0) varSet.add(k)
    }
  }
  const varNames = [...varSet].sort()
  const varId = new Map<string, number>()
  varNames.forEach((nm, i) => varId.set(nm, i))
  const orig: OrigRow[] = constraints.map(c => {
    const coef = new Map<number, bigint>()
    let konst = 0n
    for (const [k, v] of Object.entries(c.lin)) {
      if (v === 0) continue
      if (k === '1') konst = BigInt(v)
      else coef.set(varId.get(k)!, BigInt(v))
    }
    return {coef, konst, strict: c.strict === true}
  })

  const res = solveFacialCore(varNames, orig, opts)
  if (res.kind === 'unknown') return {kind: 'unknown', stats: res.stats}
  if (res.kind === 'sat') {
    const witness: Record<string, number> = Object.create(null)
    for (const [k, r] of Object.entries(res.rational)) witness[k] = qnum(r)
    return {kind: 'sat', witness, rational: res.rational, stats: res.stats}
  }
  const steps = farkasCoreToSteps(constraints, res.core)
  if (!steps) return {kind: 'unknown', core: res.core, stats: res.stats}
  return {kind: 'refuted', steps, core: res.core, stats: res.stats}
}

export function solveFacialLPBig(constraints: BigConstraint[], opts: FacialLpOptions = {}): BigFacialLpVerdict {
  const varSet = new Set<string>()
  for (const c of constraints) {
    for (const [k, v] of Object.entries(c.lin)) {
      if (k !== '1' && v !== 0n) varSet.add(k)
    }
  }
  const varNames = [...varSet].sort()
  const varId = new Map<string, number>()
  varNames.forEach((nm, i) => varId.set(nm, i))
  const orig: OrigRow[] = constraints.map(c => {
    const coef = new Map<number, bigint>()
    let konst = 0n
    for (const [k, v] of Object.entries(c.lin)) {
      if (v === 0n) continue
      if (k === '1') konst = v
      else coef.set(varId.get(k)!, v)
    }
    return {coef, konst, strict: c.strict === true}
  })

  const res = solveFacialCore(varNames, orig, opts)
  if (res.kind === 'unknown') return {kind: 'unknown', stats: res.stats}
  if (res.kind === 'sat') {
    const witness: Record<string, bigint> = Object.create(null)
    for (const [k, r] of Object.entries(res.rational)) witness[k] = qfloor(r)
    return {kind: 'sat', witness, rational: res.rational, stats: res.stats}
  }
  const steps = farkasCoreToBigSteps(constraints, res.core)
  if (!steps) return {kind: 'unknown', core: res.core, stats: res.stats}
  return {kind: 'refuted', steps, core: res.core, stats: res.stats}
}

// --- Exact Rational LP Optimizer via Dual Standard-Form Simplex (reused by Tier 3 LLL) ------------
// Solves max { d · x : a_i · x + c_i <= 0 } by solving its exact n-row dual LP:
//   min Σ (-c_i) λ_i  s.t.  Σ a_i λ_i = d,  λ_i >= 0.
// Returns exact optimal value, sparse dual multipliers λ >= 0 (<= n nonzeros, giving Chvátal cuts!),
// and exact primal optimal vertex x* (or exact Farkas infeasibility core if primal is infeasible).

export function optimizeLinearExact(
  constraints: {lin: Lin}[],
  objective: Record<string, bigint>,
  maxPivots = 4_000,
): ExactOptResult {
  const m = constraints.length
  const varSet = new Set<string>()
  for (const c of constraints) for (const [k, v] of Object.entries(c.lin)) if (k !== '1' && v !== 0) varSet.add(k)
  for (const [k, v] of Object.entries(objective)) if (k !== '1' && v !== 0n) varSet.add(k)
  const varNames = [...varSet].sort()
  const n = varNames.length
  if (n === 0) {
    for (let i = 0; i < m; i++) {
      if ((constraints[i]!.lin['1'] ?? 0) > 0) return {kind: 'infeasible', core: {rows: [i], multipliers: [[i, Q1]]}, pivots: 0}
    }
    return {kind: 'optimal', value: Q0, dual: [], primal: Object.create(null), pivots: 0}
  }
  if (m === 0) {
    const anyObj = Object.values(objective).some(v => v !== 0n)
    if (anyObj) return {kind: 'unbounded', pivots: 0}
    const primal: Record<string, Rat> = Object.create(null)
    for (const nm of varNames) primal[nm] = Q0
    return {kind: 'optimal', value: Q0, dual: [], primal, pivots: 0}
  }

  // Dual standard form: M λ = rhs, λ >= 0, min Σ (-c_i) λ_i.
  // Columns: 0..m-1 are λ_i; m..m+n-1 are Phase-I artificials; col m+n is RHS.
  const cols = m + n
  const rowSign = new Int8Array(n)
  const T: Rat[][] = Array.from({length: n}, () => Array.from({length: cols + 1}, () => Q0))
  const cost: Rat[] = Array.from({length: cols}, () => Q0)
  for (let i = 0; i < m; i++) {
    const lin = constraints[i]!.lin
    cost[i] = q(-(Object.hasOwn(lin, '1') ? lin['1']! : 0))
  }
  for (let r = 0; r < n; r++) {
    const nm = varNames[r]!
    const dr = Object.hasOwn(objective, nm) ? objective[nm]! : 0n
    const sgn = dr < 0n ? -1 : 1
    rowSign[r] = sgn
    for (let i = 0; i < m; i++) {
      const lin = constraints[i]!.lin
      const a = Object.hasOwn(lin, nm) ? lin[nm]! : 0
      if (a !== 0) T[r]![i] = q(a * sgn)
    }
    T[r]![m + r] = Q1
    T[r]![cols] = q(dr < 0n ? -dr : dr)
  }

  const basis: number[] = Array.from({length: n}, (_, r) => m + r)
  let pivots = 0

  const pivotAt = (leave: number, enter: number, z: Rat[]) => {
    const p = T[leave]!, pv = p[enter]!
    for (let j = 0; j <= cols; j++) p[j] = qdiv(p[j]!, pv)
    for (let r = 0; r < n; r++) {
      if (r === leave) continue
      const row = T[r]!, f = row[enter]!
      if (f.num === 0n) continue
      for (let j = 0; j <= cols; j++) row[j] = qsub(row[j]!, qmul(f, p[j]!))
    }
    const fz = z[enter]!
    if (fz.num !== 0n) for (let j = 0; j <= cols; j++) z[j] = qsub(z[j]!, qmul(fz, p[j]!))
    basis[leave] = enter
    pivots++
  }

  // Phase I: minimize sum of artificials (indices m..m+n-1).
  const z1: Rat[] = Array.from({length: cols + 1}, () => Q0)
  for (let r = 0; r < n; r++) {
    for (let j = 0; j < m; j++) z1[j] = qsub(z1[j]!, T[r]![j]!)
    z1[cols] = qsub(z1[cols]!, T[r]![cols]!)
  }
  while (pivots < maxPivots) {
    let enter = -1
    for (let j = 0; j < cols; j++) if (z1[j]!.num < 0n) { enter = j; break }
    if (enter < 0) break
    let leave = -1
    let bestRatio: Rat | undefined
    for (let r = 0; r < n; r++) {
      const a = T[r]![enter]!
      if (a.num > 0n) {
        const ratio = qdiv(T[r]![cols]!, a)
        if (!bestRatio || qcmp(ratio, bestRatio) < 0 || (qcmp(ratio, bestRatio) === 0 && basis[r]! < basis[leave]!)) {
          bestRatio = ratio; leave = r
        }
      }
    }
    if (leave < 0) return {kind: 'unknown', pivots}
    pivotAt(leave, enter, z1)
  }
  if (pivots >= maxPivots && z1.slice(0, cols).some(v => v.num < 0n)) return {kind: 'unknown', pivots}
  // Phase-I optimal objective = -z1[cols]. If > 0, dual is infeasible => primal is unbounded (or infeasible).
  if (z1[cols]!.num < 0n) return {kind: 'unbounded', pivots}

  // Drive out any remaining degenerate artificial basic variables if possible.
  const activeRows: boolean[] = Array.from({length: n}, () => true)
  for (let r = 0; r < n; r++) {
    if (basis[r]! >= m) {
      let pivCol = -1
      for (let j = 0; j < m; j++) if (T[r]![j]!.num !== 0n) { pivCol = j; break }
      if (pivCol >= 0) pivotAt(r, pivCol, z1)
      else activeRows[r] = false // redundant 0 = 0 row
    }
  }

  // Phase II: minimize Σ (-c_i) λ_i over structural columns 0..m-1 (keep artificial columns m..m+n-1
  // in the tableau so their reduced costs immediately give the primal vertex x*!).
  const z2: Rat[] = Array.from({length: cols + 1}, () => Q0)
  for (let j = 0; j < m; j++) z2[j] = cost[j]!
  for (let r = 0; r < n; r++) {
    if (!activeRows[r]) continue
    const cb = cost[basis[r]!]!
    if (cb.num === 0n) continue
    for (let j = 0; j <= cols; j++) z2[j] = qsub(z2[j]!, qmul(cb, T[r]![j]!))
  }

  while (pivots < maxPivots) {
    let enter = -1
    for (let j = 0; j < m; j++) if (z2[j]!.num < 0n) { enter = j; break }
    if (enter < 0) break
    let leave = -1
    let bestRatio: Rat | undefined
    for (let r = 0; r < n; r++) {
      if (!activeRows[r]) continue
      const a = T[r]![enter]!
      if (a.num > 0n) {
        const ratio = qdiv(T[r]![cols]!, a)
        if (!bestRatio || qcmp(ratio, bestRatio) < 0 || (qcmp(ratio, bestRatio) === 0 && basis[r]! < basis[leave]!)) {
          bestRatio = ratio; leave = r
        }
      }
    }
    if (leave < 0) {
      // Dual unbounded ray => Primal infeasible! Ray: μ[enter] = 1, μ[basis[r]] = -T[r][enter] (>= 0).
      const mults = new Map<number, Rat>()
      mults.set(enter, Q1)
      for (let r = 0; r < n; r++) {
        if (!activeRows[r]) continue
        const v = qneg(T[r]![enter]!)
        if (v.num > 0n) mults.set(basis[r]!, v)
      }
      const pairs = [...mults.entries()].sort((a, b) => a[0] - b[0])
      return {kind: 'infeasible', core: {rows: pairs.map(p => p[0]), multipliers: pairs}, pivots}
    }
    pivotAt(leave, enter, z2)
  }
  if (pivots >= maxPivots && z2.slice(0, m).some(v => v.num < 0n)) return {kind: 'unknown', pivots}

  // Optimal! Value = -z2[cols], dual multipliers from basis, primal vertex x_r* = -rowSign[r] * z2[m + r].
  const dualMap = new Map<number, Rat>()
  for (let r = 0; r < n; r++) {
    if (!activeRows[r]) continue
    const b = basis[r]!, v = T[r]![cols]!
    if (b < m && v.num > 0n) dualMap.set(b, v)
  }
  const dual = [...dualMap.entries()].sort((a, b) => a[0] - b[0])
  const primal: Record<string, Rat> = Object.create(null)
  for (let r = 0; r < n; r++) {
    const raw = z2[m + r]!
    primal[varNames[r]!] = rowSign[r] === 1 ? qneg(raw) : raw
  }
  return {kind: 'optimal', value: qneg(z2[cols]!), dual, primal, pivots}
}
