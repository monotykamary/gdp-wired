// Untrusted Pseudo-Boolean / Cutting-Planes Quorum Bridge (S3).
//
// Pure CNF/EPR encodings suffer exponential pigeonhole lower bounds on quorum,
// majority, and threshold counting obligations ("two majorities share a node",
// "Flexible Paxos q1 + q2 > n", "BFT q1 + q2 > n + f", "> 2f + 1 signed").
//
// This module translates concrete n-node and parametric unbounded-n quorum
// intersection and agreement safety obligations into linear integer inequalities
// (`Constraint[]`) and emits polynomial-size O(n) (concrete) / O(1) (parametric)
// Chvatal-Gomory cutting-planes refutations (`Step[]` using `input`, `combine`,
// and GCD `cut`) verified directly by the unmodified kernel (`core/check.ts`).
//
// Whenever a quorum threshold is insufficient (e.g. q1 + q2 <= n or q1 + q2 <= n + f),
// this module NEVER produces a proof; instead it constructs a concrete integer
// counterexample witness directly verified by `checkWitness`.

import {checkRefutation, checkWitness} from './check.ts'
import {type Constraint, type Lin, type Step, add, gcd, scale} from './solver.ts'

export type PbQuorumSpec =
  | {readonly kind: 'majority', readonly n: number, readonly minOverlap?: number}
  | {readonly kind: 'threshold', readonly n: number, readonly k: number, readonly minOverlap?: number}
  | {readonly kind: 'flexible', readonly n: number, readonly q1: number, readonly q2: number, readonly minOverlap?: number}
  | {
      readonly kind: 'byzantine'
      readonly n: number
      readonly f: number
      /** Defaults to `n - f` (standard BFT 2f+1 quorum when n = 3f+1). */
      readonly q1?: number
      /** Defaults to `n - f`. */
      readonly q2?: number
      /** Required number of HONEST nodes in Q1 ∩ Q2 (default 1). */
      readonly minHonestOverlap?: number
    }
  | {
      readonly kind: 'supermajority'
      readonly n: number
      /** Scaled quorum rule: `scale * |Q1| >= rhs1` and `scale * |Q2| >= rhs2` (e.g. 3*|Q| >= 2n + 1). */
      readonly scale: number
      readonly rhs1: number
      readonly rhs2?: number
      /** Optional Byzantine fault bound f (0 for crash-fault). */
      readonly f?: number
      readonly minOverlap?: number
    }
  | {
      readonly kind: 'weighted'
      /** Positive integer voting weights for nodes 0 .. n - 1. */
      readonly weights: readonly number[]
      readonly w1: number
      readonly w2: number
      /** Optional Byzantine fault weight budget F (default 0). */
      readonly faultWeight?: number
    }

export type PbQuorumCounterexample = {
  readonly q1Members: readonly number[]
  readonly q2Members: readonly number[]
  readonly byzantineMembers?: readonly number[]
  readonly totalOverlap: readonly number[]
  readonly honestOverlap: readonly number[]
}

export type PbQuorumVerdict =
  | {
      readonly kind: 'proved'
      readonly checked: boolean
      readonly constraints: Constraint[]
      readonly steps: Step[]
      readonly cutsUsed: number
      readonly n: number
      readonly guaranteedOverlap: number
    }
  | {
      readonly kind: 'refuted'
      readonly checked: boolean
      readonly constraints: Constraint[]
      readonly witness: Record<string, number>
      readonly counterexample: PbQuorumCounterexample
      readonly reason: string
    }

export type ParametricPbQuorumSpec =
  | {readonly kind: 'majority'}
  | {readonly kind: 'threshold'}
  | {readonly kind: 'flexible'}
  | {readonly kind: 'byzantine'}
  | {readonly kind: 'flexible-byzantine'}
  /** Invalid variants (for refusal/counterexample verification). */
  | {readonly kind: 'invalid-flexible-le'}
  | {readonly kind: 'invalid-bft-le'}

export type ParametricPbVerdict =
  | {
      readonly kind: 'proved'
      readonly checked: boolean
      readonly constraints: Constraint[]
      readonly steps: Step[]
      readonly cutsUsed: number
    }
  | {
      readonly kind: 'refuted'
      readonly checked: boolean
      readonly constraints: Constraint[]
      readonly witness: Record<string, number>
      readonly reason: string
    }

function cleanLin(raw: Record<string, number>): Lin {
  const out: Lin = Object.create(null)
  for (const [k, v] of Object.entries(raw)) {
    if (v !== 0) out[k] = v
  }
  return out
}

class CuttingPlanesBuilder {
  readonly constraints: Constraint[] = []
  readonly steps: Step[] = []
  private readonly rows: Lin[] = []
  cutsUsed = 0

  addConstraint(raw: Record<string, number>, label: string): number {
    const idx = this.constraints.length
    this.constraints.push({lin: cleanLin(raw), label})
    return idx
  }

  input(index: number): number {
    const id = this.steps.length
    this.steps.push({kind: 'input', index})
    this.rows.push(this.constraints[index]!.lin)
    return id
  }

  combine(a: number, b: number, ma = 1, mb = 1): number {
    const id = this.steps.length
    this.steps.push({kind: 'combine', a, b, ma, mb})
    this.rows.push(add(scale(this.rows[a]!, ma), scale(this.rows[b]!, mb)))
    return id
  }

  cut(of: number, g: number): number {
    const row = this.rows[of]!
    const out: Lin = Object.create(null)
    for (const [key, c] of Object.entries(row)) {
      if (key === '1') continue
      if (c % g !== 0) throw new Error(`CuttingPlanesBuilder.cut: g=${g} does not divide ${key}:${c}`)
      const q = c / g
      if (q !== 0) out[key] = q
    }
    const c1 = Math.ceil((row['1'] ?? 0) / g)
    if (c1 !== 0) out['1'] = c1
    const id = this.steps.length
    this.steps.push({kind: 'cut', of, g})
    this.rows.push(out)
    this.cutsUsed++
    return id
  }
}

type NormalizedUniformSpec = {
  readonly n: number
  readonly f: number
  readonly hasBft: boolean
  /** Quorum 1 linear inequality: `c1 * sum(a_i) >= rhs1` -> `-c1 * sum(a_i) + rhs1 <= 0`. */
  readonly c1: number
  readonly rhs1: number
  /** Quorum 2 linear inequality: `c2 * sum(b_i) >= rhs2` -> `-c2 * sum(b_i) + rhs2 <= 0`. */
  readonly c2: number
  readonly rhs2: number
  /** Effective integer lower bounds after GCD cuts: `ceil(rhs1 / c1)`, `ceil(rhs2 / c2)`. */
  readonly effQ1: number
  readonly effQ2: number
  /** Required number of shared (honest) nodes `t >= 1`. */
  readonly targetOverlap: number
}

function normalizeUniformSpec(spec: Exclude<PbQuorumSpec, {kind: 'weighted'}>): NormalizedUniformSpec {
  const assertNat = (val: number, name: string) => {
    if (!Number.isSafeInteger(val) || val < 0) throw new Error(`pb-quorum: ${name} must be a non-negative safe integer, got ${val}`)
  }
  switch (spec.kind) {
    case 'majority': {
      assertNat(spec.n, 'n')
      const rhs = spec.n + 1 // 2 * |Q| >= n + 1  (strict majority)
      const eff = Math.ceil(rhs / 2)
      return {
        n: spec.n, f: 0, hasBft: false,
        c1: 2, rhs1: rhs, c2: 2, rhs2: rhs,
        effQ1: eff, effQ2: eff,
        targetOverlap: spec.minOverlap ?? 1,
      }
    }
    case 'threshold': {
      assertNat(spec.n, 'n')
      assertNat(spec.k, 'k')
      return {
        n: spec.n, f: 0, hasBft: false,
        c1: 1, rhs1: spec.k, c2: 1, rhs2: spec.k,
        effQ1: spec.k, effQ2: spec.k,
        targetOverlap: spec.minOverlap ?? 1,
      }
    }
    case 'flexible': {
      assertNat(spec.n, 'n')
      assertNat(spec.q1, 'q1')
      assertNat(spec.q2, 'q2')
      return {
        n: spec.n, f: 0, hasBft: false,
        c1: 1, rhs1: spec.q1, c2: 1, rhs2: spec.q2,
        effQ1: spec.q1, effQ2: spec.q2,
        targetOverlap: spec.minOverlap ?? 1,
      }
    }
    case 'byzantine': {
      assertNat(spec.n, 'n')
      assertNat(spec.f, 'f')
      const q1 = spec.q1 ?? Math.max(0, spec.n - spec.f)
      const q2 = spec.q2 ?? Math.max(0, spec.n - spec.f)
      assertNat(q1, 'q1')
      assertNat(q2, 'q2')
      return {
        n: spec.n, f: spec.f, hasBft: true,
        c1: 1, rhs1: q1, c2: 1, rhs2: q2,
        effQ1: q1, effQ2: q2,
        targetOverlap: spec.minHonestOverlap ?? 1,
      }
    }
    case 'supermajority': {
      assertNat(spec.n, 'n')
      assertNat(spec.rhs1, 'rhs1')
      const rhs2 = spec.rhs2 ?? spec.rhs1
      assertNat(rhs2, 'rhs2')
      const f = spec.f ?? 0
      assertNat(f, 'f')
      if (!Number.isSafeInteger(spec.scale) || spec.scale <= 0) {
        throw new Error(`pb-quorum: scale must be a positive safe integer, got ${spec.scale}`)
      }
      return {
        n: spec.n, f, hasBft: f > 0,
        c1: spec.scale, rhs1: spec.rhs1,
        c2: spec.scale, rhs2,
        effQ1: Math.ceil(spec.rhs1 / spec.scale),
        effQ2: Math.ceil(rhs2 / spec.scale),
        targetOverlap: spec.minOverlap ?? 1,
      }
    }
  }
}

function addBoolBounds(b: CuttingPlanesBuilder, varName: string): void {
  b.addConstraint({[varName]: -1}, `${varName} >= 0`)
  b.addConstraint({[varName]: 1, '1': -1}, `${varName} <= 1`)
}

/**
 * Construct a concrete integer counterexample witness for a uniform quorum obligation
 * whenever `effQ1 <= n && effQ2 <= n && effQ1 + effQ2 - n - f < targetOverlap`.
 */
function buildUniformCounterexample(
  u: NormalizedUniformSpec,
  includeVotes: boolean,
): {witness: Record<string, number>, counterexample: PbQuorumCounterexample} {
  const {n, f, hasBft, effQ1, effQ2} = u
  const byzCount = Math.min(f, n)
  const q1Set = new Set<number>()
  const q2Set = new Set<number>()
  const byzSet = new Set<number>()

  // 1. Place Byzantine nodes in {0 .. byzCount - 1}: they may belong to BOTH Q1 and Q2 and equivocate!
  for (let i = 0; i < byzCount; i++) {
    byzSet.add(i)
    if (q1Set.size < effQ1) q1Set.add(i)
    if (q2Set.size < effQ2) q2Set.add(i)
  }

  // 2. Fill remaining Q1 members from honest prefix {byzCount .. n - 1}.
  for (let i = byzCount; i < n && q1Set.size < effQ1; i++) q1Set.add(i)

  // 3. Fill remaining Q2 members from honest suffix {n - 1 .. byzCount} to minimize honest overlap!
  for (let i = n - 1; i >= byzCount && q2Set.size < effQ2; i--) q2Set.add(i)

  const witness: Record<string, number> = {}
  const q1Members: number[] = []
  const q2Members: number[] = []
  const byzantineMembers: number[] = []
  const totalOverlap: number[] = []
  const honestOverlap: number[] = []

  for (let i = 0; i < n; i++) {
    const a = q1Set.has(i) ? 1 : 0
    const b = q2Set.has(i) ? 1 : 0
    const z = byzSet.has(i) ? 1 : 0
    witness[`a_${i}`] = a
    witness[`b_${i}`] = b
    if (hasBft) witness[`z_${i}`] = z
    if (u.targetOverlap > 1) witness[`c_${i}`] = a === 1 && b === 1 && z === 0 ? 1 : 0
    if (includeVotes) {
      witness[`v1_${i}`] = a
      witness[`v2_${i}`] = b
    }
    if (a) q1Members.push(i)
    if (b) q2Members.push(i)
    if (z) byzantineMembers.push(i)
    if (a && b) {
      totalOverlap.push(i)
      if (!z) honestOverlap.push(i)
    }
  }

  return {
    witness,
    counterexample: {
      q1Members,
      q2Members,
      ...(hasBft ? {byzantineMembers} : {}),
      totalOverlap,
      honestOverlap,
    },
  }
}

/**
 * Prove (or refute with a kernel-checked witness) weighted PB quorum intersection
 * over n nodes with positive integer weights `w_0 .. w_{n-1}`.
 */
function proveWeightedPbQuorum(
  spec: Extract<PbQuorumSpec, {kind: 'weighted'}>,
  includeVotes: boolean,
): PbQuorumVerdict {
  const {weights, w1, w2} = spec
  const faultWeight = spec.faultWeight ?? 0
  const hasBft = faultWeight > 0
  const n = weights.length
  if (n === 0) throw new Error('pb-quorum(weighted): weights must be non-empty')
  for (let i = 0; i < n; i++) {
    if (!Number.isSafeInteger(weights[i]) || weights[i]! <= 0) {
      throw new Error(`pb-quorum(weighted): weight[${i}] must be a positive safe integer`)
    }
  }

  const b = new CuttingPlanesBuilder()
  const aUpperIdx: number[] = []
  const bUpperIdx: number[] = []
  const zLowerIdx: number[] = []
  for (let i = 0; i < n; i++) {
    b.addConstraint({[`a_${i}`]: -1}, `a_${i} >= 0`)
    aUpperIdx.push(b.addConstraint({[`a_${i}`]: 1, '1': -1}, `a_${i} <= 1`))
    b.addConstraint({[`b_${i}`]: -1}, `b_${i} >= 0`)
    bUpperIdx.push(b.addConstraint({[`b_${i}`]: 1, '1': -1}, `b_${i} <= 1`))
    if (hasBft) {
      zLowerIdx.push(b.addConstraint({[`z_${i}`]: -1}, `z_${i} >= 0`))
      b.addConstraint({[`z_${i}`]: 1, '1': -1}, `z_${i} <= 1`)
    }
    if (includeVotes) {
      addBoolBounds(b, `v1_${i}`)
      addBoolBounds(b, `v2_${i}`)
    }
  }

  // Weighted quorum constraints: -sum(w_i * a_i) + w1 <= 0, -sum(w_i * b_i) + w2 <= 0, sum(w_i * z_i) - F <= 0
  const q1Lin: Record<string, number> = {'1': w1}
  const q2Lin: Record<string, number> = {'1': w2}
  const fLin: Record<string, number> = {'1': -faultWeight}
  for (let i = 0; i < n; i++) {
    q1Lin[`a_${i}`] = -weights[i]!
    q2Lin[`b_${i}`] = -weights[i]!
    fLin[`z_${i}`] = weights[i]!
  }
  const cQ1 = b.addConstraint(q1Lin, `sum(w_i * a_i) >= ${w1}`)
  const cQ2 = b.addConstraint(q2Lin, `sum(w_i * b_i) >= ${w2}`)
  const cFault = hasBft ? b.addConstraint(fLin, `sum(w_i * z_i) <= ${faultWeight}`) : -1

  const cBack1: number[] = []
  const cBack2: number[] = []
  const cDisjoint: number[] = []
  for (let i = 0; i < n; i++) {
    if (includeVotes) {
      cBack1.push(b.addConstraint({[`a_${i}`]: 1, [`v1_${i}`]: -1}, `a_${i} <= v1_${i}`))
      cBack2.push(b.addConstraint({[`b_${i}`]: 1, [`v2_${i}`]: -1}, `b_${i} <= v2_${i}`))
      cDisjoint.push(
        b.addConstraint(
          hasBft
            ? {[`v1_${i}`]: 1, [`v2_${i}`]: 1, [`z_${i}`]: -1, '1': -1}
            : {[`v1_${i}`]: 1, [`v2_${i}`]: 1, '1': -1},
          hasBft ? `v1_${i} + v2_${i} - z_${i} <= 1` : `v1_${i} + v2_${i} <= 1`,
        ),
      )
    } else {
      cDisjoint.push(
        b.addConstraint(
          hasBft
            ? {[`a_${i}`]: 1, [`b_${i}`]: 1, [`z_${i}`]: -1, '1': -1}
            : {[`a_${i}`]: 1, [`b_${i}`]: 1, '1': -1},
          hasBft ? `a_${i} + b_${i} - z_${i} <= 1` : `a_${i} + b_${i} <= 1`,
        ),
      )
    }
  }

  // Compute common weight GCD g = gcd(w_0, ..., w_{n-1}) for Chvatal-Gomory rounding!
  const g = weights.reduce((acc, w) => gcd(acc, w), weights[0]!)
  const scaledWeights = weights.map(w => w / g)
  const scaledTotal = scaledWeights.reduce((s, w) => s + w, 0)
  const scaledW1 = Math.ceil(w1 / g)
  const scaledW2 = Math.ceil(w2 / g)
  const scaledF = Math.floor(faultWeight / g)

  // Case A: Single quorum infeasible (> total weight): refute directly via Q1 or Q2 + upper bounds!
  if (scaledW1 > scaledTotal || scaledW2 > scaledTotal) {
    const useQ1 = scaledW1 > scaledTotal
    let acc = b.input(useQ1 ? cQ1 : cQ2)
    if (g > 1) acc = b.cut(acc, g)
    const upper = useQ1 ? aUpperIdx : bUpperIdx
    for (let i = 0; i < n; i++) {
      const u = b.input(upper[i]!)
      acc = b.combine(acc, u, 1, scaledWeights[i]!)
    }
    const checked = checkRefutation(b.constraints, b.steps, true)
    return {kind: 'proved', checked, constraints: b.constraints, steps: b.steps, cutsUsed: b.cutsUsed, n, guaranteedOverlap: 1}
  }

  // Case B: Cutting-planes weighted pigeonhole proof succeeds whenever scaledW1 + scaledW2 > scaledTotal + scaledF!
  const margin = scaledW1 + scaledW2 - scaledTotal - scaledF
  if (margin > 0) {
    let s1 = b.input(cQ1)
    if (g > 1) s1 = b.cut(s1, g)
    let s2 = b.input(cQ2)
    if (g > 1) s2 = b.cut(s2, g)
    let acc = b.combine(s1, s2, 1, 1)
    if (hasBft) {
      let sf = b.input(cFault)
      if (g > 1) sf = b.cut(sf, g)
      acc = b.combine(acc, sf, 1, 1)
    }
    for (let i = 0; i < n; i++) {
      let nodeDisj: number
      if (includeVotes) {
        const b1 = b.input(cBack1[i]!)
        const b2 = b.input(cBack2[i]!)
        const d = b.input(cDisjoint[i]!)
        const tmp = b.combine(b1, b2, 1, 1)
        nodeDisj = b.combine(tmp, d, 1, 1)
      } else {
        nodeDisj = b.input(cDisjoint[i]!)
      }
      acc = b.combine(acc, nodeDisj, 1, scaledWeights[i]!)
    }
    const checked = checkRefutation(b.constraints, b.steps, true)
    return {
      kind: 'proved',
      checked,
      constraints: b.constraints,
      steps: b.steps,
      cutsUsed: b.cutsUsed,
      n,
      guaranteedOverlap: margin,
    }
  }

  // Case C: Non-intersecting weighted assignment search (subset-sum DP / greedy) to produce a concrete witness!
  // Assign each node to one of 3 roles: byz (both Q1 & Q2, costs w_i of faultWeight), Q1-only, Q2-only, or neither.
  const order = Array.from({length: n}, (_, i) => i).sort((i, j) => weights[j]! - weights[i]!)
  const aArr = new Array<number>(n).fill(0)
  const bArr = new Array<number>(n).fill(0)
  const zArr = new Array<number>(n).fill(0)
  let remF = faultWeight, cur1 = 0, cur2 = 0
  for (const idx of order) {
    const w = weights[idx]!
    if (hasBft && w <= remF && (cur1 < w1 || cur2 < w2)) {
      zArr[idx] = 1
      aArr[idx] = 1
      bArr[idx] = 1
      remF -= w
      cur1 += w
      cur2 += w
    } else if (cur1 < w1) {
      aArr[idx] = 1
      cur1 += w
    } else if (cur2 < w2) {
      bArr[idx] = 1
      cur2 += w
    }
  }
  const witness: Record<string, number> = {}
  const q1Members: number[] = [], q2Members: number[] = [], byzantineMembers: number[] = []
  const totalOverlap: number[] = [], honestOverlap: number[] = []
  for (let i = 0; i < n; i++) {
    witness[`a_${i}`] = aArr[i]!
    witness[`b_${i}`] = bArr[i]!
    if (hasBft) witness[`z_${i}`] = zArr[i]!
    if (includeVotes) { witness[`v1_${i}`] = aArr[i]!; witness[`v2_${i}`] = bArr[i]! }
    if (aArr[i]) q1Members.push(i)
    if (bArr[i]) q2Members.push(i)
    if (zArr[i]) byzantineMembers.push(i)
    if (aArr[i] && bArr[i]) { totalOverlap.push(i); if (!zArr[i]) honestOverlap.push(i) }
  }
  const checked = checkWitness(b.constraints, witness)
  return {
    kind: 'refuted',
    checked,
    constraints: b.constraints,
    witness,
    counterexample: {
      q1Members,
      q2Members,
      ...(hasBft ? {byzantineMembers} : {}),
      totalOverlap,
      honestOverlap,
    },
    reason: `weighted quorum sum ${w1} + ${w2} <= total weight ${weights.reduce((s, w) => s + w, 0)} + fault weight ${faultWeight}`,
  }
}

/**
 * Core PB cutting-planes encoder/prover for concrete n-node quorum intersection (when `includeVotes = false`)
 * or end-to-end quorum agreement safety (when `includeVotes = true`).
 */
function proveUniformPbQuorum(
  spec: Exclude<PbQuorumSpec, {kind: 'weighted'}>,
  includeVotes: boolean,
): PbQuorumVerdict {
  const u = normalizeUniformSpec(spec)
  const {n, f, hasBft, c1, rhs1, c2, rhs2, effQ1, effQ2, targetOverlap} = u
  if (targetOverlap < 1) throw new Error(`pb-quorum: targetOverlap must be >= 1, got ${targetOverlap}`)

  const b = new CuttingPlanesBuilder()
  const aUpperIdx: number[] = []
  const bUpperIdx: number[] = []

  // 1. Boolean variable bounds: 0 <= a_i, b_i [, z_i, c_i, v1_i, v2_i] <= 1.
  for (let i = 0; i < n; i++) {
    b.addConstraint({[`a_${i}`]: -1}, `a_${i} >= 0`)
    aUpperIdx.push(b.addConstraint({[`a_${i}`]: 1, '1': -1}, `a_${i} <= 1`))
    b.addConstraint({[`b_${i}`]: -1}, `b_${i} >= 0`)
    bUpperIdx.push(b.addConstraint({[`b_${i}`]: 1, '1': -1}, `b_${i} <= 1`))
    if (hasBft) addBoolBounds(b, `z_${i}`)
    if (targetOverlap > 1) addBoolBounds(b, `c_${i}`)
    if (includeVotes) {
      addBoolBounds(b, `v1_${i}`)
      addBoolBounds(b, `v2_${i}`)
    }
  }

  // 2. Quorum cardinality bounds: -c1 * sum(a_i) + rhs1 <= 0, -c2 * sum(b_i) + rhs2 <= 0.
  const q1Lin: Record<string, number> = {'1': rhs1}
  const q2Lin: Record<string, number> = {'1': rhs2}
  for (let i = 0; i < n; i++) {
    q1Lin[`a_${i}`] = -c1
    q2Lin[`b_${i}`] = -c2
  }
  const cQ1 = b.addConstraint(q1Lin, `${c1} * |Q1| >= ${rhs1}`)
  const cQ2 = b.addConstraint(q2Lin, `${c2} * |Q2| >= ${rhs2}`)

  // 3. BFT fault budget: sum(z_i) - f <= 0.
  let cFault = -1
  if (hasBft) {
    const fLin: Record<string, number> = {'1': -f}
    for (let i = 0; i < n; i++) fLin[`z_${i}`] = 1
    cFault = b.addConstraint(fLin, `|Byzantine| <= ${f}`)
  }

  // 4. Per-node voting / disjointness / overlap indicator constraints.
  const cBack1: number[] = []
  const cBack2: number[] = []
  const cNodeClause: number[] = []
  for (let i = 0; i < n; i++) {
    if (includeVotes) {
      cBack1.push(b.addConstraint({[`a_${i}`]: 1, [`v1_${i}`]: -1}, `Q1[${i}] -> V1[${i}]`))
      cBack2.push(b.addConstraint({[`b_${i}`]: 1, [`v2_${i}`]: -1}, `Q2[${i}] -> V2[${i}]`))
      const clause: Record<string, number> = {[`v1_${i}`]: 1, [`v2_${i}`]: 1, '1': -1}
      if (hasBft) clause[`z_${i}`] = -1
      if (targetOverlap > 1) clause[`c_${i}`] = -1
      cNodeClause.push(b.addConstraint(clause, hasBft ? `honest(${i}) -> no equivocation` : `no equivocation(${i})`))
    } else {
      const clause: Record<string, number> = {[`a_${i}`]: 1, [`b_${i}`]: 1, '1': -1}
      if (hasBft) clause[`z_${i}`] = -1
      if (targetOverlap > 1) clause[`c_${i}`] = -1
      cNodeClause.push(b.addConstraint(clause, hasBft ? `honest(${i}) not in Q1∩Q2` : `node(${i}) not in Q1∩Q2`))
    }
  }

  // 5. Negated overlap threshold when targetOverlap > 1: sum(c_i) - (targetOverlap - 1) <= 0.
  let cOverlapCap = -1
  if (targetOverlap > 1) {
    const capLin: Record<string, number> = {'1': -(targetOverlap - 1)}
    for (let i = 0; i < n; i++) capLin[`c_${i}`] = 1
    cOverlapCap = b.addConstraint(capLin, `|honest(Q1 ∩ Q2)| <= ${targetOverlap - 1}`)
  }

  // Case 1: Vacuously unsat if either quorum requires more than n nodes (e.g. n = 0 for strict majority, or q1 > n).
  if (effQ1 > n || effQ2 > n) {
    const useQ1 = effQ1 > n
    let acc = b.input(useQ1 ? cQ1 : cQ2)
    const scaleC = useQ1 ? c1 : c2
    if (scaleC > 1) acc = b.cut(acc, scaleC)
    const upper = useQ1 ? aUpperIdx : bUpperIdx
    for (let i = 0; i < n; i++) acc = b.combine(acc, b.input(upper[i]!), 1, 1)
    const checked = checkRefutation(b.constraints, b.steps, true)
    return {kind: 'proved', checked, constraints: b.constraints, steps: b.steps, cutsUsed: b.cutsUsed, n, guaranteedOverlap: targetOverlap}
  }

  // Case 2: Polynomial O(n) cutting-planes refutation when effQ1 + effQ2 - n - f >= targetOverlap!
  const guaranteedOverlap = effQ1 + effQ2 - n - f
  if (guaranteedOverlap >= targetOverlap) {
    let s1 = b.input(cQ1)
    if (c1 > 1) s1 = b.cut(s1, c1)
    let s2 = b.input(cQ2)
    if (c2 > 1) s2 = b.cut(s2, c2)
    let acc = b.combine(s1, s2, 1, 1)
    if (hasBft) acc = b.combine(acc, b.input(cFault), 1, 1)
    if (targetOverlap > 1) acc = b.combine(acc, b.input(cOverlapCap), 1, 1)

    for (let i = 0; i < n; i++) {
      let nodeStep: number
      if (includeVotes) {
        const b1 = b.input(cBack1[i]!)
        const b2 = b.input(cBack2[i]!)
        const cl = b.input(cNodeClause[i]!)
        nodeStep = b.combine(b.combine(b1, b2, 1, 1), cl, 1, 1)
      } else {
        nodeStep = b.input(cNodeClause[i]!)
      }
      acc = b.combine(acc, nodeStep, 1, 1)
    }

    const checked = checkRefutation(b.constraints, b.steps, true)
    return {
      kind: 'proved',
      checked,
      constraints: b.constraints,
      steps: b.steps,
      cutsUsed: b.cutsUsed,
      n,
      guaranteedOverlap,
    }
  }

  // Case 3: Insufficient quorum sizes -> NEVER prove; build & kernel-verify a concrete counterexample witness!
  const {witness, counterexample} = buildUniformCounterexample(u, includeVotes)
  const checked = checkWitness(b.constraints, witness)
  return {
    kind: 'refuted',
    checked,
    constraints: b.constraints,
    witness,
    counterexample,
    reason: hasBft
      ? `q1 (${effQ1}) + q2 (${effQ2}) <= n (${n}) + f (${f}) + ${targetOverlap - 1}: non-intersecting honest quorums exist`
      : `q1 (${effQ1}) + q2 (${effQ2}) <= n (${n}) + ${targetOverlap - 1}: disjoint quorums exist`,
  }
}

/**
 * Translate a concrete n-node quorum / threshold / pigeonhole intersection obligation
 * into PB linear inequalities + Chvatal-Gomory GCD cuts, returning either:
 *   - a polynomial-size O(n) `Step[]` refutation verified by `core/check.ts::checkRefutation`, or
 *   - a concrete 0/1 counterexample witness verified by `core/check.ts::checkWitness`.
 */
export function provePbQuorumIntersection(spec: PbQuorumSpec): PbQuorumVerdict {
  if (spec.kind === 'weighted') return proveWeightedPbQuorum(spec, false)
  return proveUniformPbQuorum(spec, false)
}

/**
 * End-to-end PB cutting-planes proof (or concrete equivocation counterexample) of quorum
 * agreement safety: two quorums Q1 (for value V1) and Q2 (for conflicting value V2)
 * cannot both commit when honest nodes vote for at most one value.
 */
export function provePbQuorumAgreement(spec: PbQuorumSpec): PbQuorumVerdict {
  if (spec.kind === 'weighted') return proveWeightedPbQuorum(spec, true)
  return proveUniformPbQuorum(spec, true)
}

/**
 * Parametric (unbounded n) O(1)-step cutting-planes refutations (and counterexample refusals)
 * verified directly by `core/check.ts::checkRefutation` / `checkWitness`.
 */
export function proveParametricPbQuorum(spec: ParametricPbQuorumSpec): ParametricPbVerdict {
  const b = new CuttingPlanesBuilder()
  // Common inclusion-exclusion constraints over natural variables n, q1, q2, union, inter:
  //   union <= n  <=>  union - n <= 0
  //   q1 + q2 = union + inter  <=>  q1 + q2 - union - inter <= 0  AND  -q1 - q2 + union + inter <= 0
  const cUnionLeN = b.addConstraint({union: 1, n: -1}, 'union <= n')
  const cInclExcl = b.addConstraint({q1: 1, q2: 1, union: -1, inter: -1}, 'q1 + q2 <= union + inter')
  b.addConstraint({q1: -1, q2: -1, union: 1, inter: 1}, 'union + inter <= q1 + q2')
  for (const name of ['n', 'q1', 'q2', 'union', 'inter']) {
    b.addConstraint({[name]: -1}, `${name} >= 0`)
  }

  switch (spec.kind) {
    case 'majority': {
      // 2*q1 > n  <=> -2*q1 + n + 1 <= 0
      // 2*q2 > n  <=> -2*q2 + n + 1 <= 0
      // Negate inter >= 1 <=> inter <= 0
      const cQ1 = b.addConstraint({q1: -2, n: 1, '1': 1}, '2*q1 > n')
      const cQ2 = b.addConstraint({q2: -2, n: 1, '1': 1}, '2*q2 > n')
      const cNeg = b.addConstraint({inter: 1}, 'not (inter >= 1)')

      // (-2*q1 + n + 1) + (-2*q2 + n + 1) = -2*q1 - 2*q2 + 2*n + 2 <= 0
      // GCD cut (g = 2) -> -q1 - q2 + n + 1 <= 0
      const sSum = b.combine(b.input(cQ1), b.input(cQ2), 1, 1)
      const sCut = b.cut(sSum, 2)
      const s1 = b.combine(sCut, b.input(cInclExcl), 1, 1)
      const s2 = b.combine(s1, b.input(cUnionLeN), 1, 1)
      b.combine(s2, b.input(cNeg), 1, 1)
      const checked = checkRefutation(b.constraints, b.steps, true)
      return {kind: 'proved', checked, constraints: b.constraints, steps: b.steps, cutsUsed: b.cutsUsed}
    }
    case 'threshold': {
      b.addConstraint({k: -1}, 'k >= 0')
      const cPre = b.addConstraint({k: -2, n: 1, '1': 1}, '2*k > n')
      const cQ1 = b.addConstraint({q1: -1, k: 1}, 'q1 >= k')
      const cQ2 = b.addConstraint({q2: -1, k: 1}, 'q2 >= k')
      const cNeg = b.addConstraint({inter: 1}, 'not (inter >= 1)')

      const s1 = b.combine(b.input(cQ1), b.input(cQ2), 1, 1)
      const s2 = b.combine(s1, b.input(cPre), 1, 1)
      const s3 = b.combine(s2, b.input(cInclExcl), 1, 1)
      const s4 = b.combine(s3, b.input(cUnionLeN), 1, 1)
      b.combine(s4, b.input(cNeg), 1, 1)
      const checked = checkRefutation(b.constraints, b.steps, true)
      return {kind: 'proved', checked, constraints: b.constraints, steps: b.steps, cutsUsed: b.cutsUsed}
    }
    case 'flexible': {
      b.addConstraint({k1: -1}, 'k1 >= 0')
      b.addConstraint({k2: -1}, 'k2 >= 0')
      const cPre = b.addConstraint({k1: -1, k2: -1, n: 1, '1': 1}, 'k1 + k2 > n')
      const cQ1 = b.addConstraint({q1: -1, k1: 1}, 'q1 >= k1')
      const cQ2 = b.addConstraint({q2: -1, k2: 1}, 'q2 >= k2')
      const cNeg = b.addConstraint({inter: 1}, 'not (inter >= 1)')

      const s1 = b.combine(b.input(cQ1), b.input(cQ2), 1, 1)
      const s2 = b.combine(s1, b.input(cPre), 1, 1)
      const s3 = b.combine(s2, b.input(cInclExcl), 1, 1)
      const s4 = b.combine(s3, b.input(cUnionLeN), 1, 1)
      b.combine(s4, b.input(cNeg), 1, 1)
      const checked = checkRefutation(b.constraints, b.steps, true)
      return {kind: 'proved', checked, constraints: b.constraints, steps: b.steps, cutsUsed: b.cutsUsed}
    }
    case 'byzantine': {
      b.addConstraint({f: -1}, 'f >= 0')
      const cPre = b.addConstraint({n: -1, f: 3, '1': 1}, 'n > 3*f')
      const cQ1 = b.addConstraint({q1: -1, f: -1, n: 1}, 'q1 + f >= n')
      const cQ2 = b.addConstraint({q2: -1, f: -1, n: 1}, 'q2 + f >= n')
      const cNeg = b.addConstraint({inter: 1, f: -1}, 'not (inter > f)')

      const s1 = b.combine(b.input(cQ1), b.input(cQ2), 1, 1)
      const s2 = b.combine(s1, b.input(cInclExcl), 1, 1)
      const s3 = b.combine(s2, b.input(cUnionLeN), 1, 1)
      const s4 = b.combine(s3, b.input(cNeg), 1, 1)
      b.combine(s4, b.input(cPre), 1, 1)
      const checked = checkRefutation(b.constraints, b.steps, true)
      return {kind: 'proved', checked, constraints: b.constraints, steps: b.steps, cutsUsed: b.cutsUsed}
    }
    case 'flexible-byzantine': {
      b.addConstraint({f: -1}, 'f >= 0')
      b.addConstraint({k1: -1}, 'k1 >= 0')
      b.addConstraint({k2: -1}, 'k2 >= 0')
      const cPre = b.addConstraint({k1: -1, k2: -1, n: 1, f: 1, '1': 1}, 'k1 + k2 > n + f')
      const cQ1 = b.addConstraint({q1: -1, k1: 1}, 'q1 >= k1')
      const cQ2 = b.addConstraint({q2: -1, k2: 1}, 'q2 >= k2')
      const cNeg = b.addConstraint({inter: 1, f: -1}, 'not (inter > f)')

      const s1 = b.combine(b.input(cQ1), b.input(cQ2), 1, 1)
      const s2 = b.combine(s1, b.input(cPre), 1, 1)
      const s3 = b.combine(s2, b.input(cInclExcl), 1, 1)
      const s4 = b.combine(s3, b.input(cUnionLeN), 1, 1)
      b.combine(s4, b.input(cNeg), 1, 1)
      const checked = checkRefutation(b.constraints, b.steps, true)
      return {kind: 'proved', checked, constraints: b.constraints, steps: b.steps, cutsUsed: b.cutsUsed}
    }
    case 'invalid-flexible-le': {
      // Weakened precondition k1 + k2 <= n admits disjoint quorums!
      b.addConstraint({k1: -1}, 'k1 >= 0')
      b.addConstraint({k2: -1}, 'k2 >= 0')
      b.addConstraint({k1: 1, k2: 1, n: -1}, 'k1 + k2 <= n')
      b.addConstraint({q1: -1, k1: 1}, 'q1 >= k1')
      b.addConstraint({q2: -1, k2: 1}, 'q2 >= k2')
      b.addConstraint({inter: 1}, 'not (inter >= 1)')
      const witness = {n: 4, k1: 2, k2: 2, q1: 2, q2: 2, union: 4, inter: 0}
      const checked = checkWitness(b.constraints, witness)
      return {kind: 'refuted', checked, constraints: b.constraints, witness, reason: 'k1 + k2 <= n admits disjoint quorums (n=4, q1=2, q2=2, inter=0)'}
    }
    case 'invalid-bft-le': {
      // Weakened BFT precondition k1 + k2 <= n + f admits zero honest overlap!
      b.addConstraint({f: -1}, 'f >= 0')
      b.addConstraint({k1: -1}, 'k1 >= 0')
      b.addConstraint({k2: -1}, 'k2 >= 0')
      b.addConstraint({k1: 1, k2: 1, n: -1, f: -1}, 'k1 + k2 <= n + f')
      b.addConstraint({q1: -1, k1: 1}, 'q1 >= k1')
      b.addConstraint({q2: -1, k2: 1}, 'q2 >= k2')
      b.addConstraint({inter: 1, f: -1}, 'not (inter > f)')
      const witness = {n: 4, f: 1, k1: 2, k2: 3, q1: 2, q2: 3, union: 4, inter: 1}
      const checked = checkWitness(b.constraints, witness)
      return {kind: 'refuted', checked, constraints: b.constraints, witness, reason: 'k1 + k2 <= n + f admits Byzantine-only intersection (n=4, f=1, q1=2, q2=3, inter=1)'}
    }
  }
}
