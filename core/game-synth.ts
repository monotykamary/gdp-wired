// Untrusted Parity Game + Mean-Payoff / Energy Game synthesis engine (`core/game-synth.ts`).
//
// SOUNDNESS INVARIANT: Nothing in this file is trusted. Every proven liveness, loop termination,
// inductive energy invariant, or nontermination/fair-ring refutation is strictly verified by
// `gdp-wired`'s unmodified trusted kernel (`proveLiveness`, `loopObligations` + `check`,
// `proveLaws` / `checkLaws`, `checkRecur`, or concrete interpreter replay + `refutedBy`).
//
// Contents:
//   1. Quasi-Polynomial Parity Game Solver (Jurdziński–Lazić 2017 succinct ordered-tree progress
//      measures, n^{O(log d)}), primal + dual positional strategies, dense lexicographic rank
//      extraction, adversary winning cycle extraction, and O(|E|) solution self-verification.
//   2. Exact Energy Game Solver (Brim–Chaloupka–Doyen–Gentilini–Raskin 2011 small energy progress
//      measures over BigInt) and Exact Mean-Payoff Game Solver (Karp exact minimum cycle-mean +
//      exact rational Policy Iteration + guaranteed exact Farey binary search over the Energy
//      Game Oracle), with exact integer/rational LP-potential certificates and negative-mean
//      cycle extraction.
//   3. Untrusted synthesis bridges translating parity progress measures and energy/mean-payoff
//      potentials into kernel-verifiable mode-indexed ranks, strong-fairness levels, amortized
//      potential ranks `q·v + Φ(mode)`, inductive energy invariants `resource ≥ c(mode)`, and
//      replayed starving/nonterminating adversary cycles (`Ring` / `Recur`).

import {type C, type E, type Law, type Machine, type Rand, type Request, type State, evalC, evalE, interpret, seeded, walk} from './machine.ts'
import {type Goal, type Liveness, type Loop, type Rat, type Recur, type StepLaw, type Subst, type Tree, check, checkRecur, falseC, livenessHelpful, livenessParts, loopLiveness, loopMachine, loopObligations, plainOf, recurGoal, strongly, substC, substE, trueC} from '../kernel/kernel.ts'
import {clock, grow, proveLaws, proveLiveness, withDeadline} from '../kernel/prove.ts'
import {allowed, watch} from './watch.ts'
import {inferLaws} from './infer.ts'
import {withStageDeadline} from './dsl-deadline.ts'
import {Q0, Q1, bgcd, q, qadd, qcmp, qeq, qmax, qmin, qmul, qsub} from './q.ts'
import type {LeadsVerdict, RankVerdict} from './cycles.ts'
import type {Draws, Ring, RingVerdict} from './live.ts'

// =================================================================================================
// 1. QUASI-POLYNOMIAL PARITY GAME SOLVER (Jurdziński–Lazić Succinct Progress Measures)
// =================================================================================================

export type Player = 0 | 1

export type ParityEdge = {
  from: number
  to: number
  label?: string
}

/**
 * Finite 2-player max-even parity game:
 * - Player 0 (Even / System) wins an infinite play iff the maximum priority visited infinitely
 *   often is even (or Player 1 hits a dead-end).
 * - Player 1 (Odd / Adversary) wins iff the maximum priority visited infinitely often is odd
 *   (or Player 0 hits a dead-end).
 */
export type ParityGame = {
  numVertices: number
  owner: Player[]
  priority: number[]
  edges: ParityEdge[]
}

/**
 * A leaf of the Jurdziński–Lazić universal ordered tree T_{h, μ} (tuple of `h` binary strings
 * with total bit-length <= μ, indexed from highest odd priority down to lowest odd priority),
 * or `'TOP'` (indicating Player 1 wins).
 */
export type SuccinctMeasure = string[] | 'TOP'

export type AdversaryCycle = {
  stem: number[]
  cycle: number[]
  maxPriority: number
}

export type ParitySolution = {
  winners: Player[]
  winning0: number[]
  winning1: number[]
  strategy0: Map<number, number>
  strategy1: Map<number, number>
  measure0: SuccinctMeasure[]
  measure1: SuccinctMeasure[]
  /** Dense order-preserving natural tuples for every vertex in W_0 (indexed highest-to-lowest odd priority). */
  lexRanks0: Map<number, number[]>
  adversaryCycle?: AdversaryCycle
  stats: {
    lifts: number
    height: number
    bitBudget: number
    maxPriority: number
  }
}

/**
 * In-order binary tree ordering on `{0, 1}^*`: `0·s ≺ ε ≺ 1·t`.
 * Equivalent to ordering dyadic rationals `f(ε) = 1/2, f(0·s) = f(s)/2, f(1·s) = (1 + f(s))/2`.
 */
export function compareOrderedString(a: string, b: string): -1 | 0 | 1 {
  const len = Math.min(a.length, b.length)
  for (let i = 0; i < len; i++) {
    const ca = a.charCodeAt(i), cb = b.charCodeAt(i)
    if (ca !== cb) return ca < cb ? -1 : 1
  }
  if (a.length === b.length) return 0
  if (a.length < b.length) {
    // a ended (middle), compare against b[a.length]: '0' < end < '1'
    return b.charCodeAt(a.length) === 48 /* '0' */ ? 1 : -1
  }
  // b ended (middle), compare a[b.length] against end
  return a.charCodeAt(b.length) === 48 /* '0' */ ? -1 : 1
}

export function compareSuccinctMeasure(a: SuccinctMeasure, b: SuccinctMeasure): -1 | 0 | 1 {
  if (a === 'TOP' && b === 'TOP') return 0
  if (a === 'TOP') return 1
  if (b === 'TOP') return -1
  const len = Math.min(a.length, b.length)
  for (let i = 0; i < len; i++) {
    const c = compareOrderedString(a[i]!, b[i]!)
    if (c !== 0) return c
  }
  return 0
}

/** Compares two succinct measures truncated to odd components >= `prio`. */
function compareTruncated(a: SuccinctMeasure, b: SuccinctMeasure, prio: number, height: number): -1 | 0 | 1 {
  if (a === 'TOP' && b === 'TOP') return 0
  if (a === 'TOP') return 1
  if (b === 'TOP') return -1
  const keep = Math.max(0, height - Math.floor(prio / 2))
  for (let i = 0; i < keep; i++) {
    const c = compareOrderedString(a[i]!, b[i]!)
    if (c !== 0) return c
  }
  return 0
}

function bottomMeasure(height: number, bitBudget: number): string[] {
  if (height <= 0) return []
  const out = new Array<string>(height).fill('')
  out[0] = '0'.repeat(bitBudget)
  return out
}

/**
 * Computes the least succinct progress measure `m'` in `T_{height, bitBudget} ∪ {TOP}` such that:
 * - If `prio` is even: `m' >=_{prio} m` (truncated to odd priorities > prio)
 * - If `prio` is odd:  `m' >_{prio} m`  (strictly greater on odd priorities >= prio)
 */
export function progSuccinct(
  m: SuccinctMeasure,
  prio: number,
  height: number,
  bitBudget: number,
): SuccinctMeasure {
  if (m === 'TOP') return 'TOP'
  if (height === 0) return []
  const keep = Math.max(0, height - Math.floor(prio / 2))
  if (prio % 2 === 0) {
    if (keep >= height) return m.slice()
    let used = 0
    for (let i = 0; i < keep; i++) used += m[i]!.length
    const rem = Math.max(0, bitBudget - used)
    const out = new Array<string>(height).fill('')
    for (let i = 0; i < keep; i++) out[i] = m[i]!
    out[keep] = '0'.repeat(rem)
    return out
  }
  // Odd priority: keep >= 1 (since prio <= 2*height - 1).
  // Carry from the lowest kept component `keep - 1` up to `0`.
  for (let c = keep - 1; c >= 0; c--) {
    let usedPrefix = 0
    for (let j = 0; j <= c; j++) usedPrefix += m[j]!.length
    const rem = bitBudget - usedPrefix
    const s = m[c]!
    if (rem > 0) {
      const out = new Array<string>(height).fill('')
      for (let j = 0; j < c; j++) out[j] = m[j]!
      out[c] = s + '1' + '0'.repeat(rem - 1)
      return out
    }
    const lastZero = s.lastIndexOf('0')
    if (lastZero >= 0) {
      const nextS = s.slice(0, lastZero)
      const newRem = s.length - lastZero
      const out = new Array<string>(height).fill('')
      for (let j = 0; j < c; j++) out[j] = m[j]!
      out[c] = nextS
      if (c + 1 < height) out[c + 1] = '0'.repeat(newRem)
      return out
    }
  }
  return 'TOP'
}

/**
 * Parity-preserving priority compression: collapses adjacent distinct priorities of the same parity
 * so the universal-tree height `h` is minimal without changing any play's winner.
 */
function compressPriorities(priorities: number[]): {compressed: number[], maxPrio: number} {
  if (!priorities.length) return {compressed: [], maxPrio: 0}
  const uniq = [...new Set(priorities)].sort((a, b) => a - b)
  const map = new Map<number, number>()
  let cur = uniq[0]! % 2 === 0 ? 0 : 1
  map.set(uniq[0]!, cur)
  for (let i = 1; i < uniq.length; i++) {
    if ((uniq[i]! & 1) !== (cur & 1)) cur++
    map.set(uniq[i]!, cur)
  }
  return {compressed: priorities.map(p => map.get(p)!), maxPrio: cur}
}

function solveParityOneSide(
  numVertices: number,
  owner: Player[],
  compressedPrio: number[],
  maxPrio: number,
  adj: number[][],
  rev: number[][],
  maxLifts: number,
): {measure: SuccinctMeasure[], strategy0: Map<number, number>, lifts: number, height: number, bitBudget: number} {
  const height = Math.floor((maxPrio + 1) / 2)
  // Universal tree with bit budget μ = floor(log2(max(1, n))) has 2^{μ+1} - 1 >= n leaves per level.
  const bitBudget = numVertices <= 1 ? 0 : Math.floor(Math.log2(numVertices))
  const bot = bottomMeasure(height, bitBudget)
  const measure: SuccinctMeasure[] = Array.from({length: numVertices}, (_, v) =>
    adj[v]!.length === 0 && owner[v] === 0 ? 'TOP' : bot.slice(),
  )

  const inQueue = new Uint8Array(numVertices)
  const queue: number[] = []
  let head = 0
  const enqueue = (v: number) => {
    if (!inQueue[v] && measure[v] !== 'TOP') {
      inQueue[v] = 1
      queue.push(v)
    }
  }
  // Seed worklist with odd-priority vertices and predecessors of dead-ends first.
  for (let v = 0; v < numVertices; v++) {
    if (measure[v] === 'TOP') {
      for (const p of rev[v]!) enqueue(p)
    } else if (compressedPrio[v]! % 2 === 1) {
      enqueue(v)
    }
  }
  for (let v = 0; v < numVertices; v++) enqueue(v)

  let lifts = 0
  while (head < queue.length && lifts < maxLifts) {
    const v = queue[head++]!
    inQueue[v] = 0
    if (measure[v] === 'TOP') continue
    const outs = adj[v]!
    if (!outs.length) continue
    const p = compressedPrio[v]!
    let best: SuccinctMeasure = progSuccinct(measure[outs[0]!]!, p, height, bitBudget)
    if (owner[v] === 0) {
      for (let i = 1; i < outs.length; i++) {
        const cand = progSuccinct(measure[outs[i]!]!, p, height, bitBudget)
        if (compareSuccinctMeasure(cand, best) < 0) best = cand
      }
    } else {
      for (let i = 1; i < outs.length; i++) {
        const cand = progSuccinct(measure[outs[i]!]!, p, height, bitBudget)
        if (compareSuccinctMeasure(cand, best) > 0) best = cand
      }
    }
    if (compareSuccinctMeasure(best, measure[v]!) > 0) {
      measure[v] = best
      lifts++
      for (const pred of rev[v]!) enqueue(pred)
    }
  }

  const strategy0 = new Map<number, number>()
  for (let v = 0; v < numVertices; v++) {
    if (measure[v] === 'TOP' || owner[v] !== 0) continue
    const outs = adj[v]!
    if (!outs.length) continue
    const p = compressedPrio[v]!
    let bestTo = outs[0]!
    let bestM = progSuccinct(measure[bestTo]!, p, height, bitBudget)
    for (let i = 1; i < outs.length; i++) {
      const to = outs[i]!
      const cand = progSuccinct(measure[to]!, p, height, bitBudget)
      if (compareSuccinctMeasure(cand, bestM) < 0) {
        bestM = cand
        bestTo = to
      }
    }
    strategy0.set(v, bestTo)
  }

  return {measure, strategy0, lifts, height, bitBudget}
}

/**
 * Extracts dense, strictly order-preserving natural-number tuples from succinct progress measures
 * on `W_0`. Each coordinate `c` maps distinct ordered binary strings to `0, 1, ..., k_c - 1`.
 */
function denseLexRanks(measure: SuccinctMeasure[], height: number): Map<number, number[]> {
  const out = new Map<number, number[]>()
  if (height === 0) {
    for (let v = 0; v < measure.length; v++) if (measure[v] !== 'TOP') out.set(v, [0])
    return out
  }
  const tables: Map<string, number>[] = []
  for (let c = 0; c < height; c++) {
    const vals = new Set<string>()
    for (const m of measure) if (m !== 'TOP') vals.add(m[c]!)
    const sorted = [...vals].sort(compareOrderedString)
    tables.push(new Map(sorted.map((s, idx) => [s, idx])))
  }
  for (let v = 0; v < measure.length; v++) {
    const m = measure[v]!
    if (m === 'TOP') continue
    out.set(v, tables.map((tab, c) => tab.get(m[c]!)!))
  }
  return out
}

/**
 * Extracts a concrete adversary winning cycle (odd max priority) reachable inside `W_1` when
 * Player 1 follows `sol.strategy1` (and Player 0 picks any legal move remaining in `W_1`).
 */
export function extractAdversaryCycle(
  game: ParityGame,
  sol: Pick<ParitySolution, 'winning1' | 'strategy1'>,
  startVertex?: number,
): AdversaryCycle | undefined {
  if (!sol.winning1.length) return undefined
  const inW1 = new Set(sol.winning1)
  const adj: number[][] = Array.from({length: game.numVertices}, () => [])
  for (const e of game.edges) if (inW1.has(e.from) && inW1.has(e.to)) adj[e.from]!.push(e.to)

  const roots = startVertex !== undefined && inW1.has(startVertex)
    ? [startVertex, ...sol.winning1.filter(v => v !== startVertex)]
    : sol.winning1

  for (const root of roots) {
    const path: number[] = []
    const pos = new Map<number, number>()
    let cur: number | undefined = root
    while (cur !== undefined) {
      const seenAt = pos.get(cur)
      if (seenAt !== undefined) {
        const cycle = path.slice(seenAt)
        const maxPriority = Math.max(...cycle.map(v => game.priority[v]!))
        if (maxPriority % 2 === 1) {
          return {stem: path.slice(0, seenAt), cycle, maxPriority}
        }
        break
      }
      pos.set(cur, path.length)
      path.push(cur)
      if (game.owner[cur] === 1) {
        cur = sol.strategy1.get(cur)
      } else {
        // Player 0 moves inside W_1 (since W_1 is a trap for Player 0, all successors stay in W_1).
        const outs = adj[cur]!
        cur = outs.length ? outs[0] : undefined
      }
    }
  }
  return undefined
}

/**
 * Solves a finite 2-player max-even parity game using Jurdziński–Lazić succinct progress measures
 * (both primal for W_0 / σ_0 and dual restricted to W_1 for σ_1 + adversary cycle extraction).
 */
export function solveParityGame(
  game: ParityGame,
  opts: {maxLifts?: number} = {},
): ParitySolution {
  const n = game.numVertices
  if (n === 0) {
    return {
      winners: [],
      winning0: [],
      winning1: [],
      strategy0: new Map(),
      strategy1: new Map(),
      measure0: [],
      measure1: [],
      lexRanks0: new Map(),
      stats: {lifts: 0, height: 0, bitBudget: 0, maxPriority: 0},
    }
  }
  const maxLifts = opts.maxLifts ?? 500_000
  const adj: number[][] = Array.from({length: n}, () => [])
  const rev: number[][] = Array.from({length: n}, () => [])
  for (const e of game.edges) {
    if (e.from < 0 || e.from >= n || e.to < 0 || e.to >= n) continue
    if (!adj[e.from]!.includes(e.to)) {
      adj[e.from]!.push(e.to)
      rev[e.to]!.push(e.from)
    }
  }

  const {compressed, maxPrio} = compressPriorities(game.priority)
  const primal = solveParityOneSide(n, game.owner, compressed, maxPrio, adj, rev, maxLifts)

  const winners: Player[] = Array.from({length: n}, (_, v) => (primal.measure[v] === 'TOP' ? 1 : 0))
  const winning0: number[] = []
  const winning1: number[] = []
  for (let v = 0; v < n; v++) (winners[v] === 0 ? winning0 : winning1).push(v)

  // Dual solve restricted to W_1 to extract exact positional winning strategy σ_1 and dual measure.
  const strategy1 = new Map<number, number>()
  const measure1: SuccinctMeasure[] = Array.from({length: n}, () => 'TOP')
  let totalLifts = primal.lifts

  if (winning1.length > 0) {
    const idxOf = new Map(winning1.map((v, i) => [v, i]))
    const m1 = winning1.length
    const dualOwner: Player[] = winning1.map(v => (game.owner[v] === 0 ? 1 : 0))
    const dualOrigPrio = winning1.map(v => game.priority[v]! + 1)
    const {compressed: dComp, maxPrio: dMax} = compressPriorities(dualOrigPrio)
    const dAdj: number[][] = Array.from({length: m1}, () => [])
    const dRev: number[][] = Array.from({length: m1}, () => [])
    for (const v of winning1) {
      const iv = idxOf.get(v)!
      for (const to of adj[v]!) {
        const ito = idxOf.get(to)
        if (ito !== undefined) {
          dAdj[iv]!.push(ito)
          dRev[ito]!.push(iv)
        }
      }
    }
    const dual = solveParityOneSide(m1, dualOwner, dComp, dMax, dAdj, dRev, maxLifts)
    totalLifts += dual.lifts
    for (let i = 0; i < m1; i++) {
      const origV = winning1[i]!
      measure1[origV] = dual.measure[i]!
      const toIdx = dual.strategy0.get(i)
      if (toIdx !== undefined) strategy1.set(origV, winning1[toIdx]!)
    }
  }

  const lexRanks0 = denseLexRanks(primal.measure, primal.height)
  const adversaryCycle = extractAdversaryCycle(game, {winning1, strategy1})

  return {
    winners,
    winning0,
    winning1,
    strategy0: primal.strategy0,
    strategy1,
    measure0: primal.measure,
    measure1,
    lexRanks0,
    ...(adversaryCycle ? {adversaryCycle} : {}),
    stats: {
      lifts: totalLifts,
      height: primal.height,
      bitBudget: primal.bitBudget,
      maxPriority: Math.max(0, ...game.priority),
    },
  }
}

/**
 * Independent O(|E|) certificate verifier for a parity game solution: checks that W_0 is a trap
 * for Player 1 with a valid progress measure under σ_0, and W_1 is a trap for Player 0 with a
 * valid dual progress measure under σ_1.
 */
export function verifyParitySolution(game: ParityGame, sol: ParitySolution): {valid: boolean, why?: string} {
  const n = game.numVertices
  if (sol.winners.length !== n) return {valid: false, why: 'winner vector length mismatch'}
  const adj: number[][] = Array.from({length: n}, () => [])
  for (const e of game.edges) adj[e.from]!.push(e.to)
  const {compressed, maxPrio} = compressPriorities(game.priority)
  const height = Math.floor((maxPrio + 1) / 2)

  for (let v = 0; v < n; v++) {
    const w = sol.winners[v]!
    if (w === 0) {
      if (sol.measure0[v] === 'TOP') return {valid: false, why: `v=${v} in W0 has TOP measure`}
      const p = compressed[v]!
      if (game.owner[v] === 0) {
        const to = sol.strategy0.get(v)
        if (to === undefined || !adj[v]!.includes(to)) return {valid: false, why: `v=${v} in W0 missing valid σ0 move`}
        if (sol.winners[to] !== 0) return {valid: false, why: `σ0(${v})=${to} leaves W0`}
        const cmp = compareTruncated(sol.measure0[v]!, sol.measure0[to]!, p, height)
        if (p % 2 === 1 ? cmp <= 0 : cmp < 0) return {valid: false, why: `progress inequality fails on σ0(${v})->${to}`}
      } else {
        for (const to of adj[v]!) {
          if (sol.winners[to] !== 0) return {valid: false, why: `adversary move ${v}->${to} leaves W0`}
          const cmp = compareTruncated(sol.measure0[v]!, sol.measure0[to]!, p, height)
          if (p % 2 === 1 ? cmp <= 0 : cmp < 0) return {valid: false, why: `progress inequality fails on ${v}->${to}`}
        }
      }
    } else {
      if (sol.measure1[v] === 'TOP') return {valid: false, why: `v=${v} in W1 has TOP dual measure`}
      const dualPrios = sol.winning1.map(u => game.priority[u]! + 1)
      const {compressed: dComp, maxPrio: dMax} = compressPriorities(dualPrios)
      const dHeight = Math.floor((dMax + 1) / 2)
      const dPrioOf = new Map(sol.winning1.map((u, i) => [u, dComp[i]!]))
      const dp = dPrioOf.get(v)!
      if (game.owner[v] === 1) {
        const to = sol.strategy1.get(v)
        if (to === undefined || !adj[v]!.includes(to)) return {valid: false, why: `v=${v} in W1 missing valid σ1 move`}
        if (sol.winners[to] !== 1) return {valid: false, why: `σ1(${v})=${to} leaves W1`}
        const cmp = compareTruncated(sol.measure1[v]!, sol.measure1[to]!, dp, dHeight)
        if (dp % 2 === 1 ? cmp <= 0 : cmp < 0) return {valid: false, why: `dual progress inequality fails on σ1(${v})->${to}`}
      } else {
        for (const to of adj[v]!) {
          if (sol.winners[to] !== 1) return {valid: false, why: `Player 0 move ${v}->${to} escapes W1`}
          const cmp = compareTruncated(sol.measure1[v]!, sol.measure1[to]!, dp, dHeight)
          if (dp % 2 === 1 ? cmp <= 0 : cmp < 0) return {valid: false, why: `dual progress inequality fails on ${v}->${to}`}
        }
      }
    }
  }
  return {valid: true}
}

// =================================================================================================
// 2. EXACT MEAN-PAYOFF & ENERGY GAME SOLVER
// =================================================================================================

export type WeightedEdge = {
  from: number
  to: number
  weight: number
  label?: string
}

/**
 * Finite 2-player weighted game:
 * - Player 0 (Maximizer / System) maximizes mean payoff (or maintains non-negative energy).
 * - Player 1 (Minimizer / Adversary) minimizes mean payoff (or tries to drain energy to -∞).
 */
export type WeightedGame = {
  numVertices: number
  owner: Player[]
  edges: WeightedEdge[]
}

export type NegativeCycle = {
  vertices: number[]
  edges: WeightedEdge[]
  totalWeight: bigint
  mean: Rat
}

export type EnergySolution = {
  winners: Player[]
  winning0: number[]
  winning1: number[]
  /** Exact minimum sufficient initial credit `c(v) ∈ ℕ` for `v ∈ W_0`, or `null` for `v ∈ W_1`. */
  minCredit: (bigint | null)[]
  strategy0: Map<number, number>
  strategy1: Map<number, number>
  negativeCycle?: NegativeCycle
  stats: {
    lifts: number
    creditCap: bigint
  }
}

export type MeanPayoffSolution = {
  /** Exact rational mean-payoff value `ν*(v) = p_v / q_v` for every vertex `v`. */
  values: Rat[]
  strategy0: Map<number, number>
  strategy1: Map<number, number>
  /**
   * Exact integer potentials `Φ(v) ∈ ℤ` (scaled by `scaleQ`) certifying the lower bound
   * `scaleQ · w(u, v) + Φ(u) - Φ(v) >= scaleQ · ν*(u)` on every edge staying in the same value class.
   */
  potentials0: Map<number, bigint>
  scaleQ: bigint
  method: 'policy-iteration' | 'energy-binary-search'
  negativeCycle?: NegativeCycle
  stats: {
    iterations: number
    energyCalls: number
  }
}

export type KarpResult = {
  mean: Rat
  cycleVertices: number[]
  cycleEdges: WeightedEdge[]
  /** Exact integer potential `π` satisfying `π[v] - π[u] <= q·w(u,v) - p` on every edge of the SCC. */
  potential: bigint[]
  scaleQ: bigint
}

function tarjanSCC(n: number, adj: number[][]): number[][] {
  const index = new Int32Array(n).fill(-1)
  const low = new Int32Array(n)
  const onStack = new Uint8Array(n)
  const stack: number[] = []
  const comps: number[][] = []
  let next = 0

  const dfs = (u: number) => {
    index[u] = low[u] = next++
    stack.push(u)
    onStack[u] = 1
    for (const v of adj[u]!) {
      if (index[v] === -1) {
        dfs(v)
        if (low[v]! < low[u]!) low[u] = low[v]!
      } else if (onStack[v]) {
        if (index[v]! < low[u]!) low[u] = index[v]!
      }
    }
    if (low[u] === index[u]) {
      const comp: number[] = []
      while (true) {
        const w = stack.pop()!
        onStack[w] = 0
        comp.push(w)
        if (w === u) break
      }
      comps.push(comp)
    }
  }
  for (let u = 0; u < n; u++) if (index[u] === -1) dfs(u)
  // Tarjan emits SCCs in reverse topological order (sinks first).
  return comps
}

/**
 * Karp's exact O(n·m) minimum cycle-mean algorithm on a directed weighted graph, returning the
 * exact rational minimum cycle mean `p/q`, a concrete witness simple cycle achieving `p/q`, and
 * an exact integer LP-dual potential `π` certifying that no cycle has mean `< p/q`.
 */
export function karpMinCycleMean(numVertices: number, edges: WeightedEdge[]): KarpResult | undefined {
  if (numVertices === 0 || !edges.length) return undefined
  const adjIdx: number[][] = Array.from({length: numVertices}, () => [])
  for (const e of edges) adjIdx[e.from]!.push(e.to)
  const comps = tarjanSCC(numVertices, adjIdx)

  let globalBest: KarpResult | undefined

  for (const comp of comps) {
    const localIdx = new Map(comp.map((v, i) => [v, i]))
    const localEdges: {u: number, v: number, w: bigint, orig: WeightedEdge}[] = []
    for (const e of edges) {
      const u = localIdx.get(e.from), v = localIdx.get(e.to)
      if (u !== undefined && v !== undefined) {
        localEdges.push({u, v, w: BigInt(Math.round(e.weight)), orig: e})
      }
    }
    if (!localEdges.length) continue
    const k = comp.length
    // dp[t][v] = min weight walk of length t ending at v (super-source initialization dp[0][*] = 0).
    const dp: (bigint | null)[][] = Array.from({length: k + 1}, () => new Array<bigint | null>(k).fill(null))
    for (let v = 0; v < k; v++) dp[0]![v] = 0n
    for (let t = 1; t <= k; t++) {
      const prev = dp[t - 1]!, cur = dp[t]!
      for (const e of localEdges) {
        const pu = prev[e.u]
        if (pu === null || pu === undefined) continue
        const cand = pu + e.w
        if (cur[e.v] === null || cur[e.v] === undefined || cand < cur[e.v]!) cur[e.v] = cand
      }
    }

    let compMean: Rat | undefined
    for (let v = 0; v < k; v++) {
      const dk = dp[k]![v]
      if (dk === null || dk === undefined) continue
      let maxRatio: Rat | undefined
      for (let t = 0; t < k; t++) {
        const dt = dp[t]![v]
        if (dt === null || dt === undefined) continue
        const ratio = q(dk - dt, BigInt(k - t))
        if (!maxRatio || qcmp(ratio, maxRatio) > 0) maxRatio = ratio
      }
      if (maxRatio && (!compMean || qcmp(maxRatio, compMean) < 0)) compMean = maxRatio
    }
    if (!compMean) continue

    if (!globalBest || qcmp(compMean, globalBest.mean) < 0) {
      // Extract exact integer potential π on this SCC under reweighted edges w'(e) = q*w(e) - p >= 0
      // and extract a zero-weight tight cycle.
      const pNum = compMean.num, qDen = compMean.den
      const dist = new Array<bigint>(k).fill(0n)
      for (let iter = 0; iter < k; iter++) {
        let changed = false
        for (const e of localEdges) {
          const rw = qDen * e.w - pNum
          const cand = dist[e.u]! + rw
          if (cand < dist[e.v]!) {
            dist[e.v] = cand
            changed = true
          }
        }
        if (!changed) break
      }

      // Tight edges: dist[u] + (q*w - p) == dist[v]. Every minimum-mean cycle consists solely of tight edges.
      const tightAdj: {to: number, orig: WeightedEdge}[][] = Array.from({length: k}, () => [])
      for (const e of localEdges) {
        if (dist[e.u]! + (qDen * e.w - pNum) === dist[e.v]!) {
          tightAdj[e.u]!.push({to: e.v, orig: e.orig})
        }
      }

      // DFS for a simple cycle in the tight subgraph.
      const color = new Uint8Array(k) // 0=unvisited, 1=on-stack, 2=done
      const stackV: number[] = []
      const stackE: WeightedEdge[] = []
      let cycleVertices: number[] = []
      let cycleEdges: WeightedEdge[] = []

      const findCycle = (u: number): boolean => {
        color[u] = 1
        stackV.push(u)
        for (const nxt of tightAdj[u]!) {
          if (color[nxt.to] === 1) {
            const idx = stackV.indexOf(nxt.to)
            cycleVertices = stackV.slice(idx).map(li => comp[li]!)
            cycleEdges = [...stackE.slice(idx), nxt.orig]
            return true
          }
          if (color[nxt.to] === 0) {
            stackE.push(nxt.orig)
            if (findCycle(nxt.to)) return true
            stackE.pop()
          }
        }
        stackV.pop()
        color[u] = 2
        return false
      }
      for (let u = 0; u < k && !cycleVertices.length; u++) {
        if (color[u] === 0) findCycle(u)
      }

      // Full-graph potential array (only meaningful on this SCC unless single SCC).
      const fullPot = new Array<bigint>(numVertices).fill(0n)
      for (let i = 0; i < k; i++) fullPot[comp[i]!] = dist[i]!
      globalBest = {
        mean: compMean,
        cycleVertices,
        cycleEdges,
        potential: fullPot,
        scaleQ: qDen,
      }
    }
  }

  return globalBest
}

/**
 * Solves a 2-player Energy Game (threshold 0) using Brim–Chaloupka–Doyen–Gentilini–Raskin (2011)
 * small energy progress measures with exact BigInt arithmetic.
 */
export function solveEnergyGame(
  game: WeightedGame,
  opts: {maxLifts?: number} = {},
): EnergySolution {
  const n = game.numVertices
  if (n === 0) {
    return {
      winners: [],
      winning0: [],
      winning1: [],
      minCredit: [],
      strategy0: new Map(),
      strategy1: new Map(),
      stats: {lifts: 0, creditCap: 0n},
    }
  }
  const maxLifts = opts.maxLifts ?? 500_000
  const adj: {to: number, w: bigint, orig: WeightedEdge}[][] = Array.from({length: n}, () => [])
  const rev: number[][] = Array.from({length: n}, () => [])
  for (const e of game.edges) {
    if (e.from < 0 || e.from >= n || e.to < 0 || e.to >= n) continue
    adj[e.from]!.push({to: e.to, w: BigInt(Math.round(e.weight)), orig: e})
    if (!rev[e.to]!.includes(e.from)) rev[e.to]!.push(e.from)
  }

  // Exact upper bound M on finite minimum initial credit: sum over vertices of max outgoing drop.
  let creditCap = 0n
  for (let v = 0; v < n; v++) {
    let worstDrop = 0n
    for (const e of adj[v]!) if (-e.w > worstDrop) worstDrop = -e.w
    creditCap += worstDrop
  }

  const req = (val: bigint | null, w: bigint): bigint | null => {
    if (val === null) return null
    const need = val - w
    if (need > creditCap) return null
    return need < 0n ? 0n : need
  }
  const cmpCredit = (a: bigint | null, b: bigint | null): -1 | 0 | 1 => {
    if (a === null && b === null) return 0
    if (a === null) return 1
    if (b === null) return -1
    return a < b ? -1 : a > b ? 1 : 0
  }

  const credit: (bigint | null)[] = Array.from({length: n}, (_, v) =>
    adj[v]!.length === 0 && game.owner[v] === 0 ? null : 0n,
  )

  const inQueue = new Uint8Array(n)
  const queue: number[] = []
  let head = 0
  const enqueue = (v: number) => {
    if (!inQueue[v] && credit[v] !== null) {
      inQueue[v] = 1
      queue.push(v)
    }
  }
  for (let v = 0; v < n; v++) {
    if (credit[v] === null) {
      for (const p of rev[v]!) enqueue(p)
    } else if (adj[v]!.some(e => e.w < 0n)) {
      enqueue(v)
    }
  }
  for (let v = 0; v < n; v++) enqueue(v)

  let lifts = 0
  while (head < queue.length && lifts < maxLifts) {
    const v = queue[head++]!
    inQueue[v] = 0
    if (credit[v] === null) continue
    const outs = adj[v]!
    if (!outs.length) continue
    let best: bigint | null = req(credit[outs[0]!.to]!, outs[0]!.w)
    if (game.owner[v] === 0) {
      for (let i = 1; i < outs.length; i++) {
        const cand = req(credit[outs[i]!.to]!, outs[i]!.w)
        if (cmpCredit(cand, best) < 0) best = cand
      }
    } else {
      for (let i = 1; i < outs.length; i++) {
        const cand = req(credit[outs[i]!.to]!, outs[i]!.w)
        if (cmpCredit(cand, best) > 0) best = cand
      }
    }
    if (cmpCredit(best, credit[v]!) > 0) {
      credit[v] = best
      lifts++
      for (const pred of rev[v]!) enqueue(pred)
    }
  }

  const winners: Player[] = Array.from({length: n}, (_, v) => (credit[v] === null ? 1 : 0))
  const winning0: number[] = []
  const winning1: number[] = []
  for (let v = 0; v < n; v++) (winners[v] === 0 ? winning0 : winning1).push(v)

  const strategy0 = new Map<number, number>()
  for (const v of winning0) {
    if (game.owner[v] !== 0 || !adj[v]!.length) continue
    let bestTo = adj[v]![0]!.to
    let bestReq = req(credit[bestTo]!, adj[v]![0]!.w)
    for (let i = 1; i < adj[v]!.length; i++) {
      const e = adj[v]![i]!
      const r = req(credit[e.to]!, e.w)
      if (cmpCredit(r, bestReq) < 0) {
        bestReq = r
        bestTo = e.to
      }
    }
    strategy0.set(v, bestTo)
  }

  // Extract Player 1's winning strategy and a negative-mean cycle on W_1 (if non-empty).
  const strategy1 = new Map<number, number>()
  let negativeCycle: NegativeCycle | undefined
  if (winning1.length > 0) {
    // Dual energy game on W_1: swap players, negate weights, and subtract 1 (strictly negative mean => mean <= -1/|W_1|,
    // so multiplying weights by |W_1| and adding -1 on negated edges ensures Player 1 wins the dual energy game!).
    const m1 = winning1.length
    const idxOf = new Map(winning1.map((v, i) => [v, i]))
    const dualEdges: WeightedEdge[] = []
    for (const v of winning1) {
      const iv = idxOf.get(v)!
      for (const e of adj[v]!) {
        const ito = idxOf.get(e.to)
        if (ito !== undefined) {
          // Player 1 wants mean <= -1/m1  <=>  m1 * (-w) - 1 >= 0!
          dualEdges.push({from: iv, to: ito, weight: -m1 * Number(e.w) - 1})
        }
      }
    }
    const dualOwner: Player[] = winning1.map(v => (game.owner[v] === 0 ? 1 : 0))
    const dualSol = solveEnergyGameNoDual({numVertices: m1, owner: dualOwner, edges: dualEdges}, maxLifts)
    for (let i = 0; i < m1; i++) {
      const origV = winning1[i]!
      if (game.owner[origV] === 1) {
        const toIdx = dualSol.strategy0.get(i)
        if (toIdx !== undefined) strategy1.set(origV, winning1[toIdx]!)
      }
    }
    // Extract concrete negative-mean cycle in the 1-player graph G[W_1, σ_1] using Karp.
    const inducedEdges: WeightedEdge[] = []
    for (const v of winning1) {
      if (game.owner[v] === 1) {
        const to = strategy1.get(v)
        if (to !== undefined) {
          // pick minimum-weight edge v -> to
          const best = adj[v]!.filter(e => e.to === to).sort((a, b) => (a.w < b.w ? -1 : a.w > b.w ? 1 : 0))[0]
          if (best) inducedEdges.push(best.orig)
        }
      } else {
        for (const e of adj[v]!) if (idxOf.has(e.to)) inducedEdges.push(e.orig)
      }
    }
    const karp = karpMinCycleMean(n, inducedEdges)
    if (karp && qcmp(karp.mean, Q0) < 0 && karp.cycleEdges.length) {
      const totalWeight = karp.cycleEdges.reduce((acc, e) => acc + BigInt(Math.round(e.weight)), 0n)
      negativeCycle = {vertices: karp.cycleVertices, edges: karp.cycleEdges, totalWeight, mean: karp.mean}
    }
  }

  return {
    winners,
    winning0,
    winning1,
    minCredit: credit,
    strategy0,
    strategy1,
    ...(negativeCycle ? {negativeCycle} : {}),
    stats: {lifts, creditCap},
  }
}

/** Internal single-pass energy solver (without recursing into dual extraction). */
function solveEnergyGameNoDual(
  game: WeightedGame,
  maxLifts: number,
  bigEdges?: {from: number, to: number, w: bigint}[],
): {winners: Player[], minCredit: (bigint | null)[], strategy0: Map<number, number>, lifts: number} {
  const n = game.numVertices
  const adj: {to: number, w: bigint}[][] = Array.from({length: n}, () => [])
  const rev: number[][] = Array.from({length: n}, () => [])
  if (bigEdges) {
    for (const e of bigEdges) {
      adj[e.from]!.push({to: e.to, w: e.w})
      if (!rev[e.to]!.includes(e.from)) rev[e.to]!.push(e.from)
    }
  } else {
    for (const e of game.edges) {
      adj[e.from]!.push({to: e.to, w: BigInt(Math.round(e.weight))})
      if (!rev[e.to]!.includes(e.from)) rev[e.to]!.push(e.from)
    }
  }
  let creditCap = 0n
  for (let v = 0; v < n; v++) {
    let worstDrop = 0n
    for (const e of adj[v]!) if (-e.w > worstDrop) worstDrop = -e.w
    creditCap += worstDrop
  }
  const req = (val: bigint | null, w: bigint): bigint | null => {
    if (val === null) return null
    const need = val - w
    if (need > creditCap) return null
    return need < 0n ? 0n : need
  }
  const cmp = (a: bigint | null, b: bigint | null): -1 | 0 | 1 =>
    a === null && b === null ? 0 : a === null ? 1 : b === null ? -1 : a < b ? -1 : a > b ? 1 : 0

  const credit: (bigint | null)[] = Array.from({length: n}, (_, v) =>
    adj[v]!.length === 0 && game.owner[v] === 0 ? null : 0n,
  )
  const inQ = new Uint8Array(n)
  const queue: number[] = []
  let head = 0
  const enq = (v: number) => {
    if (!inQ[v] && credit[v] !== null) {
      inQ[v] = 1
      queue.push(v)
    }
  }
  for (let v = 0; v < n; v++) {
    if (credit[v] === null) for (const p of rev[v]!) enq(p)
    else if (adj[v]!.some(e => e.w < 0n)) enq(v)
  }
  for (let v = 0; v < n; v++) enq(v)

  let lifts = 0
  while (head < queue.length && lifts < maxLifts) {
    const v = queue[head++]!
    inQ[v] = 0
    if (credit[v] === null) continue
    const outs = adj[v]!
    if (!outs.length) continue
    let best = req(credit[outs[0]!.to]!, outs[0]!.w)
    if (game.owner[v] === 0) {
      for (let i = 1; i < outs.length; i++) {
        const c = req(credit[outs[i]!.to]!, outs[i]!.w)
        if (cmp(c, best) < 0) best = c
      }
    } else {
      for (let i = 1; i < outs.length; i++) {
        const c = req(credit[outs[i]!.to]!, outs[i]!.w)
        if (cmp(c, best) > 0) best = c
      }
    }
    if (cmp(best, credit[v]!) > 0) {
      credit[v] = best
      lifts++
      for (const p of rev[v]!) enq(p)
    }
  }
  const winners: Player[] = Array.from({length: n}, (_, v) => (credit[v] === null ? 1 : 0))
  const strategy0 = new Map<number, number>()
  for (let v = 0; v < n; v++) {
    if (credit[v] === null || game.owner[v] !== 0 || !adj[v]!.length) continue
    let bestTo = adj[v]![0]!.to
    let bestReq = req(credit[bestTo]!, adj[v]![0]!.w)
    for (let i = 1; i < adj[v]!.length; i++) {
      const e = adj[v]![i]!
      const r = req(credit[e.to]!, e.w)
      if (cmp(r, bestReq) < 0) {
        bestReq = r
        bestTo = e.to
      }
    }
    strategy0.set(v, bestTo)
  }
  return {winners, minCredit: credit, strategy0, lifts}
}

/** Independent O(|E|) verifier for an Energy Game solution's potential inequalities on W_0. */
export function verifyEnergySolution(game: WeightedGame, sol: EnergySolution): {valid: boolean, why?: string} {
  const n = game.numVertices
  const adj: WeightedEdge[][] = Array.from({length: n}, () => [])
  for (const e of game.edges) adj[e.from]!.push(e)
  for (let v = 0; v < n; v++) {
    if (sol.winners[v] === 0) {
      const cv = sol.minCredit[v]
      if (cv === null || cv === undefined || cv < 0n) return {valid: false, why: `v=${v} in W0 has invalid credit`}
      if (game.owner[v] === 0) {
        const to = sol.strategy0.get(v)
        if (to === undefined) return {valid: false, why: `v=${v} in W0 missing σ0`}
        const edge = adj[v]!.filter(e => e.to === to).sort((a, b) => b.weight - a.weight)[0]
        if (!edge) return {valid: false, why: `σ0(${v})->${to} not an edge`}
        const cto = sol.minCredit[to]
        if (cto === null || cto === undefined) return {valid: false, why: `σ0(${v})->${to} leaves W0`}
        if (cv + BigInt(Math.round(edge.weight)) < cto) {
          return {valid: false, why: `energy inequality fails on σ0(${v})->${to}: ${cv} + ${edge.weight} < ${cto}`}
        }
      } else {
        for (const e of adj[v]!) {
          const cto = sol.minCredit[e.to]
          if (cto === null || cto === undefined) return {valid: false, why: `adversary edge ${v}->${e.to} leaves W0`}
          if (cv + BigInt(Math.round(e.weight)) < cto) {
            return {valid: false, why: `energy inequality fails on ${v}->${e.to}: ${cv} + ${e.weight} < ${cto}`}
          }
        }
      }
    }
  }
  return {valid: true}
}

/**
 * Evaluates a fixed Player 0 strategy `sigma0` in a weighted game, computing for every vertex `v`:
 * - `g[v]`: exact minimum mean payoff Player 1 can enforce from `v`
 * - `h[v]`: exact rational bias/potential satisfying Bellman's multichain equations
 * - `sigma1`: optimal Player 1 counter-strategy
 */
function evaluateFixedStrategy0(
  n: number,
  owner: Player[],
  adj: WeightedEdge[][],
  sigma0: Map<number, WeightedEdge>,
): {g: Rat[], h: Rat[], sigma1: Map<number, number>} | undefined {
  const inducedAdj: WeightedEdge[][] = Array.from({length: n}, () => [])
  const adjIdx: number[][] = Array.from({length: n}, () => [])
  for (let u = 0; u < n; u++) {
    if (owner[u] === 0) {
      const e = sigma0.get(u)
      if (!e) return undefined
      inducedAdj[u]!.push(e)
      adjIdx[u]!.push(e.to)
    } else {
      if (!adj[u]!.length) return undefined
      for (const e of adj[u]!) {
        inducedAdj[u]!.push(e)
        adjIdx[u]!.push(e.to)
      }
    }
  }

  const comps = tarjanSCC(n, adjIdx)
  const compOf = new Int32Array(n)
  comps.forEach((c, cid) => c.forEach(v => { compOf[v] = cid }))

  const g: (Rat | undefined)[] = new Array(n).fill(undefined)
  const h: (Rat | undefined)[] = new Array(n).fill(undefined)
  const sigma1 = new Map<number, number>()

  // Process SCCs in reverse topological order (sinks first).
  for (let cid = 0; cid < comps.length; cid++) {
    const comp = comps[cid]!
    const internalEdges: WeightedEdge[] = []
    const exitEdges: WeightedEdge[] = []
    for (const u of comp) {
      for (const e of inducedAdj[u]!) {
        if (compOf[e.to] === cid) internalEdges.push(e)
        else exitEdges.push(e)
      }
    }

    let gOut: Rat | undefined
    for (const e of exitEdges) {
      const gv = g[e.to]!
      if (!gOut || qcmp(gv, gOut) < 0) gOut = gv
    }

    let karp: KarpResult | undefined
    if (internalEdges.length > 0) {
      // Run Karp restricted to this SCC.
      const localMap = new Map(comp.map((v, i) => [v, i]))
      const remapped = internalEdges.map(e => ({from: localMap.get(e.from)!, to: localMap.get(e.to)!, weight: e.weight}))
      const k = karpMinCycleMean(comp.length, remapped)
      if (k) {
        karp = {
          ...k,
          cycleVertices: k.cycleVertices.map(i => comp[i]!),
          cycleEdges: k.cycleEdges.map(e => ({from: comp[e.from]!, to: comp[e.to]!, weight: e.weight})),
        }
      }
    }

    let gC: Rat
    if (karp && gOut) gC = qmin(karp.mean, gOut)
    else if (karp) gC = karp.mean
    else if (gOut) gC = gOut
    else return undefined

    for (const u of comp) g[u] = gC

    const k = comp.length
    const useExit = gOut !== undefined && qeq(gOut, gC)
    if (useExit) {
      // Shortest-path bias to optimal exits under edge weights `w - gC`.
      for (const u of comp) {
        for (const e of exitEdges) {
          if (e.from !== u || !qeq(g[e.to]!, gC)) continue
          const cand = qadd(qsub(q(Math.round(e.weight)), gC), h[e.to]!)
          if (h[u] === undefined || qcmp(cand, h[u]!) < 0) {
            h[u] = cand
            if (owner[u] === 1) sigma1.set(u, e.to)
          }
        }
      }
      for (let iter = 0; iter < k; iter++) {
        let changed = false
        for (const e of internalEdges) {
          const hv = h[e.to]
          if (hv === undefined) continue
          const cand = qadd(qsub(q(Math.round(e.weight)), gC), hv)
          if (h[e.from] === undefined || qcmp(cand, h[e.from]!) < 0) {
            h[e.from] = cand
            if (owner[e.from] === 1) sigma1.set(e.from, e.to)
            changed = true
          }
        }
        if (!changed) break
      }
    } else if (karp && karp.cycleVertices.length) {
      // Staying inside C is strictly optimal: pin canonical min-index vertex on optimal cycle to h = 0.
      const cycle = karp.cycleVertices
      let rootIdx = 0
      for (let i = 1; i < cycle.length; i++) if (cycle[i]! < cycle[rootIdx]!) rootIdx = i
      const root = cycle[rootIdx]!
      h[root] = Q0
      // Record root's outgoing edge along the optimal cycle first.
      const rootEdge = karp.cycleEdges[rootIdx]!
      if (owner[root] === 1) sigma1.set(root, rootEdge.to)

      for (let iter = 0; iter < k; iter++) {
        let changed = false
        for (const e of internalEdges) {
          const hv = h[e.to]
          if (hv === undefined) continue
          const cand = qadd(qsub(q(Math.round(e.weight)), gC), hv)
          if (h[e.from] === undefined || qcmp(cand, h[e.from]!) < 0) {
            h[e.from] = cand
            if (owner[e.from] === 1) sigma1.set(e.from, e.to)
            changed = true
          }
        }
        if (!changed) break
      }
      // Ensure every Player 1 vertex has an optimal outgoing edge (especially root if not updated).
      for (const u of comp) {
        if (owner[u] === 1 && !sigma1.has(u)) {
          let bestTo = inducedAdj[u]![0]!.to
          let bestVal = qadd(qsub(q(Math.round(inducedAdj[u]![0]!.weight)), gC), h[bestTo]!)
          for (const e of inducedAdj[u]!) {
            if (!qeq(g[e.to]!, gC)) continue
            const val = qadd(qsub(q(Math.round(e.weight)), gC), h[e.to]!)
            if (qcmp(val, bestVal) < 0) {
              bestVal = val
              bestTo = e.to
            }
          }
          sigma1.set(u, bestTo)
        }
      }
    } else {
      return undefined
    }
  }

  if (g.some(x => x === undefined) || h.some(x => x === undefined)) return undefined
  return {g: g as Rat[], h: h as Rat[], sigma1}
}

/**
 * Checks whether `(g, h, sigma0, sigma1)` satisfies the exact 2-player MPG Bellman optimality
 * equations at every vertex (which mathematically certifies global optimality of `g` and strategies).
 */
function checkBellmanOptimality(
  n: number,
  owner: Player[],
  adj: WeightedEdge[][],
  g: Rat[],
  h: Rat[],
): boolean {
  for (let u = 0; u < n; u++) {
    const gu = g[u]!, hu = h[u]!
    if (owner[u] === 0) {
      let hasEq = false
      for (const e of adj[u]!) {
        const gv = g[e.to]!, hv = h[e.to]!
        const c = qcmp(gv, gu)
        if (c > 0) return false
        if (c === 0) {
          const rhs = qadd(qsub(q(Math.round(e.weight)), gu), hv)
          const ch = qcmp(rhs, hu)
          if (ch > 0) return false
          if (ch === 0) hasEq = true
        }
      }
      if (!hasEq) return false
    } else {
      let hasEq = false
      for (const e of adj[u]!) {
        const gv = g[e.to]!, hv = h[e.to]!
        const c = qcmp(gv, gu)
        if (c < 0) return false
        if (c === 0) {
          const rhs = qadd(qsub(q(Math.round(e.weight)), gu), hv)
          const ch = qcmp(rhs, hu)
          if (ch < 0) return false
          if (ch === 0) hasEq = true
        }
      }
      if (!hasEq) return false
    }
  }
  return true
}

/**
 * Finds the unique fraction `p/q` with `1 <= q <= maxDen` inside `[lo, hi]` using Stern–Brocot /
 * continued-fraction best rational approximation (guaranteed unique when `hi - lo < 1 / maxDen^2`).
 */
function uniqueRationalInInterval(lo: Rat, hi: Rat, maxDen: bigint): Rat {
  if (qeq(lo, hi)) return lo
  // Stern–Brocot mediant walk between floor(lo) and ceil(hi).
  const floorInt = lo.num >= 0n ? lo.num / lo.den : -((-lo.num + lo.den - 1n) / lo.den)
  let aN = floorInt, aD = 1n
  let bN = floorInt + 1n, bD = 1n
  while (qcmp(q(bN, bD), hi) < 0) bN++
  for (let step = 0; step < 500; step++) {
    const mN = aN + bN, mD = aD + bD
    if (mD > maxDen) break
    const m = q(mN, mD)
    if (qcmp(m, lo) >= 0 && qcmp(m, hi) <= 0) return m
    if (qcmp(m, lo) < 0) {
      aN = mN; aD = mD
    } else {
      bN = mN; bD = mD
    }
  }
  // Fallback: check exact denominators 1..maxDen (always small: maxDen = n).
  for (let d = 1n; d <= maxDen; d++) {
    // smallest integer p >= lo * d
    const numLo = lo.num * d
    const p = numLo >= 0n ? (numLo + lo.den - 1n) / lo.den : -((-numLo) / lo.den)
    const cand = q(p, d)
    if (qcmp(cand, lo) >= 0 && qcmp(cand, hi) <= 0) return cand
  }
  return lo
}

/**
 * Scales rational potentials `h` on each value class to exact integer potentials `Φ` with common
 * denominator `scaleQ` so `scaleQ * w(u, v) + Φ(u) - Φ(v) >= scaleQ * ν*(u)` holds in exact BigInt.
 */
function extractIntegerPotentials(
  n: number,
  values: Rat[],
  h: Rat[],
): {potentials0: Map<number, bigint>, scaleQ: bigint} {
  let lcm = 1n
  for (let v = 0; v < n; v++) {
    const dv = values[v]!.den
    lcm = (lcm / bgcd(lcm, dv)) * dv
    const dh = h[v]!.den
    lcm = (lcm / bgcd(lcm, dh)) * dh
  }
  const potentials0 = new Map<number, bigint>()
  let minP = 0n
  let first = true
  for (let v = 0; v < n; v++) {
    // Note: in Bellman equations `h[u] <= w - g + h[v]  <=>  w + (-h[u]) - (-h[v]) >= g`,
    // so setting Φ(v) = -scaleQ * h[v] (shifted by constant to be >= 0) yields:
    // scaleQ * w(u, v) + Φ(u) - Φ(v) >= scaleQ * g[u].
    const p = -(h[v]!.num * (lcm / h[v]!.den))
    potentials0.set(v, p)
    if (first || p < minP) {
      minP = p
      first = false
    }
  }
  for (let v = 0; v < n; v++) potentials0.set(v, potentials0.get(v)! - minP)
  return {potentials0, scaleQ: lcm}
}

/**
 * Solves a finite 2-player Mean-Payoff Game exactly over `ℚ`:
 * 1. Fast path: Exact rational Policy Iteration with Karp cycle-mean + SCC Bellman evaluation,
 *    certified by the exact O(|E|) Bellman optimality check.
 * 2. Guaranteed exact fallback: Exact interval bisection + Stern–Brocot rounding over the
 *    Energy Game Oracle (`solveEnergyGameNoDual`), followed by exact integer potential extraction
 *    on every value class.
 */
export function solveMeanPayoffGame(
  game: WeightedGame,
  opts: {maxIterations?: number} = {},
): MeanPayoffSolution {
  const n = game.numVertices
  if (n === 0) {
    return {
      values: [],
      strategy0: new Map(),
      strategy1: new Map(),
      potentials0: new Map(),
      scaleQ: 1n,
      method: 'policy-iteration',
      stats: {iterations: 0, energyCalls: 0},
    }
  }
  const maxIter = opts.maxIterations ?? Math.max(64, 4 * n)
  const adj: WeightedEdge[][] = Array.from({length: n}, () => [])
  for (const e of game.edges) {
    if (e.from >= 0 && e.from < n && e.to >= 0 && e.to < n) adj[e.from]!.push(e)
  }

  // Deduplicate parallel edges by player dominance for policy iteration.
  const domAdj: WeightedEdge[][] = Array.from({length: n}, (_, u) => {
    const best = new Map<number, WeightedEdge>()
    for (const e of adj[u]!) {
      const prev = best.get(e.to)
      if (!prev || (game.owner[u] === 0 ? e.weight > prev.weight : e.weight < prev.weight)) {
        best.set(e.to, e)
      }
    }
    return [...best.values()]
  })

  // Initial Player 0 strategy: pick maximum immediate weight edge at each V_0 vertex.
  const sigma0 = new Map<number, WeightedEdge>()
  for (let u = 0; u < n; u++) {
    if (game.owner[u] === 0 && domAdj[u]!.length) {
      let best = domAdj[u]![0]!
      for (const e of domAdj[u]!) if (e.weight > best.weight) best = e
      sigma0.set(u, best)
    }
  }

  const seenPolicies = new Set<string>()
  let iterations = 0

  for (; iterations < maxIter; iterations++) {
    const policyKey = Array.from({length: n}, (_, u) => sigma0.get(u)?.to ?? -1).join(',')
    if (seenPolicies.has(policyKey)) break
    seenPolicies.add(policyKey)

    const evalRes = evaluateFixedStrategy0(n, game.owner, domAdj, sigma0)
    if (!evalRes) break
    const {g, h, sigma1} = evalRes

    // Check for improving switches for Player 0.
    let improved = false
    for (let u = 0; u < n; u++) {
      if (game.owner[u] !== 0) continue
      const cur = sigma0.get(u)!
      let bestEdge = cur
      let bestG = g[u]!
      let bestH = h[u]!
      for (const e of domAdj[u]!) {
        const gv = g[e.to]!
        const cg = qcmp(gv, bestG)
        if (cg > 0) {
          bestG = gv
          bestH = qadd(qsub(q(Math.round(e.weight)), gv), h[e.to]!)
          bestEdge = e
        } else if (cg === 0) {
          const candH = qadd(qsub(q(Math.round(e.weight)), bestG), h[e.to]!)
          if (qcmp(candH, bestH) > 0) {
            bestH = candH
            bestEdge = e
          }
        }
      }
      if (bestEdge !== cur) {
        sigma0.set(u, bestEdge)
        improved = true
      }
    }

    if (!improved && checkBellmanOptimality(n, game.owner, domAdj, g, h)) {
      const strat0Map = new Map<number, number>()
      for (const [u, e] of sigma0) strat0Map.set(u, e.to)
      const {potentials0, scaleQ} = extractIntegerPotentials(n, g, h)
      const negCycle = extractNegativeCycleFromSolution(n, game.owner, domAdj, g, sigma1)
      return {
        values: g,
        strategy0: strat0Map,
        strategy1: sigma1,
        potentials0,
        scaleQ,
        method: 'policy-iteration',
        ...(negCycle ? {negativeCycle: negCycle} : {}),
        stats: {iterations: iterations + 1, energyCalls: 0},
      }
    }
  }

  // Guaranteed exact fallback: Farey / bisection over the Energy Game Oracle.
  return solveMeanPayoffByEnergyBinarySearch(n, game.owner, domAdj, iterations)
}

function extractNegativeCycleFromSolution(
  n: number,
  owner: Player[],
  adj: WeightedEdge[][],
  values: Rat[],
  strategy1: Map<number, number>,
): NegativeCycle | undefined {
  const negVerts = new Set<number>()
  for (let v = 0; v < n; v++) if (qcmp(values[v]!, Q0) < 0) negVerts.add(v)
  if (!negVerts.size) return undefined
  const induced: WeightedEdge[] = []
  for (const v of negVerts) {
    if (owner[v] === 1) {
      const to = strategy1.get(v)
      const e = adj[v]!.find(x => x.to === to)
      if (e && negVerts.has(e.to)) induced.push(e)
    } else {
      for (const e of adj[v]!) if (negVerts.has(e.to)) induced.push(e)
    }
  }
  const karp = karpMinCycleMean(n, induced)
  if (!karp || qcmp(karp.mean, Q0) >= 0 || !karp.cycleEdges.length) return undefined
  const totalWeight = karp.cycleEdges.reduce((acc, e) => acc + BigInt(Math.round(e.weight)), 0n)
  return {vertices: karp.cycleVertices, edges: karp.cycleEdges, totalWeight, mean: karp.mean}
}

function solveMeanPayoffByEnergyBinarySearch(
  n: number,
  owner: Player[],
  adj: WeightedEdge[][],
  priorIterations: number,
): MeanPayoffSolution {
  let maxAbsW = 0n
  const flatEdges: {from: number, to: number, w: bigint}[] = []
  for (let u = 0; u < n; u++) {
    for (const e of adj[u]!) {
      const bw = BigInt(Math.round(e.weight))
      const a = bw < 0n ? -bw : bw
      if (a > maxAbsW) maxAbsW = a
      flatEdges.push({from: u, to: e.to, w: bw})
    }
  }

  let energyCalls = 0
  const maxDen = BigInt(Math.max(1, n))
  const eps = q(1n, maxDen * maxDen * 2n)
  const lo: Rat[] = Array.from({length: n}, () => q(-maxAbsW))
  const hi: Rat[] = Array.from({length: n}, () => q(maxAbsW))

  const testThreshold = (thr: Rat): Player[] => {
    energyCalls++
    const reweighted = flatEdges.map(e => ({from: e.from, to: e.to, w: thr.den * e.w - thr.num}))
    const res = solveEnergyGameNoDual({numVertices: n, owner, edges: []}, 500_000, reweighted)
    return res.winners
  }

  // Refine intervals until every vertex's interval has width < 1/(2n^2), uniquely pinning its exact rational value.
  for (let round = 0; round < 200; round++) {
    // Pick a vertex with widest interval >= eps and bisect at its midpoint (simultaneously updating ALL vertices!).
    let pick = -1
    let maxSpan = Q0
    for (let v = 0; v < n; v++) {
      const span = qsub(hi[v]!, lo[v]!)
      if (qcmp(span, maxSpan) > 0) {
        maxSpan = span
        pick = v
      }
    }
    if (pick < 0 || qcmp(maxSpan, eps) < 0) break
    const mid = qmul(qadd(lo[pick]!, hi[pick]!), q(1n, 2n))
    const winners = testThreshold(mid)
    for (let v = 0; v < n; v++) {
      if (winners[v] === 0) {
        if (qcmp(mid, lo[v]!) > 0) lo[v] = mid
      } else {
        if (qcmp(mid, hi[v]!) < 0) hi[v] = mid
      }
    }
  }

  const values: Rat[] = Array.from({length: n}, (_, v) => uniqueRationalInInterval(lo[v]!, hi[v]!, maxDen))

  // Extract strategies and exact integer potentials per distinct value class using the Energy Oracle.
  let scaleQ = 1n
  for (const val of values) scaleQ = (scaleQ / bgcd(scaleQ, val.den)) * val.den

  const strategy0 = new Map<number, number>()
  const strategy1 = new Map<number, number>()
  const potentials0 = new Map<number, bigint>()

  const distinctVals = [...new Map(values.map(val => [`${val.num}/${val.den}`, val])).values()]
  for (const val of distinctVals) {
    const cls = Array.from({length: n}, (_, v) => v).filter(v => qeq(values[v]!, val))
    const clsSet = new Set(cls)
    const idxOf = new Map(cls.map((v, i) => [v, i]))
    const m = cls.length
    const clsOwner: Player[] = cls.map(v => owner[v]!)

    // Primal energy on value class: Player 0 enforces >= val (edges going to higher value classes are winning exits).
    const primalEdges: {from: number, to: number, w: bigint}[] = []
    const scaleFactor = scaleQ / val.den
    const scaledVal = val.num * scaleFactor
    for (const u of cls) {
      const iu = idxOf.get(u)!
      for (const e of adj[u]!) {
        if (clsSet.has(e.to)) {
          primalEdges.push({from: iu, to: idxOf.get(e.to)!, w: scaleQ * BigInt(Math.round(e.weight)) - scaledVal})
        } else if (owner[u] === 0 && qcmp(values[e.to]!, val) > 0) {
          // Strictly better exit for Player 0: model as 0-cost self-loop so Player 0 immediately wins.
          strategy0.set(u, e.to)
          primalEdges.push({from: iu, to: iu, w: 0n})
        }
      }
    }
    energyCalls++
    const pSol = solveEnergyGameNoDual({numVertices: m, owner: clsOwner, edges: []}, 500_000, primalEdges)
    for (let i = 0; i < m; i++) {
      const origV = cls[i]!
      if (owner[origV] === 0 && !strategy0.has(origV)) {
        const toI = pSol.strategy0.get(i)
        if (toI !== undefined) strategy0.set(origV, cls[toI]!)
      }
      potentials0.set(origV, pSol.minCredit[i] ?? 0n)
    }

    // Dual energy on value class for Player 1 strategy.
    const dualOwner: Player[] = cls.map(v => (owner[v] === 0 ? 1 : 0))
    const dualEdges: {from: number, to: number, w: bigint}[] = []
    for (const u of cls) {
      const iu = idxOf.get(u)!
      for (const e of adj[u]!) {
        if (clsSet.has(e.to)) {
          dualEdges.push({from: iu, to: idxOf.get(e.to)!, w: scaledVal - scaleQ * BigInt(Math.round(e.weight))})
        } else if (owner[u] === 1 && qcmp(values[e.to]!, val) < 0) {
          strategy1.set(u, e.to)
          dualEdges.push({from: iu, to: iu, w: 0n})
        }
      }
    }
    energyCalls++
    const dSol = solveEnergyGameNoDual({numVertices: m, owner: dualOwner, edges: []}, 500_000, dualEdges)
    for (let i = 0; i < m; i++) {
      const origV = cls[i]!
      if (owner[origV] === 1 && !strategy1.has(origV)) {
        const toI = dSol.strategy0.get(i)
        if (toI !== undefined) strategy1.set(origV, cls[toI]!)
      }
    }
  }

  const negCycle = extractNegativeCycleFromSolution(n, owner, adj, values, strategy1)
  return {
    values,
    strategy0,
    strategy1,
    potentials0,
    scaleQ,
    method: 'energy-binary-search',
    ...(negCycle ? {negativeCycle: negCycle} : {}),
    stats: {iterations: priorIterations, energyCalls},
  }
}

/**
 * Independent O(|E|) verifier for a Mean-Payoff Game solution's LP-potential inequalities:
 * Checks that for every vertex `u`, Player 0's strategy `σ_0(u)` (and all adversary moves for V_1)
 * satisfy `scaleQ · w(u, v) + Φ(u) - Φ(v) >= scaleQ · ν*(u)` within each value class, and never
 * drop into a lower value class.
 */
export function verifyMeanPayoffSolution(
  game: WeightedGame,
  sol: MeanPayoffSolution,
): {valid: boolean, why?: string} {
  const n = game.numVertices
  if (sol.values.length !== n) return {valid: false, why: 'values length mismatch'}
  const adj: WeightedEdge[][] = Array.from({length: n}, () => [])
  for (const e of game.edges) adj[e.from]!.push(e)

  for (let u = 0; u < n; u++) {
    const gu = sol.values[u]!
    const phiU = sol.potentials0.get(u)
    if (phiU === undefined) return {valid: false, why: `missing potential for v=${u}`}
    if (sol.scaleQ % gu.den !== 0n) return {valid: false, why: `scaleQ does not divide value denominator at v=${u}`}
    const scaledG = gu.num * (sol.scaleQ / gu.den)

    const checkEdge = (e: WeightedEdge, who: string): string | undefined => {
      const gv = sol.values[e.to]!
      const cmp = qcmp(gv, gu)
      if (cmp < 0) return `${who} move ${u}->${e.to} drops value from ${gu.num}/${gu.den} to ${gv.num}/${gv.den}`
      if (cmp === 0) {
        const phiV = sol.potentials0.get(e.to)!
        const lhs = sol.scaleQ * BigInt(Math.round(e.weight)) + phiU - phiV
        if (lhs < scaledG) {
          return `potential inequality fails on ${who} move ${u}->${e.to}: ${lhs} < ${scaledG}`
        }
      }
      return undefined
    }

    if (game.owner[u] === 0) {
      const to = sol.strategy0.get(u)
      if (to === undefined) return {valid: false, why: `missing σ0 at v=${u}`}
      const edge = adj[u]!.filter(e => e.to === to).sort((a, b) => b.weight - a.weight)[0]
      if (!edge) return {valid: false, why: `σ0(${u})->${to} not an edge`}
      const err = checkEdge(edge, 'σ0')
      if (err) return {valid: false, why: err}
    } else {
      for (const e of adj[u]!) {
        const err = checkEdge(e, 'adversary')
        if (err) return {valid: false, why: err}
      }
    }
  }
  return {valid: true}
}

// =================================================================================================
// 3. GDP-WIRED BRIDGES: MODE EXTRACTION, AMORTIZED RANKS, ENERGY INVARIANTS & ADVERSARY CYCLES
// =================================================================================================

type Env = Record<string, number>
const kE = (value: number): E => ({op: 'const', value})
const vE = (name: string): E => ({op: 'var', name})
const addE = (a: E, b: E): E =>
  a.op === 'const' && a.value === 0 ? b : b.op === 'const' && b.value === 0 ? a : {op: 'add', a, b}
const subE = (a: E, b: E): E => (b.op === 'const' && b.value === 0 ? a : {op: 'sub', a, b})
const mulE = (k: number, a: E): E =>
  k === 0 ? kE(0) : k === 1 ? a : a.op === 'const' ? kE(k * a.value) : {op: 'mul', k, a}
const eqC = (a: E, b: E): C => ({op: '=', a, b})
const leC = (a: E, b: E): C => ({op: '<=', a, b})
const andC = (xs: C[]): C => (xs.length === 0 ? trueC : xs.length === 1 ? xs[0]! : {op: 'and', xs})
const idOf = (x: unknown): string => JSON.stringify(x)

function formatE(e: E): string {
  switch (e.op) {
    case 'var': return e.name
    case 'const': return String(e.value)
    case 'add': return `${formatE(e.a)} + ${formatE(e.b)}`
    case 'sub': return `${formatE(e.a)} − ${formatE(e.b)}`
    case 'mul': return `${e.k}·${e.a.op === 'var' || e.a.op === 'const' ? formatE(e.a) : `(${formatE(e.a)})`}`
    case 'prod': return `${formatE(e.a)}·${formatE(e.b)}`
    case 'min': case 'max': return `${e.op}(${formatE(e.a)}, ${formatE(e.b)})`
    case 'if': return `if ${formatC(e.c)} then ${formatE(e.then)} else ${formatE(e.else)}`
    case 'get': return `${e.map}(${formatE(e.key)})`
    case 'tup': return `⟨${formatE(e.a)}, ${formatE(e.b)}⟩`
    case 'proj': return `${e.k === 0 ? 'fst' : 'snd'}(${formatE(e.a)})`
  }
}

function formatC(c: C): string {
  switch (c.op) {
    case '<': case '<=': case '=': return `${formatE(c.a)} ${c.op === '<=' ? '≤' : c.op} ${formatE(c.b)}`
    case 'and': return c.xs.map(formatC).join(' ∧ ')
    case 'or': return c.xs.map(formatC).join(' ∨ ')
    case 'not': return `¬(${formatC(c.x)})`
    case 'flag': return `?${c.name}`
    case 'all': return `∀${c.key}. ${formatC(c.c)}`
  }
}

const readsAny = (t: unknown, names: string[]): boolean => {
  let hit = false
  walk(t, o => { if (o.op === 'var' && names.includes(o.name as string)) hit = true })
  return hit
}

const isConstantE = (e: E): boolean => {
  let c = true
  walk(e, o => { if (o.op === 'var' || o.op === 'get') c = false })
  return c
}

/** Builds a nested `if mode = v_0 then r_0 else if ... else r_{k-1}` AST term from a mode table. */
function buildModeTableE(modeExpr: E, entries: [number, number][]): E {
  if (!entries.length) return kE(0)
  const sorted = [...entries].sort((a, b) => a[0] - b[0])
  if (sorted.every(([, val]) => val === sorted[0]![1])) return kE(sorted[0]![1]!)
  let acc = kE(sorted[sorted.length - 1]![1]!)
  for (let i = sorted.length - 2; i >= 0; i--) {
    const [mVal, rVal] = sorted[i]!
    if (rVal === (acc.op === 'const' ? acc.value : -1)) continue
    acc = {op: 'if', c: eqC(modeExpr, kE(mVal)), then: kE(rVal), else: acc}
  }
  return acc
}

/** Builds an `if cond_0 then r_0 else ...` AST term from predicate-indexed mode entries. */
function buildCondTableE(entries: {cond: C, value: number}[]): E {
  if (!entries.length) return kE(0)
  if (entries.every(e => e.value === entries[0]!.value)) return kE(entries[0]!.value)
  let acc = kE(entries[entries.length - 1]!.value)
  for (let i = entries.length - 2; i >= 0; i--) {
    const {cond, value} = entries[i]!
    if (acc.op === 'const' && acc.value === value) continue
    acc = {op: 'if', c: cond, then: kE(value), else: acc}
  }
  return acc
}

/**
 * Given a mode graph with transitions `(from, to, delta, mustLower)` on a numeric observable `obs`,
 * solves for the smallest integer multiplier `q >= 1` and exact mode potential `Φ : Mode -> ℕ`
 * such that:
 * - On every `mustLower` edge: `q·obs' + Φ(to) <= q·obs + Φ(from) - 1`
 * - On every `keep` edge:      `q·obs' + Φ(to) <= q·obs + Φ(from)`
 *
 * Uses our exact Energy Game & Mean-Payoff Game solvers!
 */
function synthesizeAmortizedPotential(
  numModes: number,
  transitions: {from: number, to: number, delta: number, mustLower: boolean}[],
  maxQ = 8,
): {q: number, phi: number[]} | undefined {
  if (numModes === 0 || !transitions.length) return undefined
  // All vertices owned by Player 1 (Adversary), since every allowed transition must satisfy the descent/keep law.
  const owner: Player[] = new Array<Player>(numModes).fill(1)

  // First check exact Mean-Payoff on `mustLower` transitions (or all transitions if all are mustLower)
  // to discover a non-trivial denominator `q` quickly when `q <= maxQ`.
  const candidateQs: number[] = [1, 2, 3, 4, 5, 6]
  if (transitions.every(t => t.mustLower)) {
    const mpgEdges: WeightedEdge[] = transitions.map(t => ({from: t.from, to: t.to, weight: -t.delta}))
    const mpg = solveMeanPayoffGame({numVertices: numModes, owner, edges: mpgEdges})
    if (mpg.values.every(val => qcmp(val, Q0) > 0)) {
      const den = Number(mpg.scaleQ)
      if (den >= 1 && den <= 32 && !candidateQs.includes(den)) candidateQs.unshift(den)
    }
  }
  for (let qCand = 1; qCand <= maxQ; qCand++) if (!candidateQs.includes(qCand)) candidateQs.push(qCand)

  for (const qCand of candidateQs) {
    // Edge weight in energy game:
    //   c(from) + q * (-delta) - (mustLower ? 1 : 0) >= c(to)
    // <=> q * (obs + delta) + c(to) <= q * obs + c(from) - (mustLower ? 1 : 0)
    const eEdges: WeightedEdge[] = transitions.map(t => ({
      from: t.from,
      to: t.to,
      weight: qCand * (-t.delta) - (t.mustLower ? 1 : 0),
    }))
    const sol = solveEnergyGameNoDual({numVertices: numModes, owner, edges: eEdges}, 100_000)
    if (sol.winners.every(w => w === 0)) {
      const phi = sol.minCredit.map(c => Number(c ?? 0n))
      if (phi.every(x => Number.isSafeInteger(x) && x >= 0 && x <= 10_000)) {
        // Double-check every transition strictly/weakly holds.
        const ok = transitions.every(t => {
          const lhs = qCand * t.delta + phi[t.to]!
          const rhs = phi[t.from]! - (t.mustLower ? 1 : 0)
          return lhs <= rhs
        })
        if (ok) return {q: qCand, phi}
      }
    }
  }
  return undefined
}

// --- Mode discovery for Machines & Loops ---------------------------------------------------------

function findControlModeExprs(m: Machine, laws: Law[], l?: Liveness, keyParam?: string): E[] {
  const out = new Map<string, E>()
  const add = (e: E) => {
    if (!isConstantE(e) && !readsAny(e, m.inputs)) out.set(idOf(e), e)
  }
  // 1. State variables bounded by kind laws (`x <= c` or `x < c` with small constant c <= 32)
  for (const law of laws) {
    if (law.forall) continue
    walk(law.holds, o => {
      const a = o.a as E | undefined, b = o.b as E | undefined
      if ((o.op === '<' || o.op === '<=') && a?.op === 'var' && a.name in m.state && b?.op === 'const' && b.value <= 32) {
        add(vE(a.name))
      }
    })
  }
  // 2. State variables compared against small constants with `=` in step / assume / from / to / helpful
  const targets: unknown[] = [m.step, m.assume]
  if (l) targets.push(l.from, l.to, livenessHelpful(l).map(h => h.when))
  walk(targets, o => {
    if (o.op === '=' || o.op === '<' || o.op === '<=') {
      const a = o.a as E | undefined, b = o.b as E | undefined
      if (a?.op === 'var' && a.name in m.state && b?.op === 'const' && b.value <= 16) add(vE(a.name))
      if (b?.op === 'var' && b.name in m.state && a?.op === 'const' && a.value <= 16) add(vE(b.name))
    }
  })
  // 3. Per-key map cells read at a parameter key (essential for keyed-live!)
  if (l) {
    walk([l.from, l.to, livenessHelpful(l).map(h => h.when)], o => {
      if (o.op === 'get' && !readsAny(o.key, [...m.inputs, ...Object.keys(m.state)]) && !idOf(o.key).includes('"op":"get"')) {
        add(o as unknown as E)
      }
    })
  }
  if (keyParam) {
    for (const mapName of Object.keys(m.maps ?? {})) {
      add({op: 'get', map: mapName, key: vE(keyParam)})
    }
  }
  return [...out.values()]
}

function candidateObservablesMachine(m: Machine, l: Liveness, keyParam?: string): E[] {
  const out = new Map<string, E>()
  const add = (e: E) => {
    if (!isConstantE(e) && !readsAny(e, m.inputs)) out.set(idOf(e), e)
  }
  const stateVars = Object.keys(m.state)
  for (const x of stateVars) add(vE(x))
  // Guard-derived distances (b - a, a - b, (b + 1) - a, (a + 1) - b)
  const comps: [E, E][] = []
  const helpful = livenessHelpful(l)
  const collectComps = (t: unknown) => walk(t, o => {
    if ((o.op === '<' || o.op === '<=' || o.op === '=') && typeof o.a === 'object' && typeof o.b === 'object') {
      let plain = true
      walk([o.a, o.b], x => { if (x.op === 'flag' || x.op === 'all') plain = false })
      if (plain) comps.push([o.a as E, o.b as E])
    }
  })
  collectComps([m.step, m.assume, l.from, l.to, helpful.map(h => h.when)])
  for (const h of helpful) {
    const s: Subst = {vars: h.request, maps: {}, flags: {}}
    const subComps: [E, E][] = []
    walk([m.step, m.assume], o => {
      if ((o.op === '<' || o.op === '<=' || o.op === '=') && typeof o.a === 'object' && typeof o.b === 'object') {
        let plain = true
        walk([o.a, o.b], x => { if (x.op === 'flag' || x.op === 'all') plain = false })
        if (plain) subComps.push([substE(o.a as E, s), substE(o.b as E, s)])
      }
    })
    comps.push(...subComps)
  }
  for (const [a, b] of comps) {
    if (readsAny(a, m.inputs) || readsAny(b, m.inputs) || (isConstantE(a) && isConstantE(b))) continue
    add(subE(b, a))
    add(subE(a, b))
    add(subE(addE(b, kE(1)), a))
    add(subE(addE(a, kE(1)), b))
  }
  // Pairwise sums of state vars (for multi-resource amortized bounds)
  for (let i = 0; i < stateVars.length && i < 6; i++) {
    for (let j = i + 1; j < stateVars.length && j < 6; j++) {
      add(addE(vE(stateVars[i]!), vE(stateVars[j]!)))
    }
  }
  if (keyParam) {
    for (const mapName of Object.keys(m.maps ?? {})) {
      const cell: E = {op: 'get', map: mapName, key: vE(keyParam)}
      add(cell)
      for (const p of m.params) {
        if (p !== keyParam) {
          add(subE(vE(p), cell))
          add(subE(addE(vE(p), kE(1)), cell))
        }
      }
    }
  }
  return [...out.values()]
}

// =================================================================================================
// 3A. GAME-BASED LIVENESS SYNTHESIS (Parity + Mean-Payoff/Energy -> proveLiveness)
// =================================================================================================

export type GameLivenessOptions = {
  ms?: number
  keyParam?: string
  maxModes?: number
  refute?: (m: Machine, laws: Law[], l: Liveness, ring: Ring) => RingVerdict
}

export type GameLivenessVerdict = LeadsVerdict & {
  gameMethod?: 'parity' | 'mean-payoff' | 'hybrid'
  adversaryRing?: {ring: Ring, verdict: RingVerdict}
}

type LiveStep = {
  ps: Env
  s: State
  t: State
  req: Request
  lower: boolean
  handoffs?: {from: number[], to: number[]}
}

/**
 * Untrusted game-theoretic liveness synthesizer:
 * 1. Samples reachable + law-allowed pending transitions (and refines from kernel counterexamples).
 * 2. Builds finite-mode Parity Games (Jurdziński–Lazić) and Mean-Payoff/Energy Games over mode
 *    control expressions (including per-key map cells `M[keyParam]`).
 * 3. Extracts mode-indexed parity ranks, strong-fairness region levels, amortized potential ranks
 *    `q·obs + Φ(mode)`, and hybrid lexicographic combinations.
 * 4. Verifies every candidate strictly through `proveLiveness` (and `inferLaws` if helper
 *    invariants are needed). Nothing new is trusted.
 */
export function synthesizeLivenessWithGames(
  m: Machine,
  laws: Law[],
  l: Liveness,
  draws: Draws,
  opts: GameLivenessOptions = {},
): GameLivenessVerdict {
  const t0 = clock(), until = t0 + (opts.ms ?? 8_000), maxModes = opts.maxModes ?? 24
  const rand = seeded(43), run = interpret(m), helpful = livenessHelpful(l), strong = strongly(l)
  const env = (ps: Env, st: State): Env => ({...ps, ...st.scalars})
  const holds = (c: C, ps: Env, st: State) => { try { return evalC(c, env(ps, st), st, m) } catch { return undefined } }
  const valOf = (e: E, ps: Env, st: State) => { try { return evalE(e, env(ps, st), st, m) } catch { return NaN } }
  const pending = (ps: Env, st: State) => holds(l.from, ps, st) === true && holds(l.to, ps, st) === false
  const regions = (ps: Env, st: State) => helpful.map(h => holds(h.when, ps, st) === true)
  const takenIn = (ps: Env, st: State, input: Request, was: boolean[]) =>
    helpful.flatMap((h, i) =>
      was[i] && Object.entries(h.request).every(([name, term]) => valOf(term, ps, st) === input[name]) ? [i] : [],
    )

  const steps: LiveStep[] = []
  const finishes = new Set<number>()
  // Track concrete stems + pending transitions for adversary ring extraction if needed.
  const reachingTo: {ps: Env, s: State, req: Request}[] = []

  const take = (ps: Env, st: State, bound: number, h?: number): State | undefined => {
    for (let tries = 0; tries < 20; tries++) {
      try {
        const input = draws.input(rand, bound, ps)
        if (h !== undefined) {
          for (const [x, t] of Object.entries(helpful[h]!.request)) input[x] = evalE(t, env(ps, st), st, m)
        }
        if (!allowed(m, run, ps, st, input)) continue
        const next = run.step(ps, st, input)
        if (pending(ps, st)) {
          const was = regions(ps, st), nextPending = pending(ps, next)
          if (strong) {
            const from = takenIn(ps, st, input, was)
            if (nextPending) {
              steps.push({ps, s: st, t: next, req: input, lower: false, handoffs: {from, to: regions(ps, next).flatMap((b, i) => (b ? [i] : []))}})
            } else if (holds(l.to, ps, next)) {
              for (const i of from) finishes.add(i)
              reachingTo.push({ps, s: st, req: input})
            }
          } else if (nextPending) {
            const now = regions(ps, next)
            steps.push({ps, s: st, t: next, req: input, lower: h !== undefined || was.some((r, i) => r && !now[i])})
          } else if (holds(l.to, ps, next)) {
            reachingTo.push({ps, s: st, req: input})
          }
        }
        return next
      } catch { /* refused */ }
    }
    return undefined
  }

  const pick = (ps: Env, st: State): number | undefined => {
    const rs = regions(ps, st).flatMap((r, i) => (r ? [i] : []))
    return rs.length && rand(2) ? rs[rand(rs.length)] : undefined
  }

  const sampleUntil = t0 + Math.min(1200, (until - t0) / 5)
  for (const bound of [2, 4, 8]) {
    for (let trial = 0; trial < 20 && clock() < sampleUntil; trial++) {
      let ps: Env, st: State | undefined
      try {
        ps = draws.params(rand, bound)
        if (m.pre && !evalC(m.pre, ps, {scalars: {}, maps: {}}, m)) continue
        st = run.init(ps)
      } catch { continue }
      for (let turn = 0; turn < 60 && st; turn++) {
        st = pending(ps, st) ? take(ps, st, bound, pick(ps, st)) : take(ps, st, bound)
      }
    }
  }
  if (!m.history) {
    for (let trial = 0, found = 0; trial < 3000 && found < 260 && clock() < sampleUntil; trial++) {
      const bound = 4
      let ps: Env
      try {
        ps = draws.params(rand, bound)
        if (m.pre && !evalC(m.pre, ps, {scalars: {}, maps: {}}, m)) continue
      } catch { continue }
      const scalars: Env = {...Object.fromEntries(Object.keys(m.state).map(n => [n, rand(8)])), ...(draws.state?.(rand, bound) ?? {})}
      const st: State = {
        scalars,
        maps: Object.fromEntries(
          Object.keys(m.maps ?? {}).map(n => [n, new Map(Array.from({length: rand(3)}, () => [rand(bound + 1), rand(bound + 1)] as const))]),
        ),
      }
      try {
        if (!pending(ps, st) || !laws.every(law => watch(m, run, law, ps, bound).start(st))) continue
      } catch { continue }
      found++
      take(ps, st, bound, pick(ps, st))
    }
  }

  if (!steps.length) return {proven: false, checked: false, why: 'game-synth: no pending transitions sampled'}

  // Compute strong-fairness region levels using Parity Game reachability / shortest distance to `to`.
  const computeLevels = (): number[] | undefined => {
    if (!strong) return undefined
    if (l.levels) return l.levels
    const H = helpful.length
    // Build a parity game on helpful regions 0..H-1 plus target sink H (even priority 2).
    // Regions not directly finishing get priority 1 (odd); edges go from region i to region j
    // whenever a helpful step in i hands off to j.
    const sink = H
    const pgEdges: ParityEdge[] = [{from: sink, to: sink}]
    for (let i = 0; i < H; i++) {
      if (finishes.has(i)) pgEdges.push({from: i, to: sink})
    }
    for (const s of steps) {
      if (!s.handoffs) continue
      for (const i of s.handoffs.from) for (const j of s.handoffs.to) {
        if (i !== j) pgEdges.push({from: i, to: j})
      }
    }
    const owner: Player[] = Array.from({length: H + 1}, () => 0)
    const priority: number[] = Array.from({length: H + 1}, (_, i) => (i === sink ? 2 : 1))
    const pSol = solveParityGame({numVertices: H + 1, owner, priority, edges: pgEdges})
    if (pSol.winning0.length === H + 1 && pSol.lexRanks0.size === H + 1) {
      // Higher parity rank = further from target => lower level!
      const raw = Array.from({length: H}, (_, i) => pSol.lexRanks0.get(i)?.[0] ?? H)
      const top = Math.max(0, ...raw)
      return raw.map(r => top - r)
    }
    const dist = helpful.map((_, i) => (finishes.has(i) ? 0 : H))
    for (let round = 0; round < H; round++) {
      for (const {handoffs} of steps) if (handoffs) {
        for (const i of handoffs.from) for (const j of handoffs.to) dist[i] = Math.min(dist[i]!, dist[j]! + 1)
      }
    }
    return dist.map(d => H - d)
  }

  const levels = computeLevels()
  const mustLowerStrong = (from: number[], to: number[]) => from.some(i => !to.some(j => levels![i]! < levels![j]!))
  if (levels) {
    for (const s of steps) if (s.handoffs) s.lower = mustLowerStrong(s.handoffs.from, s.handoffs.to)
  }

  const goalOf = (rank: E[]): Liveness => ({...l, rank, ...(levels ? {levels} : {})})
  const rankText = (rank: E[]) => `(${rank.map(formatE).join(', ')})`

  // Witness CEGIS feedback into `steps`.
  const addWitnessStep = (w: Record<string, number>, goal: string): boolean => {
    const ps = Object.fromEntries(m.params.map(p => [p, w[p] ?? 0]))
    const maps: State['maps'] = Object.fromEntries(Object.keys(m.maps ?? {}).map(n => [n, new Map()]))
    for (const [name, x] of Object.entries(w)) {
      const at = name.indexOf('[')
      if (at < 0 || !name.endsWith(']') || !maps[name.slice(0, at)]) continue
      let key = 0
      for (const part of name.slice(at + 1, -1).split(',')) {
        const c = part.lastIndexOf(':'), n = part.slice(0, c)
        key += Number(part.slice(c + 1)) * (n === '1' ? 1 : w[n] ?? 0)
      }
      if (Number.isInteger(key) && key >= 0) maps[name.slice(0, at)]!.set(key, x)
    }
    const st: State = {scalars: Object.fromEntries(Object.keys(m.state).map(x => [x, w[x] ?? 0])), maps}
    const input: Request = Object.fromEntries(m.inputs.map(i => [i, w[i] ?? 0]))
    try {
      if (!pending(ps, st) || !allowed(m, run, ps, st, input)) return false
      const next = run.step(ps, st, input)
      if (!pending(ps, next)) return false
      const was = regions(ps, st), now = regions(ps, next), h = /helpful request (\d+)/.exec(goal)
      const lower = strong
        ? (h ? mustLowerStrong([Number(h[1]) - 1], now.flatMap((b, i) => (b ? [i] : [])))
          : mustLowerStrong(takenIn(ps, st, input, was), now.flatMap((b, i) => (b ? [i] : []))))
        : !!h || was.some((r, i) => r && !now[i])
      steps.push({ps, s: st, t: next, req: input, lower})
      return true
    } catch { return false }
  }

  const modeExprs = findControlModeExprs(m, laws, l, opts.keyParam)
  const observables = candidateObservablesMachine(m, l, opts.keyParam)
  const tried = new Set<string>()
  let lastReport: ReturnType<typeof proveLiveness> | undefined
  let bestCandidate: {rank: E[], method: 'parity' | 'mean-payoff' | 'hybrid'} | undefined

  const tryVerifyRank = (
    rank: E[],
    method: 'parity' | 'mean-payoff' | 'hybrid',
    budgetMs: number,
  ): GameLivenessVerdict | 'learned' | undefined => {
    const key = idOf(rank)
    if (tried.has(key) || budgetMs < 150) return undefined
    tried.add(key)
    bestCandidate ??= {rank, method}
    const lv = goalOf(rank)
    const report = withStageDeadline(clock() + budgetMs, () => proveLiveness(m, laws, lv), () => undefined)
    lastReport = report ?? lastReport
    if (report?.proven && report.checked) {
      return {
        proven: true,
        checked: true,
        rank,
        levels: report.levels ?? levels,
        laws: [],
        evidence: {machine: m, laws, liveness: {...lv, ...(report.levels ? {levels: report.levels} : {})}, report},
        found: {rank: rankText(rank), laws: []},
        gameMethod: method,
      }
    }
    if (report?.failed?.witness && addWitnessStep(report.failed.witness, report.failed.goal)) return 'learned'
    return undefined
  }

  // Synthesize candidate ranks for a given control mode expression `modeExpr`.
  const candidatesForMode = (modeExpr: E): {rank: E[], method: 'parity' | 'mean-payoff' | 'hybrid'}[] => {
    const out: {rank: E[], method: 'parity' | 'mean-payoff' | 'hybrid'}[] = []
    const modeValsSet = new Set<number>()
    const rawTransitions: {fromVal: number, toVal: number, step: LiveStep}[] = []
    for (const st of steps) {
      const a = valOf(modeExpr, st.ps, st.s), b = valOf(modeExpr, st.ps, st.t)
      if (!Number.isInteger(a) || !Number.isInteger(b) || a < 0 || b < 0) return []
      modeValsSet.add(a); modeValsSet.add(b)
      rawTransitions.push({fromVal: a, toVal: b, step: st})
    }
    for (const r of reachingTo) {
      const a = valOf(modeExpr, r.ps, r.s)
      if (Number.isInteger(a) && a >= 0) modeValsSet.add(a)
    }
    if (modeValsSet.size < 2 || modeValsSet.size > maxModes) return []
    const modeVals = [...modeValsSet].sort((a, b) => a - b)
    const idxOf = new Map(modeVals.map((mv, i) => [mv, i]))
    const K = modeVals.length

    // --- Strategy 1: Quasi-Polynomial Parity Game over control modes ---
    // Vertices 0..K-1 = pending modes (owner 1 = adversary picks transition);
    // Vertex K = target sink (even priority 2);
    // Intermediate vertices for `mustLower` transitions have odd priority 1, `keep` transitions have even priority 0.
    const buildParityModeRank = (filterPred: (st: LiveStep) => boolean): E[] | undefined => {
      const sink = K
      const pOwner: Player[] = Array.from({length: K + 1}, (_, i) => (i === sink ? 0 : 1))
      const pPrio: number[] = Array.from({length: K + 1}, (_, i) => (i === sink ? 2 : 0))
      const pEdges: ParityEdge[] = [{from: sink, to: sink}]
      const seenEdge = new Set<string>()
      let hasMustLower = false

      for (const tr of rawTransitions) {
        if (!filterPred(tr.step)) continue
        const u = idxOf.get(tr.fromVal)!, v = idxOf.get(tr.toVal)!
        const tag = `${u}->${v}:${tr.step.lower ? 1 : 0}`
        if (seenEdge.has(tag)) continue
        seenEdge.add(tag)
        if (tr.step.lower) {
          hasMustLower = true
          const mid = pOwner.length
          pOwner.push(1)
          pPrio.push(1) // odd priority => strict progress required across this transition!
          pEdges.push({from: u, to: mid}, {from: mid, to: v})
        } else {
          pEdges.push({from: u, to: v})
        }
      }
      for (const r of reachingTo) {
        const a = valOf(modeExpr, r.ps, r.s)
        const u = idxOf.get(a)
        if (u !== undefined) pEdges.push({from: u, to: sink})
      }
      // Modes with no outgoing edges in this slice connect to sink.
      for (let u = 0; u < K; u++) {
        if (!pEdges.some(e => e.from === u)) pEdges.push({from: u, to: sink})
      }
      if (!hasMustLower) return undefined
      const sol = solveParityGame({numVertices: pOwner.length, owner: pOwner, priority: pPrio, edges: pEdges})
      const allPendingWon = Array.from({length: K}, (_, u) => u).every(u => sol.winners[u] === 0)
      if (!allPendingWon) return undefined
      const dim = sol.lexRanks0.get(0)?.length ?? 1
      const comps: E[] = []
      for (let d = 0; d < dim; d++) {
        const entries: [number, number][] = modeVals.map((mv, u) => [mv, sol.lexRanks0.get(u)?.[d] ?? 0])
        comps.push(buildModeTableE(modeExpr, entries))
      }
      return comps
    }

    const pureParity = buildParityModeRank(() => true)
    if (pureParity) out.push({rank: pureParity, method: 'parity'})

    // --- Strategy 2: Mean-Payoff / Energy Amortized Potential `q·obs + Φ(mode)` ---
    for (const obs of observables) {
      if (idOf(obs) === idOf(modeExpr)) continue
      const edgeMap = new Map<string, {from: number, to: number, delta: number, mustLower: boolean}>()
      let okObs = true
      let hasPositiveDelta = false
      let hasNegativeDelta = false
      for (const tr of rawTransitions) {
        const va = valOf(obs, tr.step.ps, tr.step.s), vb = valOf(obs, tr.step.ps, tr.step.t)
        if (!Number.isInteger(va) || !Number.isInteger(vb)) { okObs = false; break }
        const delta = vb - va
        if (delta > 0) hasPositiveDelta = true
        if (delta < 0) hasNegativeDelta = true
        const u = idxOf.get(tr.fromVal)!, v = idxOf.get(tr.toVal)!
        const key = `${u}->${v}:${tr.step.lower ? 1 : 0}`
        const prev = edgeMap.get(key)
        // Worst case for adversary (largest delta = smallest drop).
        if (!prev || delta > prev.delta) edgeMap.set(key, {from: u, to: v, delta, mustLower: tr.step.lower})
      }
      if (!okObs || (!hasNegativeDelta && !hasPositiveDelta)) continue
      const transList = [...edgeMap.values()]
      const pot = synthesizeAmortizedPotential(K, transList, 8)
      if (pot) {
        const modePhi = buildModeTableE(modeExpr, modeVals.map((mv, u) => [mv, pot.phi[u]!]))
        const rankTerm = addE(mulE(pot.q, obs), modePhi)
        out.push({rank: [rankTerm], method: 'mean-payoff'})
      } else if (hasNegativeDelta) {
        // --- Strategy 3: Hybrid Lexicographic (obs amortized/non-increasing + parity mode tie-breaker) ---
        // Check if an energy potential makes `q·obs + Φ(mode)` non-increasing everywhere and strictly
        // decreasing on some transitions, while parity mode rank resolves remaining ties!
        const nonInc = synthesizeAmortizedPotential(
          K,
          transList.map(t => ({...t, mustLower: false})),
          4,
        )
        if (nonInc) {
          const modePhi = buildModeTableE(modeExpr, modeVals.map((mv, u) => [mv, nonInc.phi[u]!]))
          const outer = addE(mulE(nonInc.q, obs), modePhi)
          // Remaining transitions where `outer` does not strictly drop:
          const tiedParity = buildParityModeRank(st => {
            const va = valOf(obs, st.ps, st.s), vb = valOf(obs, st.ps, st.t)
            const ma = idxOf.get(valOf(modeExpr, st.ps, st.s))!, mb = idxOf.get(valOf(modeExpr, st.ps, st.t))!
            const before = nonInc.q * va + nonInc.phi[ma]!, after = nonInc.q * vb + nonInc.phi[mb]!
            return after >= before
          })
          if (tiedParity) out.push({rank: [outer, ...tiedParity], method: 'hybrid'})
        }
      }
    }

    // Also try multi-mode pure parity + observable tie-breaker `[parityRank, obs]`
    if (pureParity) {
      for (const obs of observables.slice(0, 6)) {
        if (idOf(obs) !== idOf(modeExpr)) out.push({rank: [...pureParity, obs], method: 'hybrid'})
      }
    }

    return out
  }

  // CEGIS loop: synthesize candidates from modes, verify via trusted kernel, refine on counterexample.
  const searchUntil = until - Math.max(400, (until - clock()) / 3)
  for (let round = 0; round < 5 && clock() < searchUntil; round++) {
    let learned = false
    for (const modeExpr of modeExprs) {
      if (clock() >= searchUntil) break
      const cands = candidatesForMode(modeExpr)
      for (const cand of cands) {
        const left = searchUntil - clock()
        if (left < 200) break
        const res = tryVerifyRank(cand.rank, cand.method, Math.min(left, Math.max(600, left / 2)))
        if (res && res !== 'learned') return res
        if (res === 'learned') {
          learned = true
          break
        }
      }
      if (learned) break
    }
    if (!learned) break
  }

  // Fallback: infer inductive helper invariants for the best synthesized game rank, then re-verify!
  if (bestCandidate && until - clock() > 350) {
    const lv = goalOf(bestCandidate.rank)
    const {stay, cover, helps} = livenessParts(m, lv)
    const inf = inferLaws(draws.rule ?? m, laws, [stay, cover, ...helps], {ms: until - clock()})
    const kept = inf.found.filter(f => !f.law.some?.length)
    const more = kept.map(f => f.law)
    if (inf.proven && more.length) {
      const again = withStageDeadline(until, () => proveLiveness(m, [...laws, ...more], lv), () => undefined)
      if (again?.proven && again.checked) {
        return {
          proven: true,
          checked: true,
          rank: bestCandidate.rank,
          levels: again.levels ?? lv.levels,
          laws: more,
          evidence: {machine: m, laws: [...laws, ...more], liveness: {...lv, ...(again.levels ? {levels: again.levels} : {})}, report: again},
          found: {rank: rankText(bestCandidate.rank), laws: kept.map(f => f.text)},
          gameMethod: bestCandidate.method,
        }
      }
    }
  }

  // Optional adversary cycle extraction -> Ring refutation (if caller supplied `refute` checker).
  if (opts.refute && until - clock() > 300) {
    const adv = findAdversaryRingWithGames(m, laws, l, draws, opts.refute, {ms: until - clock()})
    if (adv?.verdict.refuted) {
      return {
        proven: false,
        checked: false,
        goal: `${l.name} @liveness (refuted by game adversary cycle)`,
        stuck: 'sat',
        adversaryRing: adv,
        why: `refuted by kernel-checked fair ring (${adv.verdict.fair?.join(', ') ?? 'fair'}) from parity adversary cycle`,
      }
    }
  }

  return {
    proven: false,
    checked: false,
    ...(bestCandidate ? {rank: bestCandidate.rank, found: {rank: rankText(bestCandidate.rank), laws: []}} : {}),
    ...(lastReport?.failed ? {goal: lastReport.failed.goal, stuck: lastReport.failed.stuck, ...(lastReport.failed.witness ? {witness: lastReport.failed.witness} : {})} : {}),
    why: `game-synth: no kernel-verified parity/energy rank found across ${modeExprs.length} mode expressions`,
  }
}

/**
 * Extracts a fair starving adversary cycle using the parity game solver on concrete reachable
 * pending states, builds a candidate `Ring`, and checks it through `refuteFn` (`core/live.ts`'s `refutedBy`).
 */
export function findAdversaryRingWithGames(
  m: Machine,
  laws: Law[],
  l: Liveness,
  draws: Draws,
  refuteFn: (m: Machine, laws: Law[], l: Liveness, ring: Ring) => RingVerdict,
  opts: {ms?: number} = {},
): {ring: Ring, verdict: RingVerdict} | undefined {
  const until = clock() + (opts.ms ?? 3_000), rand = seeded(59), run = interpret(m)
  const helpful = livenessHelpful(l), strong = strongly(l)
  const queries = new Set(Object.keys(m.history?.queries ?? {}))
  const clientInputs = m.inputs.filter(i => !queries.has(i))
  const env = (ps: Env, st: State): Env => ({...ps, ...st.scalars})
  const holds = (c: C, ps: Env, st: State) => { try { return evalC(c, env(ps, st), st, m) } catch { return undefined } }
  const valOf = (e: E, ps: Env, st: State) => { try { return evalE(e, env(ps, st), st, m) } catch { return NaN } }
  const pending = (ps: Env, st: State) => holds(l.from, ps, st) === true && holds(l.to, ps, st) === false

  const stateKey = (st: State) =>
    JSON.stringify([
      Object.keys(m.state).map(k => st.scalars[k] ?? 0),
      Object.keys(m.maps ?? {}).map(mp => [...(st.maps[mp]?.entries() ?? [])].sort((a, b) => a[0] - b[0])),
    ])

  const stateCond = (ps: Env, st: State): C => {
    const xs: C[] = [l.from, {op: 'not', x: l.to}]
    for (const p of m.params) xs.push(eqC(vE(p), kE(ps[p] ?? 0)))
    for (const s of Object.keys(m.state)) xs.push(eqC(vE(s), kE(st.scalars[s] ?? 0)))
    for (const mp of Object.keys(m.maps ?? {})) {
      for (const [k, v] of st.maps[mp]?.entries() ?? []) xs.push(eqC({op: 'get', map: mp, key: kE(k)}, kE(v)))
    }
    return andC(xs)
  }

  for (let trial = 0; trial < 20 && clock() < until; trial++) {
    let ps: Env, initSt: State
    try {
      ps = draws.params(rand, trial < 5 ? 2 : 4)
      if (m.pre && !evalC(m.pre, ps, {scalars: {}, maps: {}}, m)) continue
      initSt = run.init(ps)
    } catch { continue }

    // Explore bounded concrete state graph from initSt to find reachable pending states & fair cycles.
    type NodeInfo = {st: State, stem: Request[], isPending: boolean}
    const nodes: NodeInfo[] = [{st: initSt, stem: [], isPending: pending(ps, initSt)}]
    const keyToId = new Map<string, number>([[stateKey(initSt), 0]])
    const concreteEdges: {from: number, to: number, req: Request, takenIdx: number[]}[] = []
    const MAX_NODES = 80

    for (let cursor = 0; cursor < nodes.length && nodes.length < MAX_NODES && clock() < until; cursor++) {
      const cur = nodes[cursor]!
      const candReqs: Request[] = []
      // Always include helpful requests enabled at cur!
      for (const h of helpful) {
        const r: Request = Object.fromEntries(clientInputs.map(i => [i, 0]))
        let ok = true
        for (const [x, t] of Object.entries(h.request)) {
          const val = valOf(t, ps, cur.st)
          if (!Number.isInteger(val) || val < 0) { ok = false; break }
          r[x] = val
        }
        if (ok) candReqs.push(r)
      }
      for (let k = 0; k < 6; k++) {
        try { candReqs.push(draws.input(rand, 3, ps)) } catch { /* skip */ }
      }

      const seenReq = new Set<string>()
      for (const req of candReqs) {
        const rKey = JSON.stringify(req)
        if (seenReq.has(rKey)) continue
        seenReq.add(rKey)
        try {
          if (!allowed(m, run, ps, cur.st, req)) continue
          const next = run.step(ps, cur.st, req)
          const nk = stateKey(next)
          let toId = keyToId.get(nk)
          if (toId === undefined) {
            if (nodes.length >= MAX_NODES) continue
            toId = nodes.length
            keyToId.set(nk, toId)
            nodes.push({st: next, stem: [...cur.stem, req], isPending: pending(ps, next)})
          }
          // `takenIdx`: helpful requests whose named inputs match `req` (weak fairness counts taken even outside h.when;
          // strong fairness additionally requires `regionAt[u][i]`).
          const takenIdx = helpful.flatMap((h, i) =>
            Object.entries(h.request).every(([x, t]) => valOf(t, ps, cur.st) === req[x]) ? [i] : [],
          )
          concreteEdges.push({from: cursor, to: toId, req, takenIdx})
        } catch { /* refused */ }
      }
    }

    // Multi-priority Parity Game for fair adversary cycle detection (Generalized Büchi -> Parity):
    // Product vertices `(pendIdx, fairStage)` for `fairStage ∈ 0..H-1`, plus:
    //   - `resetVerts`: priority 3 (ODD — best for Player 1!) entered whenever all H helpful
    //     fairness conditions have been met along the lap, then returning to `(v, 0)`
    //   - regular pending `(u, stage)`: priority 2 (EVEN — stalling without satisfying all H
    //     fairness obligations loses for Player 1!)
    //   - `sink` (non-pending / reached `to`): priority 4 (EVEN — Player 0 wins!)
    // Thus Player 1 wins iff there is an infinite pending cycle meeting EVERY helpful fairness
    // condition infinitely often!
    const pendIds = nodes.flatMap((nd, idx) => (nd.isPending ? [idx] : []))
    if (!pendIds.length) continue
    const H = helpful.length
    const pIdx = new Map(pendIds.map((id, i) => [id, i]))
    const P = pendIds.length
    const sink = P * H
    const vertId = (u: number, stage: number) => u * H + stage

    // Precompute whether each pending state allows each helpful request (for weak/strong fairness).
    const allowsAt: boolean[][] = pendIds.map(nid => {
      const st = nodes[nid]!.st
      return helpful.map(h => {
        const r: Request = Object.fromEntries(clientInputs.map(i => [i, 0]))
        for (const [x, t] of Object.entries(h.request)) {
          const v = valOf(t, ps, st)
          if (!Number.isInteger(v) || v < 0) return false
          r[x] = v
        }
        try { return allowed(m, run, ps, st, r) } catch { return false }
      })
    })
    const regionAt: boolean[][] = pendIds.map(nid => helpful.map(h => holds(h.when, ps, nodes[nid]!.st) === true))

    const pgOwner: Player[] = Array.from({length: sink + 1}, (_, i) => (i === sink ? 0 : 1))
    const pgPrio: number[] = Array.from({length: sink + 1}, (_, i) => (i === sink ? 4 : 2))
    const pgEdges: ParityEdge[] = [{from: sink, to: sink}]
    const edgeLookup = new Map<string, Request>()
    const resetOf = new Map<number, number>() // resetVert -> target (v, 0)
    const prodOf = (vid: number): {u: number, stage: number} | undefined =>
      vid < sink ? {u: Math.floor(vid / H), stage: vid % H} : undefined

    for (const ce of concreteEdges) {
      const u = pIdx.get(ce.from)
      if (u === undefined) continue
      const v = pIdx.get(ce.to)
      for (let stage = 0; stage < H; stage++) {
        const fromV = vertId(u, stage)
        if (v === undefined) {
          pgEdges.push({from: fromV, to: sink})
          continue
        }
        // Advance `stage` across all consecutive helpful obligations satisfied by `(u, ce.req)`.
        let nextStage = stage
        while (nextStage < H) {
          const met = strong
            ? (ce.takenIdx.includes(nextStage) && regionAt[u]![nextStage]!) || !(allowsAt[u]![nextStage]! && regionAt[u]![nextStage]!)
            : ce.takenIdx.includes(nextStage) || !allowsAt[u]![nextStage]!
          if (met) nextStage++
          else break
        }
        if (nextStage >= H) {
          // Completed a full fair lap! Route through an odd-priority-3 vertex to `(v, 0)`.
          const mid = pgOwner.length
          pgOwner.push(1)
          pgPrio.push(3)
          const dst = vertId(v, 0)
          pgEdges.push({from: fromV, to: mid}, {from: mid, to: dst})
          resetOf.set(mid, dst)
          edgeLookup.set(`${fromV}->${mid}`, ce.req)
        } else {
          const dst = vertId(v, nextStage)
          pgEdges.push({from: fromV, to: dst})
          if (!edgeLookup.has(`${fromV}->${dst}`)) edgeLookup.set(`${fromV}->${dst}`, ce.req)
        }
      }
    }

    const sol = solveParityGame({numVertices: pgOwner.length, owner: pgOwner, priority: pgPrio, edges: pgEdges})
    if (!sol.adversaryCycle || !sol.adversaryCycle.cycle.length) continue

    // Project the parity cycle (skipping synthetic priority-3 reset vertices) back to concrete steps.
    const rawCyc = sol.adversaryCycle.cycle
    const stepsOnCyc: {u: number, req: Request}[] = []
    let validRing = true
    for (let j = 0; j < rawCyc.length; j++) {
      const a = rawCyc[j]!, b = rawCyc[(j + 1) % rawCyc.length]!
      if (resetOf.has(a)) continue // synthetic mid -> dst hop carries no machine step
      const pa = prodOf(a)
      const req = edgeLookup.get(`${a}->${b}`)
      if (!pa || !req) { validRing = false; break }
      stepsOnCyc.push({u: pa.u, req})
    }
    if (!validRing || !stepsOnCyc.length) continue

    const entryNode = nodes[pendIds[stepsOnCyc[0]!.u]!]!
    const sets: Ring['sets'] = stepsOnCyc.map(({u, req}) => {
      const nd = nodes[pendIds[u]!]!
      const reqTerms: Record<string, E> = Object.fromEntries(
        clientInputs.map(inp => {
          const hTerm = helpful.map(h => h.request[inp]).find(t => t && valOf(t, ps, nd.st) === req[inp])
          return [inp, hTerm ?? kE(Number(req[inp] ?? 0))]
        }),
      )
      return {holds: stateCond(ps, nd.st), request: reqTerms}
    })
    const ring: Ring = {params: ps, stem: entryNode.stem, sets}
    const verdict = withDeadline(until, () => refuteFn(m, laws, l, ring))
    if (verdict.refuted) return {ring, verdict}
  }
  return undefined
}

// =================================================================================================
// 3B. GAME-BASED LOOP TERMINATION & NONTERMINATION SYNTHESIS (Loop -> loopObligations / checkRecur)
// =================================================================================================

function evalLoopE(e: E, env: Env): number {
  switch (e.op) {
    case 'var': return env[e.name] ?? 0
    case 'const': return e.value
    case 'add': return evalLoopE(e.a, env) + evalLoopE(e.b, env)
    case 'sub': return Math.max(0, evalLoopE(e.a, env) - evalLoopE(e.b, env))
    case 'mul': return e.k * evalLoopE(e.a, env)
    case 'prod': return evalLoopE(e.a, env) * evalLoopE(e.b, env)
    case 'min': return Math.min(evalLoopE(e.a, env), evalLoopE(e.b, env))
    case 'max': return Math.max(evalLoopE(e.a, env), evalLoopE(e.b, env))
    case 'if': return evalLoopC(e.c, env) ? evalLoopE(e.then, env) : evalLoopE(e.else, env)
    case 'get': case 'tup': case 'proj': return NaN
  }
}

function evalLoopC(c: C, env: Env): boolean {
  switch (c.op) {
    case '<': return evalLoopE(c.a, env) < evalLoopE(c.b, env)
    case '<=': return evalLoopE(c.a, env) <= evalLoopE(c.b, env)
    case '=': return evalLoopE(c.a, env) === evalLoopE(c.b, env)
    case 'and': return c.xs.every(x => evalLoopC(x, env))
    case 'or': return c.xs.some(x => evalLoopC(x, env))
    case 'not': return !evalLoopC(c.x, env)
    case 'flag': case 'all': return false
  }
}

function proveLoopGoals(goals: Goal[], until: number): {trees: Record<string, Tree>} | {goal: string, stuck: string, witness?: Record<string, number>} {
  const trees: Record<string, Tree> = {}
  for (const g of goals) {
    const out = withDeadline(until, () => grow(g))
    if (!('tree' in out) || !check(g, out.tree)) {
      return {
        goal: g.name,
        stuck: 'tree' in out ? 'the kernel refused the tree' : out.stuck,
        ...('witness' in out && out.witness ? {witness: out.witness} : {}),
      }
    }
    trees[g.name] = out.tree
  }
  return {trees}
}

/**
 * Untrusted game-theoretic loop ranking synthesizer (Parity + Mean-Payoff / Energy Potential):
 * Synthesizes amortized potential ranks `q·v + Φ(mode)` and parity mode ranks for loops whose
 * variables rise in some modes and fall in others, verifying every obligation strictly through
 * `loopObligations` + `grow` + `check` (and `inferLaws` if inductive invariants are needed).
 */
export function synthesizeLoopRankWithGames(
  l: Loop,
  laws: Law[] = [],
  opts: {ms?: number, maxModes?: number} = {},
): RankVerdict & {gameMethod?: 'parity' | 'mean-payoff' | 'hybrid'} {
  const t0 = clock(), until = t0 + (opts.ms ?? 8_000), maxModes = opts.maxModes ?? 24
  const rand = seeded(67)
  const stateNames = Object.keys(l.state)

  // Sample transitions `(s, t)` where `while` holds at `s`.
  const edges: {s: Env, t: Env, exits: boolean}[] = []
  const sampleUntil = t0 + Math.min(800, (until - t0) / 5)

  for (const bound of [2, 4, 8, 16]) {
    for (let trial = 0; trial < 30 && clock() < sampleUntil; trial++) {
      const ps = Object.fromEntries(l.params.map(p => [p, rand(bound + 1)]))
      if (l.pre && !evalLoopC(l.pre, ps)) continue
      const st: Env = {...ps}
      for (const s of stateNames) st[s] = evalLoopE(l.state[s]!, ps)
      let cur = st
      for (let turn = 0; turn < 120; turn++) {
        if (!evalLoopC(l.while, cur)) break
        let inp: Env | undefined
        for (let tries = 0; tries < 20 && !inp; tries++) {
          const cand = Object.fromEntries(l.inputs.map(x => [x, rand(bound + 1)]))
          if (!l.assume || evalLoopC(l.assume, {...cur, ...cand})) inp = cand
        }
        if (!inp) break
        const next: Env = {...cur}
        for (const [s, e] of Object.entries(l.body)) next[s] = evalLoopE(e, {...cur, ...inp})
        const exits = !evalLoopC(l.while, next)
        edges.push({s: cur, t: next, exits})
        if (exits) break
        cur = next
      }
    }
  }
  // Also sample law-satisfying states inside `while` (kernel goals quantify over all inductive states).
  for (let trial = 0, found = 0; trial < 2000 && found < 200 && clock() < sampleUntil; trial++) {
    const bound = 6
    const ps = Object.fromEntries(l.params.map(p => [p, rand(bound + 1)]))
    if (l.pre && !evalLoopC(l.pre, ps)) continue
    const cur: Env = {...ps, ...Object.fromEntries(stateNames.map(s => [s, rand(bound + 1)]))}
    if (!evalLoopC(l.while, cur)) continue
    if (!laws.every(law => evalLoopC(law.holds, cur))) continue
    let inp: Env | undefined
    for (let tries = 0; tries < 10 && !inp; tries++) {
      const cand = Object.fromEntries(l.inputs.map(x => [x, rand(bound + 1)]))
      if (!l.assume || evalLoopC(l.assume, {...cur, ...cand})) inp = cand
    }
    if (!inp) continue
    const next: Env = {...cur}
    for (const [s, e] of Object.entries(l.body)) next[s] = evalLoopE(e, {...cur, ...inp})
    found++
    edges.push({s: cur, t: next, exits: !evalLoopC(l.while, next)})
  }

  if (!edges.length) return {proven: false, checked: false, why: 'game-synth: no loop transitions sampled'}

  // Identify candidate mode variables (state vars compared against small constants or having small domain).
  const modeVars: string[] = []
  const seenMode = new Set<string>()
  walk([l.while, l.assume, l.body, laws.map(w => w.holds)], o => {
    if (o.op === '=' || o.op === '<' || o.op === '<=') {
      const a = o.a as E | undefined, b = o.b as E | undefined
      if (a?.op === 'var' && stateNames.includes(a.name) && b?.op === 'const' && b.value <= 16 && !seenMode.has(a.name)) {
        seenMode.add(a.name); modeVars.push(a.name)
      }
      if (b?.op === 'var' && stateNames.includes(b.name) && a?.op === 'const' && a.value <= 16 && !seenMode.has(b.name)) {
        seenMode.add(b.name); modeVars.push(b.name)
      }
    }
  })
  for (const s of stateNames) {
    if (seenMode.has(s)) continue
    const vals = new Set(edges.flatMap(e => [e.s[s]!, e.t[s]!]))
    if (vals.size >= 2 && vals.size <= maxModes) { seenMode.add(s); modeVars.push(s) }
  }

  // Candidate numeric observables: state vars, param/const - var, pairwise sums.
  const obsMap = new Map<string, E>()
  const addObs = (e: E) => { if (!isConstantE(e) && !readsAny(e, l.inputs)) obsMap.set(idOf(e), e) }
  for (const s of stateNames) {
    addObs(vE(s))
    for (const p of l.params) {
      addObs(subE(vE(p), vE(s)))
      addObs(subE(addE(vE(p), kE(1)), vE(s)))
    }
  }
  walk([l.while, l.assume, l.body], o => {
    if ((o.op === '<' || o.op === '<=' || o.op === '=') && typeof o.a === 'object' && typeof o.b === 'object') {
      const a = o.a as E, b = o.b as E
      if (!readsAny(a, l.inputs) && !readsAny(b, l.inputs) && !(isConstantE(a) && isConstantE(b))) {
        addObs(subE(b, a)); addObs(subE(a, b)); addObs(subE(addE(b, kE(1)), a))
      }
    }
  })
  for (let i = 0; i < stateNames.length && i < 5; i++) {
    for (let j = i + 1; j < stateNames.length && j < 5; j++) {
      addObs(addE(vE(stateNames[i]!), vE(stateNames[j]!)))
    }
  }
  const observables = [...obsMap.values()]

  const tried = new Set<string>()
  const addWitnessEdge = (w: Record<string, number>): boolean => {
    const cur: Env = {
      ...Object.fromEntries(l.params.map(p => [p, w[p] ?? 0])),
      ...Object.fromEntries(stateNames.map(s => [s, w[s] ?? 0])),
    }
    const inp = Object.fromEntries(l.inputs.map(x => [x, w[x] ?? 0]))
    if (!evalLoopC(l.while, cur) || (l.assume && !evalLoopC(l.assume, {...cur, ...inp}))) return false
    const next: Env = {...cur}
    for (const [s, e] of Object.entries(l.body)) next[s] = evalLoopE(e, {...cur, ...inp})
    edges.push({s: cur, t: next, exits: !evalLoopC(l.while, next)})
    return true
  }

  let bestCand: {rank: E[], method: 'parity' | 'mean-payoff' | 'hybrid'} | undefined
  let lastFail: {goal: string, stuck: string, witness?: Record<string, number>} | undefined

  const searchUntil = until - Math.max(400, (until - clock()) / 3)
  for (let round = 0; round < 5 && clock() < searchUntil; round++) {
    let learned = false
    for (const mv of modeVars) {
      const mVals = [...new Set(edges.flatMap(e => [e.s[mv]!, e.t[mv]!]))].sort((a, b) => a - b)
      if (mVals.length < 2 || mVals.length > maxModes) continue
      const idxOf = new Map(mVals.map((val, i) => [val, i]))
      const K = mVals.length
      const staying = edges.filter(e => !e.exits)

      const cands: {rank: E[], method: 'parity' | 'mean-payoff' | 'hybrid'}[] = []

      // 1. Parity game over mode transitions (sink = exiting while)
      const pOwner: Player[] = Array.from({length: K + 1}, (_, i) => (i === K ? 0 : 1))
      const pPrio: number[] = Array.from({length: K + 1}, (_, i) => (i === K ? 2 : 1))
      const pEdges: ParityEdge[] = [{from: K, to: K}]
      const seenE = new Set<string>()
      for (const e of edges) {
        const u = idxOf.get(e.s[mv]!)!, v = e.exits ? K : idxOf.get(e.t[mv]!)!
        const ek = `${u}->${v}`
        if (!seenE.has(ek)) { seenE.add(ek); pEdges.push({from: u, to: v}) }
      }
      const pSol = solveParityGame({numVertices: K + 1, owner: pOwner, priority: pPrio, edges: pEdges})
      if (Array.from({length: K}, (_, u) => u).every(u => pSol.winners[u] === 0)) {
        const dim = pSol.lexRanks0.get(0)?.length ?? 1
        const pRank = Array.from({length: dim}, (_, d) =>
          buildModeTableE(vE(mv), mVals.map((val, u) => [val, pSol.lexRanks0.get(u)?.[d] ?? 0])),
        )
        cands.push({rank: pRank, method: 'parity'})
      }

      // 2. Mean-payoff / Energy amortized potential `q·obs + Φ(mode)`
      for (const obs of observables) {
        if (obs.op === 'var' && obs.name === mv) continue
        const edgeMap = new Map<string, {from: number, to: number, delta: number, mustLower: boolean}>()
        let ok = true
        for (const e of staying) {
          const va = evalLoopE(obs, e.s), vb = evalLoopE(obs, e.t)
          if (!Number.isInteger(va) || !Number.isInteger(vb)) { ok = false; break }
          const delta = vb - va
          const u = idxOf.get(e.s[mv]!)!, v = idxOf.get(e.t[mv]!)!
          const ek = `${u}->${v}`
          const prev = edgeMap.get(ek)
          if (!prev || delta > prev.delta) edgeMap.set(ek, {from: u, to: v, delta, mustLower: true})
        }
        if (!ok || !edgeMap.size) continue
        const pot = synthesizeAmortizedPotential(K, [...edgeMap.values()], 10)
        if (pot) {
          const modePhi = buildModeTableE(vE(mv), mVals.map((val, u) => [val, pot.phi[u]!]))
          cands.push({rank: [addE(mulE(pot.q, obs), modePhi)], method: 'mean-payoff'})
        }
      }

      for (const cand of cands) {
        const key = idOf(cand.rank)
        if (tried.has(key)) continue
        tried.add(key)
        bestCand ??= cand
        const res = proveLoopGoals(loopObligations(l, laws, cand.rank), Math.min(searchUntil, clock() + 2500))
        if ('trees' in res) {
          return {
            proven: true,
            checked: true,
            rank: cand.rank,
            laws: [],
            found: {rank: `(${cand.rank.map(formatE).join(', ')})`, laws: []},
            trees: res.trees,
            gameMethod: cand.method,
          }
        }
        lastFail = res
        if (res.witness && addWitnessEdge(res.witness)) {
          learned = true
          break
        }
      }
      if (learned) break
    }
    if (!learned) break
  }

  // Fallback: infer inductive helper invariants for the best synthesized game rank, then re-verify!
  if (bestCand && until - clock() > 350) {
    const m = loopMachine(l), {stay, cover, helps} = livenessParts(m, loopLiveness(l, bestCand.rank))
    const inf = inferLaws(m, laws, [stay, cover, ...helps] as StepLaw[], {ms: until - clock()})
    const kept = inf.found.filter(f => !f.law.forall && !f.law.keys?.length)
    const more = kept.map(f => f.law)
    if (inf.proven && more.length) {
      const all = [...laws, ...more]
      const res = proveLoopGoals(loopObligations(l, all, bestCand.rank), until)
      if ('trees' in res) {
        return {
          proven: true,
          checked: true,
          rank: bestCand.rank,
          laws: more,
          found: {rank: `(${bestCand.rank.map(formatE).join(', ')})`, laws: kept.map(f => f.text)},
          trees: res.trees,
          gameMethod: bestCand.method,
        }
      }
    }
  }

  return {
    proven: false,
    checked: false,
    ...(bestCand ? {rank: bestCand.rank, found: {rank: `(${bestCand.rank.map(formatE).join(', ')})`, laws: []}} : {}),
    ...(lastFail ? {goal: lastFail.goal, stuck: lastFail.stuck, ...(lastFail.witness ? {witness: lastFail.witness} : {})} : {}),
    why: 'game-synth: no kernel-verified parity/energy loop rank found',
  }
}

/**
 * Uses the parity game solver on concrete bounded loop executions to find an adversary winning
 * cycle, builds a closed recurrent set (`Recur`), and strictly verifies it via `checkRecur`.
 */
export function synthesizeLoopNonTermWithGames(
  l: Loop,
  opts: {ms?: number} = {},
): {
  proven: boolean
  checked: boolean
  recur?: Recur
  cycle?: {params: Record<string, number>, stem: Record<string, number>[], cycle: Record<string, number>[]}
  why?: string
} {
  const until = clock() + (opts.ms ?? 4_000), rand = seeded(71)
  const stateNames = Object.keys(l.state), kept = [...l.params, ...stateNames]
  const stateKey = (env: Env) => kept.map(n => env[n] ?? 0).join(',')
  const stateEq = (env: Env): C => andC(kept.map(n => eqC(vE(n), kE(env[n] ?? 0))))

  for (let trial = 0; trial < 24 && clock() < until; trial++) {
    const bound = trial < 8 ? 3 : 6
    const ps = Object.fromEntries(l.params.map(p => [p, trial < 3 ? trial : rand(bound + 1)]))
    if (l.pre && !evalLoopC(l.pre, ps)) continue
    const initEnv: Env = {...ps}
    for (const s of stateNames) initEnv[s] = evalLoopE(l.state[s]!, ps)
    if (!evalLoopC(l.while, initEnv)) continue

    type Nd = {env: Env, stem: Env[], inside: boolean}
    const nodes: Nd[] = [{env: initEnv, stem: [], inside: true}]
    const keyMap = new Map<string, number>([[stateKey(initEnv), 0]])
    const edgeList: {from: number, to: number, inp: Env}[] = []
    const MAX = 96

    for (let cursor = 0; cursor < nodes.length && nodes.length < MAX && clock() < until; cursor++) {
      const cur = nodes[cursor]!
      if (!cur.inside) continue
      const triedIn = new Set<string>()
      for (let k = 0; k < 8; k++) {
        const inp = Object.fromEntries(l.inputs.map(x => [x, k < 3 ? k : rand(bound + 1)]))
        const ik = JSON.stringify(inp)
        if (triedIn.has(ik)) continue
        triedIn.add(ik)
        if (l.assume && !evalLoopC(l.assume, {...cur.env, ...inp})) continue
        const next: Env = {...cur.env}
        for (const [s, e] of Object.entries(l.body)) next[s] = evalLoopE(e, {...cur.env, ...inp})
        const nk = stateKey(next)
        let toId = keyMap.get(nk)
        if (toId === undefined) {
          if (nodes.length >= MAX) continue
          toId = nodes.length
          keyMap.set(nk, toId)
          nodes.push({env: next, stem: [...cur.stem, inp], inside: evalLoopC(l.while, next)})
        }
        edgeList.push({from: cursor, to: toId, inp})
      }
    }

    // Parity game: vertices staying inside `while` have odd priority 1 (adversary wants to stay forever!),
    // exited vertices have even priority 2 (Player 0 wins if loop exits).
    const N = nodes.length
    const pOwner: Player[] = nodes.map(nd => (nd.inside ? 1 : 0))
    const pPrio: number[] = nodes.map(nd => (nd.inside ? 1 : 2))
    const pEdges: ParityEdge[] = []
    const edgeByPair = new Map<string, Env>()
    for (const e of edgeList) {
      pEdges.push({from: e.from, to: e.to})
      if (!edgeByPair.has(`${e.from}->${e.to}`)) edgeByPair.set(`${e.from}->${e.to}`, e.inp)
    }
    for (let i = 0; i < N; i++) if (!nodes[i]!.inside) pEdges.push({from: i, to: i})

    const sol = solveParityGame({numVertices: N, owner: pOwner, priority: pPrio, edges: pEdges})
    if (!sol.adversaryCycle || !sol.adversaryCycle.cycle.length) continue

    const cyc = sol.adversaryCycle.cycle
    const cycStates = cyc.map(id => nodes[id]!.env)
    const cycInputs: Env[] = []
    let ok = true
    for (let j = 0; j < cyc.length; j++) {
      const inp = edgeByPair.get(`${cyc[j]!}->${cyc[(j + 1) % cyc.length]!}`)
      if (!inp) { ok = false; break }
      cycInputs.push(inp)
    }
    if (!ok) continue

    const entry = nodes[cyc[0]!]!
    const set: C = cycStates.length === 1 ? stateEq(cycStates[0]!) : {op: 'or', xs: cycStates.map(stateEq)}
    const wit: Record<string, E> = {}
    for (const inpName of l.inputs) {
      wit[inpName] = buildCondTableE(
        cycStates.map((st, j) => ({cond: stateEq(st), value: cycInputs[j]![inpName] ?? 0})),
      )
    }
    const goal = recurGoal(l, {set, wit})
    const out = withDeadline(until, () => grow(goal))
    if ('tree' in out) {
      const recur: Recur = {
        start: ps,
        stem: entry.stem,
        set,
        wit,
        tree: out.tree,
      }
      if (checkRecur(l, recur)) {
        return {
          proven: true,
          checked: true,
          recur,
          cycle: {params: ps, stem: entry.stem, cycle: cycInputs},
        }
      }
    }
  }
  return {proven: false, checked: false, why: 'game-synth: no kernel-verified nonterminating cycle found'}
}

// =================================================================================================
// 3C. ENERGY-GAME INDUCTIVE INVARIANT SYNTHESIS (Token Buckets / Credit Flow Control -> proveLaws)
// =================================================================================================

export type EnergyInvariantSpec = {
  /** Resource term (e.g. `tokens`, `credits`) whose energy must remain covered across mode transitions. */
  resource: E
  /** Mode expression (defaults to `var(modeVar)`). */
  modeVar?: string
  modeExpr?: E
  draws?: Draws
  ms?: number
}

export type EnergyInvariantVerdict = {
  proven: boolean
  checked: boolean
  law?: Law
  minCredits?: Map<number, bigint>
  energySolution?: EnergySolution
  counterexample?: {params: Env, trace: Request[], finalResource: number, cycleMean: Rat}
  why?: string
}

/**
 * Synthesizes an exact mode-indexed inductive energy invariant `resource >= c(mode)` for token
 * buckets, credit/debit ledgers, or rate limiters using `solveEnergyGame`:
 * - When Player 0 wins the energy game: extracts minimum sufficient credits `c(mode)` and proves
 *   the invariant `resource >= c(mode)` strictly via `proveLaws` (`proven && checked`).
 * - When Player 1 wins (negative-mean draining cycle): extracts the starving cycle and replays it
 *   on `interpret(m)` to produce a concrete counterexample trace!
 */
export function synthesizeEnergyInvariant(
  m: Machine,
  laws: Law[],
  spec: EnergyInvariantSpec,
): EnergyInvariantVerdict {
  const until = clock() + (spec.ms ?? 8_000), rand = seeded(83), run = interpret(m)
  const modeExpr = spec.modeExpr ?? (spec.modeVar ? vE(spec.modeVar) : undefined)
  if (!modeExpr) return {proven: false, checked: false, why: 'modeVar or modeExpr required'}

  const draws: Draws = spec.draws ?? {
    params: (r, b) => Object.fromEntries(m.params.map(p => [p, r(b + 1)])),
    input: (r, b) => Object.fromEntries(m.inputs.map(i => [i, r(b + 1)])),
  }
  const env = (ps: Env, st: State): Env => ({...ps, ...st.scalars})
  const valOf = (e: E, ps: Env, st: State) => { try { return evalE(e, env(ps, st), st, m) } catch { return NaN } }

  // Sample mode transitions and worst-case net resource deltas Δ = resource' - resource.
  // Use sufficiently large starting states when probing deltas so natural subtraction does not hide
  // the true negative weight of a burst/debit edge!
  const modeSet = new Set<number>()
  const edgeDelta = new Map<string, {fromVal: number, toVal: number, minDelta: number, sampleReq: Request}>()
  const reachedStarts: {ps: Env, initSt: State, mode: number}[] = []

  for (const bound of [4, 12, 24]) {
    for (let trial = 0; trial < 25 && clock() < until - 500; trial++) {
      let ps: Env, st: State
      try {
        ps = draws.params(rand, bound)
        if (m.pre && !evalC(m.pre, ps, {scalars: {}, maps: {}}, m)) continue
        st = run.init(ps)
      } catch { continue }
      const initMode = valOf(modeExpr, ps, st)
      if (Number.isInteger(initMode) && initMode >= 0) {
        modeSet.add(initMode)
        if (reachedStarts.length < 16) reachedStarts.push({ps, initSt: st, mode: initMode})
      }
      for (let step = 0; step < 40; step++) {
        const m0 = valOf(modeExpr, ps, st), r0 = valOf(spec.resource, ps, st)
        if (!Number.isInteger(m0) || !Number.isInteger(r0)) break
        modeSet.add(m0)
        let nextState: State | undefined
        for (let k = 0; k < 8; k++) {
          try {
            const req = draws.input(rand, bound, ps)
            if (!allowed(m, run, ps, st, req)) continue
            const next = run.step(ps, st, req)
            const m1 = valOf(modeExpr, ps, next), r1 = valOf(spec.resource, ps, next)
            if (!Number.isInteger(m1) || !Number.isInteger(r1)) continue
            modeSet.add(m1)
            const delta = r1 - r0
            const ek = `${m0}->${m1}`
            const prev = edgeDelta.get(ek)
            if (!prev || delta < prev.minDelta) edgeDelta.set(ek, {fromVal: m0, toVal: m1, minDelta: delta, sampleReq: req})
            nextState ??= next
          } catch { /* skip */ }
        }
        if (!nextState) break
        st = nextState
      }
    }
  }

  // Probe from high-resource states (so debit transitions don't saturate at 0!)
  if (spec.resource.op === 'var' && spec.resource.name in m.state) {
    for (let trial = 0; trial < 200; trial++) {
      let ps: Env
      try {
        ps = draws.params(rand, 16)
        if (m.pre && !evalC(m.pre, ps, {scalars: {}, maps: {}}, m)) continue
      } catch { continue }
      for (const mv of [...modeSet]) {
        const scalars: Env = Object.fromEntries(Object.keys(m.state).map(n => [n, rand(8)]))
        scalars[spec.resource.name] = 50 + rand(20)
        if (modeExpr.op === 'var' && modeExpr.name in m.state) scalars[modeExpr.name] = mv
        const st: State = {scalars, maps: Object.fromEntries(Object.keys(m.maps ?? {}).map(n => [n, new Map()]))}
        const m0 = valOf(modeExpr, ps, st), r0 = valOf(spec.resource, ps, st)
        if (!Number.isInteger(m0) || !Number.isInteger(r0)) continue
        for (let k = 0; k < 6; k++) {
          try {
            const req = draws.input(rand, 8, ps)
            if (!allowed(m, run, ps, st, req)) continue
            const next = run.step(ps, st, req)
            const m1 = valOf(modeExpr, ps, next), r1 = valOf(spec.resource, ps, next)
            if (!Number.isInteger(m1) || !Number.isInteger(r1)) continue
            modeSet.add(m1)
            const delta = r1 - r0
            const ek = `${m0}->${m1}`
            const prev = edgeDelta.get(ek)
            if (!prev || delta < prev.minDelta) edgeDelta.set(ek, {fromVal: m0, toVal: m1, minDelta: delta, sampleReq: req})
          } catch { /* skip */ }
        }
      }
    }
  }

  const modeVals = [...modeSet].sort((a, b) => a - b)
  if (!modeVals.length || !edgeDelta.size) {
    return {proven: false, checked: false, why: 'energy-synth: no mode transitions observed'}
  }
  const idxOf = new Map(modeVals.map((mv, i) => [mv, i]))
  const K = modeVals.length
  const wEdges: WeightedEdge[] = [...edgeDelta.values()].map(e => ({
    from: idxOf.get(e.fromVal)!,
    to: idxOf.get(e.toVal)!,
    weight: e.minDelta,
  }))
  // Adversary (Player 1) chooses among all allowed mode transitions to minimize energy.
  const owner: Player[] = new Array<Player>(K).fill(1)
  const energySol = solveEnergyGame({numVertices: K, owner, edges: wEdges})

  if (energySol.winners.every(w => w === 0)) {
    const minCredits = new Map<number, bigint>(modeVals.map((mv, i) => [mv, energySol.minCredit[i]!]))
    const entries: [number, number][] = modeVals.map((mv, i) => [mv, Number(energySol.minCredit[i]!)])
    const floorExpr = buildModeTableE(modeExpr, entries)
    const law: Law = {
      name: `energy potential bound on ${formatE(spec.resource)}`,
      holds: leC(floorExpr, spec.resource),
    }
    const report = withDeadline(until, () => proveLaws(m, [...laws, law]))
    if (report.proven && report.checked) {
      return {proven: true, checked: true, law, minCredits, energySolution: energySol}
    }
    return {
      proven: false,
      checked: false,
      law,
      minCredits,
      energySolution: energySol,
      why: `energy law synthesized (${formatC(law.holds)}), kernel failed: ${report.failed?.goal ?? 'unknown'}`,
    }
  }

  // Player 1 wins (negative-mean draining cycle!): replay concretely on `interpret(m)`.
  const neg = energySol.negativeCycle
  if (neg && neg.vertices.length && reachedStarts.length) {
    const cycleModes = neg.vertices.map(i => modeVals[i]!)
    for (const start of reachedStarts) {
      // Replay up to 40 laps of the draining cycle from start (walking to cycleModes[0] if needed).
      let st = start.initSt
      const trace: Request[] = []
      // Short BFS/walk from start to cycleModes[0] if not already there.
      if (valOf(modeExpr, start.ps, st) !== cycleModes[0]) {
        for (let hop = 0; hop < 8 && valOf(modeExpr, start.ps, st) !== cycleModes[0]; hop++) {
          const curM = valOf(modeExpr, start.ps, st)
          const cand = [...edgeDelta.values()].find(e => e.fromVal === curM)
          if (!cand || !allowed(m, run, start.ps, st, cand.sampleReq)) break
          st = run.step(start.ps, st, cand.sampleReq)
          trace.push(cand.sampleReq)
        }
      }
      if (valOf(modeExpr, start.ps, st) === cycleModes[0]) {
        const initRes = valOf(spec.resource, start.ps, st)
        const maxLaps = Math.max(3, Math.min(30, initRes + 3))
        for (let lap = 0; lap < maxLaps; lap++) {
          for (let j = 0; j < cycleModes.length; j++) {
            const fromM = cycleModes[j]!, toM = cycleModes[(j + 1) % cycleModes.length]!
            const eInfo = edgeDelta.get(`${fromM}->${toM}`)
            if (!eInfo || !allowed(m, run, start.ps, st, eInfo.sampleReq)) break
            st = run.step(start.ps, st, eInfo.sampleReq)
            trace.push(eInfo.sampleReq)
          }
        }
        const finalResource = valOf(spec.resource, start.ps, st)
        return {
          proven: false,
          checked: false,
          energySolution: energySol,
          counterexample: {params: start.ps, trace, finalResource, cycleMean: neg.mean},
          why: `negative-mean draining cycle (${neg.mean.num}/${neg.mean.den}) replayed to resource=${finalResource}`,
        }
      }
    }
  }

  return {
    proven: false,
    checked: false,
    energySolution: energySol,
    why: `energy game lost by Player 0 (negative cycle mean ${neg ? `${neg.mean.num}/${neg.mean.den}` : 'unknown'})`,
  }
}
