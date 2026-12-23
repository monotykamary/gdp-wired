// Proof-Aware Ordinary TypeScript Functions + Fast Deterministic Pre-Pass (`core/ts-fn-verify.ts`).
//
// Two cohesive layers with 100% zero-solver-trust kernel verification (`kernel/kernel.ts`'s `check`):
//
// 1. Fast Deterministic Interval + Difference-Bound Pre-Pass (`tryFastDischargeGoal`, `proveGoalFast`):
//    - Mirrors Blood's `compiler/prove/{kernel,witness}.blood` and Rust's `fast_domain.rs`.
//    - Discharges constant contradictions, single-variable interval empties & GCD integer cuts,
//      opposing parallel half-spaces, 2-variable difference-bound negative cycles (Bellman-Ford),
//      and multi-variable linear rows refuted by derived variable intervals — constructing an
//      explicit `Step[]` proof tree verified by `kernel.check(goal, tree)`.
//    - Falls back to `kernel/prove.ts`'s `grow(goal)` when splitting or deeper search is needed.
//
// 2. Proof-Aware Ordinary TS Function Verifier (`verifyTsFunctions`, `verifyTsSource`, `extractTsFnMetadata`):
//    - Verifies ordinary TS functions with lightweight JSDoc contracts (`@requires`, `@ensures`,
//      `@invariant`, `@nat`, `@unreachable`) — no DSL rewrite required.
//    - Automatically checks implicit safety obligations: array bounds (`0 <= i < arr.length`),
//      division/modulo by zero (`denom !== 0`), `assert`/`invariant` calls, `@unreachable` throws,
//      and optional safe-integer bounds (`checkSafeInt: true`).
//    - Supports exact signed integer arithmetic (`pos - neg` over kernel naturals), exact Euclidean
//      `Math.floor(e / k)` / `Math.trunc(e / k)` / `Math.ceil(e / k)` / `e % k` for positive integer
//      constant `k`, `Math.min` / `Math.max` / `Math.abs`, modular cross-function calls, and
//      inductive `for`/`while` loops (explicit `@invariant` or auto-inferred counting bounds).

import {createHash} from 'node:crypto'
import ts from 'typescript'
import {type Goal, type Path, type Tree, check, leafConstraints} from '../kernel/kernel.ts'
import {grow} from '../kernel/prove.ts'
import {type C, type E, all, any, atMost, get, ite, less, n, not, plus, prod, same, times, x} from './machine.ts'
import {type Constraint, type Lin, type Step, gcd} from './solver.ts'
import {
  type CollectedTsFunction,
  type LoadedTsProgram,
  type TsEffectLocation,
  type TsFilesInput,
  collectTsFunctions,
  createTsProgram,
  getLeadingCommentText,
  locationOf,
  unwrapExpr,
} from './ts-effects.ts'

export const SAFE_MAX = Number.MAX_SAFE_INTEGER // 9_007_199_254_740_991 (2^53 - 1)
const DEFAULT_KERNEL_SAFE_MAX = SAFE_MAX - 1 // ensures SAFE_MAX - x <= 0 stays within safe integers

// ====================================================================================================================
// PART 1: Fast Deterministic Interval + Difference-Bound Pre-Pass
// ====================================================================================================================

export type FastDischargeStrategy =
  | 'const-contra'
  | 'interval-empty'
  | 'interval-cut'
  | 'opposing-rows'
  | 'diff-neg-cycle'
  | 'interval-eval'

export type FastDischargeResult = {
  tree: Tree
  strategy: FastDischargeStrategy
  steps: number
}

export type GoalProofResult = {
  proven: boolean
  checked: boolean
  fastPath: boolean
  strategy?: FastDischargeStrategy
  tree?: Tree
  nodes: number
  stuck?: 'sat' | 'unknown'
  witness?: Record<string, number>
  why?: string
}

class StepBuilder {
  readonly steps: Step[] = []
  private readonly inputMemo = new Map<number, number>()
  private readonly cutMemo = new Map<string, number>()

  input(rowIdx: number): number {
    const prev = this.inputMemo.get(rowIdx)
    if (prev !== undefined) return prev
    const idx = this.steps.length
    this.steps.push({kind: 'input', index: rowIdx})
    this.inputMemo.set(rowIdx, idx)
    return idx
  }

  cut(stepIdx: number, g: number): number {
    if (g <= 1) return stepIdx
    const key = `${stepIdx}/${g}`
    const prev = this.cutMemo.get(key)
    if (prev !== undefined) return prev
    const idx = this.steps.length
    this.steps.push({kind: 'cut', of: stepIdx, g})
    this.cutMemo.set(key, idx)
    return idx
  }

  inputCut(rowIdx: number, g: number): number {
    return this.cut(this.input(rowIdx), g)
  }

  combine(a: number, b: number, ma: number, mb: number): number {
    const idx = this.steps.length
    this.steps.push({kind: 'combine', a, b, ma, mb})
    return idx
  }
}

type DiffEdge = {
  from: string
  to: string
  weight: number
  rowIdx: number
  g: number
}

const ZERO_NODE = '\0'

function safeLin(lin: Lin): boolean {
  for (const key in lin) {
    if (!Number.isSafeInteger(lin[key])) return false
  }
  return true
}

function rowEntries(lin: Lin): [string, number][] {
  const out: [string, number][] = []
  for (const key in lin) {
    if (key === '1') continue
    const val = lin[key]!
    if (val !== 0) out.push([key, val])
  }
  return out
}

function rowGcd(entries: readonly [string, number][]): number {
  let g = 0
  for (const [, coef] of entries) {
    g = gcd(g, coef)
    if (g === 1) return 1
  }
  return g
}

function verifyFastTree(goal: Goal, steps: Step[], strategy: FastDischargeStrategy, path: Path): FastDischargeResult | undefined {
  const tree: Tree = {leaf: steps}
  if (!check(goal, tree, path)) return undefined
  return {tree, strategy, steps: steps.length}
}

export function tryFastDischargeGoal(goal: Goal, path: Path = new Map()): FastDischargeResult | undefined {
  let rows: Constraint[]
  try {
    rows = leafConstraints(goal, path)
  } catch {
    return undefined
  }
  if (rows.length === 0) return undefined

  // Track tightest single-variable bounds:
  //   upper:  x + cutConst <= 0  (so x <= -cutConst)
  //   lower: -x + cutConst <= 0  (so x >=  cutConst)
  type BoundInfo = {cutConst: number, rowIdx: number, g: number}
  const upper = new Map<string, BoundInfo>()
  const lower = new Map<string, BoundInfo>()

  // Track normalized opposing half-spaces (arbitrary arity & coefficients, e.g. 25*q - rows <= 0 vs rows - 25*q + 1 <= 0)
  type DirInfo = {cutConst: number, rowIdx: number, g: number}
  const dirSeen = new Map<string, DirInfo>()

  // Difference graph edges: `u -> v` of weight `w` means `v - u - w <= 0` (with ZERO_NODE standing for 0).
  const edgeBest = new Map<string, DiffEdge>()
  const nodesSet = new Set<string>([ZERO_NODE])

  const addDiffEdge = (from: string, to: string, weight: number, rowIdx: number, g: number): void => {
    if (!Number.isSafeInteger(weight)) return
    nodesSet.add(from)
    nodesSet.add(to)
    const key = `${from}\u0001${to}`
    const prev = edgeBest.get(key)
    if (!prev || weight < prev.weight) {
      edgeBest.set(key, {from, to, weight, rowIdx, g})
    }
  }

  for (let i = 0; i < rows.length; i++) {
    const lin = rows[i]!.lin
    if (!safeLin(lin)) continue
    const entries = rowEntries(lin)
    const c = lin['1'] ?? 0

    // Strategy 1: Immediate constant contradiction `c <= 0` with `c > 0`
    if (entries.length === 0) {
      if (c > 0) {
        const res = verifyFastTree(goal, [{kind: 'input', index: i}], 'const-contra', path)
        if (res) return res
      }
      continue
    }

    const g = rowGcd(entries)
    if (g <= 0) continue
    const cutConst = g === 1 ? c : Math.ceil(c / g)
    if (!Number.isSafeInteger(cutConst)) continue

    // Strategy 2: Single-variable interval empty / integer cut
    if (entries.length === 1) {
      const [varName, coef] = entries[0]!
      if (coef > 0) {
        // x + cutConst <= 0  <=>  x <= -cutConst  <=>  edge ZERO -> x of weight -cutConst
        const cur = upper.get(varName)
        if (!cur || cutConst > cur.cutConst) {
          upper.set(varName, {cutConst, rowIdx: i, g})
        }
        const lo = lower.get(varName)
        if (lo && Number.isSafeInteger(lo.cutConst + cutConst) && lo.cutConst + cutConst > 0) {
          const b = new StepBuilder()
          const sLo = b.inputCut(lo.rowIdx, lo.g)
          const sHi = b.inputCut(i, g)
          b.combine(sLo, sHi, 1, 1)
          const strat: FastDischargeStrategy = (lo.g > 1 || g > 1) ? 'interval-cut' : 'interval-empty'
          const res = verifyFastTree(goal, b.steps, strat, path)
          if (res) return res
        }
        addDiffEdge(ZERO_NODE, varName, -cutConst, i, g)
      } else {
        // -x + cutConst <= 0  <=>  x >= cutConst  <=>  edge x -> ZERO of weight -cutConst
        const cur = lower.get(varName)
        if (!cur || cutConst > cur.cutConst) {
          lower.set(varName, {cutConst, rowIdx: i, g})
        }
        const hi = upper.get(varName)
        if (hi && Number.isSafeInteger(hi.cutConst + cutConst) && hi.cutConst + cutConst > 0) {
          const b = new StepBuilder()
          const sLo = b.inputCut(i, g)
          const sHi = b.inputCut(hi.rowIdx, hi.g)
          b.combine(sLo, sHi, 1, 1)
          const strat: FastDischargeStrategy = (hi.g > 1 || g > 1) ? 'interval-cut' : 'interval-empty'
          const res = verifyFastTree(goal, b.steps, strat, path)
          if (res) return res
        }
        addDiffEdge(varName, ZERO_NODE, -cutConst, i, g)
      }
      continue
    }

    // Strategy 3: Parallel opposing half-spaces (any number of variables, any coefficients!)
    const sorted = [...entries].sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0))
    const sig = sorted.map(([k, v]) => `${k}:${v / g}`).join(',')
    const negSig = sorted.map(([k, v]) => `${k}:${-v / g}`).join(',')
    const opp = dirSeen.get(negSig)
    if (opp && Number.isSafeInteger(opp.cutConst + cutConst) && opp.cutConst + cutConst > 0) {
      const b = new StepBuilder()
      const s1 = b.inputCut(opp.rowIdx, opp.g)
      const s2 = b.inputCut(i, g)
      b.combine(s1, s2, 1, 1)
      const res = verifyFastTree(goal, b.steps, 'opposing-rows', path)
      if (res) return res
    }
    const prevDir = dirSeen.get(sig)
    if (!prevDir || cutConst > prevDir.cutConst) {
      dirSeen.set(sig, {cutConst, rowIdx: i, g})
    }

    // Collect 2-variable difference edges (`k*x - k*y + c <= 0`)
    if (entries.length === 2) {
      const [xName, a] = entries[0]!
      const [yName, b] = entries[1]!
      if (a === -b) {
        if (a > 0) {
          // x - y + cutConst <= 0  <=>  x - y <= -cutConst  <=>  y -> x with weight -cutConst
          addDiffEdge(yName, xName, -cutConst, i, g)
        } else {
          // y - x + cutConst <= 0  <=>  y - x <= -cutConst  <=>  x -> y with weight -cutConst
          addDiffEdge(xName, yName, -cutConst, i, g)
        }
      }
    }
  }

  // Strategy 4: Difference-Bound Matrix / Bellman-Ford negative cycle detection
  const nodes = [...nodesSet]
  const edges = [...edgeBest.values()]
  if (edges.length > 0 && nodes.length <= 512) {
    const dist = new Map<string, number>()
    const predEdge = new Map<string, DiffEdge>()
    for (const nd of nodes) dist.set(nd, 0)

    let lastRelaxed: string | undefined
    for (let iter = 0; iter < nodes.length; iter++) {
      lastRelaxed = undefined
      for (const e of edges) {
        const du = dist.get(e.from)!
        const next = du + e.weight
        if (Number.isSafeInteger(next) && next < dist.get(e.to)!) {
          dist.set(e.to, next)
          predEdge.set(e.to, e)
          lastRelaxed = e.to
        }
      }
      if (lastRelaxed === undefined) break
    }

    if (lastRelaxed !== undefined) {
      // Trace back |V| times to land strictly inside the negative cycle
      let cur = lastRelaxed
      for (let step = 0; step < nodes.length; step++) {
        const pe = predEdge.get(cur)
        if (!pe) break
        cur = pe.from
      }
      const cycleEdges: DiffEdge[] = []
      const startNode = cur
      const visited = new Set<string>()
      let walker = startNode
      while (!visited.has(walker)) {
        visited.add(walker)
        const pe = predEdge.get(walker)
        if (!pe) break
        cycleEdges.push(pe)
        walker = pe.from
        if (walker === startNode) break
      }
      if (walker === startNode && cycleEdges.length > 0) {
        const b = new StepBuilder()
        let acc = b.inputCut(cycleEdges[0]!.rowIdx, cycleEdges[0]!.g)
        for (let k = 1; k < cycleEdges.length; k++) {
          const eStep = b.inputCut(cycleEdges[k]!.rowIdx, cycleEdges[k]!.g)
          acc = b.combine(acc, eStep, 1, 1)
        }
        const res = verifyFastTree(goal, b.steps, 'diff-neg-cycle', path)
        if (res) return res
      }
    }

    // Strategy 5: Derive tightest [lo, hi] via shortest paths from/to ZERO, then evaluate multi-var rows
    const hiDist = new Map<string, number>([[ZERO_NODE, 0]])
    const hiPred = new Map<string, DiffEdge>()
    for (let iter = 0; iter < nodes.length - 1; iter++) {
      let relaxed = false
      for (const e of edges) {
        const du = hiDist.get(e.from)
        if (du === undefined) continue
        const next = du + e.weight
        const cur = hiDist.get(e.to)
        if (Number.isSafeInteger(next) && (cur === undefined || next < cur)) {
          hiDist.set(e.to, next)
          hiPred.set(e.to, e)
          relaxed = true
        }
      }
      if (!relaxed) break
    }

    // Shortest path TO ZERO gives `-v <= distToZero[v]`, i.e. `v >= -distToZero[v]`
    const loNegDist = new Map<string, number>([[ZERO_NODE, 0]])
    const loNext = new Map<string, DiffEdge>()
    for (let iter = 0; iter < nodes.length - 1; iter++) {
      let relaxed = false
      for (const e of edges) {
        const dv = loNegDist.get(e.to)
        if (dv === undefined) continue
        const next = dv + e.weight
        const cur = loNegDist.get(e.from)
        if (Number.isSafeInteger(next) && (cur === undefined || next < cur)) {
          loNegDist.set(e.from, next)
          loNext.set(e.from, e)
          relaxed = true
        }
      }
      if (!relaxed) break
    }

    const emitUpperChain = (b: StepBuilder, varName: string): number | undefined => {
      const chain: DiffEdge[] = []
      const seen = new Set<string>()
      let cur = varName
      while (cur !== ZERO_NODE) {
        if (seen.has(cur)) return undefined
        seen.add(cur)
        const pe = hiPred.get(cur)
        if (!pe) return undefined
        chain.push(pe)
        cur = pe.from
      }
      if (chain.length === 0) return undefined
      let acc = b.inputCut(chain[0]!.rowIdx, chain[0]!.g)
      for (let k = 1; k < chain.length; k++) {
        acc = b.combine(acc, b.inputCut(chain[k]!.rowIdx, chain[k]!.g), 1, 1)
      }
      return acc
    }

    const emitLowerChain = (b: StepBuilder, varName: string): number | undefined => {
      const chain: DiffEdge[] = []
      const seen = new Set<string>()
      let cur = varName
      while (cur !== ZERO_NODE) {
        if (seen.has(cur)) return undefined
        seen.add(cur)
        const ne = loNext.get(cur)
        if (!ne) return undefined
        chain.push(ne)
        cur = ne.to
      }
      if (chain.length === 0) return undefined
      let acc = b.inputCut(chain[0]!.rowIdx, chain[0]!.g)
      for (let k = 1; k < chain.length; k++) {
        acc = b.combine(acc, b.inputCut(chain[k]!.rowIdx, chain[k]!.g), 1, 1)
      }
      return acc
    }

    for (let i = 0; i < rows.length; i++) {
      const lin = rows[i]!.lin
      if (!safeLin(lin)) continue
      const entries = rowEntries(lin)
      if (entries.length < 2) continue
      let minVal = lin['1'] ?? 0
      let feasible = true
      for (const [varName, coef] of entries) {
        if (coef > 0) {
          const negLo = loNegDist.get(varName)
          if (negLo === undefined) { feasible = false; break }
          const lo = -negLo
          const term = coef * lo
          if (!Number.isSafeInteger(term) || !Number.isSafeInteger(minVal + term)) { feasible = false; break }
          minVal += term
        } else {
          const hi = hiDist.get(varName)
          if (hi === undefined) { feasible = false; break }
          const term = coef * hi
          if (!Number.isSafeInteger(term) || !Number.isSafeInteger(minVal + term)) { feasible = false; break }
          minVal += term
        }
      }
      if (!feasible || minVal <= 0) continue

      const b = new StepBuilder()
      let acc = b.input(i)
      let ok = true
      for (const [varName, coef] of entries) {
        if (coef > 0) {
          const loStep = emitLowerChain(b, varName)
          if (loStep === undefined) { ok = false; break }
          acc = b.combine(acc, loStep, 1, coef)
        } else {
          const hiStep = emitUpperChain(b, varName)
          if (hiStep === undefined) { ok = false; break }
          acc = b.combine(acc, hiStep, 1, -coef)
        }
      }
      if (ok) {
        const res = verifyFastTree(goal, b.steps, 'interval-eval', path)
        if (res) return res
      }
    }
  }

  return undefined
}

export function proveGoalFast(goal: Goal): GoalProofResult {
  const fast = tryFastDischargeGoal(goal)
  if (fast) {
    return {
      proven: true,
      checked: true,
      fastPath: true,
      strategy: fast.strategy,
      tree: fast.tree,
      nodes: 1,
    }
  }

  const out = grow(goal)
  if ('tree' in out) {
    const checked = check(goal, out.tree)
    return {
      proven: checked,
      checked,
      fastPath: false,
      tree: out.tree,
      nodes: out.nodes,
    }
  }

  return {
    proven: false,
    checked: false,
    fastPath: false,
    nodes: 0,
    stuck: out.stuck,
    ...(out.witness ? {witness: out.witness} : {}),
    ...(out.why ? {why: out.why} : {}),
  }
}

// ====================================================================================================================
// PART 2: Ordinary TypeScript Function Verifier & Metadata Extraction
// ====================================================================================================================

export type ObligationKind =
  | 'ensures'
  | 'bounds'
  | 'div-zero'
  | 'assert'
  | 'unreachable'
  | 'call-requires'
  | 'loop-init'
  | 'loop-preserve'
  | 'safe-int'

export type TsFnContract = {
  requires: string[]
  ensures: string[]
  invariants: string[]
  nats: string[]
}

export type TsObligationResult = {
  id: string
  kind: ObligationKind
  description: string
  location: TsEffectLocation
  goal: Goal
  proven: boolean
  checked: boolean
  fastPath: boolean
  strategy?: FastDischargeStrategy
  tree?: Tree
  counterexample?: Record<string, number>
  why?: string
}

export type TsFnVerifyResult = {
  defId: string
  fnName: string
  file: string
  line: number
  column: number
  contract: TsFnContract
  bodyHash: string
  contractHash: string
  callees: string[]
  obligations: TsObligationResult[]
  allProved: boolean
  allChecked: boolean
  unsupported: string[]
}

export type TsVerifyOptions = {
  checkBounds?: boolean
  checkDivZero?: boolean
  checkAsserts?: boolean
  checkUnreachableThrows?: boolean
  checkSafeInt?: boolean
  safeMax?: number
  onlyDefs?: readonly string[]
  /** Optional custom goal prover hook (used by `proof-cache.ts` for Level-B goal caching). */
  proveGoal?: (goal: Goal) => GoalProofResult
}

export type TsVerifyReport = {
  functions: TsFnVerifyResult[]
  totalObligations: number
  provedObligations: number
  fastDischarged: number
  failedObligations: number
  allProved: boolean
  allChecked: boolean
}

export type TsFnMetadata = {
  defId: string
  fnName: string
  qualifiedName: string
  file: string
  line: number
  column: number
  bodyHash: string
  contractHash: string
  callees: string[]
  contract: TsFnContract
}

// --- Exact Signed Integer Arithmetic over Kernel Naturals -----------------------------------------------------------

type IntExpr = {pos: E, neg: E}
type SymVal =
  | {kind: 'int', expr: IntExpr}
  | {kind: 'bool', cond: C}
  | {kind: 'array', name: string, length: IntExpr}
  | {kind: 'unknown'}

const TRUE_C: C = atMost(n(0), n(0))
const FALSE_C: C = less(n(0), n(0))

function addE(a: E, b: E): E {
  if (a.op === 'const' && a.value === 0) return b
  if (b.op === 'const' && b.value === 0) return a
  if (a.op === 'const' && b.op === 'const' && Number.isSafeInteger(a.value + b.value)) {
    return n(a.value + b.value)
  }
  return plus(a, b)
}

function mulE(k: number, a: E): E {
  if (k === 0) return n(0)
  if (k === 1) return a
  if (a.op === 'const' && Number.isSafeInteger(k * a.value)) return n(k * a.value)
  return times(k, a)
}

const INT_ZERO: IntExpr = {pos: n(0), neg: n(0)}

function intConst(value: number): IntExpr {
  if (value >= 0) return {pos: n(value), neg: n(0)}
  return {pos: n(0), neg: n(-value)}
}

function intNatVar(name: string): IntExpr {
  return {pos: x(name), neg: n(0)}
}

function intSignedVar(name: string): IntExpr {
  return {pos: x(`${name}$pos`), neg: x(`${name}$neg`)}
}

function intAsConst(e: IntExpr): number | undefined {
  if (e.pos.op === 'const' && e.neg.op === 'const') {
    const diff = e.pos.value - e.neg.value
    return Number.isSafeInteger(diff) ? diff : undefined
  }
  return undefined
}

function intIsNonNeg(e: IntExpr): boolean {
  return e.neg.op === 'const' && e.neg.value === 0
}

function intAdd(a: IntExpr, b: IntExpr): IntExpr {
  const ca = intAsConst(a), cb = intAsConst(b)
  if (ca !== undefined && cb !== undefined && Number.isSafeInteger(ca + cb)) {
    return intConst(ca + cb)
  }
  return {pos: addE(a.pos, b.pos), neg: addE(a.neg, b.neg)}
}

function intNeg(a: IntExpr): IntExpr {
  return {pos: a.neg, neg: a.pos}
}

function intSub(a: IntExpr, b: IntExpr): IntExpr {
  return intAdd(a, intNeg(b))
}

function intMulConst(a: IntExpr, k: number): IntExpr {
  const ca = intAsConst(a)
  if (ca !== undefined && Number.isSafeInteger(ca * k)) return intConst(ca * k)
  if (k === 0) return INT_ZERO
  if (k > 0) return {pos: mulE(k, a.pos), neg: mulE(k, a.neg)}
  return {pos: mulE(-k, a.neg), neg: mulE(-k, a.pos)}
}

function mulPairE(a: E, b: E): E {
  if ((a.op === 'const' && a.value === 0) || (b.op === 'const' && b.value === 0)) return n(0)
  if (a.op === 'const') return mulE(a.value, b)
  if (b.op === 'const') return mulE(b.value, a)
  return prod(a, b)
}

function intMul(a: IntExpr, b: IntExpr): IntExpr {
  const ca = intAsConst(a)
  if (ca !== undefined) return intMulConst(b, ca)
  const cb = intAsConst(b)
  if (cb !== undefined) return intMulConst(a, cb)
  return {
    pos: addE(mulPairE(a.pos, b.pos), mulPairE(a.neg, b.neg)),
    neg: addE(mulPairE(a.pos, b.neg), mulPairE(a.neg, b.pos)),
  }
}

function intIte(cond: C, t: IntExpr, f: IntExpr): IntExpr {
  return {pos: ite(cond, t.pos, f.pos), neg: ite(cond, t.neg, f.neg)}
}

function intLe(a: IntExpr, b: IntExpr): C {
  const ca = intAsConst(a), cb = intAsConst(b)
  if (ca !== undefined && cb !== undefined) return ca <= cb ? TRUE_C : FALSE_C
  return atMost(addE(a.pos, b.neg), addE(b.pos, a.neg))
}

function intLt(a: IntExpr, b: IntExpr): C {
  const ca = intAsConst(a), cb = intAsConst(b)
  if (ca !== undefined && cb !== undefined) return ca < cb ? TRUE_C : FALSE_C
  return less(addE(a.pos, b.neg), addE(b.pos, a.neg))
}

function intEq(a: IntExpr, b: IntExpr): C {
  const ca = intAsConst(a), cb = intAsConst(b)
  if (ca !== undefined && cb !== undefined) return ca === cb ? TRUE_C : FALSE_C
  return same(addE(a.pos, b.neg), addE(b.pos, a.neg))
}

function negateC(c: C): C {
  switch (c.op) {
    case 'not': return c.x
    case '<': return atMost(c.b, c.a)
    case '<=': return less(c.b, c.a)
    case 'or': return all(...c.xs.map(negateC))
    case '=':
    case 'and':
    case 'flag':
    case 'all':
      return not(c)
  }
}

function isTriviallyTrueC(c: C): boolean {
  return c.op === '<=' && c.a.op === 'const' && c.b.op === 'const' && c.a.value <= c.b.value
}

function andC(...cs: C[]): C {
  const flat: C[] = []
  for (const c of cs) {
    if (isTriviallyTrueC(c)) continue
    if (c.op === 'and') flat.push(...c.xs)
    else flat.push(c)
  }
  if (flat.length === 0) return TRUE_C
  if (flat.length === 1) return flat[0]!
  return all(...flat)
}

function orC(...cs: C[]): C {
  const flat: C[] = []
  for (const c of cs) {
    if (c.op === 'or') flat.push(...c.xs)
    else flat.push(c)
  }
  if (flat.length === 0) return FALSE_C
  if (flat.length === 1) return flat[0]!
  return any(...flat)
}

// --- JSDoc Contract Parser & Canonical Hashing ----------------------------------------------------------------------

function extractContractLines(rawComments: string): string[] {
  return rawComments
    .replace(/\/\*\*|\*\/|\/\*/g, '')
    .split('\n')
    .map(l => l.replace(/^\s*(?:\*|\/\/)\s?/, '').trim())
    .filter(l => l.length > 0)
}

export function parseTsFnContract(sf: ts.SourceFile, anchor: ts.Node, fnNode: ts.Node): TsFnContract {
  const raw = anchor === fnNode
    ? getLeadingCommentText(sf, anchor)
    : `${getLeadingCommentText(sf, anchor)}\n${getLeadingCommentText(sf, fnNode)}`

  const requires: string[] = []
  const ensures: string[] = []
  const invariants: string[] = []
  const nats = new Set<string>()

  for (const line of extractContractLines(raw)) {
    const reqM = /^@requires\s+(.+)$/i.exec(line)
    if (reqM) { requires.push(reqM[1]!.trim()); continue }
    const ensM = /^@ensures\s+(.+)$/i.exec(line)
    if (ensM) { ensures.push(ensM[1]!.trim()); continue }
    const invM = /^@invariant\s+(.+)$/i.exec(line)
    if (invM) { invariants.push(invM[1]!.trim()); continue }
    const natM = /^@nat\s+(.+)$/i.exec(line)
    if (natM) {
      for (const tok of natM[1]!.split(/[,\s]+/)) {
        const clean = tok.trim()
        if (clean) nats.add(clean)
      }
    }
  }

  return {requires, ensures, invariants, nats: [...nats].sort()}
}

function parseStatementInvariants(sf: ts.SourceFile, stmt: ts.Node): string[] {
  const raw = getLeadingCommentText(sf, stmt)
  const invs: string[] = []
  for (const line of extractContractLines(raw)) {
    const invM = /^@invariant\s+(.+)$/i.exec(line)
    if (invM) invs.push(invM[1]!.trim())
  }
  return invs
}

function hasUnreachableTag(sf: ts.SourceFile, stmt: ts.Node): boolean {
  const raw = getLeadingCommentText(sf, stmt)
  return /@unreachable\b/i.test(raw)
}

function parseContractExpression(exprText: string): ts.Expression | undefined {
  // Support `a ==> b` implication sugar alongside standard TS expressions
  const desugared = desugarImplication(exprText)
  const sf = ts.createSourceFile('__contract__.ts', `(${desugared})`, ts.ScriptTarget.ES2022, true, ts.ScriptKind.TS)
  const first = sf.statements[0]
  if (!first || !ts.isExpressionStatement(first)) return undefined
  return unwrapExpr(first.expression)
}

function desugarImplication(src: string): string {
  // Find top-level `==>` outside parentheses
  let depth = 0
  for (let i = 0; i < src.length - 2; i++) {
    const ch = src[i]!
    if (ch === '(' || ch === '[') depth++
    else if (ch === ')' || ch === ']') depth--
    else if (depth === 0 && src.slice(i, i + 3) === '==>') {
      const lhs = src.slice(0, i).trim()
      const rhs = desugarImplication(src.slice(i + 3).trim())
      return `(!(${lhs}) || (${rhs}))`
    }
  }
  return src
}

function inferNaturalParamsFromRequires(requires: readonly string[]): Set<string> {
  const nats = new Set<string>()
  const inspectCond = (expr: ts.Expression): void => {
    const e = unwrapExpr(expr)
    if (ts.isBinaryExpression(e)) {
      if (e.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
        inspectCond(e.left)
        inspectCond(e.right)
        return
      }
      const op = e.operatorToken.kind
      const l = unwrapExpr(e.left), r = unwrapExpr(e.right)
      const numOf = (node: ts.Expression): number | undefined => {
        if (ts.isNumericLiteral(node)) return Number(node.text)
        if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(node.operand)) {
          return -Number(node.operand.text)
        }
        return undefined
      }
      // x >= k (k >= 0) or x > k (k >= -1)
      if (ts.isIdentifier(l)) {
        const rv = numOf(r)
        if (rv !== undefined) {
          if ((op === ts.SyntaxKind.GreaterThanEqualsToken && rv >= 0) || (op === ts.SyntaxKind.GreaterThanToken && rv >= -1)) {
            nats.add(l.text)
          }
        }
      }
      // k <= x (k >= 0) or k < x (k >= -1)
      if (ts.isIdentifier(r)) {
        const lv = numOf(l)
        if (lv !== undefined) {
          if ((op === ts.SyntaxKind.LessThanEqualsToken && lv >= 0) || (op === ts.SyntaxKind.LessThanToken && lv >= -1)) {
            nats.add(r.text)
          }
        }
      }
    }
  }
  for (const req of requires) {
    const parsed = parseContractExpression(req)
    if (parsed) inspectCond(parsed)
  }
  return nats
}

function canonicalTokenStream(sf: ts.SourceFile, node: ts.Node): string {
  const text = sf.getFullText().slice(node.getStart(sf), node.end)
  const scanner = ts.createScanner(ts.ScriptTarget.ES2022, true, ts.LanguageVariant.Standard, text)
  const tokens: string[] = []
  let tok = scanner.scan()
  while (tok !== ts.SyntaxKind.EndOfFileToken) {
    tokens.push(`${tok}:${scanner.getTokenText()}`)
    tok = scanner.scan()
  }
  return tokens.join(' ')
}

function computeBodyHash(fn: CollectedTsFunction): string {
  const body = fn.node.body
  const stream = body ? canonicalTokenStream(fn.sf, body) : ''
  return createHash('sha256').update(stream).digest('hex')
}

function computeContractHash(fn: CollectedTsFunction, contract: TsFnContract): string {
  const params = fn.node.parameters.map(p => ({
    name: p.name.getText(fn.sf),
    type: p.type ? p.type.getText(fn.sf).replace(/\s+/g, ' ').trim() : '',
    optional: p.questionToken !== undefined,
  }))
  const returnType = fn.node.type ? fn.node.type.getText(fn.sf).replace(/\s+/g, ' ').trim() : ''
  const payload = JSON.stringify({
    params,
    returnType,
    requires: contract.requires.map(s => s.replace(/\s+/g, ' ').trim()),
    ensures: contract.ensures.map(s => s.replace(/\s+/g, ' ').trim()),
    invariants: contract.invariants.map(s => s.replace(/\s+/g, ' ').trim()),
    nats: contract.nats,
  })
  return createHash('sha256').update(payload).digest('hex')
}

// --- Local call graph resolution (shared between extractTsFnMetadata & modular verifier) ----------------------------

type FnCatalog = {
  fns: CollectedTsFunction[]
  byDefId: Map<string, CollectedTsFunction>
  byNode: Map<ts.Node, CollectedTsFunction>
  bySymbol: Map<ts.Symbol, CollectedTsFunction>
  byFileAndName: Map<string, CollectedTsFunction>
  contracts: Map<string, TsFnContract>
}

function buildFnCatalog(loaded: LoadedTsProgram): FnCatalog {
  const fns = collectTsFunctions(loaded)
  const byDefId = new Map<string, CollectedTsFunction>()
  const byNode = new Map<ts.Node, CollectedTsFunction>()
  const bySymbol = new Map<ts.Symbol, CollectedTsFunction>()
  const byFileAndName = new Map<string, CollectedTsFunction>()
  const contracts = new Map<string, TsFnContract>()

  for (const fn of fns) {
    byDefId.set(fn.defId, fn)
    byNode.set(fn.node, fn)
    if (fn.ownerSymbol) bySymbol.set(fn.ownerSymbol, fn)
    byFileAndName.set(`${fn.sf.fileName}::${fn.qualifiedName}`, fn)
    contracts.set(fn.defId, parseTsFnContract(fn.sf, fn.commentAnchor, fn.node))
  }
  return {fns, byDefId, byNode, bySymbol, byFileAndName, contracts}
}

function resolveCalleeInCatalog(
  expr: ts.Expression,
  enclosing: CollectedTsFunction,
  checker: ts.TypeChecker,
  catalog: FnCatalog,
): CollectedTsFunction | undefined {
  const target = unwrapExpr(expr)
  let sym = checker.getSymbolAtLocation(target)
  if (sym && (sym.flags & ts.SymbolFlags.Alias) !== 0) {
    sym = checker.getAliasedSymbol(sym)
  }
  if (sym) {
    const hit = catalog.bySymbol.get(sym)
    if (hit) return hit
    for (const d of sym.declarations ?? []) {
      const direct = catalog.byNode.get(d)
      if (direct) return direct
      if (ts.isVariableDeclaration(d) && d.initializer) {
        const initHit = catalog.byNode.get(unwrapExpr(d.initializer))
        if (initHit) return initHit
      }
      if (ts.isPropertyAssignment(d)) {
        const initHit = catalog.byNode.get(unwrapExpr(d.initializer))
        if (initHit) return initHit
      }
    }
  }
  if (ts.isIdentifier(target)) {
    return catalog.byFileAndName.get(`${enclosing.sf.fileName}::${target.text}`)
  }
  if (ts.isPropertyAccessExpression(target) && target.expression.kind === ts.SyntaxKind.ThisKeyword) {
    const dot = enclosing.qualifiedName.lastIndexOf('.')
    if (dot > 0) {
      const cls = enclosing.qualifiedName.slice(0, dot)
      return catalog.byFileAndName.get(`${enclosing.sf.fileName}::${cls}.${target.name.text}`)
    }
  }
  return undefined
}

function collectLocalCallees(
  fn: CollectedTsFunction,
  checker: ts.TypeChecker,
  catalog: FnCatalog,
): string[] {
  const found = new Set<string>()
  const visit = (node: ts.Node): void => {
    if (node !== fn.node && catalog.byNode.has(node)) return
    if (ts.isCallExpression(node)) {
      const callee = resolveCalleeInCatalog(node.expression, fn, checker, catalog)
      if (callee) found.add(callee.defId)
    }
    ts.forEachChild(node, visit)
  }
  if (fn.node.body) visit(fn.node.body)
  return [...found].sort()
}

export function extractTsFnMetadata(files: TsFilesInput): TsFnMetadata[] {
  const loaded = createTsProgram(files)
  const catalog = buildFnCatalog(loaded)
  return catalog.fns.map(fn => {
    const contract = catalog.contracts.get(fn.defId)!
    return {
      defId: fn.defId,
      fnName: fn.fnName,
      qualifiedName: fn.qualifiedName,
      file: fn.file,
      line: fn.line,
      column: fn.column,
      bodyHash: computeBodyHash(fn),
      contractHash: computeContractHash(fn, contract),
      callees: collectLocalCallees(fn, loaded.checker, catalog),
      contract,
    }
  })
}

// --- Symbolic Executor & Verification Condition Generator -----------------------------------------------------------

type SymState = {
  env: Map<string, SymVal>
  pc: C[]
}

type PendingObligation = {
  kind: ObligationKind
  description: string
  location: TsEffectLocation
  hyps: C[]
  target: C
  resultExpr?: IntExpr
}

type ExecFlow = {
  live: SymState[]
  returns: {state: SymState, value: SymVal}[]
}

const MAX_FORKED_PATHS = 32

function cloneState(st: SymState): SymState {
  return {env: new Map(st.env), pc: [...st.pc]}
}

function isArrayLikeParam(param: ts.ParameterDeclaration, checker: ts.TypeChecker, fnBody: ts.Node | undefined): boolean {
  const pType = checker.getTypeAtLocation(param)
  if (checker.isArrayType(pType) || checker.isTupleType(pType)) return true
  const symName = pType.getSymbol()?.getName()
  if (
    symName === 'ReadonlyArray' || symName === 'Array'
    || symName === 'Uint8Array' || symName === 'Int32Array' || symName === 'Float64Array'
    || symName === 'Uint16Array' || symName === 'Uint32Array' || symName === 'Int8Array' || symName === 'Int16Array'
  ) {
    return true
  }
  if ((pType.flags & ts.TypeFlags.StringLike) !== 0) return true
  // Fallback: inspect syntax if untyped JS/TS
  if (param.type && (ts.isArrayTypeNode(param.type) || ts.isTupleTypeNode(param.type))) return true
  if (ts.isIdentifier(param.name) && fnBody) {
    const name = param.name.text
    let usedAsArray = false
    const scan = (n: ts.Node): void => {
      if (usedAsArray) return
      if (ts.isElementAccessExpression(n) && ts.isIdentifier(unwrapExpr(n.expression)) && (unwrapExpr(n.expression) as ts.Identifier).text === name) {
        usedAsArray = true
      } else if (ts.isPropertyAccessExpression(n) && n.name.text === 'length' && ts.isIdentifier(unwrapExpr(n.expression)) && (unwrapExpr(n.expression) as ts.Identifier).text === name) {
        usedAsArray = true
      }
      ts.forEachChild(n, scan)
    }
    scan(fnBody)
    if (usedAsArray) return true
  }
  return false
}

function isBooleanParam(param: ts.ParameterDeclaration, checker: ts.TypeChecker): boolean {
  const pType = checker.getTypeAtLocation(param)
  if ((pType.flags & ts.TypeFlags.BooleanLike) !== 0) return true
  if (pType.isUnion() && pType.types.every(t => (t.flags & ts.TypeFlags.BooleanLiteral) !== 0)) return true
  return param.type?.kind === ts.SyntaxKind.BooleanKeyword
}

function collectModifiedIdentifiers(node: ts.Node, declaredInside: Set<string>): Set<string> {
  const modified = new Set<string>()
  const visit = (cur: ts.Node): void => {
    if (ts.isVariableDeclaration(cur) && ts.isIdentifier(cur.name)) {
      declaredInside.add(cur.name.text)
    } else if (ts.isBinaryExpression(cur)) {
      const k = cur.operatorToken.kind
      if (
        k === ts.SyntaxKind.EqualsToken || k === ts.SyntaxKind.PlusEqualsToken
        || k === ts.SyntaxKind.MinusEqualsToken || k === ts.SyntaxKind.AsteriskEqualsToken
        || k === ts.SyntaxKind.SlashEqualsToken || k === ts.SyntaxKind.PercentEqualsToken
      ) {
        const lhs = unwrapExpr(cur.left)
        if (ts.isIdentifier(lhs) && !declaredInside.has(lhs.text)) {
          modified.add(lhs.text)
        }
      }
    } else if (
      (ts.isPrefixUnaryExpression(cur) || ts.isPostfixUnaryExpression(cur))
      && (cur.operator === ts.SyntaxKind.PlusPlusToken || cur.operator === ts.SyntaxKind.MinusMinusToken)
    ) {
      const op = unwrapExpr(cur.operand)
      if (ts.isIdentifier(op) && !declaredInside.has(op.text)) {
        modified.add(op.text)
      }
    }
    ts.forEachChild(cur, visit)
  }
  visit(node)
  return modified
}

function verifySingleFunction(
  fn: CollectedTsFunction,
  loaded: LoadedTsProgram,
  catalog: FnCatalog,
  options: TsVerifyOptions,
): TsFnVerifyResult {
  const contract = catalog.contracts.get(fn.defId)!
  const bodyHash = computeBodyHash(fn)
  const contractHash = computeContractHash(fn, contract)
  const callees = collectLocalCallees(fn, loaded.checker, catalog)
  const sf = fn.sf
  const checker = loaded.checker

  const checkBounds = options.checkBounds !== false
  const checkDivZero = options.checkDivZero !== false
  const checkAsserts = options.checkAsserts !== false
  const checkUnreachableThrows = options.checkUnreachableThrows === true
  const checkSafeInt = options.checkSafeInt === true
  const safeMax = options.safeMax ?? DEFAULT_KERNEL_SAFE_MAX

  const obligations: PendingObligation[] = []
  const unsupported: string[] = []
  const signedParamNames = new Set<string>()
  const natParamNames = new Set<string>()
  const arrayParamNames = new Set<string>()
  let freshCounter = 0

  const freshName = (prefix: string): string => `${prefix}$${++freshCounter}`
  const freshSigned = (prefix: string): IntExpr => intSignedVar(freshName(prefix))
  const freshNat = (prefix: string): IntExpr => intNatVar(freshName(prefix))

  const pushObligation = (
    kind: ObligationKind,
    description: string,
    node: ts.Node,
    state: SymState,
    target: C,
    resultExpr?: IntExpr,
  ): void => {
    obligations.push({
      kind,
      description,
      location: locationOf(sf, node, fn.file),
      hyps: [...state.pc],
      target,
      ...(resultExpr ? {resultExpr} : {}),
    })
  }

  const checkSafeIntValue = (expr: IntExpr, node: ts.Node, state: SymState, label: string): void => {
    if (!checkSafeInt) return
    const c = intAsConst(expr)
    if (c !== undefined && Math.abs(c) <= safeMax) return
    pushObligation('safe-int', `${fn.qualifiedName}: ${label} <= safeMax`, node, state, intLe(expr, intConst(safeMax)))
    if (!intIsNonNeg(expr)) {
      pushObligation('safe-int', `${fn.qualifiedName}: ${label} >= -safeMax`, node, state, intLe(intConst(-safeMax), expr))
    }
  }

  // Initialize parameter bindings
  const inferredNats = inferNaturalParamsFromRequires(contract.requires)
  for (const name of contract.nats) inferredNats.add(name)

  const initEnv = new Map<string, SymVal>()
  const initPc: C[] = []

  for (const param of fn.node.parameters) {
    if (!ts.isIdentifier(param.name)) continue
    const pName = param.name.text
    if (isArrayLikeParam(param, checker, fn.node.body)) {
      const lenVar = `${pName}$length`
      arrayParamNames.add(pName)
      initEnv.set(pName, {kind: 'array', name: pName, length: intNatVar(lenVar)})
    } else if (isBooleanParam(param, checker)) {
      const bVar = `${pName}$bool`
      natParamNames.add(pName)
      initPc.push(atMost(x(bVar), n(1)))
      initEnv.set(pName, {kind: 'bool', cond: same(x(bVar), n(1))})
    } else if (inferredNats.has(pName)) {
      natParamNames.add(pName)
      initEnv.set(pName, {kind: 'int', expr: intNatVar(pName)})
    } else {
      signedParamNames.add(pName)
      initEnv.set(pName, {kind: 'int', expr: intSignedVar(pName)})
    }
  }

  // Evaluate an expression on `state` (mutating `state.pc` only with sound definitions / fresh quotient axioms)
  const evalExpr = (exprNode: ts.Expression, state: SymState, emitChecks = true): SymVal => {
    const e = unwrapExpr(exprNode)

    // Literals
    if (ts.isNumericLiteral(e)) {
      const num = Number(e.text)
      if (Number.isSafeInteger(num)) return {kind: 'int', expr: intConst(num)}
      unsupported.push(`non-integer numeric literal ${e.text}`)
      return {kind: 'unknown'}
    }
    if (e.kind === ts.SyntaxKind.TrueKeyword) return {kind: 'bool', cond: TRUE_C}
    if (e.kind === ts.SyntaxKind.FalseKeyword) return {kind: 'bool', cond: FALSE_C}

    // Identifiers
    if (ts.isIdentifier(e)) {
      const hit = state.env.get(e.text)
      if (hit) return hit
      // Unbound variable (e.g. module constant)
      const sym = checker.getSymbolAtLocation(e)
      const decl = sym?.declarations?.[0]
      if (decl && ts.isVariableDeclaration(decl) && decl.initializer) {
        const init = unwrapExpr(decl.initializer)
        if (ts.isNumericLiteral(init) && Number.isSafeInteger(Number(init.text))) {
          return {kind: 'int', expr: intConst(Number(init.text))}
        }
      }
      return {kind: 'int', expr: freshSigned(e.text)}
    }

    // Prefix unary (-x, +x, !b, ++x, --x)
    if (ts.isPrefixUnaryExpression(e)) {
      if (e.operator === ts.SyntaxKind.MinusToken) {
        const inner = evalExpr(e.operand, state, emitChecks)
        return inner.kind === 'int' ? {kind: 'int', expr: intNeg(inner.expr)} : {kind: 'unknown'}
      }
      if (e.operator === ts.SyntaxKind.PlusToken) {
        return evalExpr(e.operand, state, emitChecks)
      }
      if (e.operator === ts.SyntaxKind.ExclamationToken) {
        const inner = evalExpr(e.operand, state, emitChecks)
        return inner.kind === 'bool' ? {kind: 'bool', cond: negateC(inner.cond)} : {kind: 'unknown'}
      }
      if (e.operator === ts.SyntaxKind.PlusPlusToken || e.operator === ts.SyntaxKind.MinusMinusToken) {
        const target = unwrapExpr(e.operand)
        if (ts.isIdentifier(target)) {
          const cur = state.env.get(target.text)
          if (cur?.kind === 'int') {
            const delta = e.operator === ts.SyntaxKind.PlusPlusToken ? 1 : -1
            const next = intAdd(cur.expr, intConst(delta))
            if (emitChecks) checkSafeIntValue(next, e, state, target.text)
            state.env.set(target.text, {kind: 'int', expr: next})
            return {kind: 'int', expr: next}
          }
        }
      }
      return {kind: 'unknown'}
    }

    // Postfix unary (x++, x--)
    if (ts.isPostfixUnaryExpression(e)) {
      const target = unwrapExpr(e.operand)
      if (ts.isIdentifier(target)) {
        const cur = state.env.get(target.text)
        if (cur?.kind === 'int') {
          const delta = e.operator === ts.SyntaxKind.PlusPlusToken ? 1 : -1
          const next = intAdd(cur.expr, intConst(delta))
          if (emitChecks) checkSafeIntValue(next, e, state, target.text)
          state.env.set(target.text, {kind: 'int', expr: next})
          return {kind: 'int', expr: cur.expr}
        }
      }
      return {kind: 'unknown'}
    }

    // Property access (`arr.length`)
    if (ts.isPropertyAccessExpression(e)) {
      if (e.name.text === 'length') {
        const recv = evalExpr(e.expression, state, emitChecks)
        if (recv.kind === 'array') return {kind: 'int', expr: recv.length}
      }
      return {kind: 'unknown'}
    }

    // Element access (`arr[i]` -> automatic bounds check!)
    if (ts.isElementAccessExpression(e)) {
      const recv = evalExpr(e.expression, state, emitChecks)
      const idx = evalExpr(e.argumentExpression, state, emitChecks)
      if (recv.kind === 'array' && idx.kind === 'int') {
        if (emitChecks && checkBounds) {
          pushObligation('bounds', `${fn.qualifiedName}: ${recv.name}[i] lower bound (0 <= i)`, e, state, intLe(INT_ZERO, idx.expr))
          pushObligation('bounds', `${fn.qualifiedName}: ${recv.name}[i] upper bound (i < ${recv.name}.length)`, e, state, intLt(idx.expr, recv.length))
        }
        // Preserve congruence `arr[i] === arr[i]` when index is non-negative
        if (intIsNonNeg(idx.expr)) {
          return {
            kind: 'int',
            expr: {
              pos: get(`${recv.name}$pos`, idx.expr.pos),
              neg: get(`${recv.name}$neg`, idx.expr.pos),
            },
          }
        }
        return {kind: 'int', expr: freshSigned(`${recv.name}_el`)}
      }
      return {kind: 'unknown'}
    }

    // Ternary `cond ? a : b`
    if (ts.isConditionalExpression(e)) {
      const cVal = evalExpr(e.condition, state, emitChecks)
      if (cVal.kind !== 'bool') return {kind: 'unknown'}
      const stThen = cloneState(state)
      stThen.pc.push(cVal.cond)
      const stElse = cloneState(state)
      stElse.pc.push(negateC(cVal.cond))
      const vt = evalExpr(e.whenTrue, stThen, emitChecks)
      const ve = evalExpr(e.whenFalse, stElse, emitChecks)
      // Propagate any fresh quotient definitions guarded by branch condition
      const extraThen = stThen.pc.slice(state.pc.length + 1)
      const extraElse = stElse.pc.slice(state.pc.length + 1)
      for (const hyp of extraThen) state.pc.push(orC(negateC(cVal.cond), hyp))
      for (const hyp of extraElse) state.pc.push(orC(cVal.cond, hyp))
      if (vt.kind === 'int' && ve.kind === 'int') {
        return {kind: 'int', expr: intIte(cVal.cond, vt.expr, ve.expr)}
      }
      if (vt.kind === 'bool' && ve.kind === 'bool') {
        return {kind: 'bool', cond: orC(andC(cVal.cond, vt.cond), andC(negateC(cVal.cond), ve.cond))}
      }
      return {kind: 'unknown'}
    }

    // Binary expressions
    if (ts.isBinaryExpression(e)) {
      const op = e.operatorToken.kind

      // Assignments (`x = ...`, `x += ...`, `x -= ...`, `x *= ...`)
      if (
        op === ts.SyntaxKind.EqualsToken || op === ts.SyntaxKind.PlusEqualsToken
        || op === ts.SyntaxKind.MinusEqualsToken || op === ts.SyntaxKind.AsteriskEqualsToken
      ) {
        const rhs = evalExpr(e.right, state, emitChecks)
        const lhs = unwrapExpr(e.left)
        if (ts.isIdentifier(lhs)) {
          if (op === ts.SyntaxKind.EqualsToken) {
            state.env.set(lhs.text, rhs)
            return rhs
          }
          const cur = state.env.get(lhs.text)
          if (cur?.kind === 'int' && rhs.kind === 'int') {
            const next = op === ts.SyntaxKind.PlusEqualsToken
              ? intAdd(cur.expr, rhs.expr)
              : op === ts.SyntaxKind.MinusEqualsToken
                ? intSub(cur.expr, rhs.expr)
                : intMul(cur.expr, rhs.expr)
            if (emitChecks) checkSafeIntValue(next, e, state, lhs.text)
            const out: SymVal = {kind: 'int', expr: next}
            state.env.set(lhs.text, out)
            return out
          }
        } else if (ts.isElementAccessExpression(lhs)) {
          // Check bounds on array write `arr[i] = val`
          evalExpr(lhs, state, emitChecks)
        }
        return rhs
      }

      // Short-circuit boolean operators (`&&`, `||`)
      if (op === ts.SyntaxKind.AmpersandAmpersandToken) {
        const lv = evalExpr(e.left, state, emitChecks)
        if (lv.kind !== 'bool') return {kind: 'unknown'}
        const stRight = cloneState(state)
        stRight.pc.push(lv.cond)
        const rv = evalExpr(e.right, stRight, emitChecks)
        const extra = stRight.pc.slice(state.pc.length + 1)
        for (const hyp of extra) state.pc.push(orC(negateC(lv.cond), hyp))
        if (rv.kind !== 'bool') return {kind: 'unknown'}
        return {kind: 'bool', cond: andC(lv.cond, rv.cond)}
      }
      if (op === ts.SyntaxKind.BarBarToken) {
        const lv = evalExpr(e.left, state, emitChecks)
        if (lv.kind !== 'bool') return {kind: 'unknown'}
        const stRight = cloneState(state)
        stRight.pc.push(negateC(lv.cond))
        const rv = evalExpr(e.right, stRight, emitChecks)
        const extra = stRight.pc.slice(state.pc.length + 1)
        for (const hyp of extra) state.pc.push(orC(lv.cond, hyp))
        if (rv.kind !== 'bool') return {kind: 'unknown'}
        return {kind: 'bool', cond: orC(lv.cond, rv.cond)}
      }

      const lv = evalExpr(e.left, state, emitChecks)
      const rv = evalExpr(e.right, state, emitChecks)

      // Arithmetic
      if (lv.kind === 'int' && rv.kind === 'int') {
        if (op === ts.SyntaxKind.PlusToken) {
          const out = intAdd(lv.expr, rv.expr)
          if (emitChecks) checkSafeIntValue(out, e, state, 'addition')
          return {kind: 'int', expr: out}
        }
        if (op === ts.SyntaxKind.MinusToken) {
          const out = intSub(lv.expr, rv.expr)
          if (emitChecks) checkSafeIntValue(out, e, state, 'subtraction')
          return {kind: 'int', expr: out}
        }
        if (op === ts.SyntaxKind.AsteriskToken) {
          const out = intMul(lv.expr, rv.expr)
          if (emitChecks) checkSafeIntValue(out, e, state, 'multiplication')
          return {kind: 'int', expr: out}
        }
        if (op === ts.SyntaxKind.SlashToken) {
          return evalDivision(lv.expr, rv.expr, 'trunc', e, state, emitChecks)
        }
        if (op === ts.SyntaxKind.PercentToken) {
          return evalModulo(lv.expr, rv.expr, e, state, emitChecks)
        }
        // Integer comparisons
        if (op === ts.SyntaxKind.LessThanToken) return {kind: 'bool', cond: intLt(lv.expr, rv.expr)}
        if (op === ts.SyntaxKind.LessThanEqualsToken) return {kind: 'bool', cond: intLe(lv.expr, rv.expr)}
        if (op === ts.SyntaxKind.GreaterThanToken) return {kind: 'bool', cond: intLt(rv.expr, lv.expr)}
        if (op === ts.SyntaxKind.GreaterThanEqualsToken) return {kind: 'bool', cond: intLe(rv.expr, lv.expr)}
        if (op === ts.SyntaxKind.EqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsEqualsToken) {
          return {kind: 'bool', cond: intEq(lv.expr, rv.expr)}
        }
        if (op === ts.SyntaxKind.ExclamationEqualsToken || op === ts.SyntaxKind.ExclamationEqualsEqualsToken) {
          return {kind: 'bool', cond: not(intEq(lv.expr, rv.expr))}
        }
      }

      // Boolean equality
      if (lv.kind === 'bool' && rv.kind === 'bool') {
        if (op === ts.SyntaxKind.EqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsEqualsToken) {
          return {kind: 'bool', cond: orC(andC(lv.cond, rv.cond), andC(negateC(lv.cond), negateC(rv.cond)))}
        }
        if (op === ts.SyntaxKind.ExclamationEqualsToken || op === ts.SyntaxKind.ExclamationEqualsEqualsToken) {
          return {kind: 'bool', cond: orC(andC(lv.cond, negateC(rv.cond)), andC(negateC(lv.cond), rv.cond))}
        }
      }
      return {kind: 'unknown'}
    }

    // Call expressions (`Math.floor(a / k)`, `Math.trunc`, `Math.ceil`, `Math.min`, `Math.max`, `Math.abs`, `assert`, modular calls)
    if (ts.isCallExpression(e)) {
      const calleeExpr = unwrapExpr(e.expression)

      // Math.* helpers
      if (ts.isPropertyAccessExpression(calleeExpr) && ts.isIdentifier(calleeExpr.expression) && calleeExpr.expression.text === 'Math') {
        const m = calleeExpr.name.text
        if ((m === 'floor' || m === 'trunc' || m === 'ceil') && e.arguments.length === 1) {
          const arg = unwrapExpr(e.arguments[0]!)
          if (ts.isBinaryExpression(arg) && arg.operatorToken.kind === ts.SyntaxKind.SlashToken) {
            const num = evalExpr(arg.left, state, emitChecks)
            const den = evalExpr(arg.right, state, emitChecks)
            if (num.kind === 'int' && den.kind === 'int') {
              return evalDivision(num.expr, den.expr, m, e, state, emitChecks)
            }
          }
          // Math.floor(int) on already-integer value is identity
          return evalExpr(arg, state, emitChecks)
        }
        if (m === 'min' && e.arguments.length >= 1) {
          let acc = evalExpr(e.arguments[0]!, state, emitChecks)
          for (let i = 1; i < e.arguments.length; i++) {
            const next = evalExpr(e.arguments[i]!, state, emitChecks)
            if (acc.kind === 'int' && next.kind === 'int') {
              acc = {kind: 'int', expr: intIte(intLe(acc.expr, next.expr), acc.expr, next.expr)}
            } else {
              return {kind: 'unknown'}
            }
          }
          return acc
        }
        if (m === 'max' && e.arguments.length >= 1) {
          let acc = evalExpr(e.arguments[0]!, state, emitChecks)
          for (let i = 1; i < e.arguments.length; i++) {
            const next = evalExpr(e.arguments[i]!, state, emitChecks)
            if (acc.kind === 'int' && next.kind === 'int') {
              acc = {kind: 'int', expr: intIte(intLe(next.expr, acc.expr), acc.expr, next.expr)}
            } else {
              return {kind: 'unknown'}
            }
          }
          return acc
        }
        if (m === 'abs' && e.arguments.length === 1) {
          const arg = evalExpr(e.arguments[0]!, state, emitChecks)
          if (arg.kind === 'int') {
            return {kind: 'int', expr: intIte(intLe(INT_ZERO, arg.expr), arg.expr, intNeg(arg.expr))}
          }
        }
      }

      // Explicit assertions: `assert(cond)` / `invariant(cond)` / `assertUnreachable()`
      if (ts.isIdentifier(calleeExpr)) {
        const name = calleeExpr.text
        if ((name === 'assert' || name === 'invariant') && e.arguments.length >= 1) {
          const condVal = evalExpr(e.arguments[0]!, state, emitChecks)
          if (condVal.kind === 'bool') {
            if (emitChecks && checkAsserts) {
              pushObligation('assert', `${fn.qualifiedName}: ${name}(${e.arguments[0]!.getText(sf)})`, e, state, condVal.cond)
            }
            state.pc.push(condVal.cond)
          }
          return {kind: 'unknown'}
        }
        if (name === 'assertUnreachable' || name === 'unreachable') {
          if (emitChecks) {
            pushObligation('unreachable', `${fn.qualifiedName}: ${name}() must be unreachable`, e, state, FALSE_C)
          }
          return {kind: 'unknown'}
        }
      }

      // Modular call to another function in the same module / project!
      const localCallee = resolveCalleeInCatalog(calleeExpr, fn, checker, catalog)
      if (localCallee) {
        const argVals = e.arguments.map(a => evalExpr(a, state, emitChecks))
        const calleeContract = catalog.contracts.get(localCallee.defId)!
        const calleeEnv = new Map<string, SymVal>()
        localCallee.node.parameters.forEach((p, idx) => {
          if (ts.isIdentifier(p.name) && idx < argVals.length) {
            calleeEnv.set(p.name.text, argVals[idx]!)
          }
        })
        const calleeState: SymState = {env: calleeEnv, pc: [...state.pc]}
        // 1. Verify callee @requires at call site
        if (emitChecks) {
          for (const reqStr of calleeContract.requires) {
            const reqExpr = parseContractExpression(reqStr)
            if (!reqExpr) continue
            const reqVal = evalExpr(reqExpr, calleeState, false)
            if (reqVal.kind === 'bool') {
              pushObligation(
                'call-requires',
                `${fn.qualifiedName} -> ${localCallee.qualifiedName} @requires ${reqStr}`,
                e,
                state,
                reqVal.cond,
              )
            }
          }
        }
        // 2. Assume callee @ensures on fresh symbolic return value
        const retExpr = calleeContract.nats.includes('result')
          ? freshNat(`ret_${localCallee.fnName}`)
          : freshSigned(`ret_${localCallee.fnName}`)
        calleeEnv.set('result', {kind: 'int', expr: retExpr})
        for (const ensStr of calleeContract.ensures) {
          const ensExpr = parseContractExpression(ensStr)
          if (!ensExpr) continue
          const ensVal = evalExpr(ensExpr, calleeState, false)
          if (ensVal.kind === 'bool') {
            state.pc.push(ensVal.cond)
          }
        }
        return {kind: 'int', expr: retExpr}
      }

      // Unrecognized call -> evaluate arguments for checks and return fresh unknown/int
      for (const a of e.arguments) evalExpr(a, state, emitChecks)
      return {kind: 'int', expr: freshSigned('call')}
    }

    return {kind: 'unknown'}
  }

  const evalDivision = (
    num: IntExpr,
    den: IntExpr,
    mode: 'floor' | 'trunc' | 'ceil',
    node: ts.Node,
    state: SymState,
    emitChecks: boolean,
  ): SymVal => {
    const denConst = intAsConst(den)
    if (emitChecks && checkDivZero) {
      if (denConst === undefined || denConst === 0) {
        pushObligation('div-zero', `${fn.qualifiedName}: divisor !== 0`, node, state, not(intEq(den, INT_ZERO)))
      }
    }
    if (denConst !== undefined && denConst >= 1) {
      const k = denConst
      const nonNegNum = intIsNonNeg(num)
      const q = nonNegNum ? freshNat('div') : freshSigned('div')
      const kq = intMulConst(q, k)
      if (mode === 'floor') {
        // Exact Euclidean QF_LIA encoding for all integers Z: k * q <= num <= k * q + (k - 1)
        state.pc.push(intLe(kq, num))
        state.pc.push(intLe(num, intAdd(kq, intConst(k - 1))))
      } else if (mode === 'ceil') {
        // Exact ceiling encoding: num <= k * q <= num + (k - 1)
        state.pc.push(intLe(num, kq))
        state.pc.push(intLe(kq, intAdd(num, intConst(k - 1))))
      } else {
        // Math.trunc: matches floor for num >= 0 and ceil for num < 0
        if (nonNegNum) {
          state.pc.push(intLe(kq, num))
          state.pc.push(intLe(num, intAdd(kq, intConst(k - 1))))
        } else {
          state.pc.push(
            orC(
              andC(intLe(INT_ZERO, num), intLe(kq, num), intLe(num, intAdd(kq, intConst(k - 1)))),
              andC(intLt(num, INT_ZERO), intLe(num, kq), intLe(kq, intAdd(num, intConst(k - 1)))),
            ),
          )
        }
      }
      return {kind: 'int', expr: q}
    }
    // Symbolic non-constant divisor: fresh quotient with sound non-negative bounds when num >= 0 && den >= 1
    const q = freshSigned('div')
    state.pc.push(orC(negateC(andC(intLe(INT_ZERO, num), intLe(intConst(1), den))), andC(intLe(INT_ZERO, q), intLe(q, num))))
    return {kind: 'int', expr: q}
  }

  const evalModulo = (
    num: IntExpr,
    den: IntExpr,
    node: ts.Node,
    state: SymState,
    emitChecks: boolean,
  ): SymVal => {
    const denConst = intAsConst(den)
    if (emitChecks && checkDivZero) {
      if (denConst === undefined || denConst === 0) {
        pushObligation('div-zero', `${fn.qualifiedName}: modulo divisor !== 0`, node, state, not(intEq(den, INT_ZERO)))
      }
    }
    if (denConst !== undefined && denConst >= 1) {
      const qVal = evalDivision(num, den, 'trunc', node, state, false)
      if (qVal.kind === 'int') {
        return {kind: 'int', expr: intSub(num, intMulConst(qVal.expr, denConst))}
      }
    }
    const r = freshSigned('mod')
    state.pc.push(orC(negateC(andC(intLe(INT_ZERO, num), intLe(intConst(1), den))), andC(intLe(INT_ZERO, r), intLt(r, den))))
    return {kind: 'int', expr: r}
  }

  // Merge two states into one via `ite` if path explosion cap is reached
  const mergeStates = (a: SymState, b: SymState): SymState => {
    const condA = andC(...a.pc)
    const condB = andC(...b.pc)
    const env = new Map<string, SymVal>()
    for (const [k, va] of a.env) {
      const vb = b.env.get(k)
      if (!vb) continue
      if (va.kind === 'int' && vb.kind === 'int') {
        env.set(k, {kind: 'int', expr: intIte(condA, va.expr, vb.expr)})
      } else if (va.kind === 'bool' && vb.kind === 'bool') {
        env.set(k, {kind: 'bool', cond: orC(andC(condA, va.cond), andC(condB, vb.cond))})
      } else if (va.kind === 'array' && vb.kind === 'array' && va.name === vb.name) {
        env.set(k, va)
      }
    }
    return {env, pc: [orC(condA, condB)]}
  }

  // Try to auto-infer a sound loop invariant for simple counting `for (let i = init; i < bound; i++)` loops
  const inferForLoopInvariant = (
    stmt: ts.ForStatement,
    preState: SymState,
    bodyModified: Set<string>,
  ): {varName: string, condOf: (env: Map<string, SymVal>) => C} | undefined => {
    if (!stmt.initializer || !ts.isVariableDeclarationList(stmt.initializer)) return undefined
    if (stmt.initializer.declarations.length !== 1) return undefined
    const decl = stmt.initializer.declarations[0]!
    if (!ts.isIdentifier(decl.name) || !decl.initializer) return undefined
    const idxName = decl.name.text
    if (bodyModified.has(idxName)) return undefined

    const initVal = evalExpr(decl.initializer, cloneState(preState), false)
    if (initVal.kind !== 'int') return undefined

    // Determine step direction (+1 or -1)
    let stepDelta: 1 | -1 | undefined
    if (stmt.incrementor) {
      const inc = unwrapExpr(stmt.incrementor)
      if (
        (ts.isPostfixUnaryExpression(inc) || ts.isPrefixUnaryExpression(inc))
        && ts.isIdentifier(unwrapExpr(inc.operand))
        && (unwrapExpr(inc.operand) as ts.Identifier).text === idxName
      ) {
        if (inc.operator === ts.SyntaxKind.PlusPlusToken) stepDelta = 1
        else if (inc.operator === ts.SyntaxKind.MinusMinusToken) stepDelta = -1
      } else if (ts.isBinaryExpression(inc) && ts.isIdentifier(unwrapExpr(inc.left)) && (unwrapExpr(inc.left) as ts.Identifier).text === idxName) {
        const rhs = unwrapExpr(inc.right)
        if (inc.operatorToken.kind === ts.SyntaxKind.PlusEqualsToken && ts.isNumericLiteral(rhs) && Number(rhs.text) === 1) stepDelta = 1
        else if (inc.operatorToken.kind === ts.SyntaxKind.MinusEqualsToken && ts.isNumericLiteral(rhs) && Number(rhs.text) === 1) stepDelta = -1
      }
    }
    if (stepDelta === undefined || !stmt.condition) return undefined

    const cond = unwrapExpr(stmt.condition)
    if (!ts.isBinaryExpression(cond)) return undefined
    const l = unwrapExpr(cond.left), r = unwrapExpr(cond.right)
    const op = cond.operatorToken.kind

    if (stepDelta === 1 && ts.isIdentifier(l) && l.text === idxName && (op === ts.SyntaxKind.LessThanToken || op === ts.SyntaxKind.LessThanEqualsToken)) {
      const boundVal = evalExpr(r, cloneState(preState), false)
      if (boundVal.kind !== 'int') return undefined
      const upperExpr = op === ts.SyntaxKind.LessThanToken ? boundVal.expr : intAdd(boundVal.expr, intConst(1))
      return {
        varName: idxName,
        condOf: (env) => {
          const iv = env.get(idxName)
          if (!iv || iv.kind !== 'int') return TRUE_C
          // Sound for ALL init & bound: i >= init && (i === init || i <= upper)
          const lowerOk = intLe(initVal.expr, iv.expr)
          const initZeroAndNonNegBound = intAsConst(initVal.expr) === 0 && intIsNonNeg(upperExpr)
          if (initZeroAndNonNegBound) {
            return andC(lowerOk, intLe(iv.expr, upperExpr))
          }
          return andC(lowerOk, orC(intEq(iv.expr, initVal.expr), intLe(iv.expr, upperExpr)))
        },
      }
    }

    if (stepDelta === -1 && ts.isIdentifier(l) && l.text === idxName && (op === ts.SyntaxKind.GreaterThanToken || op === ts.SyntaxKind.GreaterThanEqualsToken)) {
      const boundVal = evalExpr(r, cloneState(preState), false)
      if (boundVal.kind !== 'int') return undefined
      const lowerExpr = op === ts.SyntaxKind.GreaterThanToken ? boundVal.expr : intSub(boundVal.expr, intConst(1))
      return {
        varName: idxName,
        condOf: (env) => {
          const iv = env.get(idxName)
          if (!iv || iv.kind !== 'int') return TRUE_C
          return andC(intLe(iv.expr, initVal.expr), orC(intEq(iv.expr, initVal.expr), intLe(lowerExpr, iv.expr)))
        },
      }
    }

    return undefined
  }

  const execLoop = (
    stmt: ts.ForStatement | ts.WhileStatement,
    preState: SymState,
    usedFnInvariants: {used: boolean},
  ): ExecFlow => {
    const pre = cloneState(preState)
    const loopVarsToRestore: string[] = []
    const bodyDeclared = new Set<string>()
    const bodyModified = collectModifiedIdentifiers(stmt.statement, bodyDeclared)

    let autoInv: {varName: string, condOf: (env: Map<string, SymVal>) => C} | undefined
    if (ts.isForStatement(stmt)) {
      autoInv = inferForLoopInvariant(stmt, pre, bodyModified)
      if (stmt.initializer) {
        if (ts.isVariableDeclarationList(stmt.initializer)) {
          for (const decl of stmt.initializer.declarations) {
            if (ts.isIdentifier(decl.name)) {
              loopVarsToRestore.push(decl.name.text)
              const initV = decl.initializer ? evalExpr(decl.initializer, pre, true) : {kind: 'unknown' as const}
              pre.env.set(decl.name.text, initV)
            }
          }
        } else {
          evalExpr(stmt.initializer, pre, true)
        }
      }
    }

    const modified = new Set<string>(bodyModified)
    if (ts.isForStatement(stmt) && stmt.incrementor) {
      const incMod = collectModifiedIdentifiers(stmt.incrementor, new Set<string>())
      for (const v of incMod) modified.add(v)
    }

    // Collect explicit @invariant expressions on this loop (or function-level @invariant if first loop)
    let explicitInvStrings = parseStatementInvariants(sf, stmt)
    if (explicitInvStrings.length === 0 && contract.invariants.length > 0 && !usedFnInvariants.used) {
      explicitInvStrings = contract.invariants
      usedFnInvariants.used = true
    }

    const invCheckers: {label: string, evalOn: (st: SymState) => C | undefined}[] = []
    if (autoInv) {
      const ai = autoInv
      invCheckers.push({label: `auto loop bound on ${ai.varName}`, evalOn: (st) => ai.condOf(st.env)})
    }
    for (const invStr of explicitInvStrings) {
      const parsed = parseContractExpression(invStr)
      if (!parsed) continue
      invCheckers.push({
        label: invStr,
        evalOn: (st) => {
          const v = evalExpr(parsed, cloneState(st), false)
          return v.kind === 'bool' ? v.cond : undefined
        },
      })
    }

    // 1. Check loop invariant initialization on `pre`
    for (const ic of invCheckers) {
      const cond = ic.evalOn(pre)
      if (cond) {
        pushObligation('loop-init', `${fn.qualifiedName}: loop invariant init (${ic.label})`, stmt, pre, cond)
      }
    }

    // 2. Inductive step: havoc modified vars, assume invariants + loop condition
    const bodyStart = cloneState(pre)
    for (const v of modified) {
      const prevVal = pre.env.get(v)
      if (prevVal?.kind === 'int') {
        bodyStart.env.set(v, {kind: 'int', expr: freshSigned(`${v}_loop`)})
      } else if (prevVal?.kind === 'bool') {
        const bVar = freshName(`${v}_loop_b`)
        bodyStart.pc.push(atMost(x(bVar), n(1)))
        bodyStart.env.set(v, {kind: 'bool', cond: same(x(bVar), n(1))})
      }
    }
    for (const ic of invCheckers) {
      const cond = ic.evalOn(bodyStart)
      if (cond) bodyStart.pc.push(cond)
    }

    const condExpr = ts.isForStatement(stmt) ? stmt.condition : stmt.expression
    if (condExpr) {
      const condVal = evalExpr(condExpr, bodyStart, true)
      if (condVal.kind === 'bool') bodyStart.pc.push(condVal.cond)
    }

    const bodyFlow = execStmt(stmt.statement, [bodyStart], usedFnInvariants)
    for (const endSt of bodyFlow.live) {
      if (ts.isForStatement(stmt) && stmt.incrementor) {
        evalExpr(stmt.incrementor, endSt, true)
      }
      for (const ic of invCheckers) {
        const cond = ic.evalOn(endSt)
        if (cond) {
          pushObligation('loop-preserve', `${fn.qualifiedName}: loop invariant preservation (${ic.label})`, stmt, endSt, cond)
        }
      }
    }

    // 3. Post-loop continuation: havoc modified vars, assume invariants + !(loop condition)
    const afterState = cloneState(pre)
    for (const v of modified) {
      const prevVal = pre.env.get(v)
      if (prevVal?.kind === 'int') {
        afterState.env.set(v, {kind: 'int', expr: freshSigned(`${v}_after`)})
      } else if (prevVal?.kind === 'bool') {
        const bVar = freshName(`${v}_after_b`)
        afterState.pc.push(atMost(x(bVar), n(1)))
        afterState.env.set(v, {kind: 'bool', cond: same(x(bVar), n(1))})
      }
    }
    for (const ic of invCheckers) {
      const cond = ic.evalOn(afterState)
      if (cond) afterState.pc.push(cond)
    }
    if (condExpr) {
      const condVal = evalExpr(condExpr, afterState, false)
      if (condVal.kind === 'bool') afterState.pc.push(negateC(condVal.cond))
    }
    for (const v of loopVarsToRestore) {
      if (!preState.env.has(v)) afterState.env.delete(v)
    }

    return {live: [afterState], returns: bodyFlow.returns}
  }

  const execBlock = (stmts: readonly ts.Statement[], states: SymState[], usedFnInvariants: {used: boolean}): ExecFlow => {
    let live = states
    const returns: {state: SymState, value: SymVal}[] = []
    for (const st of stmts) {
      if (live.length === 0) break
      const next = execStmt(st, live, usedFnInvariants)
      live = next.live
      returns.push(...next.returns)
      if (live.length > MAX_FORKED_PATHS) {
        let merged = live[0]!
        for (let i = 1; i < live.length; i++) merged = mergeStates(merged, live[i]!)
        live = [merged]
      }
    }
    return {live, returns}
  }

  const execStmt = (stmt: ts.Statement, states: SymState[], usedFnInvariants: {used: boolean}): ExecFlow => {
    if (ts.isBlock(stmt)) {
      return execBlock(stmt.statements, states, usedFnInvariants)
    }
    if (ts.isEmptyStatement(stmt)) {
      return {live: states, returns: []}
    }
    if (ts.isVariableStatement(stmt)) {
      const live = states.map(st => {
        const copy = cloneState(st)
        for (const decl of stmt.declarationList.declarations) {
          if (ts.isIdentifier(decl.name)) {
            const val = decl.initializer ? evalExpr(decl.initializer, copy, true) : {kind: 'unknown' as const}
            copy.env.set(decl.name.text, val)
          }
        }
        return copy
      })
      return {live, returns: []}
    }
    if (ts.isExpressionStatement(stmt)) {
      const live = states.map(st => {
        const copy = cloneState(st)
        evalExpr(stmt.expression, copy, true)
        return copy
      })
      return {live, returns: []}
    }
    if (ts.isReturnStatement(stmt)) {
      const returns = states.map(st => {
        const copy = cloneState(st)
        const val = stmt.expression ? evalExpr(stmt.expression, copy, true) : {kind: 'unknown' as const}
        return {state: copy, value: val}
      })
      return {live: [], returns}
    }
    if (ts.isThrowStatement(stmt)) {
      const mustBeUnreachable = checkUnreachableThrows || hasUnreachableTag(sf, stmt)
      if (mustBeUnreachable) {
        for (const st of states) {
          pushObligation('unreachable', `${fn.qualifiedName}: throw statement must be unreachable`, stmt, st, FALSE_C)
        }
      }
      // Throwing exits abnormally: no live continuation path
      return {live: [], returns: []}
    }
    if (ts.isIfStatement(stmt)) {
      const thenIn: SymState[] = []
      const elseIn: SymState[] = []
      for (const st of states) {
        const base = cloneState(st)
        const condVal = evalExpr(stmt.expression, base, true)
        if (condVal.kind === 'bool') {
          const tSt = cloneState(base)
          tSt.pc.push(condVal.cond)
          thenIn.push(tSt)
          const eSt = cloneState(base)
          eSt.pc.push(negateC(condVal.cond))
          elseIn.push(eSt)
        } else {
          thenIn.push(cloneState(base))
          elseIn.push(cloneState(base))
        }
      }
      const thenFlow = execStmt(stmt.thenStatement, thenIn, usedFnInvariants)
      const elseFlow = stmt.elseStatement
        ? execStmt(stmt.elseStatement, elseIn, usedFnInvariants)
        : {live: elseIn, returns: []}
      return {
        live: [...thenFlow.live, ...elseFlow.live],
        returns: [...thenFlow.returns, ...elseFlow.returns],
      }
    }
    if (ts.isForStatement(stmt) || ts.isWhileStatement(stmt)) {
      const live: SymState[] = []
      const returns: {state: SymState, value: SymVal}[] = []
      for (const st of states) {
        const res = execLoop(stmt, st, usedFnInvariants)
        live.push(...res.live)
        returns.push(...res.returns)
      }
      return {live, returns}
    }
    unsupported.push(`statement ${ts.SyntaxKind[stmt.kind]}`)
    return {live: states, returns: []}
  }

  // Evaluate @requires preconditions into initial path state
  const startState: SymState = {env: initEnv, pc: initPc}
  for (const reqStr of contract.requires) {
    const parsed = parseContractExpression(reqStr)
    if (!parsed) {
      unsupported.push(`unparseable @requires: ${reqStr}`)
      continue
    }
    const v = evalExpr(parsed, startState, false)
    if (v.kind === 'bool') {
      startState.pc.push(v.cond)
    } else {
      unsupported.push(`non-boolean @requires: ${reqStr}`)
    }
  }

  // Execute function body
  let flow: ExecFlow = {live: [startState], returns: []}
  const usedFnInvariants = {used: false}
  if (fn.node.body) {
    if (ts.isBlock(fn.node.body)) {
      flow = execBlock(fn.node.body.statements, [startState], usedFnInvariants)
    } else {
      // Expression-bodied arrow function: `(x) => expr`
      const copy = cloneState(startState)
      const val = evalExpr(fn.node.body, copy, true)
      flow = {live: [], returns: [{state: copy, value: val}]}
    }
  }

  // Emit @ensures obligations on every return path
  for (const [retIdx, ret] of flow.returns.entries()) {
    for (const ensStr of contract.ensures) {
      const parsed = parseContractExpression(ensStr)
      if (!parsed) {
        unsupported.push(`unparseable @ensures: ${ensStr}`)
        continue
      }
      const checkState = cloneState(ret.state)
      checkState.env.set('result', ret.value)
      const ensVal = evalExpr(parsed, checkState, false)
      if (ensVal.kind !== 'bool') {
        unsupported.push(`non-boolean @ensures: ${ensStr}`)
        continue
      }
      const pathSuffix = flow.returns.length > 1 ? ` [path ${retIdx + 1}]` : ''
      pushObligation(
        'ensures',
        `${fn.qualifiedName} @ensures ${ensStr}${pathSuffix}`,
        fn.node,
        checkState,
        ensVal.cond,
        ret.value.kind === 'int' ? ret.value.expr : undefined,
      )
    }
  }

  // Decode raw natural kernel witness back into human-readable signed parameter/result values
  const evalEOnWitness = (e: E, w: Record<string, number>): number | undefined => {
    switch (e.op) {
      case 'const': return e.value
      case 'var': return w[e.name] ?? 0
      case 'add': {
        const a = evalEOnWitness(e.a, w), b = evalEOnWitness(e.b, w)
        return a !== undefined && b !== undefined ? a + b : undefined
      }
      case 'sub': {
        const a = evalEOnWitness(e.a, w), b = evalEOnWitness(e.b, w)
        return a !== undefined && b !== undefined ? Math.max(0, a - b) : undefined
      }
      case 'mul': {
        const a = evalEOnWitness(e.a, w)
        return a !== undefined ? e.k * a : undefined
      }
      case 'prod': {
        const a = evalEOnWitness(e.a, w), b = evalEOnWitness(e.b, w)
        return a !== undefined && b !== undefined ? a * b : undefined
      }
      case 'min': {
        const a = evalEOnWitness(e.a, w), b = evalEOnWitness(e.b, w)
        return a !== undefined && b !== undefined ? Math.min(a, b) : undefined
      }
      case 'max': {
        const a = evalEOnWitness(e.a, w), b = evalEOnWitness(e.b, w)
        return a !== undefined && b !== undefined ? Math.max(a, b) : undefined
      }
      case 'if':
      case 'get':
      case 'tup':
      case 'proj':
        return undefined
    }
  }

  const decodeWitness = (raw: Record<string, number>, resultExpr?: IntExpr): Record<string, number> => {
    const out: Record<string, number> = {}
    for (const p of natParamNames) {
      if (p in raw) out[p] = raw[p]!
      else if (`${p}$bool` in raw) out[p] = raw[`${p}$bool`]!
    }
    for (const p of signedParamNames) {
      if (`${p}$pos` in raw || `${p}$neg` in raw) {
        out[p] = (raw[`${p}$pos`] ?? 0) - (raw[`${p}$neg`] ?? 0)
      }
    }
    for (const a of arrayParamNames) {
      if (`${a}$length` in raw) out[`${a}.length`] = raw[`${a}$length`]!
    }
    if (resultExpr) {
      const p = evalEOnWitness(resultExpr.pos, raw)
      const ng = evalEOnWitness(resultExpr.neg, raw)
      if (p !== undefined && ng !== undefined) out.result = p - ng
    }
    // Include any raw variables not yet covered if nothing else matched
    if (Object.keys(out).length === 0) {
      for (const [k, v] of Object.entries(raw)) out[k] = v
    }
    return out
  }

  // Discharge every obligation via `proveGoalFast` (or custom hook) and enforce `kernel.check`
  const prover = options.proveGoal ?? proveGoalFast
  const results: TsObligationResult[] = obligations.map((ob, idx) => {
    const goal: Goal = {
      name: ob.description,
      hyps: [...ob.hyps, negateC(ob.target)],
    }
    const res = prover(goal)
    const counterexample = !res.proven && res.witness ? decodeWitness(res.witness, ob.resultExpr) : undefined
    return {
      id: `${fn.defId}#${idx + 1}`,
      kind: ob.kind,
      description: ob.description,
      location: ob.location,
      goal,
      proven: res.proven,
      checked: res.checked,
      fastPath: res.fastPath,
      ...(res.strategy ? {strategy: res.strategy} : {}),
      ...(res.tree ? {tree: res.tree} : {}),
      ...(counterexample ? {counterexample} : {}),
      ...(res.why ? {why: res.why} : {}),
    }
  })

  const allProved = results.every(r => r.proven)
  const allChecked = results.every(r => r.checked)

  return {
    defId: fn.defId,
    fnName: fn.qualifiedName,
    file: fn.file,
    line: fn.line,
    column: fn.column,
    contract,
    bodyHash,
    contractHash,
    callees,
    obligations: results,
    allProved,
    allChecked,
    unsupported,
  }
}

export function verifyTsFunctions(files: TsFilesInput, options: TsVerifyOptions = {}): TsVerifyReport {
  const loaded = createTsProgram(files)
  const catalog = buildFnCatalog(loaded)
  const onlySet = options.onlyDefs ? new Set(options.onlyDefs) : undefined

  const functions: TsFnVerifyResult[] = []
  let totalObligations = 0
  let provedObligations = 0
  let fastDischarged = 0
  let failedObligations = 0

  for (const fn of catalog.fns) {
    if (onlySet && !onlySet.has(fn.defId)) continue
    const res = verifySingleFunction(fn, loaded, catalog, options)
    functions.push(res)
    for (const ob of res.obligations) {
      totalObligations++
      if (ob.proven) {
        provedObligations++
        if (ob.fastPath) fastDischarged++
      } else {
        failedObligations++
      }
    }
  }

  return {
    functions,
    totalObligations,
    provedObligations,
    fastDischarged,
    failedObligations,
    allProved: functions.every(f => f.allProved),
    allChecked: functions.every(f => f.allChecked),
  }
}

export function verifyTsSource(
  code: string,
  options: TsVerifyOptions = {},
  fileName = 'input.ts',
): TsVerifyReport {
  return verifyTsFunctions({[fileName]: code}, options)
}
