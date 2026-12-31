// Untrusted post-proof certificate compressor ("anti-leanslop") and reviewer-readable
// mathematical proof summary generator (`core/proof-summary.ts`).
//
// Zero-trust contract:
//   - Every simplification (dead-step elimination, unused product/square pruning,
//     dead-branch pruning / split hoisting) is strictly UNTRUSTED.
//   - Every compressed tree or machine proof is ALWAYS re-verified through
//     `kernel/kernel.ts` (`check`, `checkLaws`, `checkStepLaws`) before acceptance.
//   - If an input certificate is invalid, compression refuses to mark it checked.
import type {C, E, Law, Machine} from './machine.ts'
import type {Constraint, Lin, RowSrc, Step} from './solver.ts'
import {
  type Goal,
  type Instances,
  type Path,
  type StepLaw,
  type Tree,
  canon,
  check,
  checkLaws,
  checkStepLaws,
  columnTerm,
  leafConstraints,
  obligations,
  stepLawObligations,
  withProducts,
} from '../kernel/kernel.ts'

export const PROOF_SUMMARY_SCHEMA = 'gdp-wired/proof-summary/v1'

export type LawsProofShape = Readonly<{
  instances: Record<string, Instances>
  trees: Record<string, Tree>
}>

export type StepProofShape = Readonly<{
  laws: LawsProofShape
  instances: Instances
  perStep?: Record<string, Instances>
  trees: Record<string, Tree>
}>

export type CompressionStats = Readonly<{
  originalNodes: number
  compressedNodes: number
  originalLeaves: number
  compressedLeaves: number
  originalSteps: number
  compressedSteps: number
  originalDepth: number
  compressedDepth: number
  prunedBranches: number
  prunedSteps: number
  prunedProducts: number
  prunedSquares: number
  nodeReductionRatio: number
  stepReductionRatio: number
}>

export type CompressedSplitTree = Readonly<{
  tree: Tree
  checked: boolean
  stats: CompressionStats
}>

export type FarkasCoreRow = Readonly<{
  /** Row index inside the leaf's constraint table. */
  rowIndex: number
  /** Exact multiplier (integer string like `"2"`, or reduced fraction `"1/2"` across integer cuts). */
  multiplier: string
  /** Plain mathematical inequality (`LHS ≤ RHS`). */
  inequality: string
  /** Human-readable provenance (`hypothesis #0`, `split decision`, `naturality`, `map congruence`, `SOS square`, `product`). */
  source: string
}>

export type CutSummary = Readonly<{
  divisor: number
  before: string
  after: string
}>

export type LeafProofSummary = Readonly<{
  leafIndex: number
  /** Path of branch decisions reaching this leaf in plain math notation. */
  branchPath: readonly string[]
  /** Minimal core rows actually participating in the contradiction. */
  farkasCore: readonly FarkasCoreRow[]
  /** Integer Chvátal-Gomory cuts used in this leaf (empty for pure Farkas refutations). */
  cuts: readonly CutSummary[]
  /** Final derived contradiction (e.g. `"1 ≤ 0"`). */
  contradiction: string
  stepCount: number
}>

export type GoalProofSummary = Readonly<{
  goalName: string
  kernelChecked: boolean
  stats: CompressionStats
  splits: readonly string[]
  leaves: readonly LeafProofSummary[]
  farkasCoreRowCount: number
  markdown: string
}>

export type InvariantSummary = Readonly<{
  name: string
  kind: 'invariant' | 'step-law'
  statement: string
}>

export type ProofAuditSummary = Readonly<{
  schema: typeof PROOF_SUMMARY_SCHEMA
  ruleName: string
  kernelChecked: boolean
  invariants: readonly InvariantSummary[]
  preconditions: readonly string[]
  assumptions: readonly string[]
  obligations: readonly GoalProofSummary[]
  totals: CompressionStats & Readonly<{
    totalObligations: number
    totalFarkasCoreRows: number
  }>
  markdown: string
}>

// --- Plain mathematical formatting ----------------------------------------------------------------------------------

function formatTermName(name: string): string {
  if (name.startsWith('⟦') && name.endsWith('⟧')) {
    const term = columnTerm(name)
    if (term) return formatExpr(term)
  }
  return name
}

function formatScaled(coef: number, name: string): string {
  const label = formatTermName(name)
  return coef === 1 ? label : `${coef}·${label}`
}

/** Format a linear constraint `lin <= 0` in clean mathematical notation (`LHS ≤ RHS`)
 *  with positive terms on both sides (never `x - y <= 0` when `x ≤ y` is clearer). */
export function formatLinLeZero(lin: Lin): string {
  const lhs: string[] = []
  const rhs: string[] = []
  const entries = Object.entries(lin).filter(([, c]) => c !== 0)
  const vars = entries.filter(([k]) => k !== '1').sort(([a], [b]) => a.localeCompare(b))
  const c0 = lin['1'] ?? 0

  for (const [name, c] of vars) {
    if (c > 0) lhs.push(formatScaled(c, name))
    else rhs.push(formatScaled(-c, name))
  }
  if (c0 > 0) lhs.push(String(c0))
  else if (c0 < 0) rhs.push(String(-c0))

  const leftText = lhs.length ? lhs.join(' + ') : '0'
  const rightText = rhs.length ? rhs.join(' + ') : '0'
  if (lhs.length === 0 && rhs.length === 1 && !rhs[0]!.includes('·') && rhs[0] !== '0') {
    return `${rhs[0]} ≥ 0`
  }
  return `${leftText} ≤ ${rightText}`
}

/** Format the negation of `lin <= 0` over integers (`1 - lin <= 0`, i.e., `lin ≥ 1`). */
export function formatLinAtom(lin: Lin, holds: boolean): string {
  if (holds) return formatLinLeZero(lin)
  const neg: Lin = Object.create(null)
  for (const [key, c] of Object.entries(lin)) {
    if (key === '1') neg['1'] = 1 - c
    else if (c !== 0) neg[key] = -c
  }
  if (!('1' in lin)) neg['1'] = 1
  return formatLinLeZero(neg)
}

/** Format a `gdp-wired` arithmetic expression `E` in plain mathematical notation. */
export function formatExpr(e: E): string {
  switch (e.op) {
    case 'var':
      return e.name
    case 'const':
      return String(e.value)
    case 'add':
      return `${wrapAdd(e.a)} + ${wrapAdd(e.b)}`
    case 'sub':
      return `${wrapAtom(e.a)} ∸ ${wrapAtom(e.b)}`
    case 'mul':
      return `${e.k}·${wrapAtom(e.a)}`
    case 'prod':
      return `${wrapAtom(e.a)}·${wrapAtom(e.b)}`
    case 'min':
      return `min(${formatExpr(e.a)}, ${formatExpr(e.b)})`
    case 'max':
      return `max(${formatExpr(e.a)}, ${formatExpr(e.b)})`
    case 'get':
      return `${e.map}[${formatExpr(e.key)}]`
    case 'if':
      return `if (${formatCond(e.c)}) then ${formatExpr(e.then)} else ${formatExpr(e.else)}`
    case 'tup':
      return `⟨${formatExpr(e.a)}, ${formatExpr(e.b)}⟩`
    case 'proj':
      return `π_${e.k}(${formatExpr(e.a)})`
  }
}

function wrapAdd(e: E): string {
  return e.op === 'if' ? `(${formatExpr(e)})` : formatExpr(e)
}

function wrapAtom(e: E): string {
  return e.op === 'var' || e.op === 'const' || e.op === 'get' || e.op === 'min' || e.op === 'max' || e.op === 'tup' || e.op === 'proj'
    ? formatExpr(e)
    : `(${formatExpr(e)})`
}

/** Format a `gdp-wired` condition `C` in plain mathematical notation. */
export function formatCond(c: C): string {
  switch (c.op) {
    case '<=':
      return `${formatExpr(c.a)} ≤ ${formatExpr(c.b)}`
    case '<':
      return `${formatExpr(c.a)} < ${formatExpr(c.b)}`
    case '=':
      return `${formatExpr(c.a)} = ${formatExpr(c.b)}`
    case 'flag':
      return `flag(${c.name})`
    case 'not':
      if (c.x.op === '=') return `${formatExpr(c.x.a)} ≠ ${formatExpr(c.x.b)}`
      if (c.x.op === '<=') return `${formatExpr(c.x.a)} > ${formatExpr(c.x.b)}`
      if (c.x.op === '<') return `${formatExpr(c.x.a)} ≥ ${formatExpr(c.x.b)}`
      if (c.x.op === 'not') return formatCond(c.x.x)
      return `¬(${formatCond(c.x)})`
    case 'and':
      if (!c.xs.length) return '⊤'
      if (c.xs.length === 1) return formatCond(c.xs[0]!)
      return c.xs.map(x => (x.op === 'or' ? `(${formatCond(x)})` : formatCond(x))).join(' ∧ ')
    case 'or': {
      if (!c.xs.length) return '⊥'
      if (c.xs.length === 1) return formatCond(c.xs[0]!)
      if (c.xs.length === 2 && c.xs[0]!.op === 'not') {
        return `${formatCond(c.xs[0]!.x)} → ${formatCond(c.xs[1]!)}`
      }
      return c.xs.map(x => (x.op === 'and' ? `(${formatCond(x)})` : formatCond(x))).join(' ∨ ')
    }
    case 'all': {
      const binders = [c.key, ...(c.keys ?? [])].join(', ')
      return `∀ ${binders}, ${formatCond(c.c)}`
    }
  }
}

export function formatLaw(law: Law): string {
  const keys = law.forall ? [law.forall, ...(law.keys ?? [])] : []
  const body = formatCond(law.holds)
  return keys.length ? `∀ ${keys.join(', ')}, ${body}` : body
}

export function formatStepLaw(sl: StepLaw): string {
  const keys = sl.forall ? [sl.forall, ...(sl.keys ?? [])] : []
  const whens = sl.when ? (Array.isArray(sl.when) ? sl.when : [sl.when]) : []
  const premise = whens.length ? `${whens.map(formatCond).join(' ∧ ')} ⇒ ` : ''
  const prefix = keys.length ? `∀ ${keys.join(', ')}, ` : ''
  const horizon = sl.steps && sl.steps > 1 ? ` [${sl.steps} steps]` : ''
  return `${prefix}${premise}${formatCond(sl.then)}${horizon}`
}

// --- Tree metrics ---------------------------------------------------------------------------------------------------

type TreeMetrics = {
  nodes: number
  leaves: number
  steps: number
  depth: number
  products: number
  squares: number
}

function measureTree(tree: Tree): TreeMetrics {
  if ('leaf' in tree) {
    return {
      nodes: 1,
      leaves: 1,
      steps: tree.leaf.length,
      depth: 0,
      products: tree.products?.length ?? 0,
      squares: tree.squares?.length ?? 0,
    }
  }
  const y = measureTree(tree.yes)
  const n = measureTree(tree.no)
  return {
    nodes: 1 + y.nodes + n.nodes,
    leaves: y.leaves + n.leaves,
    steps: y.steps + n.steps,
    depth: 1 + Math.max(y.depth, n.depth),
    products: y.products + n.products,
    squares: y.squares + n.squares,
  }
}

function makeStats(before: TreeMetrics, after: TreeMetrics): CompressionStats {
  const prunedBranches = Math.max(0, (before.nodes - before.leaves) - (after.nodes - after.leaves))
  const prunedSteps = Math.max(0, before.steps - after.steps)
  const prunedProducts = Math.max(0, before.products - after.products)
  const prunedSquares = Math.max(0, before.squares - after.squares)
  return {
    originalNodes: before.nodes,
    compressedNodes: after.nodes,
    originalLeaves: before.leaves,
    compressedLeaves: after.leaves,
    originalSteps: before.steps,
    compressedSteps: after.steps,
    originalDepth: before.depth,
    compressedDepth: after.depth,
    prunedBranches,
    prunedSteps,
    prunedProducts,
    prunedSquares,
    nodeReductionRatio: before.nodes > 0 ? Number(((before.nodes - after.nodes) / before.nodes).toFixed(4)) : 0,
    stepReductionRatio: before.steps > 0 ? Number(((before.steps - after.steps) / before.steps).toFixed(4)) : 0,
  }
}

// --- Untrusted post-proof simplifier ("anti-leanslop") --------------------------------------------------------------

type LeafNode = Extract<Tree, {leaf: Step[]}>

function stepKey(step: Step): string {
  if (step.kind === 'input') return `I:${step.index}`
  if (step.kind === 'combine') {
    const [a, ma, b, mb] = step.a <= step.b ? [step.a, step.ma, step.b, step.mb] : [step.b, step.mb, step.a, step.ma]
    return `C:${a}*${ma}+${b}*${mb}`
  }
  return `K:${step.of}/${step.g}`
}

/** Eliminate dead steps, duplicate step subexpressions, and unused products/squares at one leaf.
 *  Always verifies the candidate against `kernel.check(goal, candidate, path)`. */
function pruneLeaf(goal: Goal, leaf: LeafNode, path: Path): LeafNode {
  if (!leaf.leaf.length) return leaf

  // 1. Common-subexpression deduplication on step DAG.
  const canonSteps: Step[] = []
  const oldToCanon = new Map<number, number>()
  const seenExpr = new Map<string, number>()

  for (const [i, raw] of leaf.leaf.entries()) {
    const rewritten: Step = raw.kind === 'input'
      ? raw
      : raw.kind === 'combine'
        ? {kind: 'combine', a: oldToCanon.get(raw.a) ?? raw.a, b: oldToCanon.get(raw.b) ?? raw.b, ma: raw.ma, mb: raw.mb}
        : {kind: 'cut', of: oldToCanon.get(raw.of) ?? raw.of, g: raw.g}
    const key = stepKey(rewritten)
    const prev = seenExpr.get(key)
    if (prev !== undefined) {
      oldToCanon.set(i, prev)
    } else {
      const idx = canonSteps.length
      canonSteps.push(rewritten)
      seenExpr.set(key, idx)
      oldToCanon.set(i, idx)
    }
  }

  const rootStep = oldToCanon.get(leaf.leaf.length - 1)
  if (rootStep === undefined) return leaf

  // 2. Backward reachability from the final contradiction step.
  const live = new Set<number>()
  const stack = [rootStep]
  while (stack.length) {
    const s = stack.pop()!
    if (live.has(s)) continue
    live.add(s)
    const st = canonSteps[s]
    if (!st) return leaf
    if (st.kind === 'combine') {
      stack.push(st.a, st.b)
    } else if (st.kind === 'cut') {
      stack.push(st.of)
    }
  }

  const keptStepIds = [...live].sort((a, b) => a - b)
  const stepRemap = new Map(keptStepIds.map((oldIdx, newIdx) => [oldIdx, newIdx]))
  const denseSteps: Step[] = keptStepIds.map(idx => {
    const st = canonSteps[idx]!
    if (st.kind === 'input') return {kind: 'input', index: st.index}
    if (st.kind === 'combine') return {kind: 'combine', a: stepRemap.get(st.a)!, b: stepRemap.get(st.b)!, ma: st.ma, mb: st.mb}
    return {kind: 'cut', of: stepRemap.get(st.of)!, g: st.g}
  })

  // 3. Prune unused squares and products (renumbering row indices past base.length).
  const base = leafConstraints(goal, path)
  const n0 = base.length
  const origSquares = leaf.squares ?? []
  const origProducts = leaf.products ?? []
  const nSq = origSquares.length

  const usedRows = new Set<number>()
  for (const st of denseSteps) {
    if (st.kind === 'input') usedRows.add(st.index)
  }
  // Propagate backwards through products (a product row may reference an earlier square or product).
  const rowQueue = [...usedRows]
  while (rowQueue.length) {
    const r = rowQueue.pop()!
    if (r >= n0 + nSq) {
      const pair = origProducts[r - n0 - nSq]
      if (pair) {
        for (const dep of pair) {
          if (!usedRows.has(dep)) {
            usedRows.add(dep)
            rowQueue.push(dep)
          }
        }
      }
    }
  }

  const keptSqIndices: number[] = []
  for (let i = 0; i < nSq; i++) {
    if (usedRows.has(n0 + i)) keptSqIndices.push(i)
  }
  const keptProdIndices: number[] = []
  for (let i = 0; i < origProducts.length; i++) {
    if (usedRows.has(n0 + nSq + i)) keptProdIndices.push(i)
  }

  const sqRemap = new Map(keptSqIndices.map((oldI, newI) => [n0 + oldI, n0 + newI]))
  const prodRemap = new Map(keptProdIndices.map((oldI, newI) => [n0 + nSq + oldI, n0 + keptSqIndices.length + newI]))
  const remapRow = (r: number): number => {
    if (r < n0) return r
    if (r < n0 + nSq) return sqRemap.get(r)!
    return prodRemap.get(r)!
  }

  const finalSteps: Step[] = denseSteps.map(st => (st.kind === 'input' ? {kind: 'input', index: remapRow(st.index)} : st))
  const finalSquares = keptSqIndices.map(i => origSquares[i]!)
  const finalProducts: [number, number][] = keptProdIndices.map(i => {
    const [a, b] = origProducts[i]!
    return [remapRow(a), remapRow(b)]
  })

  const candidate: LeafNode = {
    leaf: finalSteps,
    ...(finalProducts.length ? {products: finalProducts} : {}),
    ...(finalSquares.length ? {squares: finalSquares} : {}),
  }

  return check(goal, candidate, path) ? candidate : leaf
}

/** Attempt to hoist a subtree verified under `childPath` up to `parentPath` (removing a dead split).
 *  Returns `undefined` if any leaf depends on a constraint absent at `parentPath`. */
function tryLiftSubtree(goal: Goal, sub: Tree, childPath: Path, parentPath: Path): Tree | undefined {
  if ('leaf' in sub) {
    const childBase = leafConstraints(goal, childPath)
    const parentBase = leafConstraints(goal, parentPath)
    const parentByCanon = new Map<string, number>()
    for (const [idx, c] of parentBase.entries()) {
      const key = canon(c.lin)
      if (!parentByCanon.has(key)) parentByCanon.set(key, idx)
    }

    const childN0 = childBase.length
    const parentN0 = parentBase.length
    const remap = (idx: number): number | undefined => {
      if (idx >= childN0) return parentN0 + (idx - childN0)
      const c = childBase[idx]
      if (!c) return undefined
      return parentByCanon.get(canon(c.lin))
    }

    const newSteps: Step[] = []
    for (const st of sub.leaf) {
      if (st.kind === 'input') {
        const mapped = remap(st.index)
        if (mapped === undefined) return undefined
        newSteps.push({kind: 'input', index: mapped})
      } else {
        newSteps.push(st)
      }
    }

    let newProducts: [number, number][] | undefined
    if (sub.products?.length) {
      newProducts = []
      for (const [a, b] of sub.products) {
        const ma = remap(a)
        const mb = remap(b)
        if (ma === undefined || mb === undefined) return undefined
        newProducts.push([ma, mb])
      }
    }

    return {
      leaf: newSteps,
      ...(newProducts?.length ? {products: newProducts} : {}),
      ...(sub.squares?.length ? {squares: sub.squares} : {}),
    }
  }

  const splitId = canon(sub.split)
  const existing = parentPath.get(splitId)
  if (existing !== undefined) {
    const nextChildPath = new Map(childPath).set(splitId, {lin: sub.split, holds: existing.holds})
    return tryLiftSubtree(goal, existing.holds ? sub.yes : sub.no, nextChildPath, parentPath)
  }

  const childYes = new Map(childPath).set(splitId, {lin: sub.split, holds: true})
  const parentYes = new Map(parentPath).set(splitId, {lin: sub.split, holds: true})
  const liftedYes = tryLiftSubtree(goal, sub.yes, childYes, parentYes)
  if (!liftedYes) return undefined

  const childNo = new Map(childPath).set(splitId, {lin: sub.split, holds: false})
  const parentNo = new Map(parentPath).set(splitId, {lin: sub.split, holds: false})
  const liftedNo = tryLiftSubtree(goal, sub.no, childNo, parentNo)
  if (!liftedNo) return undefined

  return {split: sub.split, yes: liftedYes, no: liftedNo}
}

function isSmaller(a: Tree, b: Tree): boolean {
  const ma = measureTree(a)
  const mb = measureTree(b)
  if (ma.nodes !== mb.nodes) return ma.nodes < mb.nodes
  return ma.steps < mb.steps
}

function simplifyNode(goal: Goal, tree: Tree, path: Path): Tree {
  if ('leaf' in tree) return pruneLeaf(goal, tree, path)

  const splitId = canon(tree.split)
  const yesPath = new Map(path).set(splitId, {lin: tree.split, holds: true})
  const noPath = new Map(path).set(splitId, {lin: tree.split, holds: false})

  const yes = simplifyNode(goal, tree.yes, yesPath)
  const no = simplifyNode(goal, tree.no, noPath)

  // Try hoisting either branch directly to `path` (eliminating a dead/redundant split!).
  const candidates: Tree[] = []
  const liftedYes = tryLiftSubtree(goal, yes, yesPath, path)
  if (liftedYes && check(goal, liftedYes, path)) candidates.push(liftedYes)
  const liftedNo = tryLiftSubtree(goal, no, noPath, path)
  if (liftedNo && check(goal, liftedNo, path)) candidates.push(liftedNo)

  if (candidates.length) {
    let best = candidates[0]!
    for (const c of candidates.slice(1)) {
      if (isSmaller(c, best)) best = c
    }
    // Re-simplify once in case hoisting exposed further dead steps or parent splits.
    const refined = simplifyNode(goal, best, path)
    return check(goal, refined, path) ? refined : best
  }

  const rebuilt: Tree = {split: tree.split, yes, no}
  return check(goal, rebuilt, path) ? rebuilt : tree
}

/** Untrusted post-proof split-tree compressor: prunes dead steps, unused products/squares,
 *  and redundant/dead split branches, ALWAYS re-checking the result through `kernel/kernel.ts`. */
export function compressSplitTree(goal: Goal, tree: Tree): CompressedSplitTree {
  const before = measureTree(tree)
  if (!check(goal, tree)) {
    return {tree, checked: false, stats: makeStats(before, before)}
  }
  const simplified = simplifyNode(goal, tree, new Map())
  const finalTree = check(goal, simplified) ? simplified : tree
  const checked = check(goal, finalTree)
  const after = measureTree(finalTree)
  return {tree: finalTree, checked, stats: makeStats(before, after)}
}

export function compressLawsProof(
  machine: Machine,
  laws: readonly Law[],
  proof: LawsProofShape,
): Readonly<{
  proof: LawsProofShape
  checked: boolean
  perGoal: Readonly<Record<string, CompressionStats>>
  totals: CompressionStats
}> {
  const lawList = [...laws]
  const goals = obligations(machine, lawList, proof.instances)
  const newTrees: Record<string, Tree> = {}
  const perGoal: Record<string, CompressionStats> = {}
  const totalBefore: TreeMetrics = {nodes: 0, leaves: 0, steps: 0, depth: 0, products: 0, squares: 0}
  const totalAfter: TreeMetrics = {nodes: 0, leaves: 0, steps: 0, depth: 0, products: 0, squares: 0}

  for (const g of goals) {
    const orig = proof.trees[g.name]
    if (!orig) {
      return {
        proof,
        checked: false,
        perGoal,
        totals: makeStats(totalBefore, totalBefore),
      }
    }
    const b = measureTree(orig)
    const res = compressSplitTree(g, orig)
    const a = measureTree(res.tree)
    newTrees[g.name] = res.tree
    perGoal[g.name] = res.stats
    totalBefore.nodes += b.nodes; totalBefore.leaves += b.leaves; totalBefore.steps += b.steps
    totalBefore.depth = Math.max(totalBefore.depth, b.depth)
    totalBefore.products += b.products; totalBefore.squares += b.squares
    totalAfter.nodes += a.nodes; totalAfter.leaves += a.leaves; totalAfter.steps += a.steps
    totalAfter.depth = Math.max(totalAfter.depth, a.depth)
    totalAfter.products += a.products; totalAfter.squares += a.squares
  }

  const compressed: LawsProofShape = {instances: proof.instances, trees: newTrees}
  const checked = checkLaws(machine, lawList, compressed)
  return {
    proof: checked ? compressed : proof,
    checked,
    perGoal,
    totals: checked ? makeStats(totalBefore, totalAfter) : makeStats(totalBefore, totalBefore),
  }
}

export function compressStepProof(
  machine: Machine,
  laws: readonly Law[],
  stepLaws: readonly StepLaw[],
  proof: StepProofShape,
): Readonly<{
  proof: StepProofShape
  checked: boolean
  perGoal: Readonly<Record<string, CompressionStats>>
  totals: CompressionStats
}> {
  const lawList = [...laws]
  const stepList = [...stepLaws]
  const lawsRes = compressLawsProof(machine, lawList, proof.laws)
  if (!lawsRes.checked) {
    return {proof, checked: false, perGoal: lawsRes.perGoal, totals: lawsRes.totals}
  }

  const goals = stepList.flatMap(sl => stepLawObligations(machine, lawList, proof.perStep?.[sl.name] ?? proof.instances, sl))
  const newTrees: Record<string, Tree> = {}
  const perGoal: Record<string, CompressionStats> = {...lawsRes.perGoal}
  const totalBefore: TreeMetrics = {
    nodes: lawsRes.totals.originalNodes,
    leaves: lawsRes.totals.originalLeaves,
    steps: lawsRes.totals.originalSteps,
    depth: lawsRes.totals.originalDepth,
    products: lawsRes.totals.prunedProducts,
    squares: lawsRes.totals.prunedSquares,
  }
  const totalAfter: TreeMetrics = {
    nodes: lawsRes.totals.compressedNodes,
    leaves: lawsRes.totals.compressedLeaves,
    steps: lawsRes.totals.compressedSteps,
    depth: lawsRes.totals.compressedDepth,
    products: 0,
    squares: 0,
  }

  for (const g of goals) {
    const orig = proof.trees[g.name]
    if (!orig) return {proof, checked: false, perGoal, totals: makeStats(totalBefore, totalBefore)}
    const b = measureTree(orig)
    const res = compressSplitTree(g, orig)
    const a = measureTree(res.tree)
    newTrees[g.name] = res.tree
    perGoal[g.name] = res.stats
    totalBefore.nodes += b.nodes; totalBefore.leaves += b.leaves; totalBefore.steps += b.steps
    totalBefore.depth = Math.max(totalBefore.depth, b.depth)
    totalBefore.products += b.products; totalBefore.squares += b.squares
    totalAfter.nodes += a.nodes; totalAfter.leaves += a.leaves; totalAfter.steps += a.steps
    totalAfter.depth = Math.max(totalAfter.depth, a.depth)
    totalAfter.products += a.products; totalAfter.squares += a.squares
  }

  const compressed: StepProofShape = {
    laws: lawsRes.proof,
    instances: proof.instances,
    ...(proof.perStep ? {perStep: proof.perStep} : {}),
    trees: newTrees,
  }
  const checked = checkStepLaws(machine, lawList, stepList, compressed)
  return {
    proof: checked ? compressed : proof,
    checked,
    perGoal,
    totals: checked ? makeStats(totalBefore, totalAfter) : makeStats(totalBefore, totalBefore),
  }
}

// --- Exact Farkas core extraction & provenance ----------------------------------------------------------------------

type BigRat = Readonly<{n: bigint, d: bigint}>

function bgcd(a: bigint, b: bigint): bigint {
  let x = a < 0n ? -a : a
  let y = b < 0n ? -b : b
  while (y !== 0n) {
    const t = x % y
    x = y
    y = t
  }
  return x
}

function mkRat(n: bigint, d: bigint): BigRat {
  if (n === 0n) return {n: 0n, d: 1n}
  const g = bgcd(n, d)
  return {n: n / g, d: d / g}
}

function addRat(a: BigRat, b: BigRat): BigRat {
  return mkRat(a.n * b.d + b.n * a.d, a.d * b.d)
}

function mulRatInt(a: BigRat, k: bigint): BigRat {
  return mkRat(a.n * k, a.d)
}

function divRatInt(a: BigRat, g: bigint): BigRat {
  return mkRat(a.n, a.d * g)
}

function formatRat(r: BigRat): string {
  return r.d === 1n ? r.n.toString() : `${r.n.toString()}/${r.d.toString()}`
}

function addLin(a: Lin, ma: number, b: Lin, mb: number): Lin {
  const out: Lin = Object.create(null)
  for (const [k, v] of Object.entries(a)) {
    const prod = v * ma
    if (prod !== 0) out[k] = prod
  }
  for (const [k, v] of Object.entries(b)) {
    const next = (out[k] ?? 0) + v * mb
    if (next === 0) delete out[k]
    else out[k] = next
  }
  return out
}

function describeRowSource(
  idx: number,
  goal: Goal,
  base: readonly Constraint[],
  squares: readonly Lin[],
  products: readonly [number, number][],
): string {
  if (idx < base.length) {
    const src: RowSrc | undefined = base[idx]!.src
    if (!src) return `derived row #${idx}`
    if ('fact' in src) {
      const hyp = goal.hyps[src.fact]
      return hyp ? `hyp[${src.fact}]: ${formatCond(hyp)}` : `hyp[${src.fact}]`
    }
    if ('atom' in src) return `split decision #${src.atom}`
    if ('nat' in src) return `naturality (${formatTermName(src.nat)} ≥ 0)`
    if ('pair' in src) return `map congruence (${src.pair[0]} = ${src.pair[1]})`
    if ('term' in src) {
      const term = columnTerm(src.term)
      return term ? `term bound (${formatExpr(term)})` : `term bound (${src.term})`
    }
  }
  const sqIdx = idx - base.length
  if (sqIdx >= 0 && sqIdx < squares.length) {
    return `SOS square ((${formatLinExpr(squares[sqIdx]!)})² ≥ 0)`
  }
  const prodIdx = sqIdx - squares.length
  if (prodIdx >= 0 && prodIdx < products.length) {
    const [a, b] = products[prodIdx]!
    return `nonlinear product (row #${a} · row #${b} ≥ 0)`
  }
  return `row #${idx}`
}

function formatLinExpr(lin: Lin): string {
  const parts: string[] = []
  const vars = Object.entries(lin).filter(([k, c]) => k !== '1' && c !== 0).sort(([a], [b]) => a.localeCompare(b))
  for (const [k, c] of vars) {
    const abs = Math.abs(c)
    const term = formatScaled(abs, k)
    if (!parts.length) parts.push(c < 0 ? `-${term}` : term)
    else parts.push(c < 0 ? `- ${term}` : `+ ${term}`)
  }
  const c0 = lin['1'] ?? 0
  if (c0 !== 0 || !parts.length) {
    if (!parts.length) parts.push(String(c0))
    else parts.push(c0 < 0 ? `- ${-c0}` : `+ ${c0}`)
  }
  return parts.join(' ')
}

function analyzeLeaf(goal: Goal, leaf: LeafNode, path: Path, branchPath: readonly string[], leafIndex: number): LeafProofSummary {
  const base = leafConstraints(goal, path)
  const squares = leaf.squares ?? []
  const products = leaf.products ?? []
  const rows = withProducts(base, products, squares)

  const replayLins: Lin[] = []
  const weights: Map<number, BigRat>[] = []
  const cuts: CutSummary[] = []

  for (const st of leaf.leaf) {
    if (st.kind === 'input') {
      const row = rows[st.index]
      replayLins.push(row ? row.lin : {})
      weights.push(new Map([[st.index, {n: 1n, d: 1n}]]))
    } else if (st.kind === 'combine') {
      const la = replayLins[st.a] ?? {}
      const lb = replayLins[st.b] ?? {}
      replayLins.push(addLin(la, st.ma, lb, st.mb))
      const wa = weights[st.a] ?? new Map<number, BigRat>()
      const wb = weights[st.b] ?? new Map<number, BigRat>()
      const combined = new Map<number, BigRat>()
      const ma = BigInt(st.ma)
      const mb = BigInt(st.mb)
      for (const [idx, r] of wa) combined.set(idx, mulRatInt(r, ma))
      for (const [idx, r] of wb) {
        const scaled = mulRatInt(r, mb)
        const prev = combined.get(idx)
        combined.set(idx, prev ? addRat(prev, scaled) : scaled)
      }
      weights.push(combined)
    } else {
      const before = replayLins[st.of] ?? {}
      const after: Lin = Object.create(null)
      for (const [k, v] of Object.entries(before)) {
        if (k !== '1' && v !== 0) after[k] = v / st.g
      }
      const cc = Math.ceil((before['1'] ?? 0) / st.g)
      if (cc !== 0) after['1'] = cc
      replayLins.push(after)
      const g = BigInt(st.g)
      const scaled = new Map<number, BigRat>()
      for (const [idx, r] of weights[st.of] ?? []) {
        scaled.set(idx, divRatInt(r, g))
      }
      weights.push(scaled)
      cuts.push({
        divisor: st.g,
        before: formatLinLeZero(before),
        after: formatLinLeZero(after),
      })
    }
  }

  const finalWeights = weights.at(-1) ?? new Map<number, BigRat>()
  const finalLin = replayLins.at(-1) ?? {}
  const farkasCore: FarkasCoreRow[] = [...finalWeights.entries()]
    .filter(([, w]) => w.n > 0n)
    .sort(([a], [b]) => a - b)
    .map(([rowIndex, w]) => {
      const row = rows[rowIndex]
      return {
        rowIndex,
        multiplier: formatRat(w),
        inequality: row ? formatLinLeZero(row.lin) : '0 ≤ 0',
        source: describeRowSource(rowIndex, goal, base, squares, products),
      }
    })

  return {
    leafIndex,
    branchPath,
    farkasCore,
    cuts,
    contradiction: formatLinLeZero(finalLin),
    stepCount: leaf.leaf.length,
  }
}

function collectSplitsAndLeaves(goal: Goal, tree: Tree): {splits: string[], leaves: LeafProofSummary[]} {
  const splits = new Set<string>()
  const leaves: LeafProofSummary[] = []
  const visit = (t: Tree, path: Path, branchPath: readonly string[]): void => {
    if ('leaf' in t) {
      leaves.push(analyzeLeaf(goal, t, path, branchPath, leaves.length))
      return
    }
    const splitId = canon(t.split)
    splits.add(formatLinLeZero(t.split))
    visit(t.yes, new Map(path).set(splitId, {lin: t.split, holds: true}), [...branchPath, formatLinAtom(t.split, true)])
    visit(t.no, new Map(path).set(splitId, {lin: t.split, holds: false}), [...branchPath, formatLinAtom(t.split, false)])
  }
  visit(tree, new Map(), [])
  return {splits: [...splits], leaves}
}

function renderGoalMarkdown(summary: Omit<GoalProofSummary, 'markdown'>): string {
  const status = summary.kernelChecked ? 'KERNEL-CHECKED' : 'UNCHECKED'
  const lines: string[] = [
    `### Obligation \`${summary.goalName}\` [${status}]`,
    `- Split tree: ${summary.stats.compressedNodes} node(s), ${summary.stats.compressedLeaves} leaf/leaves, ${summary.stats.compressedSteps} step(s)`
      + (summary.stats.prunedBranches > 0 || summary.stats.prunedSteps > 0
        ? ` (compressed from ${summary.stats.originalNodes} nodes / ${summary.stats.originalSteps} steps; pruned ${summary.stats.prunedBranches} dead branch(es), ${summary.stats.prunedSteps} dead step(s))`
        : ''),
  ]
  if (summary.splits.length) {
    lines.push(`- Case splits: ${summary.splits.map(s => `\`${s}\``).join('; ')}`)
  }
  for (const leaf of summary.leaves) {
    const branchLabel = leaf.branchPath.length ? leaf.branchPath.join(' ∧ ') : 'direct (no case split)'
    lines.push(`- Leaf #${leaf.leafIndex} [${branchLabel}] ⇒ contradiction \`${leaf.contradiction}\` (${leaf.farkasCore.length} core row(s)):`)
    for (const row of leaf.farkasCore) {
      lines.push(`  - \`${row.multiplier} × (${row.inequality})\` — ${row.source}`)
    }
    for (const cut of leaf.cuts) {
      lines.push(`  - integer cut \`÷ ${cut.divisor}\`: \`${cut.before}\` ⊢ \`${cut.after}\``)
    }
  }
  return lines.join('\n')
}

export function summarizeGoalProof(
  goal: Goal,
  tree: Tree,
  opts: Readonly<{compress?: boolean}> = {},
): Readonly<{summary: GoalProofSummary, tree: Tree}> {
  const compress = opts.compress ?? true
  let workingTree = tree
  let kernelChecked: boolean
  let stats: CompressionStats

  if (compress) {
    const res = compressSplitTree(goal, tree)
    workingTree = res.tree
    kernelChecked = res.checked
    stats = res.stats
  } else {
    kernelChecked = check(goal, tree)
    const m = measureTree(tree)
    stats = makeStats(m, m)
  }

  const {splits, leaves} = collectSplitsAndLeaves(goal, workingTree)
  const farkasCoreRowCount = leaves.reduce((acc, l) => acc + l.farkasCore.length, 0)
  const baseSummary = {
    goalName: goal.name,
    kernelChecked,
    stats,
    splits,
    leaves,
    farkasCoreRowCount,
  }
  return {
    summary: {
      ...baseSummary,
      markdown: renderGoalMarkdown(baseSummary),
    },
    tree: workingTree,
  }
}

export type SummarizeProofInput = Readonly<{
  machine: Machine
  laws: readonly Law[]
  stepLaws?: readonly StepLaw[]
  proof?: LawsProofShape | StepProofShape
  verdict?: Readonly<{
    proven: boolean
    checked: boolean
    trees?: Record<string, Tree>
    assumes?: Readonly<{states: string, laws: readonly string[]}>
    found?: Readonly<{laws?: readonly Readonly<{law: Law, text: string}>[]}>
  }>
  /** Extra explicit assumptions (e.g. `HandoffAssumptionLedger.verdictAssumes`). */
  assumptions?: readonly string[]
  /** Run anti-leanslop split-tree compression before summarizing (default: true). */
  compress?: boolean
}>

function isStepProof(p: LawsProofShape | StepProofShape): p is StepProofShape {
  return 'laws' in p
}

export function renderProofSummaryMarkdown(summary: Omit<ProofAuditSummary, 'markdown'>): string {
  const badge = summary.kernelChecked ? 'CHECKED' : 'UNCHECKED'
  const lines: string[] = [
    `# Proof Audit Summary: \`${summary.ruleName}\` [${badge}]`,
    '',
    `- Obligations verified: ${summary.totals.totalObligations} (${summary.totals.totalFarkasCoreRows} minimal Farkas core row references)`,
    `- Anti-leanslop compression: ${summary.totals.originalNodes} → ${summary.totals.compressedNodes} node(s) (${Math.round(summary.totals.nodeReductionRatio * 100)}% reduction), ${summary.totals.originalSteps} → ${summary.totals.compressedSteps} derivation step(s), ${summary.totals.prunedBranches} dead branch(es) pruned`,
  ]

  if (summary.invariants.length) {
    lines.push('', '## Inductive Invariants & Step Laws')
    for (const inv of summary.invariants) {
      lines.push(`- **${inv.name}** (${inv.kind}): \`${inv.statement}\``)
    }
  }

  if (summary.preconditions.length || summary.assumptions.length) {
    lines.push('', '## Explicit Premises & Assumptions')
    for (const p of summary.preconditions) lines.push(`- Precondition: \`${p}\``)
    for (const a of summary.assumptions) lines.push(`- Assumption: ${a}`)
  }

  if (summary.obligations.length) {
    lines.push('', '## Minimal Farkas Cores by Obligation')
    for (const ob of summary.obligations) {
      lines.push('', ob.markdown)
    }
  }

  return `${lines.join('\n')}\n`
}

/** Compress (optional, default true), re-verify via `kernel/kernel.ts`, and emit a concise
 *  reviewer-readable audit summary (JSON + Markdown) for a machine proof or verdict. */
export function summarizeProof(input: SummarizeProofInput): Readonly<{
  summary: ProofAuditSummary
  compressedProof?: LawsProofShape | StepProofShape
}> {
  const compress = input.compress ?? true
  const lawList = [...input.laws]
  const stepList = [...(input.stepLaws ?? [])]

  const preconditions: string[] = []
  if (input.machine.pre) preconditions.push(`pre: ${formatCond(input.machine.pre)}`)
  if (input.machine.assume) preconditions.push(`assume: ${formatCond(input.machine.assume)}`)

  const assumptions: string[] = []
  if (input.verdict?.assumes?.laws?.length) {
    for (const l of input.verdict.assumes.laws) assumptions.push(`verdict.assumes(${input.verdict.assumes.states}): ${l}`)
  }
  for (const fact of input.machine.facts ?? []) {
    assumptions.push(`fn-fact(${fact.name}): ${formatLaw(fact)}`)
  }
  for (const extra of input.assumptions ?? []) {
    if (!assumptions.includes(extra)) assumptions.push(extra)
  }

  const invariants: InvariantSummary[] = [
    ...lawList.map(l => ({name: l.name, kind: 'invariant' as const, statement: formatLaw(l)})),
    ...stepList.map(sl => ({name: sl.name, kind: 'step-law' as const, statement: formatStepLaw(sl)})),
  ]

  const goalSummaries: GoalProofSummary[] = []
  let kernelChecked = false
  let compressedProof: LawsProofShape | StepProofShape | undefined

  const totalBefore: TreeMetrics = {nodes: 0, leaves: 0, steps: 0, depth: 0, products: 0, squares: 0}
  const totalAfter: TreeMetrics = {nodes: 0, leaves: 0, steps: 0, depth: 0, products: 0, squares: 0}
  const addMetrics = (s: CompressionStats): void => {
    totalBefore.nodes += s.originalNodes
    totalBefore.leaves += s.originalLeaves
    totalBefore.steps += s.originalSteps
    totalBefore.depth = Math.max(totalBefore.depth, s.originalDepth)
    totalBefore.products += s.prunedProducts
    totalBefore.squares += s.prunedSquares
    totalAfter.nodes += s.compressedNodes
    totalAfter.leaves += s.compressedLeaves
    totalAfter.steps += s.compressedSteps
    totalAfter.depth = Math.max(totalAfter.depth, s.compressedDepth)
  }

  if (input.proof && isStepProof(input.proof)) {
    const origStepProof = input.proof
    const active = compress ? compressStepProof(input.machine, lawList, stepList, origStepProof) : undefined
    const working = active ? active.proof : origStepProof
    kernelChecked = active ? active.checked : checkStepLaws(input.machine, lawList, stepList, working)
    compressedProof = working

    const lawGoals = obligations(input.machine, lawList, working.laws.instances)
    const stepGoals = stepList.flatMap(sl => stepLawObligations(input.machine, lawList, working.perStep?.[sl.name] ?? working.instances, sl))
    for (const [g, origTree, workTree] of [
      ...lawGoals.map(g => [g, origStepProof.laws.trees[g.name], working.laws.trees[g.name]] as const),
      ...stepGoals.map(g => [g, origStepProof.trees[g.name], working.trees[g.name]] as const),
    ]) {
      if (!origTree || !workTree) {
        kernelChecked = false
        continue
      }
      const stats = active?.perGoal[g.name] ?? makeStats(measureTree(origTree), measureTree(workTree))
      const {splits, leaves} = collectSplitsAndLeaves(g, workTree)
      const base = {
        goalName: g.name,
        kernelChecked: check(g, workTree),
        stats,
        splits,
        leaves,
        farkasCoreRowCount: leaves.reduce((acc, l) => acc + l.farkasCore.length, 0),
      }
      goalSummaries.push({...base, markdown: renderGoalMarkdown(base)})
      addMetrics(stats)
    }
  } else {
    const rawProof: LawsProofShape | undefined = input.proof
      ?? (input.verdict?.trees ? {instances: {}, trees: input.verdict.trees} : undefined)
    if (rawProof) {
      const discoveredLaws = !input.proof && input.verdict?.found?.laws?.length
        ? input.verdict.found.laws.map(f => f.law).filter(dl => !lawList.some(l => l.name === dl.name))
        : []
      const effectiveLaws = discoveredLaws.length && !checkLaws(input.machine, lawList, rawProof)
        ? [...lawList, ...discoveredLaws]
        : lawList
      if (effectiveLaws.length > lawList.length) {
        for (const dl of discoveredLaws) {
          invariants.push({name: dl.name, kind: 'invariant', statement: formatLaw(dl)})
        }
      }
      const active = compress ? compressLawsProof(input.machine, effectiveLaws, rawProof) : undefined
      const working = active ? active.proof : rawProof
      kernelChecked = active ? active.checked : checkLaws(input.machine, effectiveLaws, working)
      compressedProof = working

      const lawGoals = obligations(input.machine, effectiveLaws, working.instances)
      for (const g of lawGoals) {
        const origTree = rawProof.trees[g.name]
        const workTree = working.trees[g.name]
        if (!origTree || !workTree) {
          kernelChecked = false
          continue
        }
        const stats = active?.perGoal[g.name] ?? makeStats(measureTree(origTree), measureTree(workTree))
        const {splits, leaves} = collectSplitsAndLeaves(g, workTree)
        const base = {
          goalName: g.name,
          kernelChecked: check(g, workTree),
          stats,
          splits,
          leaves,
          farkasCoreRowCount: leaves.reduce((acc, l) => acc + l.farkasCore.length, 0),
        }
        goalSummaries.push({...base, markdown: renderGoalMarkdown(base)})
        addMetrics(stats)
      }
    }
  }

  const baseTotals = makeStats(totalBefore, totalAfter)
  const totals = {
    ...baseTotals,
    totalObligations: goalSummaries.length,
    totalFarkasCoreRows: goalSummaries.reduce((acc, g) => acc + g.farkasCoreRowCount, 0),
  }

  const body = {
    schema: PROOF_SUMMARY_SCHEMA,
    ruleName: input.machine.name,
    kernelChecked,
    invariants,
    preconditions,
    assumptions,
    obligations: goalSummaries,
    totals,
  } as const

  return {
    summary: {
      ...body,
      markdown: renderProofSummaryMarkdown(body),
    },
    ...(compressedProof ? {compressedProof} : {}),
  }
}
