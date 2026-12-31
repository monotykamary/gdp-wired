import {traceNow as countedTraceNow} from '../core/trace-clock.ts'
import {searchNow as countedSearchNow} from '../core/wall.ts'
// Untrusted, like prove.ts: a second search for a goal's tree, CDCL over the goal's atoms with the kernel's reading as
// the theory. Its refutation is a resolution DAG of refuted cases, unfolded into a kernel tree at the end, so the
// certificate is the kernel's as it is (kernel.ts's check); nothing here is trusted.
//
// The trail is a path (kernel.ts's Path). After unit propagation over the learned clauses (and bound propagation: an
// open atom its variables' single-variable bounds decide), the rows the kernel reads at the trail (reader.ts, which
// reads them again only where the trail changed what they read) are given to an incremental simplex (simplex.ts),
// and an infeasible one's rows are refuted exactly (core/solver.ts). Refuted, the refutation's core is the decisions
// the rows it reads need (reader.ts's reasons: a conjunction false needs one false part, a disjunction's last open part
// needs the others false, a term's value the decisions its choices took), and the leaf is that core with the
// derivation: a clause of decisions that can't all hold. Conflict analysis resolves the leaf with the clauses that propagated its latest literals down to the
// first unique implication point, learns the result, jumps back to where it is unit and asserts the flipped literal.
// Not refuted, the next decision is the open atom (growPlain's candidates at the trail) of highest activity (VSIDS),
// its last value first (phase saving); Luby restarts. A conflict at level 0 resolves to the empty clause.
//
// The DAG unfolds into a tree: a resolution on an atom the path leaves open is a split on it, its two parents the two
// sides; one the path decides follows the parent that agrees; a leaf's derivation is found again among the rows at
// its tree path (a longer path than its clause's), and where a row isn't there, the rows at the tree path are solved
// afresh.
import {type Constraint, type Lin, type Step, costs, env, refuteFast, solve, work} from '../core/solver.ts'
import {checkRefutation} from '../core/check.ts'
import {completeWorkProfile} from '../core/work-profile.ts'
import {startWork} from '../core/work-admission.ts'
import {type Goal, type Path, type Tree, atomOf, canon, canonFlip, isMonomial, leafConstraints} from './kernel.ts'
import {type DagCert, type DagCertNode, type DagLit, checkDagCert} from './dag-cert.ts'
import {getActiveProofReflexTable, getProtocolTuning, scoreSplitAtom} from '../core/proof-reflex.ts'
import {atPoint, cellPair, tupleCellPairs, growWide, late, leafRowsOf, logged, nearOf, openAt, pairedKeys, queryHook, rowsAt, unitAtoms, wideFor, wideScope, type Outcome} from './prove.ts'
import {Clausal, Reader, type Row, namesOf} from './reader.ts'
import {Simplex} from './simplex.ts'

// A derivation's own inputs: the rows it reads, in order, and the steps renumbered to them.
function localize(rows: {lin: Lin}[], steps: Step[]): {inputs: Lin[], steps: Step[], from: number[]} {
  const inputs: Lin[] = [], at = new Map<number, number>(), from: number[] = []
  const out = steps.map(st => {
    if (st.kind !== 'input') return st
    let j = at.get(st.index)
    if (j === undefined) { j = inputs.length; at.set(st.index, j); inputs.push(rows[st.index]!.lin); from.push(st.index) }
    return {...st, index: j}
  })
  return {inputs, steps: out, from}
}
// An atom's variable: the smaller of its canonical text and its flip's (remembered per form).
const keyMemo = new WeakMap<Lin, string>()
const keyOf = (lin: Lin): string => {
  let key = keyMemo.get(lin)
  if (key === undefined) { const a = canon(lin), b = canonFlip(lin); keyMemo.set(lin, (key = b < a ? b : a)) }
  return key
}
// --- the search -----------------------------------------------------------------------------------------------------------

// A node of the refutation: a leaf (its decisions, by variable, and a derivation over the rows at its path) or a
// resolution of two earlier nodes on a variable (`res[0]` the one with the atom as stored true, `res[1]` false).
// (with opts.dag, a leaf also has each input's hypothesis, -1 for a row of no hypothesis, and its clause's literals)
// (in the clausal mode, a leaf may be a clause of a hypothesis', `hyp` its index: its literals, as a leaf's, can't all hold)
type DagNode = {inputs: Lin[], steps: Step[], src?: number[], lits?: [Lin, boolean][]} | {res: [number, number], on: Lin} | {hyp: number, lits: [Lin, boolean][]}
// A refutation's DAG (opts.dag, with model): its nodes and the empty clause's, for interpolants read off it
// (core/interp.ts's fromDag) instead of the tree it unfolds to.
// (`clausal`: made in the clausal mode, its theory leaves reading the trail's atoms alone)
export type Dag = {nodes: DagNode[], top: number, clausal?: boolean}
// (the clausal mode's: `id` its index, a pair (x, v) coded 2·id + v; `hp` its place in the heap; `cond` whether a
// decision may take it)
type Var = {name: string, lin: Lin, terms: [string, number][], col: boolean, quiet?: boolean, id: number, hp?: number, cond?: boolean, val?: boolean | undefined, level: number, reason?: number | undefined, at: number, act: number, reflex: number, phase: boolean,
  bj?: number[], bjAt?: number, bsig?: number, bver?: number, sj?: (number | undefined)[], sx?: Simplex, pair?: boolean, pdirty?: boolean, fs?: number, aq?: number, an?: number}
type Clause = {lits: Map<string, boolean>, node: number, input?: boolean, vs?: Var[], ps?: boolean[]}
// Optional observer/verifier for candidate-stream equivalence tests (unset in production).
export const cdclCandHook: {on?: (cands: string[], openCellsLen: number) => void, verify?: boolean} = {}
// GDP_CDCL_LP=0: each node solved by elimination alone (no simplex); GDP_CDCL_FILL (8): the simplex's tableau begun
// again past this many entries a row the node reads (research/step's comparisons).
const pointLeaf = env.GDP_CDCL_POINT !== '0'
const lpFill = Number(env.GDP_CDCL_FILL ?? 8), lpGrow = Number(env.GDP_CDCL_GROW ?? 4), lpBase = Number(env.GDP_CDCL_BASE ?? 500), lpGreedy = Number(env.GDP_CDCL_GREEDY ?? 200), useLp = env.GDP_CDCL_LP !== '0', verify = env.GDP_CDCL_VERIFY === '1'
// Counters research/step reads (times only while `on`).
export const cdclStats = {on: false, runs: 0, proven: 0, dagProven: 0, dagMs: 0, dagNodes: 0, conflicts: 0, decisions: 0, setupMs: 0, propagationMs: 0, firstDecisionMs: 0, firstDecisions: 0, solveMs: 0, rowsMs: 0, coreMs: 0, unfoldMs: 0, leaves: 0, resolved: 0, coreSize: 0, pathSize: 0, lpMisses: 0, resolved2: 0, unfoldWhy: '', orderMs: 0, boundMs: 0, openMisses: 0, lpMs: 0, lpUnknown: 0, fmCalls: 0, pivots: 0, lpRebuilds: 0, lpRows: 0, lpNnz: 0, lpVars: 0, lpLoad: 0, nodes: 0, boundRounds: 0, fmLeafMs: 0, fmOpenMs: 0, fastMs: 0, missMs: 0}

// `opts.model`: only whether the goal has a model is wanted (core/bmc.ts): a refutation isn't unfolded into a tree, its
// outcome `unknown` with `why` REFUTED; each decision's phase is the simplex's point's (phaseAtPoint; in the tree search too
// where prove.ts's `atPoint` is on); past `opts.wall` (wall time) the search stops as past its budget.
// `opts.core`, with `model`: a refutation's outcome also names the hypotheses its leaves read (`core`, their indices in
// goal.hyps): those alone have no model (each leaf's rows are those hypotheses' facts at its decisions, or rows true of
// any value: the trail's atoms, the naturals, the term columns' definitions), as core/infer.ts's join reads it.
export const REFUTED = 'refuted, not unfolded'
export type Refuted = Outcome & {core?: number[], dag?: Dag, assumed?: number[], dagCert?: DagCert}
export type DagOutcome = {tree: Tree, nodes: number} | {dagCert: DagCert, nodes: number} | {stuck: 'sat' | 'unknown', witness?: Record<string, number>, path: Path, why?: string}
export type CdclOptions = {maxLeaves?: number, model?: boolean, core?: boolean, dag?: boolean, dagCert?: 'auto' | 'always' | 'never', clausal?: boolean, sideOf?: (hyp: number) => number, quiet?: (name: string) => boolean, point?: boolean}
export function growCdcl(goal: Goal, root: Path, budget: {nodes: number, until?: number}, opts: CdclOptions & {wall?: number} = {}): Outcome {
  // (a wide goal's model or refutation: over parts first, prove.ts's growWide)
  if (opts.model && !opts.dag && !opts.clausal && !root.size && wideFor(goal)) { const out = growWide(goal, budget, (g, until) => growCdcl(g, root, {nodes: 0, until}, opts)); if (out) return out }
  const go = () => cdclSession(goal, root, opts).run(budget, opts.wall)
  return queryHook.on && !queryHook.depth ? logged(opts.model ? 'model' : 'cdcl', goal, go) : go()
}
export function growCdclDag(goal: Goal, root: Path, budget: {nodes: number, until?: number}, opts: CdclOptions & {wall?: number} = {}): DagOutcome {
  const out = growCdcl(goal, root, budget, {dagCert: 'auto', ...opts}) as Refuted
  if ('tree' in out) return out
  if (out.dagCert) return {dagCert: out.dagCert, nodes: budget.nodes}
  return out
}
// A search kept from one run to the next (core/bmc.ts's deeper goals, core/unroll.ts's sessions): its atoms, their
// activities and phases, its learned clauses and the simplex's tableau. Between runs the caller may add hypotheses to the
// goal (goal.hyps grows; none is taken away), so every clause learned stays a consequence of the goal. A run may assume
// atoms (`assume`, each decided first, at a level of its own, in order; gen/chc5-pdr's): where the search learns one false
// the run ends refuted (REFUTED), as where nothing is assumed and the goal is refuted; given a list, the refutation names
// the assumptions it needed (`assumed`, their indices, MiniSat's analyzeFinal), and with `dag` its DAG ends in the
// clause of those assumptions. Each run's own budget: nodes, `until` on the counted clock, `wall`.
// `quiet`, with `model`: names read only as decisions (a session's selectors): an atom over one of them alone brings no
// row (the simplex and the elimination never see it).
// `clausal`, with `model`: the goal read as clauses (reader.ts's Clausal) in place of the kernel's reading: unit
// propagation over them, the rows at a node the trail's atoms and their names' naturals, a decision an atom or gate of a
// clause no literal satisfies yet (the most active), a model where every clause is satisfied and the rows have an
// integer point. Where the goal reads what the clauses don't, the kernel's reading as before. `sideOf` colors gates and
// columns for interpolation (by the hypothesis that wrote them).
export function cdclSession(goal: Goal, root: Path, opts: CdclOptions = {}) {
  let until = Infinity, budget: {nodes: number, until?: number} = {nodes: 0}, wall: number | undefined, assumed: [string, boolean][] = [], listed = false
  // (the first assumption not known to hold: those before it held when last looked at, and an assumption taken back
  // brings it down to its own; each assumption's index by name)
  // (and on each assumption's variable, `aq`, its index this run: the undo's lookup by variable, not by name)
  let aq = 0, aqOf = new Map<string, number>(), aqVars: Var[] = []
  const st = cdclStats, timing = st.on, setupStarted = timing ? countedTraceNow() : 0
  let runStarted = 0, sawDecision = false
  const noteDecision = () => {
    st.decisions++
    if (timing && !sawDecision) { sawDecision = true; st.firstDecisions++; st.firstDecisionMs += countedTraceNow() - runStarted }
  }
  const t = <T>(f: () => T, add: (ms: number) => void): T => { if (!timing) return f(); const t0 = countedTraceNow(); try { return f() } finally { add(countedTraceNow() - t0) } }
  st.runs++
  // (`tv`: the trail's variables, beside their names)
  const vars = new Map<string, Var>(), trail: string[] = [], tv: Var[] = [], levels: number[] = []
  // The clausal mode: the hypotheses as clauses (each clause a leaf of the DAG), how many literals of each input clause
  // hold and how many input clauses none satisfies; the variables by activity (a heap), and those found read by
  // satisfied clauses alone at a level (out of the heap until that level is taken back).
  let clausal = !!(opts.clausal && opts.model), enc = clausal ? new Clausal(opts.sideOf) : undefined, fed = 0, dead = -1, unread = false, lowAt = 0
  if (enc) for (; fed < goal.hyps.length; fed++) if (!enc.add(goal.hyps[fed]!, fed)) { clausal = false; enc = undefined; fed = 0; break }
  // (by a pair's code, 2·id + v: whether it holds, `vals[id]` 1 true, 2 false, 0 open; the clauses watching it; the input
  // clauses that have it; a gate's clauses needed where it holds; each clause's pairs by code, the first two watched, and
  // its gate's pair, or -1)
  const heap: Var[] = [], byId: Var[] = [], vals: number[] = []
  // (relevance, top-down: a hypothesis' own clauses' variables at level 0, a gate's clauses' where the gate is relevant
  // and holds the value that needs them; `rel` the level a variable became relevant at, or -1, `relStack` in order)
  const rel: number[] = [], relStack: number[] = []
  const wl: number[][] = [], ownBy: number[][] = [], cls: Int32Array[] = [], oc: number[] = []
  // (each hypothesis' input clauses; those of a hypothesis retired, read no more)
  const byHyp: number[][] = [], retired: boolean[] = []
  const holds = (c: number) => vals[c >> 1] === 2 - (c & 1), opposed = (c: number) => vals[c >> 1] === 1 + (c & 1)
  const heapUp = (i: number) => { const x = heap[i]!; while (i > 0) { const p = (i - 1) >> 1, y = heap[p]!; if (y.act >= x.act) break; heap[i] = y; y.hp = i; i = p } heap[i] = x; x.hp = i }
  const heapDown = (i: number) => {
    const x = heap[i]!, n = heap.length
    for (;;) { let c = 2 * i + 1; if (c >= n) break; if (c + 1 < n && heap[c + 1]!.act > heap[c]!.act) c++; if (heap[c]!.act <= x.act) break; heap[i] = heap[c]!; heap[i]!.hp = i; i = c }
    heap[i] = x; x.hp = i
  }
  const heapIn = (x: Var) => { if (!x.cond || rel[x.id]! < 0 || (x.hp !== undefined && x.hp >= 0)) return; x.hp = heap.length; heap.push(x); heapUp(x.hp) }
  const heapPop = () => { const top = heap[0]!, end = heap.pop()!; top.hp = -1; if (heap.length) { heap[0] = end; end.hp = 0; heapDown(0) } }
  let sx = useLp ? new Simplex() : undefined
  if (sx && clausal) sx.greedy = lpGreedy
  // (kernel mode's occurrence lists, by literal code 2·id + pos; parallel clause arrays c.vs/c.ps keep addClause order)
  const nodes: DagNode[] = [], clauses: Clause[] = [], occByCode: (number[] | undefined)[] = []
  // (with opts.core: each leaf's hypotheses, by node; the hypothesis each row at this node came from)
  const leafHyps = new Map<number, number[]>(), wantCore = !!(opts.core && opts.model), wantDag = !!(opts.dag && opts.model), recordLeafLits = !opts.model && opts.dagCert !== 'never'
  const hypsOf = (rs: Row[]): number[] => {
    return reader.hypsOf(rs)
  }
  let inc = 1
  const reflexTable = getActiveProofReflexTable(), reflexSplitOn = reflexTable.enabled && reflexTable.splitMaxInitAct > 0, reflexTierMargin = getProtocolTuning(reflexTable).cdclTierMargin
  // An atom as a variable: the stored form is the one whose canonical text is the variable's name (the smaller).
  const ensure = (lin: Lin): string => {
    const key = keyOf(lin)
    if (!vars.has(key)) {
      const flip = key !== canon(lin), stored = flip ? atomOf(lin, false).lin : lin, terms = Object.entries(stored).filter(([x0]) => x0 !== '1')
      const col = terms.some(([x0]) => x0.includes('⟦'))
      const initReflex = reflexSplitOn ? scoreSplitAtom(stored, terms, col, false, reflexTable) : 0
      const x: Var = {name: key, lin: stored, terms, col, quiet: undefined, id: byId.length, hp: undefined, cond: undefined, val: undefined, level: -1, reason: undefined, at: -1, act: 0, reflex: initReflex, phase: !flip,
        bj: undefined, bjAt: undefined, bsig: undefined, bver: undefined, sj: undefined, sx: undefined, pair: undefined, pdirty: undefined, fs: undefined, aq: undefined, an: undefined}
      byId.push(x); vals.push(0); rel.push(-1)
      if (opts.model && terms.length === 1 && (opts.quiet?.(terms[0]![0]) || (clausal && terms[0]![0].startsWith('τ')))) x.quiet = true
      vars.set(key, x)
      if (clausal) heapIn(x)
    }
    return key
  }
  // Each candidate form's variable (none for a constant form), and the node it was last met at (the candidates told
  // apart by form, as a set of forms would).
  type Rec = {x: Var | undefined, seen: number}
  const recs = new WeakMap<Lin, Rec>()
  const recOf = (lin: Lin) => { let r = recs.get(lin); if (!r) recs.set(lin, (r = {x: namesOf(lin).length > 0 ? vars.get(ensure(lin)) : undefined, seen: 0})); return r }
  let candGen = 0, colsOn = 0
  // prove.ts's openCells at the trail, kept incrementally from reader.cells's enter/leave deltas and indexed by each
  // pair's xd/xn variable ids: exact in both candidate stream and costs.scan, verified against a full scan under
  // GDP_CDCL_VERIFY=1.
  //
  // A cell pair (d = key_i − key_j, neg = −d, `mono` whether d reads a monomial for pairedKeys.skip): caches its
  // variables and orientations (rd/rn, xd/sd, xn/sn; `isConst` when d has no variables, which stays open whenever
  // active since no trail atom decides a constant form), whether it is live (`active`), its open state (`state`: 1 if
  // d is open, 2 if d holds and neg is open, 0 otherwise — matching prove.ts's openCells check verbatim), its doubly-
  // linked slot on `rowCell` (`rPrev`/`rNext`), its swap-remove slot in `colCell.inPairs` (`inIdx`), its swap-remove
  // slots in `pairByVar` (`di`/`ni`), and its index in `rowCell.openRecs` (`oIdx`).
  type PairRec = {
    d: Lin, neg: Lin, mono: boolean,
    rd?: Rec, rn?: Rec, xd?: Var, sd?: boolean, xn?: Var, sn?: boolean, read?: boolean,
    active: boolean, isConst: boolean, state: number,
    rowCell?: CellNode, colCell?: CellNode, rPrev?: PairRec, rNext?: PairRec,
    inIdx: number, di: number, ni: number, oIdx: number,
  }
  // A live cell in a map's doubly-linked list (`prev`/`next`, matching reader.cells's Set insertion order): keeps its
  // outgoing pairs (this, later) in column order (`rowHead`/`rowTail`), its incoming pairs (earlier, this) for O(cells)
  // removal on leave (`inPairs`), and its row's open non-constant recs in exact row order (`openRecs`, rebuilt via
  // `openDirty` only when a pair crosses state 0; 1↔2 flips overwrite `openRecs[oIdx]` in place).
  type CellNode = {
    map: MapCells, name: string, live: boolean,
    prev?: CellNode, next?: CellNode,
    rowHead?: PairRec, rowTail?: PairRec,
    inPairs: PairRec[], openRecs: Rec[], openCount: number, openDirty: boolean,
  }
  // One map's live cells (`head`/`tail` in reader.cells's insertion order), its count of open non-constant pairs
  // (`openCount`, letting the candidate loop skip quiet maps in O(1)), and a scratch array (`added`) reused by
  // multi-op syncOpenCells to attach new cells in exact (map, i, j) order.
  type MapCells = {name: string, head?: CellNode, tail?: CellNode, openCount: number, added: CellNode[]}
  const pairRecs = new Map<string, Map<string, PairRec | PairRec[]>>()
  const maps: MapCells[] = [], mapByName = new Map<string, MapCells>(), cellByName = new Map<string, CellNode>()
  // Active non-constant pairs indexed by xd/xn variable id (`pairByVar`, swap-removed via di/ni): assignKernel and
  // undoKernel only push a pair variable once (`pdirty`) onto `dirtyPairVars`, so state updates visit only pairs whose
  // key-difference atoms actually changed on the trail. `constOpenCount + nonConstOpenCount` equals openCells's exact
  // length (preserving costs.scan even though constant forms emit no variable).
  const pairByVar: (PairRec[] | undefined)[] = [], dirtyPairVars: Var[] = [], dirtyRows: CellNode[] = []
  let cellsSynced = 0, skipAt = pairedKeys.skip, constOpenCount = 0, nonConstOpenCount = 0
  const valOf = (x: Var | undefined, same: boolean | undefined): boolean | undefined => (x?.val === undefined ? undefined : same ? x.val : !x.val)
  const computePairState = (r: PairRec): number => {
    const a = valOf(r.xd, r.sd)
    if (a === undefined) return 1
    if (a === true && valOf(r.xn, r.sn) === undefined) return 2
    return 0
  }
  const readPair = (r: PairRec) => {
    const rd = recOf(r.d), rn = recOf(r.neg)
    if (rd.x) {
      rd.x.pair = true
      if (reflexSplitOn) {
        const pairReflex = scoreSplitAtom(rd.x.lin, rd.x.terms, rd.x.col, true, reflexTable)
        if (pairReflex > rd.x.reflex) rd.x.reflex = pairReflex
      }
    }
    if (rn.x) {
      rn.x.pair = true
      if (reflexSplitOn) {
        const pairReflex = scoreSplitAtom(rn.x.lin, rn.x.terms, rn.x.col, true, reflexTable)
        if (pairReflex > rn.x.reflex) rn.x.reflex = pairReflex
      }
    }
    r.rd = rd; r.rn = rn
    r.xd = rd.x; r.sd = r.xd?.name === canon(r.d)
    r.xn = rn.x; r.sn = r.xn?.name === canon(r.neg)
    r.isConst = r.xd === undefined
    r.read = true
  }
  const linkPairVar = (x: Var, r: PairRec, isD: boolean) => {
    let xs = pairByVar[x.id]
    if (!xs) pairByVar[x.id] = xs = []
    const idx = xs.length
    xs.push(r)
    if (isD) r.di = idx; else r.ni = idx
  }
  const unlinkPairVar = (x: Var, r: PairRec, isD: boolean) => {
    const xs = pairByVar[x.id]!, idx = isD ? r.di : r.ni, last = xs.pop()!
    if (idx < xs.length) {
      xs[idx] = last
      if (last.xd === x) last.di = idx; else last.ni = idx
    }
    if (isD) r.di = -1; else r.ni = -1
  }
  const markRowDirty = (u: CellNode) => { if (!u.openDirty) { u.openDirty = true; dirtyRows.push(u) } }
  const activatePair = (r: PairRec, appended: boolean) => {
    if (!r.read) readPair(r)
    r.active = true
    if (r.isConst) { r.state = 1; constOpenCount++; return }
    const xd = r.xd!, xn = r.xn
    linkPairVar(xd, r, true)
    if (xn && xn !== xd) linkPairVar(xn, r, false)
    const s = computePairState(r)
    r.state = s
    if (s !== 0) {
      const u = r.rowCell!
      nonConstOpenCount++; u.openCount++; u.map.openCount++
      if (appended && !u.openDirty) { r.oIdx = u.openRecs.length; u.openRecs.push(s === 1 ? r.rd! : r.rn!) }
      else { r.oIdx = -1; markRowDirty(u) }
    } else r.oIdx = -1
  }
  const deactivatePair = (r: PairRec, rowSurvives: boolean) => {
    if (!r.active) return
    r.active = false
    if (r.isConst) { constOpenCount--; r.state = 0; return }
    const xd = r.xd!, xn = r.xn
    unlinkPairVar(xd, r, true)
    if (xn && xn !== xd) unlinkPairVar(xn, r, false)
    if (r.state !== 0) {
      const u = r.rowCell!
      nonConstOpenCount--; u.openCount--; u.map.openCount--
      if (rowSurvives) markRowDirty(u)
    }
    r.state = 0; r.oIdx = -1
  }
  const setPairState = (r: PairRec, next: number) => {
    const prev = r.state, u = r.rowCell!
    r.state = next
    if (prev === 0) {
      nonConstOpenCount++; u.openCount++; u.map.openCount++; r.oIdx = -1; markRowDirty(u)
    } else if (next === 0) {
      nonConstOpenCount--; u.openCount--; u.map.openCount--; r.oIdx = -1; markRowDirty(u)
    } else if (!u.openDirty) {
      u.openRecs[r.oIdx] = next === 1 ? r.rd! : r.rn!
    }
  }
  const makePairRec = (d: Lin, neg: Lin, mono: boolean): PairRec => ({
    d, neg, mono, active: false, isConst: false, state: 0, inIdx: -1, di: -1, ni: -1, oIdx: -1,
  })
  const getCellPairRecs = (a: string, b: string): PairRec | PairRec[] => {
    let row = pairRecs.get(a)
    if (!row) pairRecs.set(a, (row = new Map()))
    let r = row.get(b)
    if (!r) {
      // (two tuple cells: a pair for each part, each split on as a plain key's difference is)
      const parts = tupleCellPairs(a, b)
      if (parts) r = parts.map(([d, neg]) => makePairRec(d!, neg!, false))
      else { const pair = cellPair(a, b); r = makePairRec(pair.d, pair.neg, Object.keys(pair.d).some(isMonomial)) }
      row.set(b, r)
    }
    return r
  }
  const attachPairRec = (u: CellNode, w: CellNode, r: PairRec) => {
    r.rowCell = u; r.colCell = w
    r.rPrev = u.rowTail; r.rNext = undefined
    if (u.rowTail) u.rowTail.rNext = r; else u.rowHead = r
    u.rowTail = r
    r.inIdx = w.inPairs.length; w.inPairs.push(r)
    if (!(skipAt && r.mono)) activatePair(r, true)
  }
  const addCellPair = (u: CellNode, w: CellNode) => {
    const rs = getCellPairRecs(u.name, w.name)
    if (Array.isArray(rs)) { for (let i = 0; i < rs.length; i++) attachPairRec(u, w, rs[i]!) }
    else attachPairRec(u, w, rs)
  }
  const removeCell = (u: CellNode) => {
    const m = u.map
    if (u.prev) u.prev.next = u.next; else m.head = u.next
    if (u.next) u.next.prev = u.prev; else m.tail = u.prev
    u.prev = u.next = undefined
    for (let r = u.rowHead; r !== undefined;) {
      const next = r.rNext
      deactivatePair(r, false)
      const ins = r.colCell!.inPairs, idx = r.inIdx, last = ins.pop()!
      if (idx < ins.length) { ins[idx] = last; last.inIdx = idx }
      r.inIdx = -1; r.rowCell = r.colCell = r.rPrev = r.rNext = undefined
      r = next
    }
    u.rowHead = u.rowTail = undefined; u.openRecs.length = 0; u.openCount = 0; u.openDirty = false
    const ins = u.inPairs
    for (let i = 0; i < ins.length; i++) {
      const r = ins[i]!, row = r.rowCell!
      deactivatePair(r, true)
      if (r.rPrev) r.rPrev.rNext = r.rNext; else row.rowHead = r.rNext
      if (r.rNext) r.rNext.rPrev = r.rPrev; else row.rowTail = r.rPrev
      r.rowCell = r.colCell = r.rPrev = r.rNext = undefined; r.inIdx = -1
    }
    ins.length = 0; u.live = false
  }
  const ensureMap = (name: string): MapCells => {
    let m = mapByName.get(name)
    if (!m) { m = {name, openCount: 0, added: []}; mapByName.set(name, m); maps.push(m) }
    return m
  }
  const ensureCell = (m: MapCells, name: string): CellNode => {
    let c = cellByName.get(name)
    if (!c) { c = {map: m, name, live: false, inPairs: [], openRecs: [], openCount: 0, openDirty: false}; cellByName.set(name, c) }
    return c
  }
  const lastOp = new Map<string, number>()
  // Replays reader's cellOp enter/leave deltas, pairedKeys.skip flips, and dirty pair variables onto the live lists.
  const syncOpenCells = () => {
    const opMap = reader.cellOpMap, opName = reader.cellOpName, opOn = reader.cellOpOn, L = opName.length
    // Single-op fast path (the common case when one trail step adds or removes a single cell): avoids `lastOp` map
    // writes and map scans. A leave unlinks the cell directly; an enter appends to its map's tail and pairs with every
    // earlier live cell head-to-tail, matching reader.cells's Set order and the exact ensure() call sequence.
    if (L === 1) {
      const mapName = opMap[0]!, name = opName[0]!, on = opOn[0]!
      opMap.length = 0; opName.length = 0; opOn.length = 0
      if (on === 0) {
        const c = cellByName.get(name)
        if (c && c.live) removeCell(c)
      } else {
        const m = ensureMap(mapName), w = ensureCell(m, name)
        if (w.live) removeCell(w)
        const oldTail = m.tail
        w.live = true; w.prev = oldTail; w.next = undefined
        if (oldTail) oldTail.next = w; else m.head = w
        m.tail = w
        if (oldTail) {
          for (let u = m.head; u !== undefined; u = u.next) {
            addCellPair(u, w)
            if (u === oldTail) break
          }
        }
      }
    } else if (L > 1) {
      // Multi-op path: collapses repeated ops on the same cell to its last op (a delete-then-add moves the cell to its
      // map's tail, matching Set semantics), unlinks every touched cell first, then attaches surviving adds per map in
      // exact (map, i, j) order.
      lastOp.clear()
      for (let k = 0; k < L; k++) {
        const name = opName[k]!
        lastOp.set(name, k)
        if (opOn[k] === 1) ensureMap(opMap[k]!)
      }
      for (const name of lastOp.keys()) {
        const c = cellByName.get(name)
        if (c && c.live) removeCell(c)
      }
      let anyAdded = false
      for (let k = 0; k < L; k++) {
        if (opOn[k] !== 1) continue
        const name = opName[k]!
        if (lastOp.get(name) !== k) continue
        const m = mapByName.get(opMap[k]!)!
        m.added.push(ensureCell(m, name))
        anyAdded = true
      }
      opMap.length = 0; opName.length = 0; opOn.length = 0
      if (anyAdded) {
        // (create and read new pairs in exact (map, i, j) order so ensure() order and initial phases stay identical)
        for (let mi = 0; mi < maps.length; mi++) {
          const m = maps[mi]!, added = m.added
          if (!added.length) continue
          const oldTail = m.tail
          for (let b = 0; b < added.length; b++) {
            const w = added[b]!
            w.live = true; w.prev = m.tail; w.next = undefined
            if (m.tail) m.tail.next = w; else m.head = w
            m.tail = w
          }
          if (oldTail) {
            for (let u = m.head; u !== undefined; u = u.next) {
              for (let b = 0; b < added.length; b++) addCellPair(u, added[b]!)
              if (u === oldTail) break
            }
          }
          for (let a = 0; a < added.length; a++) {
            for (let b = a + 1; b < added.length; b++) addCellPair(added[a]!, added[b]!)
          }
          added.length = 0
        }
      }
    }
    cellsSynced = reader.cellsChanged
    if (skipAt !== pairedKeys.skip) {
      skipAt = pairedKeys.skip
      for (let mi = 0; mi < maps.length; mi++) {
        for (let u = maps[mi]!.head; u !== undefined; u = u.next) {
          for (let r = u.rowHead; r !== undefined; r = r.rNext) {
            if (!r.mono) continue
            if (skipAt) { if (r.active) deactivatePair(r, true) }
            else if (!r.active) activatePair(r, false)
          }
        }
      }
    }
    if (dirtyPairVars.length) {
      for (let i = 0; i < dirtyPairVars.length; i++) {
        const x = dirtyPairVars[i]!
        x.pdirty = false
        const list = pairByVar[x.id]
        if (!list) continue
        for (let j = 0; j < list.length; j++) {
          const r = list[j]!
          const next = computePairState(r)
          if (next !== r.state) setPairState(r, next)
        }
      }
      dirtyPairVars.length = 0
    }
    if (dirtyRows.length) {
      for (let i = 0; i < dirtyRows.length; i++) {
        const u = dirtyRows[i]!
        u.openDirty = false
        if (!u.live) { u.openRecs.length = 0; continue }
        const out = u.openRecs
        out.length = 0
        if (u.openCount === 0) continue
        for (let r = u.rowHead; r !== undefined; r = r.rNext) {
          if (r.active && !r.isConst && r.state !== 0) {
            r.oIdx = out.length
            out.push(r.state === 1 ? r.rd! : r.rn!)
          }
        }
      }
      dirtyRows.length = 0
    }
  }
  const verifyOpenCells = () => {
    const refOut: Lin[] = []
    for (const names of reader.cells.values()) {
      const ns = [...names]
      for (let i = 0; i < ns.length; i++) {
        for (let j = i + 1; j < ns.length; j++) {
          const rs = getCellPairRecs(ns[i]!, ns[j]!)
          const arr = Array.isArray(rs) ? rs : [rs]
          for (const r of arr) {
            if (pairedKeys.skip && r.mono) continue
            if (!r.read || !r.active) throw new Error(`openCellsLive state mismatch on ${goal.name}: read=${r.read} active=${r.active}`)
            const a = valOf(r.xd, r.sd), b = valOf(r.xn, r.sn)
            if (a === undefined) refOut.push(r.d)
            else if (a === true && b === undefined) refOut.push(r.neg)
          }
        }
      }
    }
    const gotLen = constOpenCount + nonConstOpenCount
    if (refOut.length !== gotLen) throw new Error(`openCellsLive count mismatch on ${goal.name}: got ${gotLen} (${constOpenCount}+${nonConstOpenCount}), expected ${refOut.length}`)
    const refNonConst = refOut.map(recOf).filter(r => r.x !== undefined)
    const gotNonConst: Rec[] = []
    for (const m of maps) for (let u = m.head; u !== undefined; u = u.next) for (const r of u.openRecs) gotNonConst.push(r)
    if (gotNonConst.length !== refNonConst.length || gotNonConst.some((r, i) => r !== refNonConst[i])) {
      throw new Error(`openCellsLive stream mismatch on ${goal.name}: got ${gotNonConst.length} vs expected ${refNonConst.length}`)
    }
  }
  const listRecs = new WeakMap<Lin[], {x: Var | undefined, seen: number}[]>()
  const bx = new Simplex(true, true), bxIn = new Set<number>(), toAssert = new Set<number>(), toRetract = new Set<number>()
  // The root's own decisions are level 0, with no reason: they stay in every clause (the tree starts below them).
  const rootNames = new Set<string>(), stamps: number[] = []
  let stampN = 0
  // Path keys may be @-aliases for duplicate cut rows; only the row itself
  // determines orientation. An alias is not evidence that the atom was flipped.
  for (const a of root.values()) {
    const name = ensure(a.lin), x = vars.get(name)!, val = name === canon(a.lin) ? a.holds : !a.holds
    x.val = val; x.level = 0; x.at = trail.length; stamps[x.at] = ++stampN; trail.push(name); tv.push(x); rootNames.add(name)
    if (x.col) colsOn++
  }
  const reader = new Reader(clausal ? {name: goal.name, hyps: []} : goal, {
    get: name => vars.get(name), stamp: at => stamps[at]!, size: () => trail.length,
    lin: at => { const name = trail[at]!, x = vars.get(name)!; return {name, lin: x.lin, holds: x.val!} },
    ...(clausal || opts.quiet ? {quiet: (at: number) => !!tv[at]!.quiet} : {}),
  })
  if (!clausal) reader.trackCells = true
  let last = goal.hyps.length - 1
  const near = nearOf(goal)
  // (the hypotheses in growPlain's order: last, then near, then far; rebuilt only when goal.hyps grows)
  let hypOrder: number[] = [], hypOrderLast = -2
  const syncHypOrder = () => {
    hypOrderLast = last
    hypOrder = []
    if (last >= 0) hypOrder.push(last)
    for (let i = 0; i < last; i++) if (near[i]) hypOrder.push(i)
    for (let i = 0; i < last; i++) if (!near[i]) hypOrder.push(i)
  }
  const decidedLin = (lin: Lin) => vars.get(keyOf(lin))?.val !== undefined
  const fixed = trail.length
  const level = () => levels.length
  const pathOf = (): Path => new Map(trail.map(name => { const x = vars.get(name)!; return [name, {lin: x.lin, holds: x.val!}] }))
  // (the kernel reading's and the clausal mode's each a function of its own, so neither's hot path reads the other's)
  const assignKernel = (x: Var, val: boolean, reason?: number) => {
    const name = x.name
    lowAt = Math.min(lowAt, trail.length)
    x.val = val; x.level = level(); x.at = trail.length; x.phase = val; stamps[x.at] = ++stampN
    x.reason = reason
    trail.push(name); tv.push(x)
    if (x.col) colsOn++
    if (x.pair && !x.pdirty) { x.pdirty = true; dirtyPairVars.push(x) }
    reader.touch(name)
  }
  const assignClausal = (x: Var, val: boolean, reason?: number) => {
    lowAt = Math.min(lowAt, trail.length)
    x.val = val; x.level = level(); x.at = trail.length; x.phase = val; stamps[x.at] = ++stampN
    x.reason = reason
    trail.push(x.name); tv.push(x)
    vals[x.id] = val ? 1 : 2
    if (rel[x.id]! >= 0) activate(x.id)
  }
  const assignVar = clausal ? assignClausal : assignKernel
  const assign = (name: string, val: boolean, reason?: number) => assignVar(vars.get(name)!, val, reason)
  // A variable relevant (at this level), and, where it is a gate with a value, the clauses that value needs: their
  // variables relevant in turn.
  const relevant = (id: number) => {
    if (rel[id]! >= 0) return
    rel[id] = levels.length; relStack.push(id); heapIn(byId[id]!)
    if (vals[id]) activate(id)
  }
  // (its stack kept between calls: an assignment of a relevant variable calls it, and an array a call cost every one)
  const todo: number[] = []
  const activate = (id0: number) => {
    for (todo.push(id0); todo.length;) {
      const id = todo.pop()!, own = ownBy[2 * id + (vals[id] === 1 ? 1 : 0)]
      if (!own) continue
      for (let i = 0; i < own.length; i++) {
        const ci = own[i]!
        if (retired[ci]) continue
        const c = cls[ci]!
        if (completeWorkProfile.enabled) startWork('scan', 1, 'clause scan entry'); else costs.scan += 1 + (c.length >> 2)
        for (let j = 0; j < c.length; j++) {
          if(completeWorkProfile.enabled&&j%4===0&&j+4<=c.length)startWork('scan',1,'clause four-literal group')
          const y = c[j]! >> 1; if (rel[y]! < 0) { rel[y] = levels.length; relStack.push(y); heapIn(byId[y]!); if (vals[y]) todo.push(y) } }
      }
    }
  }
  const undoKernel = (l: number) => {
    const keep = levels[l] ?? trail.length
    while (trail.length > Math.max(keep, fixed)) {
      const name = trail.pop()!, x = tv.pop()!, q = x.aq
      x.val = undefined; x.level = -1; x.reason = undefined; if (x.col) colsOn--; if (x.pair && !x.pdirty) { x.pdirty = true; dirtyPairVars.push(x) }
      reader.touch(name)
      if (q !== undefined && q < aq) aq = q
    }
    lowAt = Math.min(lowAt, trail.length)
    levels.length = l
  }
  const undone: Var[] = []
  const undoClausal = (l: number) => {
    const keep = levels[l] ?? trail.length
    undone.length = 0
    while (trail.length > keep) {
      trail.pop(); const x = tv.pop()!, q = x.aq
      vals[x.id] = 0; undone.push(x)
      x.val = undefined; x.level = -1; x.reason = undefined
      if (q !== undefined && q < aq) aq = q
    }
    lowAt = Math.min(lowAt, trail.length)
    levels.length = l
    while (relStack.length && rel[relStack.at(-1)!]! > l) rel[relStack.pop()!] = -1
    for (const x of undone) heapIn(x)
  }
  const undoTo = clausal ? undoClausal : undoKernel
  const addClause = (lits: Map<string, boolean>, node: number): number => {
    const c: Clause = {lits, node}
    clauses.push(c)
    const i = clauses.length - 1
    if (clausal) { watches(i); return i }
    const vs: Var[] = [], ps: boolean[] = []
    for (const [name, pos] of lits) {
      const x = vars.get(name)!
      vs.push(x); ps.push(pos)
      const code = 2 * x.id + (pos ? 1 : 0)
      let xs = occByCode[code]
      if (!xs) occByCode[code] = xs = []
      xs.push(i)
    }
    c.vs = vs; c.ps = ps
    return i
  }
  // The clausal mode's watches: each clause's pairs by code, its first two watched, those that don't hold first, then
  // those that came last on the trail (a learned clause's: its latest two).
  const watches = (ci: number) => {
    const c = Int32Array.from([...clauses[ci]!.lits].map(([name, pos]) => 2 * vars.get(name)!.id + (pos ? 1 : 0)))
    cls[ci] = c; oc[ci] = -1
    if (c.length < 2) return
    const rank = (z: number) => (holds(z) ? byId[z >> 1]!.at : Infinity)
    for (const j of [0, 1]) { let b = j; for (let q = j + 1; q < c.length; q++) if (rank(c[q]!) > rank(c[b]!)) b = q; const t0 = c[j]!; c[j] = c[b]!; c[b] = t0 }
    for (const j of [0, 1]) (wl[c[j]!] ??= []).push(ci, c[1 - j]!)
  }
  // The clausal mode's clauses of the hypotheses not yet taken (each a leaf: its hypothesis and its literals), at level 0:
  // a unit's literal assigned, an empty one the goal refuted, every clause read again by propagation from the trail's
  // start; the variables left out as read by satisfied clauses alone put back.
  const take = () => {
    if (!enc) return
    for (; fed < goal.hyps.length; fed++) if (!enc.add(goal.hyps[fed]!, fed)) { unread = true; break }
    if (!enc.made.length) return
    for (const {lits, hyp, own, out} of enc.made) {
      const m = new Map<string, boolean>()
      for (const l of lits) { const name = ensure(l.lin); m.set(name, !(name === canon(l.lin) ? l.holds : !l.holds)) }
      nodes.push({hyp, lits: [...m].map(([name, pos]) => [vars.get(name)!.lin, pos])})
      // (a variable decided only where some clause reads it as more than a case's atom)
      let j = 0
      for (const name of m.keys()) { const x = vars.get(name)!; if (!x.cond && !(out && j === m.size - 1)) { x.cond = true; heapIn(x) } j++ }
      const ci = addClause(m, nodes.length - 1)
      clauses[ci]!.input = true
      ;(byHyp[hyp] ??= []).push(ci)
      if (own && m.size) { const [name, pos] = m.entries().next().value!, z = 2 * vars.get(name)!.id + (pos ? 1 : 0); oc[ci] = z; (ownBy[z] ??= []).push(ci) }
      let open: string | undefined
      for (const name of m.keys()) if (vars.get(name)!.val === undefined) open = name
      if (!m.size) dead = nodes.length - 1
      else if (m.size === 1 && open !== undefined) assign(open, !m.get(open)!, ci)
      else if (m.size === 1 && dead < 0) {
        // (a unit false at level 0, which no watch sees: resolved with the reasons below it down to the empty clause)
        let c = clauses[ci]!
        while (c.lits.size) { let best: Var | undefined; for (const name of c.lits.keys()) { const y = vars.get(name)!; if (y.val === c.lits.get(name) && (!best || y.at > best.at)) best = y } if (!best || best.reason === undefined) break; c = resolveOn(c, best.name) }
        if (!c.lits.size) dead = c.node
      }
      // (a hypothesis' own clause: its variables relevant for good; a gate's, where the gate needs it already)
      if (oc[ci]! < 0 || (rel[oc[ci]! >> 1]! >= 0 && holds(oc[ci]!))) for (const name of m.keys()) relevant(vars.get(name)!.id)
    }
    enc.made = []
    qhead = 0
  }
  // The open variable a decision takes in the clausal mode: the most active relevant one. A clause is needed where it is
  // a hypothesis' own (no gate's), or its gate is relevant and its literal in the clause false; every variable of a
  // needed clause is relevant, so where none is open, every needed clause is satisfied (unit propagation found no
  // conflict), and a model of the needed clauses is a model of the goal.
  const needed = (ci: number) => !retired[ci] && (oc[ci]! < 0 || (rel[oc[ci]! >> 1]! >= 0 && holds(oc[ci]!)))
  const satisfied = (ci: number) => {
    const c = cls[ci]!
    if (completeWorkProfile.enabled) startWork('scan',1,'clause scan entry'); else costs.scan += 1 + (c.length >> 2)
    for (let j = 0; j < c.length; j++) {
      if(completeWorkProfile.enabled&&j%4===0&&j+4<=c.length)startWork('scan',1,'clause four-literal group')
      if(opposed(c[j]!))return true
    }
    return false
  }
  const pickOpen = (): Var | undefined => {
    while (heap.length) {
      const x = heap[0]!
      if (x.val !== undefined || rel[x.id]! < 0) { heapPop(); continue }
      return x
    }
    // (never: GDP_CDCL_VERIFY=1 checks it where a model is about to be answered)
    if (verify) for (let ci = 0; ci < clauses.length; ci++) if (clauses[ci]!.input && needed(ci) && !satisfied(ci)) throw new Error('clausal: a needed clause unsatisfied with no open variable')
    return undefined
  }
  // A point of the rows the simplex is at, where it is integral and meets them all (a model then).
  const pointOf = (lp: Simplex, rows: Row[]): Record<string, number> | undefined => {
    const w: Record<string, number> = {}
    for (const r of rows) for (const n of namesOf(r.lin)) if (!(n in w)) { const j = lp.indexOf(n); if (j === undefined) return undefined; const x = lp.value(j), y = Math.round(x); if (Math.abs(x - y) > 1e-9) return undefined; w[n] = y }
    for (const r of rows) { let x = r.lin['1'] ?? 0; for (const n of namesOf(r.lin)) x += r.lin[n]! * w[n]!; if (x > 0) return undefined }
    return w
  }
  // (the point as it is, each name the rows read; undefined where the simplex doesn't know one)
  const roundless = (lp: Simplex, rows: Row[]): Record<string, number> | undefined => {
    const w: Record<string, number> = {}
    for (const r of rows) for (const n of namesOf(r.lin)) if (!(n in w)) { const j = lp.indexOf(n); if (j === undefined) return undefined; w[n] = lp.value(j) }
    return w
  }
  // (the point rounded, each name the rows read; undefined where the simplex doesn't know one)
  const roundedOf = (lp: Simplex, rows: Row[]): Record<string, number> | undefined => {
    const w: Record<string, number> = {}
    for (const r of rows) for (const n of namesOf(r.lin)) if (!(n in w)) { const j = lp.indexOf(n); if (j === undefined) return undefined; w[n] = Math.max(0, Math.round(lp.value(j))) }
    return w
  }
  let qhead = 0
  // Unit propagation: a clause whose literals all hold is a conflict (its index); all but one, the last is flipped.
  const propagateKernel = (): number | undefined => {
    while (qhead < trail.length) {
      const x = tv[qhead++]!, os = occByCode[2 * x.id + (x.val ? 1 : 0)]
      if (!os) continue
      for (let oi = 0; oi < os.length; oi++) {
        const ci = os[oi]!, c = clauses[ci]!, vs = c.vs!, ps = c.ps!
        let openX: Var | undefined, openP = false, nOpen = 0, dead = false
        for (let k = 0; k < vs.length; k++) {
          const y = vs[k]!, v = y.val
          if (v === undefined) { if (++nOpen > 1) break; openX = y; openP = ps[k]! }
          else if (v !== ps[k]!) { dead = true; break }
        }
        if (dead || nOpen > 1) continue
        if (nOpen === 0) return ci
        assignKernel(openX!, !openP, ci)
      }
    }
    return undefined
  }
  // The clausal mode's, over the watches: a pair that now holds moves its watch to a pair that doesn't, else the clause
  // is unit, its other watched pair's variable flipped, or, that pair holding too, a conflict.
  const propagateClausal = (): number | undefined => {
    // (each watch a clause and a blocker, a pair of it that, where it doesn't hold, satisfies the clause untouched)
    // (holds and opposed read inline: vals[c >> 1] is 2 − (c & 1) where pair c holds, 1 + (c & 1) where it's opposed)
    while (qhead < trail.length) {
      const x = tv[qhead++]!, code = 2 * x.id + (x.val ? 1 : 0), ws = wl[code]
      if (!ws) continue
      let n = 0
      for (let i = 0; i < ws.length;) {
        const blocker = ws[i + 1]!
        if (vals[blocker >> 1] === 1 + (blocker & 1)) { i += 2; continue }
        if (completeWorkProfile.enabled) startWork('scan', 1, 'watched clause scan')
        const ci = ws[i]!, c = cls[ci]!
        n++
        if (retired[ci]) { ws[i] = ws[ws.length - 2]!; ws[i + 1] = ws[ws.length - 1]!; ws.length -= 2; continue }
        if (c[0] === code) { c[0] = c[1]!; c[1] = code }
        const o = c[0]!
        if (vals[o >> 1] === 1 + (o & 1)) { ws[i + 1] = o; i += 2; continue }
        let j = 2
        const len = c.length
        while (j < len) { const z = c[j]!; if (vals[z >> 1] !== 2 - (z & 1)) break; j++ }
        if (j < len) { const z = c[j]!; c[j] = code; c[1] = z; (wl[z] ??= []).push(ci, o); ws[i] = ws[ws.length - 2]!; ws[i + 1] = ws[ws.length - 1]!; ws.length -= 2; continue }
        if (!vals[o >> 1]) { assignClausal(byId[o >> 1]!, !(o & 1), ci); i += 2; continue }
        if (!completeWorkProfile.enabled) costs.scan += n
        return ci
      }
      if (!completeWorkProfile.enabled) costs.scan += n
    }
    return undefined
  }
  const propagate = clausal ? propagateClausal : propagateKernel
  const bump = (lits: Map<string, boolean>) => {
    for (const name of lits.keys()) { const x = vars.get(name)!; x.act += inc; if (x.act > 1e100) { for (const y of vars.values()) y.act *= 1e-100; inc *= 1e-100 } if (clausal && x.hp !== undefined && x.hp >= 0) heapUp(x.hp) }
    inc /= 0.95
  }
  const resolveOn = (c: Clause, name: string): Clause => {
    const x = vars.get(name)!, r = clauses[x.reason!]!
    if (r.node < 0) materialize(x.reason!)
    const lits = new Map(c.lits)
    lits.delete(name)
    for (const [w, p] of r.lits) if (w !== name) lits.set(w, p)
    nodes.push({res: c.lits.get(name)! ? [c.node, r.node] : [r.node, c.node], on: x.lin})
    st.resolved++
    return {lits, node: nodes.length - 1}
  }
  // A leaf: the decisions of a reason (the root's are every leaf's, below which the tree starts: not literals of its
  // clause) and a derivation over the rows it reads.
  const leafNode = (w: Iterable<string>, inputs: Lin[], steps: Step[], extra?: [string, boolean], hyps?: number[], src?: number[]): Clause => {
    nodes.push(src ? {inputs, steps, src} : {inputs, steps})
    if (hyps) leafHyps.set(nodes.length - 1, hyps)
    st.leaves++
    const lits = new Map<string, boolean>()
    for (const name of w) if (!rootNames.has(name)) lits.set(name, vars.get(name)!.val!)
    if (extra) lits.set(extra[0], extra[1])
    if (src || recordLeafLits) (nodes.at(-1) as {lits?: [Lin, boolean][]}).lits = [...lits].map(([name, val]) => [vars.get(name)!.lin, val])
    st.coreSize += lits.size
    return {lits, node: nodes.length - 1}
  }
  // A theory conflict at the trail: the leaf at its core, the reasons of the rows its derivation reads.
  const leafAt = (rows: Row[], steps: Step[]): Clause => t(() => {
    const w = new Set<string>()
    for (const s of steps) if (s.kind === 'input') for (const name of rows[s.index]!.w) w.add(name)
    st.pathSize += trail.length - fixed
    const local = localize(rows, steps)
    return leafNode(w, local.inputs, local.steps, undefined, wantCore ? hypsOf(steps.flatMap(s => (s.kind === 'input' ? [rows[s.index]!] : []))) : undefined, wantDag ? local.from.map(i => reader.srcOf(rows[i]!) ?? -1) : undefined)
  }, ms => { st.coreMs += ms })
  // Bound propagation's reasons, made when conflict analysis reads them: the atom's bounds (single-variable rows at the
  // trail then) and its other side refute each other, a leaf at the bounds' reasons with that side decided.
  const pending = new Map<number, {w: Set<string>, used: Lin[], name: string, val: boolean, hyps?: number[], src?: number[]}>()
  const materialize = (ci: number) => t(() => {
    const b = pending.get(ci)!, x = vars.get(b.name)!, c = clauses[ci]!
    pending.delete(ci)
    const local = [...b.used.map(lin => ({lin, label: ''})), {lin: atomOf(x.lin, !b.val).lin, label: ''}]
    const s = solve(local)
    if (s.kind !== 'refuted') throw new Error('a bound propagation its bounds do not refute')
    const loc = localize(local, s.steps), made = leafNode(b.w, loc.inputs, loc.steps, [b.name, !b.val], b.hyps, b.src && loc.from.map(i => b.src![i] ?? -1))
    c.lits = made.lits; c.node = made.node
  }, ms => { st.coreMs += ms })
  // The clausal mode's conflict analysis: the same resolutions, in one pass down the trail (the clause kept as it is
  // resolved, its literals at its latest level counted, each step the latest of them on the trail).
  // (whether a variable is in the clause being resolved: its stamp `an` this call's, so the walk down the trail reads
  // each variable once, not the clause's map by its name)
  let anN = 0
  const analyzeClausal = (c: Clause): Clause => {
    const lits = new Map(c.lits), an = ++anN
    for (const name of lits.keys()) vars.get(name)!.an = an
    let node = c.node, {top, here} = levelsOf(c), p = trail.length - 1
    if (top < level()) { undoTo(top); qhead = trail.length; p = trail.length - 1 }
    while (lits.size && !(top > 0 && here === 1)) {
      while (p >= 0 && !(tv[p]!.an === an && tv[p]!.level === top)) p--
      const name = trail[p]!, x = tv[p]!
      if (top > 0 && x.reason === undefined) break
      const r = clauses[x.reason!]!
      if (r.node < 0) materialize(x.reason!)
      nodes.push({res: lits.get(name)! ? [node, r.node] : [r.node, node], on: x.lin})
      st.resolved++
      node = nodes.length - 1
      lits.delete(name); x.an = 0; here--
      for (const [w, q] of r.lits) if (w !== name && !lits.has(w)) { const y = vars.get(w)!; lits.set(w, q); y.an = an; if (y.level === top) here++ }
    }
    return {lits, node}
  }
  // (a decision at the simplex's last point, without a node: `free` of them after a node whose rows it met)
  const decideFree = (): boolean => {
    const x = pickOpen()
    if (!x) return false
    free--
    if (!x.quiet && sx) phaseAtPoint(x, sx)
    levels.push(trail.length); noteDecision()
    assignVar(x, x.phase)
    return true
  }
  const levelsOf = (c: Clause) => {
    let top = -1, here = 0, latest: string | undefined, at = -1
    for (const name of c.lits.keys()) {
      const x = vars.get(name)!
      if (x.level > top) { top = x.level; here = 1; latest = name; at = x.at } else if (x.level === top) { here++; if (x.at > at) { latest = name; at = x.at } }
    }
    let below = 0
    for (const name of c.lits.keys()) { const l = vars.get(name)!.level; if (name !== latest && l > below) below = l }
    return {top, here, latest, below}
  }
  const luby = (i: number): number => { let n = 1; while ((1 << n) - 1 < i + 1) n++; return (1 << n) - 1 === i + 1 ? 1 << (n - 1) : luby(i + 1 - (1 << (n - 1))) }
  // With a model wanted: each open atom's phase (no term column's) set to its value at the simplex's point, which meets
  // every row read (over the rationals), so a decision tends to stay feasible (runs/unsat/bmc-only-phase: 320 of
  // CHC-COMP's 475 unsat tasks, 280 without; each atom decided at once at the point instead, 271).
  // (set where it is read: for the atom decided, at the node it is decided; an atom met open at a node and decided at a
  // later one where the simplex didn't run keeps the phase it last had)
  const phaseAtPoint = (x: Var, lp: Simplex) => {
    if (x.val !== undefined || x.col) return
    // (lp.holds(x.lin), its columns kept per tableau)
    if (x.sx !== lp) { x.sx = lp; x.sj = x.terms.map(([x0]) => lp.indexOf(x0)) }
    let v = x.lin['1'] ?? 0, known = true
    for (let q = 0; q < x.sj!.length && known; q++) { const j = x.sj![q]; if (j === undefined) known = false; else v += x.terms[q]![1] * lp.value(j) }
    if (!known) { const at = lp.holds(x.lin); if (at !== undefined) x.phase = at; x.sx = undefined; return }
    x.phase = v <= 1e-7 * Math.max(1, Math.abs(v))
  }
  let restartAt = 32, nRestart = 0, sinceRestart = 0, free = 0
  const batch = Number(env.GDP_CDCL_BATCH ?? 16)
  // (the clausal mode's path left empty: its callers, core/interp.ts's sessions, read a model's witness and never the
  // path, which over a session's gates is a map of thousands, made at every model)
  const stuck = (kind: 'sat' | 'unknown', why: string, extra: {witness?: Record<string, number>} = {}): Outcome => ({stuck: kind, path: clausal ? new Map() : pathOf(), why, ...extra})
  const run = (b: {nodes: number, until?: number}, w?: number, assume?: Lin | Lin[]): Outcome => {
    budget = b; until = b.until ?? Infinity; wall = w; last = goal.hyps.length - 1
    if (timing) { runStarted = countedTraceNow(); sawDecision = false }
    restartAt = 32; nRestart = 0; sinceRestart = 0
    listed = Array.isArray(assume)
    assumed = (assume === undefined ? [] : Array.isArray(assume) ? assume : [assume]).map(lin => { const name = ensure(lin); return [name, name === canon(lin)] as [string, boolean] })
    // (a run before this one may have left decisions: given a list, the levels whose decisions are its first
    // assumptions in order stay, each assumption before them holding below them already, so the rows they read stand;
    // none where the clausal mode has hypotheses to take)
    let keep = 0
    if (listed && !(enc && fed < goal.hyps.length)) for (let l = 0, q = 0; l < levels.length; l++) {
      const d = trail[levels[l]!]!
      for (let y = q < assumed.length ? vars.get(assumed[q]![0])! : undefined; y && y.val === assumed[q]![1] && y.at < levels[l]!; y = ++q < assumed.length ? vars.get(assumed[q]![0])! : undefined);
      if (q >= assumed.length || assumed[q]![0] !== d || vars.get(d)!.val !== assumed[q]![1]) break
      q++; keep = l + 1
    }
    aq = 0; aqOf = new Map(assumed.map(([name], q) => [name, q]))
    for (const y of aqVars) y.aq = undefined
    aqVars = assumed.map(([name], q) => { const y = vars.get(name)!; y.aq = q; return y })
    undoTo(keep); qhead = Math.min(qhead, trail.length)
    take()
    if (unread) return {stuck: 'unknown', path: new Map(), why: 'a hypothesis the clauses do not read'}
    if (dead >= 0) return {stuck: 'unknown', path: new Map(), why: REFUTED, ...(listed ? {assumed: []} : {}), ...(wantDag ? {dag: {nodes, top: dead, clausal}} : {})} as Refuted
    return queryHook.on && !queryHook.depth ? logged(opts.model ? 'model' : 'cdcl', goal, search) : search()
  }
  // The assumptions a falsified one rests on: the decisions its reasons reach, each reason materialized where it is a
  // bound's (every decision on the trail is an assumption here: the search decides nothing else until they all hold).
  // (the walk by variables, each seen once a call (`fs`, a stamp); a clause of the clausal mode read by its codes)
  let finalN = 0
  const final = (q0: number): number[] => {
    const out = new Set([q0]), todo: Var[] = [vars.get(assumed[q0]![0])!], stamp = ++finalN
    while (todo.length) {
      const x = todo.pop()!
      if (x.fs === stamp || x.level <= 0) continue
      x.fs = stamp
      if (x.reason === undefined) { if (x.aq !== undefined) out.add(x.aq); continue }
      if (clauses[x.reason]!.node < 0) materialize(x.reason)
      const c = clausal ? cls[x.reason] : undefined
      if (c) { for (let j = 0; j < c.length; j++) { const y = byId[c[j]! >> 1]!; if (y !== x) todo.push(y) } } else for (const w of clauses[x.reason]!.lits.keys()) if (w !== x.name) todo.push(vars.get(w)!)
    }
    return [...out].sort((a, b) => a - b)
  }
  // With `dag`: the falsified assumption's reason resolved with the reasons of every literal in it that is no
  // assumption, latest first, down to a clause of assumptions alone (the DAG's last node).
  const finalDag = (q0: number): number => {
    const x0 = vars.get(assumed[q0]![0])!
    if (clauses[x0.reason!]!.node < 0) materialize(x0.reason!)
    let c = clauses[x0.reason!]!
    for (;;) {
      let best: Var | undefined
      for (const name of c.lits.keys()) { if (aqOf.has(name)) continue; const y = vars.get(name)!; if (!best || y.at > best.at) best = y }
      if (!best) return c.node
      c = resolveOn(c, best.name)
    }
  }
  const search = (): Outcome => {
    for (;;) {
      if (++budget.nodes > 200_000 || late(until) || (wall !== undefined && countedSearchNow() > wall)) return stuck('unknown', budget.nodes > 200_000 ? 'nodes' : 'time')
      let conflict: Clause | undefined
      const ci = t(propagate, ms => { st.propagationMs += ms })
      let open = -1, wrong = -1
      if (ci === undefined) for (; aq < assumed.length; aq++) { const val = vars.get(assumed[aq]![0])!.val; if (val === !assumed[aq]![1]) { wrong = aq; break } if (val === undefined) { open = aq; break } }
      if (ci !== undefined) conflict = clauses[ci]!
      else if (wrong >= 0) return {stuck: 'unknown', path: new Map(), why: REFUTED, ...(listed ? {assumed: final(wrong)} : {}), ...(wantDag ? {dag: {nodes, top: finalDag(wrong), clausal}} : {})} as Refuted
      else if (open >= 0) {
        levels.push(trail.length)
        assign(assumed[open]![0], assumed[open]![1])
        continue
      } else {
        // (the clausal mode: after a node whose rows the simplex met, up to `batch` decisions more before the next node,
        // each its own level, an atom's value the point's: they keep that point, so the rows meet it but where unit
        // propagation brought an atom it doesn't meet, which the next node finds)
        if (free > 0 && decideFree()) continue
        if (completeWorkProfile.enabled) startWork('cdclNodes',1,'CDCL node')
        reader.begin()
        st.nodes++
        // The rows, kept from the node before (reader.ts's sync); the forms that came and went: the single-variable
        // ones' bounds now (for bound propagation, `bx`), the simplex's when it next runs (`toAssert`, `toRetract`: a
        // form in and out between its runs never reaches it).
        const rowsR = t(() => (reader.sync(lowAt), lowAt = trail.length, reader.live), ms => { st.rowsMs += ms })
        const full: Constraint[] = rowsR
        const single = (id: number) => reader.form(full[reader.slotOf(id)]!.lin).names.length === 1
        for (const id of reader.left) { if (bxIn.delete(id)) bx.retract(id); if (sx && !toAssert.delete(id)) toRetract.add(id) }
        for (const id of reader.entered) { if (single(id)) { bxIn.add(id); bx.assert(id, full[reader.slotOf(id)]!.lin) } if (sx && !toRetract.delete(id)) toAssert.add(id) }
        if (verify && !clausal) {
          const mine = new Set(rowsR.map(r => canon(r.lin))), theirs = new Set(leafConstraints(goal, pathOf()).map(r => canon(r.lin)))
          if (mine.size !== theirs.size || [...mine].some(x => !theirs.has(x))) throw new Error(`reader.ts's rows differ from kernel.ts's at a node of ${goal.name}: reader's alone ${[...mine].filter(x => !theirs.has(x)).slice(0, 4).join(' ; ')}; kernel's alone ${[...theirs].filter(x => !mine.has(x)).slice(0, 4).join(' ; ')}; path ${[...pathOf()].map(([k2, a]) => `${a.holds ? '' : '¬'}${k2}`).join(' ; ')}`)
        }
        work.n += 1 + full.length
        if (!completeWorkProfile.enabled) costs.cdclNodes++; costs.cdclRows += full.length
        // (the elimination below reads term columns' rows only once the trail has an atom about one, as growPlain does)
        const columns = colsOn > 0
        // (the rows read by the elimination, made when it runs, in kernel.ts's order: elimination's choices, and the
        // bounded one's give-up, follow the order it is given)
        let kidx: number[] | undefined, idx: number[] | undefined, rows: Constraint[] | undefined
        const korder = (): number[] => (kidx ??= reader.rows().map(r => reader.slotOf(reader.form(r.lin).id)))
        const plain = (): Constraint[] => {
          if (rows) return rows
          idx = korder().filter(i => columns || !reader.readsColumn(full[i]!.lin))
          return (rows = idx.map(i => full[i]!))
        }
        const at = (i: number) => (i < plain().length ? idx![i]! : full.length + i - plain().length)
        // The candidates, in growPlain's order: the units, the conclusion's open atoms, the hypotheses' near it, the
        // rest, pairs of cells.
        let firstTierEnd = 0
        const cands = t(() => {
          if (clausal) { const x = pickOpen(); firstTierEnd = x ? 1 : 0; return x ? [x] : [] }
          // (each list's forms' variables kept with the list, the same array while it stands)
          const g = ++candGen, keep: Var[] = []
          const takeLins = (lins: Lin[]) => {
            const len = lins.length
            if (!len) return
            let rs = listRecs.get(lins)
            if (!completeWorkProfile.enabled) {
              if (!rs) {
                rs = new Array<Rec>(len)
                for (let k = 0; k < len; k++) rs[k] = recOf(lins[k]!)
                listRecs.set(lins, rs)
              }
              costs.scan += len
              for (let k = 0; k < len; k++) {
                const r = rs[k]!
                if (r.seen === g) continue
                r.seen = g
                if (r.x && r.x.val === undefined) keep.push(r.x)
              }
            } else if (rs) {
              for (let k = 0; k < len; k++) {
                startWork('scan', 1, 'cached candidate scan')
                const r = rs[k]!
                if (r.seen === g) continue
                r.seen = g
                if (r.x && r.x.val === undefined) keep.push(r.x)
              }
            } else {
              rs = new Array<Rec>(len)
              for (let k = 0; k < len; k++) {
                startWork('scan', 1, 'candidate scan')
                const r = recOf(lins[k]!)
                rs[k] = r
                if (r.seen === g) continue
                r.seen = g
                if (r.x && r.x.val === undefined) keep.push(r.x)
              }
              listRecs.set(lins, rs)
            }
          }
          takeLins(unitAtoms(goal))
          if (keep.length > 0) firstTierEnd = keep.length
          if (hypOrderLast !== last) syncHypOrder()
          for (let hi = 0; hi < hypOrder.length; hi++) {
            const lins = reader.openList(hypOrder[hi]!)
            if (lins.length) {
              takeLins(lins)
              if (firstTierEnd === 0 && keep.length > 0) firstTierEnd = keep.length
            }
          }
          if (reader.cellsChanged !== cellsSynced || dirtyPairVars.length > 0 || skipAt !== pairedKeys.skip) syncOpenCells()
          let openCellsCount = 0
          if (reader.hasCells()) {
            openCellsCount = constOpenCount + nonConstOpenCount
            if (!completeWorkProfile.enabled) {
              costs.scan += openCellsCount
              for (let mi = 0; mi < maps.length; mi++) {
                const m = maps[mi]!
                if (m.openCount === 0) continue
                for (let u = m.head; u !== undefined; u = u.next) {
                  if (u.openCount === 0) continue
                  const rs = u.openRecs
                  for (let k = 0; k < rs.length; k++) {
                    const r = rs[k]!
                    if (r.seen === g) continue
                    r.seen = g
                    keep.push(r.x!)
                  }
                }
              }
            } else {
              for (let mi = 0; mi < maps.length; mi++) {
                for (let u = maps[mi]!.head; u !== undefined; u = u.next) {
                  for (let p = u.rowHead; p !== undefined; p = p.rNext) {
                    if (!p.active || p.state === 0) continue
                    startWork('scan', 1, 'candidate scan')
                    if (p.isConst) continue
                    const r = p.state === 1 ? p.rd! : p.rn!
                    if (r.seen === g) continue
                    r.seen = g
                    keep.push(r.x!)
                  }
                }
              }
            }
          }
          if (firstTierEnd === 0) firstTierEnd = keep.length
          if (verify || cdclCandHook.verify) verifyOpenCells()
          if (cdclCandHook.on) cdclCandHook.on(keep.map(x => x.name), openCellsCount)
          return keep
        }, ms => { st.orderMs += ms })
        const open = cands.length > 0
        // Bound propagation: an open atom its variables' bounds (the single-variable rows) decide.
        const tb = timing ? countedTraceNow() : 0
        if (open) {
          let forced = 0
          for (const x of cands) {
            const name = x.name
            if (x.val !== undefined || x.col) continue // (a term column's rows read differently once its choice is decided)
            // (unforced at the bounds it last read, which haven't changed since: unforced still)
            // (no bound has changed since; or a name without any; or no bound it reads has)
            if (x.bver === bx.changes) continue
            if (!x.bj) {
              if (x.bjAt === bx.vars) continue
              x.bjAt = bx.vars
              const bj = x.terms.map(([x0]) => bx.indexOf(x0))
              if (bj.some(j => j === undefined)) continue
              x.bj = bj as number[]
            }
            const bj = x.bj
            let sig = 0
            for (const j of bj) sig += bx.version(j)
            if (x.bsig === sig) { x.bver = bx.changes; continue }
            const side = (val: boolean): number[] | undefined => { // the rows that force the stored atom to `val`
              let sum = x.lin['1'] ?? 0
              const used: number[] = []
              for (let q = 0; q < bj.length; q++) {
                const c = x.terms[q]![1], j = bj[q]!, up = (c > 0) === val, b = up ? bx.high(j) : bx.low(j)
                if (!Number.isFinite(b)) return undefined
                sum += c * b; used.push(reader.slotOf(up ? bx.highWhy(j) : bx.lowWhy(j)))
              }
              return (val ? sum <= 0 : sum >= 1) ? used : undefined
            }
            let hit = false
            for (const val of [true, false]) {
              const used = side(val)
              if (!used) continue
              hit = true
              const w = new Set<string>()
              for (const i of used) for (const n of rowsR[i]!.w) w.add(n)
              clauses.push({lits: new Map([[name, !val]]), node: -1})
              pending.set(clauses.length - 1, {w, used: used.map(i => full[i]!.lin), name, val, ...(wantCore ? {hyps: hypsOf(used.map(i => rowsR[i]!))} : {}), ...(wantDag ? {src: used.map(i => reader.srcOf(rowsR[i]!) ?? -1)} : {})})
              assign(name, val, clauses.length - 1)
              forced++
              break
            }
            x.bsig = hit ? undefined : sig; x.bver = hit ? undefined : bx.changes
          }
          if (timing) st.boundMs += countedTraceNow() - tb
          if (forced) { st.boundRounds++; continue }
        }
        let steps: Step[] | undefined, lpSat = false, judged = false
        let verdict: ReturnType<typeof solve> | undefined
        t(() => {
          // The simplex first (warm from the node before): a conflict's rows, refuted exactly, are the leaf. With a case
          // still open, a node it finds feasible is split; with none, the exact elimination below decides it (integers).
          if (sx) {
            const t0 = timing ? countedTraceNow() : 0
            // (a tableau that has gathered many more forms than a node reads is begun again: every pivot updates them all)
            const over = sx.size > (clausal ? lpGrow : 4) * full.length + (clausal ? lpBase : 500) || sx.nnz > lpFill * full.length
            if (over) { sx = new Simplex(); if (clausal) sx.greedy = lpGreedy; st.lpRebuilds++ }
            // (a tableau begun has the rows asserted in kernel.ts's order, which its variables', so Bland's rule, follow)
            if (over || !sx.vars) for (const r of reader.rows()) sx.assert(reader.form(r.lin).id, r.lin)
            else { for (const id of toRetract) sx.retract(id); for (const id of toAssert) sx.assert(id, full[reader.slotOf(id)]!.lin) }
            toAssert.clear(); toRetract.clear()
            const p0 = sx.pivots
            let lp = sx.settle()
            if (lp.kind === 'sat') lp = sx.check()
            if (lp.kind === 'conflict') lp = {kind: 'conflict', rows: lp.rows.map(id => reader.slotOf(id))}
            costs.pivots += sx.pivots - p0
            if (timing) { st.lpMs += countedTraceNow() - t0; st.pivots += sx.pivots - p0; st.lpRows = sx.size; st.lpNnz = sx.nnz; st.lpVars = sx.vars; st.lpLoad = full.length; if (lp.kind === 'unknown') st.lpUnknown++ }
            if (lp.kind === 'conflict') {
              const tm = timing ? countedTraceNow() : 0, support = lp.rows.sort((x, y) => x - y), out = solve(support.map(i => full[i]!))
              if (timing) st.missMs += countedTraceNow() - tm
              if (out.kind === 'refuted') steps = out.steps.map(s => (s.kind === 'input' ? {...s, index: support[s.index]!} : s))
              else st.lpMisses++
            }
            lpSat = lp.kind === 'sat'
            // (a wide goal's part, prove.ts's growWide: the simplex's point rounded, where it holds every hypothesis of the part
            // read as a state, is the part's model, whatever atoms are still open)
            if (open && lpSat && wideScope.judge) { const w = roundedOf(sx, rowsR); if (w && wideScope.judge(w)) { verdict = {kind: 'sat', witness: w}; judged = true; return } }
            if (steps || (open && lp.kind === 'sat')) return
            // (the clausal mode, every clause satisfied: the simplex's point, where it is integral, is a model)
            // (`point`, a model's search over the kernel's reading (GDP_CDCL_POINT=0: not): a leaf whose rows the simplex's
            // point meets at integers is met, and at one whose point is not integral a fractional name of it is split on
            // (branch and bound) where one is not split on yet, not the exact elimination over every row; the counted
            // search's (its leaves' elimination took 228 of paxos-hand's 600 s); the others' models stay the elimination's)
            const byPoint = pointLeaf && !!opts.point && !!opts.model
            if ((clausal || byPoint) && !open && lpSat) { const w = pointOf(sx, rowsR); if (w) { verdict = {kind: 'sat', witness: w}; return } }
            if (byPoint && !clausal && !open && lpSat) {
              const point = roundless(sx, rowsR)
              if (point && Object.entries(point).some(([x0, value]) => Math.abs(value - Math.round(value)) >= 1e-9 && !isMonomial(x0) && !decidedLin(Math.floor(value) === 0 ? {[x0]: 1} : {[x0]: 1, 1: -Math.floor(value)}))) { verdict = {kind: 'unknown', point}; return }
            }
          }
          st.fmCalls++
          const rows = plain(), tf = timing ? countedTraceNow() : 0
          if (open && rows.length > 60) { const fast = refuteFast(rows); if (fast?.kind === 'refuted') steps = fast.steps.map(s => (s.kind === 'input' ? {...s, index: at(s.index)} : s)) }
          const tf2 = timing ? countedTraceNow() : 0
          if (timing) st.fastMs += tf2 - tf
          if (!steps) {
            verdict = open && rows.length > 60 ? solve(rows, 2 * rows.length) : solve(rows)
            if (verdict.kind === 'refuted') steps = verdict.steps.map(s => (s.kind === 'input' ? {...s, index: at(s.index)} : s))
          }
          if (timing) { if (open) st.fmOpenMs += countedTraceNow() - tf2; else st.fmLeafMs += countedTraceNow() - tf2 }
          if (!steps && open && !columns && full.length > rows.length) { const k = korder(), fast = refuteFast(k.map(i => full[i]!)); if (fast?.kind === 'refuted') steps = fast.steps.map(s => (s.kind === 'input' ? {...s, index: k[s.index]!} : s)) }
        }, ms => { st.solveMs += ms })
        if (judged && verdict?.kind === 'sat') return stuck('sat', 'a model', {witness: verdict.witness})
        if (steps) conflict = leafAt(rowsR, steps)
        else {
          // A decision: highest VSIDS activity first; when all open atoms have zero conflict activity,
          // apply Proof-Reflex split preference strictly WITHIN the first active semantic tier, and ONLY
          // promote an atom over the outside-in first candidate when its reflex advantage exceeds a
          // threshold (so outer `if` selectors like `op <= k` are never preempted by inner zero-checks,
          // while expensive term-column / scaled / monomial splits yield to clean unary/binary splits).
          let pick: string | undefined, best = -1, px: Var | undefined
          for (const x of cands) if (x.val === undefined && x.act > best) { best = x.act; pick = x.name; px = x }
          if (reflexSplitOn && !opts.model && best === 0 && firstTierEnd > 1 && px) {
            const margin = reflexTable.splitMaxInitAct * reflexTierMargin
            let bestReflex = px.reflex + margin
            for (let ci = 1; ci < firstTierEnd; ci++) {
              const x = cands[ci]!
              if (x.val === undefined && x.reflex > bestReflex) { bestReflex = x.reflex; pick = x.name; px = x }
            }
          }
          if ((opts.model || atPoint.on) && lpSat && sx && open && px) phaseAtPoint(px, sx)
          if (!pick && verdict?.kind === 'unknown') {
            for (const [x0, value] of Object.entries(verdict.point ?? {})) {
              if (Math.abs(value - Math.round(value)) < 1e-9 || isMonomial(x0)) continue
              const c = Math.floor(value), lin: Lin = c === 0 ? {[x0]: 1} : {[x0]: 1, 1: -c}
              if (!decidedLin(lin)) { pick = ensure(lin); break }
            }
          }
          // Nothing open by this reading: the kernel's own reading of the trail (prove.ts's) has the last word.
          if (!pick && !clausal) {
            const p = pathOf(), more = openAt(goal, p, rowsAt(goal, p)).find(lin => Object.keys(lin).some(key => key !== '1') && !decidedLin(lin))
            if (more) { st.openMisses++; pick = ensure(more) }
          }
          if (!pick) return verdict?.kind === 'sat' ? stuck('sat', 'a model', {witness: verdict.witness}) : stuck('unknown', 'no split')
          levels.push(trail.length)
          noteDecision()
          assign(pick, vars.get(pick)!.phase)
          if (clausal && lpSat) free = batch
          continue
        }
      }
      // Conflict analysis.
      st.conflicts++; sinceRestart++; free = 0
      // (a clause's latest level, how many of its literals are at it, the latest of those on the trail, and the latest
      // level of the rest: one pass)
      let c = conflict
      if (clausal) c = analyzeClausal(c)
      for (;;) {
        if (!c.lits.size) {
          if (opts.model) {
            if (wantDag) return {stuck: 'unknown', path: new Map(), why: REFUTED, dag: {nodes, top: c.node, clausal}} as Refuted
            if (!wantCore) return {stuck: 'unknown', path: new Map(), why: REFUTED}
            // the hypotheses the leaves below the empty clause read (a clause never made into a node, a bound's not yet
            // materialized, leaves the core unknown)
            const core = new Set<number>(), seen = new Set<number>(), todo = [c.node]
            let whole = true
            while (todo.length) {
              const i = todo.pop()!
              if (i < 0) { whole = false; break }
              if (seen.has(i)) continue
              seen.add(i)
              const nd = nodes[i]!
              if ('res' in nd) todo.push(...nd.res); else for (const h of leafHyps.get(i) ?? []) core.add(h)
            }
            return {stuck: 'unknown', path: new Map(), why: REFUTED, ...(whole ? {core: [...core].sort((a, b) => a - b)} : {})} as Refuted
          }
          if (opts.dagCert === 'always') {
            const dagCert = t(() => emitDagCert(goal, {nodes, top: c.node}, root), ms => { st.dagMs += ms })
            if (dagCert) { st.dagProven++; st.dagNodes += dagCert.nodes.length; return {...stuck('unknown', 'dagCert'), dagCert} as Refuted }
            return stuck('unknown', 'dagCert')
          }
          const tree = t(() => unfold(goal, nodes, c.node, root, opts.maxLeaves ?? 20_000, until), ms => { st.unfoldMs += ms })
          if (!tree) {
            if (opts.dagCert !== 'never') {
              const dagCert = t(() => emitDagCert(goal, {nodes, top: c.node}, root), ms => { st.dagMs += ms })
              if (dagCert) { st.dagProven++; st.dagNodes += dagCert.nodes.length; return {...stuck('unknown', 'unfold'), dagCert} as Refuted }
            }
            return stuck('unknown', 'unfold')
          }
          st.proven++
          return {tree, nodes: budget.nodes}
        }
        const {top, here, latest} = levelsOf(c)
        if (top < level()) { undoTo(top); qhead = trail.length }
        if (top === 0) { c = resolveOn(c, latest!); continue }
        if (here === 1) break
        if (vars.get(latest!)!.reason === undefined) break
        c = resolveOn(c, latest!)
      }
      const {top, here, latest: uip, below} = levelsOf(c)
      bump(c.lits)
      const learned = addClause(c.lits, c.node)
      if (here !== 1) { undoTo(Math.max(0, top - 1)); qhead = Math.min(qhead, trail.length); continue }
      undoTo(below)
      qhead = trail.length
      assign(uip!, !c.lits.get(uip!)!, learned)
      if (sinceRestart >= restartAt) { sinceRestart = 0; restartAt = 32 * luby(++nRestart); undoTo(0); qhead = Math.min(qhead, trail.length) }
    }
  }
  // A hypothesis read no more (clausal mode): its clauses out of propagation and of what a decision reads. Sound where
  // nothing else reads its gates (the caller's `sideOf` gives it gates of its own) and nothing later asks it to hold:
  // the clauses learned from it stay consequences of the goal with its gates' definitions, which any model of the rest
  // extends to (a gate its formula's value).
  const retire = (hyp: number) => { for (const ci of byHyp[hyp] ?? []) retired[ci] = true }
  if (timing) st.setupMs += countedTraceNow() - setupStarted
  return {run, retire}
}

// The DAG as a kernel tree below `root`, walked depth first with a reader of its own (the tree's path is a stack, as
// the search's trail is): each leaf's derivation found again among the rows at its tree path, in kernel.ts's order (the
// tree's leaves index those), else those rows refuted afresh. GDP_CDCL_VERIFY=1 compares each leaf's rows with
// kernel.ts's (kernel/cdcl.test.ts).
function unfold(goal: Goal, nodes: DagNode[], top: number, root: Path, maxLeaves: number, until: number): Tree | undefined {
  const stack: {name: string, lin: Lin, holds: boolean}[] = [], on = new Map<string, {val: boolean, at: number}>(), stamps: number[] = []
  let stampN = 0, leaves = 0
  const reader = new Reader(goal, {get: name => on.get(name), stamp: at => stamps[at]!, size: () => stack.length, lin: at => stack[at]!})
  const push = (name: string, lin: Lin, holds: boolean) => { on.set(name, {val: holds, at: stack.length}); stamps[stack.length] = ++stampN; stack.push({name, lin, holds}); reader.touch(name) }
  const pop = () => { const name = stack.pop()!.name; on.delete(name); reader.touch(name) }
  for (const [key, a] of root) push(key, a.lin, a.holds)
  const go = (i: number): Tree | undefined => {
    const n = nodes[i]!
    if ('res' in n) {
      const key = canon(n.on), d = on.get(key)
      if (d) return go(d.val ? n.res[0] : n.res[1])
      push(key, n.on, true); const yes = go(n.res[0]); pop()
      if (!yes) return undefined
      push(key, n.on, false); const no = go(n.res[1]); pop()
      return no && {split: n.on, yes, no}
    }
    if ('hyp' in n) return undefined // (the clausal mode's: never unfolded, a model alone wanted there)
    if (++leaves > maxLeaves || late(until)) { cdclStats.unfoldWhy = leaves > maxLeaves ? 'leaves' : 'time'; return undefined }
    reader.begin()
    const src: (number | [string, string])[] = [], rows = reader.leafRows(src, completeWorkProfile.enabled ? count => startWork('unfoldRows', count, 'unfold row assembly') : undefined)
    if (!completeWorkProfile.enabled) costs.unfoldRows += rows.length
    // (the rows the leaf's derivation reads kept with it: prove.ts's leafRowsOf)
    const noted = (leaf: Step[]): Tree => {
      const t = {leaf}, at = new Map<number, {lin: Lin, src: number | [string, string]}>()
      for (const st of leaf) if (st.kind === 'input' && st.index < rows.length) at.set(st.index, {lin: rows[st.index]!.lin, src: src[st.index]!})
      leafRowsOf.set(t, {n: rows.length, at})
      return t
    }
    if (verify) {
      const path: Path = new Map(stack.map(x => [x.name, {lin: x.lin, holds: x.holds}])), kr = leafConstraints(goal, path)
      if (kr.length !== rows.length || kr.some((r, j) => canon(r.lin) !== canon(rows[j]!.lin))) {
        const j = kr.findIndex((r, j2) => canon(r.lin) !== canon(rows[j2]?.lin ?? {}))
        throw new Error(`reader.ts's rows differ from kernel.ts's at a leaf of ${goal.name}: ${kr.length} vs ${rows.length}, at ${j}: ${JSON.stringify(kr[j])} vs ${JSON.stringify(rows[j]?.lin)}; next ${JSON.stringify(kr.slice(j + 1, j + 3).map(r => r.lin))} vs ${JSON.stringify(rows.slice(j + 1, j + 3).map(r => r.lin))}`)
      }
    }
    const at = new Map<string, number>()
    rows.forEach((r, j) => { const key = canon(r.lin); if (!at.has(key)) at.set(key, j) })
    const steps: Step[] = []
    for (const s of n.steps) {
      if (s.kind !== 'input') { steps.push(s); continue }
      const j = at.get(canon(n.inputs[s.index]!))
      if (j === undefined) break
      steps.push({...s, index: j})
    }
    if (steps.length === n.steps.length && checkRefutation(rows, steps)) return noted(steps)
    // (a row a longer path reads otherwise: a hypothesis false outright there, a choice decided)
    cdclStats.resolved2++
    const fallbackRows:Constraint[]=completeWorkProfile.enabled?[]:rows
    if(completeWorkProfile.enabled)for(let i=0;i<rows.length;i++){
      startWork('unfoldRows',1,'unfold fallback row')
      fallbackRows.push(rows[i]!)
    }
    work.n += 1 + rows.length
    if (!completeWorkProfile.enabled) costs.unfoldRows += rows.length
    const fast = fallbackRows.length > 60 ? refuteFast(fallbackRows) : undefined
    if (fast?.kind === 'refuted') return noted(fast.steps)
    const out = solve(fallbackRows)
    if (out.kind === 'refuted') return noted(out.steps)
    cdclStats.unfoldWhy = 'refute'
    return undefined
  }
  return go(top)
}

// Emits a compact, topologically ordered `DagCert` directly from a CDCL resolution `Dag` (no tree unfolding) and
// verifies it through the trusted `checkDagCert` before returning.
export function emitDagCert(goal: Goal, dag: Dag, root: Path = new Map()): DagCert | undefined {
  const {nodes, top} = dag
  if (top < 0 || top >= nodes.length) return undefined

  // Iterative post-order reachability from `top` (topological order, pruning dead search branches).
  const order: number[] = []
  const state = new Uint8Array(nodes.length)
  const stack: number[] = [top]
  while (stack.length) {
    const u = stack[stack.length - 1]!
    if (state[u] === 2) { stack.pop(); continue }
    const nd = nodes[u]
    if (!nd || 'hyp' in nd) return undefined
    if ('res' in nd) {
      if (state[u] === 0) {
        state[u] = 1
        const [y, n] = nd.res
        if (y < 0 || y >= nodes.length || n < 0 || n >= nodes.length) return undefined
        if (state[y] === 1 || state[n] === 1) return undefined
        if (state[n] === 0) stack.push(n)
        if (state[y] === 0) stack.push(y)
        continue
      }
    }
    stack.pop()
    state[u] = 2
    order.push(u)
  }

  const canonLin = (lin: Lin): Lin => {
    const out: Lin = Object.create(null)
    const keys = Object.keys(lin).filter(k => lin[k] !== 0).sort()
    for (let i = 0; i < keys.length; i++) out[keys[i]!] = lin[keys[i]!]!
    return out
  }

  const remap = new Int32Array(nodes.length).fill(-1)
  const outNodes: DagCertNode[] = []
  for (let idx = 0; idx < order.length; idx++) {
    const u = order[idx]!
    const nd = nodes[u]!
    remap[u] = idx
    if ('res' in nd) {
      const yes = remap[nd.res[0]]!, no = remap[nd.res[1]]!
      if (yes < 0 || no < 0 || yes >= idx || no >= idx) return undefined
      outNodes.push({kind: 'res', yes, no, pivot: canonLin(nd.on)})
      continue
    }
    if ('hyp' in nd || nd.lits === undefined) return undefined
    const lits: DagLit[] = nd.lits.map(([lin, holds]) => ({lin: canonLin(lin), holds}))
    const leafPath: Path = new Map()
    let dup = 0
    for (const a of root.values()) { const id = canon(a.lin); leafPath.set(leafPath.has(id) ? `@${dup++}` : id, a) }
    for (const lit of lits) { const id = canon(lit.lin); leafPath.set(leafPath.has(id) ? `@${dup++}` : id, {lin: lit.lin, holds: lit.holds}) }
    const rows = leafConstraints(goal, leafPath)
    const at = new Map<string, number>()
    for (let j = 0; j < rows.length; j++) { const key = canon(rows[j]!.lin); if (!at.has(key)) at.set(key, j) }
    const mapped: Step[] = []
    for (const s of nd.steps) {
      if (s.kind !== 'input') { mapped.push(s); continue }
      const j = at.get(canon(nd.inputs[s.index]!))
      if (j === undefined) break
      mapped.push({...s, index: j})
    }
    let leafSteps: Step[] | undefined
    if (mapped.length === nd.steps.length && checkRefutation(rows, mapped)) leafSteps = mapped
    else {
      const fast = rows.length > 60 ? refuteFast(rows) : undefined
      if (fast?.kind === 'refuted' && checkRefutation(rows, fast.steps)) leafSteps = fast.steps
      else {
        const out = solve(rows)
        if (out.kind === 'refuted' && checkRefutation(rows, out.steps)) leafSteps = out.steps
      }
    }
    if (!leafSteps) return undefined
    outNodes.push({kind: 'leaf', lits, leaf: leafSteps})
  }

  const cert: DagCert = {nodes: outNodes}
  return checkDagCert(goal, cert, root) ? cert : undefined
}
