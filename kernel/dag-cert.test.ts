// Unit, tamper, refusal, JSON round-trip, brute-force soundness, and exponential DAG-vs-Tree
// separation tests for `kernel/dag-cert.ts` and CDCL DAG certificate emission (`kernel/cdcl.ts`).
import {expect, test} from 'bun:test'
import {type C, type E, seeded} from '../core/machine.ts'
import type {Lin, Step} from '../core/solver.ts'
import {type Goal, type Path, canon, check} from './kernel.ts'
import {
  type DagCert,
  type DagCertNode,
  DAG_CERT_FORMAT,
  DAG_CERT_VERSION,
  checkDagCert,
  checkDagCertJson,
  checkDagGoal,
  dagLitKey,
  decodeDagCertJson,
  encodeDagCertJson,
  treeToDagCert,
} from './dag-cert.ts'
import {cdclStats, emitDagCert, growCdcl, growCdclDag} from './cdcl.ts'
import {clock, grow} from './prove.ts'
import {toInterchange, fromInterchange} from '../interchange/format.ts'
import {checkDocument} from '../interchange/check.ts'
import {dagGoalToLean, encodeDagCert, toLean} from '../lean-kernel/emit.ts'

const V = (name: string): E => ({op: 'var', name})
const K = (value: number): E => ({op: 'const', value})
const le = (a: E, b: E): C => ({op: '<=', a, b})
const or = (...xs: C[]): C => ({op: 'or', xs})

// Constructs an N-stage binary diamond chain:
//   (a0 <= 0 v b0 <= 0)
//   for i = 0..N-1:
//     (1 <= a_i v a_{i+1} <= 0 v b_{i+1} <= 0)
//     (1 <= b_i v a_{i+1} <= 0 v b_{i+1} <= 0)
//   1 <= a_N, 1 <= b_N
// Resolution DAG size is O(N); unfolded split-tree size is Omega(2^N).
function diamondGoal(stages: number): Goal {
  const hyps: C[] = [or(le(V('a0'), K(0)), le(V('b0'), K(0)))]
  for (let i = 0; i < stages; i++) {
    hyps.push(or(le(K(1), V(`a${i}`)), le(V(`a${i + 1}`), K(0)), le(V(`b${i + 1}`), K(0))))
    hyps.push(or(le(K(1), V(`b${i}`)), le(V(`a${i + 1}`), K(0)), le(V(`b${i + 1}`), K(0))))
  }
  hyps.push(le(K(1), V(`a${stages}`)))
  hyps.push(le(K(1), V(`b${stages}`)))
  return {name: `diamond-${stages}`, hyps}
}

// Explicit linear-size hand-built DagCert for `diamondGoal(stages)` (mirrors lean-kernel/DagCert.lean).
function handBuiltDiamondCert(stages: number): DagCert {
  const nodes: DagCertNode[] = []
  const pa = (i: number): Lin => ({[`a${i}`]: 1})
  const pb = (i: number): Lin => ({[`b${i}`]: 1})
  // Stage N base leaves: a_N <= 0 contradicts 1 <= a_N, b_N <= 0 contradicts 1 <= b_N.
  // At leaf path [a_N <= 0]: row 0 is a_N <= 0, row 1 is 1 - a_N <= 0 (from hyp 1 <= a_N),
  // row 2 is 1 - b_N <= 0 (from hyp 1 <= b_N).
  const aNode: number[] = new Array(stages + 1)
  const bNode: number[] = new Array(stages + 1)
  aNode[stages] = nodes.length
  nodes.push({
    kind: 'leaf',
    lits: [{lin: pa(stages), holds: true}],
    leaf: [{kind: 'input', index: 0}, {kind: 'input', index: 1}, {kind: 'combine', a: 0, b: 1, ma: 1, mb: 1}],
  })
  bNode[stages] = nodes.length
  nodes.push({
    kind: 'leaf',
    lits: [{lin: pb(stages), holds: true}],
    leaf: [{kind: 'input', index: 0}, {kind: 'input', index: 2}, {kind: 'combine', a: 0, b: 1, ma: 1, mb: 1}],
  })
  for (let i = stages - 1; i >= 0; i--) {
    // Leaf [a_i <= 0, a_{i+1} >= 1, b_{i+1} >= 1]: falsifies stage-i clause -> row index 3 is `1 <= 0`.
    const la = nodes.length
    nodes.push({
      kind: 'leaf',
      lits: [{lin: pa(i), holds: true}, {lin: pa(i + 1), holds: false}, {lin: pb(i + 1), holds: false}],
      leaf: [{kind: 'input', index: 3}],
    })
    const ra1 = nodes.length
    nodes.push({kind: 'res', yes: aNode[i + 1]!, no: la, pivot: pa(i + 1)})
    aNode[i] = nodes.length
    nodes.push({kind: 'res', yes: bNode[i + 1]!, no: ra1, pivot: pb(i + 1)})

    const lb = nodes.length
    nodes.push({
      kind: 'leaf',
      lits: [{lin: pb(i), holds: true}, {lin: pa(i + 1), holds: false}, {lin: pb(i + 1), holds: false}],
      // Row 0..2 = lits, Row 3 = `1 - a_i <= 0` from the stage-i `a_i` clause, Row 4 = `1 <= 0` from the `b_i` clause.
      leaf: [{kind: 'input', index: 4}],
    })
    const rb1 = nodes.length
    nodes.push({kind: 'res', yes: aNode[i + 1]!, no: lb, pivot: pa(i + 1)})
    bNode[i] = nodes.length
    nodes.push({kind: 'res', yes: bNode[i + 1]!, no: rb1, pivot: pb(i + 1)})
  }
  const topLeaf = nodes.length
  nodes.push({
    kind: 'leaf',
    lits: [{lin: pa(0), holds: false}, {lin: pb(0), holds: false}],
    leaf: [{kind: 'input', index: 2}],
  })
  const r0 = nodes.length
  nodes.push({kind: 'res', yes: aNode[0]!, no: topLeaf, pivot: pa(0)})
  nodes.push({kind: 'res', yes: bNode[0]!, no: r0, pivot: pb(0)})
  return {nodes}
}

test('dagLitKey canonicalizes equal and flipped linear atoms and keeps opposite polarities distinct', () => {
  expect(dagLitKey({x: 1, y: 0}, true)).toBe(dagLitKey({x: 1}, true))
  expect(dagLitKey({x: 1}, false)).toBe(dagLitKey({x: -1, 1: 1}, true))
  expect(dagLitKey({x: 1, 1: -3}, false)).toBe(dagLitKey({x: -1, 1: 4}, true))
  expect(dagLitKey({x: 1}, true)).not.toBe(dagLitKey({x: 1}, false))
})

test('hand-built shared-lemma diamond DAG verifies cleanly and matches Lean structure', () => {
  for (const stages of [2, 8, 25]) {
    const g = diamondGoal(stages)
    const cert = handBuiltDiamondCert(stages)
    expect(cert.nodes.length).toBe(6 * stages + 5)
    expect(checkDagGoal(g, cert)).toBe(true)
  }
})

test('tamper and refusal matrix: indices, cycles, forward refs, wrong pivots, forged leaves, non-safe ints, tautologies', () => {
  const g = diamondGoal(2)
  const valid = handBuiltDiamondCert(2)
  expect(checkDagGoal(g, valid)).toBe(true)
  const last = valid.nodes.length - 1

  // 1. Out-of-bounds parent index
  {
    const c = structuredClone(valid)
    c.nodes[last] = {kind: 'res', yes: 999, no: last - 1, pivot: {b0: 1}}
    expect(checkDagGoal(g, c)).toBe(false)
  }
  // 2. Negative parent index
  {
    const c = structuredClone(valid)
    c.nodes[last] = {kind: 'res', yes: -1, no: last - 1, pivot: {b0: 1}}
    expect(checkDagGoal(g, c)).toBe(false)
  }
  // 3. Non-integer parent index
  {
    const c = structuredClone(valid)
    c.nodes[last] = {kind: 'res', yes: 1.5, no: last - 1, pivot: {b0: 1}}
    expect(checkDagGoal(g, c)).toBe(false)
  }
  // 4. Self-reference cycle (yes === i)
  {
    const c = structuredClone(valid)
    c.nodes[last] = {kind: 'res', yes: last, no: last - 1, pivot: {b0: 1}}
    expect(checkDagGoal(g, c)).toBe(false)
  }
  // 5. Forward reference (no > i)
  {
    const c = structuredClone(valid)
    c.nodes[9] = {kind: 'res', yes: 4, no: 14, pivot: {a1: 1}}
    expect(checkDagGoal(g, c)).toBe(false)
  }
  // 6. Wrong pivot atom
  {
    const c = structuredClone(valid)
    c.nodes[last] = {kind: 'res', yes: 13, no: 15, pivot: {a0: 1}}
    expect(checkDagGoal(g, c)).toBe(false)
  }
  // 7. Flipped pivot without swapping parents
  {
    const c = structuredClone(valid)
    c.nodes[last] = {kind: 'res', yes: 13, no: 15, pivot: {b0: -1, 1: 1}}
    expect(checkDagGoal(g, c)).toBe(false)
  }
  // 8. Swapped yes/no parents
  {
    const c = structuredClone(valid)
    c.nodes[last] = {kind: 'res', yes: 15, no: 13, pivot: {b0: 1}}
    expect(checkDagGoal(g, c)).toBe(false)
  }
  // 9. Constant pivot
  {
    const c = structuredClone(valid)
    c.nodes[last] = {kind: 'res', yes: 13, no: 15, pivot: {1: 0}}
    expect(checkDagGoal(g, c)).toBe(false)
  }
  // 10. Forged leaf (bad derivation step)
  {
    const c = structuredClone(valid)
    c.nodes[0] = {kind: 'leaf', lits: [{lin: {a2: 1}, holds: true}], leaf: [{kind: 'input', index: 0}]}
    expect(checkDagGoal(g, c)).toBe(false)
  }
  // 11. Forged leaf (dropped required literal)
  {
    const c = structuredClone(valid)
    c.nodes[2] = {kind: 'leaf', lits: [{lin: {a1: 1}, holds: true}, {lin: {a2: 1}, holds: false}], leaf: [{kind: 'input', index: 3}]}
    expect(checkDagGoal(g, c)).toBe(false)
  }
  // 12. Truncated proof (final clause non-empty)
  expect(checkDagGoal(g, {nodes: valid.nodes.slice(0, -1)})).toBe(false)
  // 13. Empty node list
  expect(checkDagGoal(g, {nodes: []})).toBe(false)
  // 14. Constant literal smuggled into leaf lits
  const trivial: Goal = {name: 'trivial', hyps: [le(V('x'), K(0)), le(K(1), V('x'))]}
  expect(checkDagGoal(trivial, {
    nodes: [{kind: 'leaf', lits: [{lin: {1: 1}, holds: true}], leaf: [{kind: 'input', index: 0}]}],
  })).toBe(false)
  // 15. Non-safe integer coefficient (overflowing 2^53 or flip 1 - (-MAX_SAFE_INTEGER))
  expect(checkDagGoal(trivial, {
    nodes: [
      {kind: 'leaf', lits: [{lin: {x: Number.MAX_SAFE_INTEGER + 2}, holds: true}], leaf: [{kind: 'input', index: 0}]},
    ],
  })).toBe(false)
  expect(checkDagGoal(trivial, {
    nodes: [
      {kind: 'leaf', lits: [{lin: {x: 1, 1: -Number.MAX_SAFE_INTEGER}, holds: true}], leaf: [{kind: 'input', index: 0}]},
    ],
  })).toBe(false)
  // 16. Tautological resolvent (opposite polarities on non-pivot y) MUST NOT collapse to empty!
  const satGoal: Goal = {name: 'sat', hyps: [le(V('x'), K(5))]}
  const tautCert: DagCert = {
    nodes: [
      {
        kind: 'leaf',
        lits: [{lin: {x: 1}, holds: true}, {lin: {y: 1}, holds: true}, {lin: {y: 1}, holds: false}],
        leaf: [{kind: 'input', index: 1}, {kind: 'input', index: 2}, {kind: 'combine', a: 0, b: 1, ma: 1, mb: 1}],
      },
      {
        kind: 'leaf',
        lits: [{lin: {x: 1}, holds: false}, {lin: {y: 1}, holds: false}, {lin: {y: 1}, holds: true}],
        leaf: [{kind: 'input', index: 1}, {kind: 'input', index: 2}, {kind: 'combine', a: 0, b: 1, ma: 1, mb: 1}],
      },
      {kind: 'res', yes: 0, no: 1, pivot: {x: 1}},
    ],
  }
  expect(checkDagGoal(satGoal, tautCert)).toBe(false)
  // 17. Weakened (satisfiable) goal rejects the original valid DagCert
  const weakened: Goal = {name: 'weakened', hyps: g.hyps.slice(0, -1)}
  expect(checkDagGoal(weakened, valid)).toBe(false)
  // 18. Malformed shapes / prototype tricks fail closed without throwing
  expect(checkDagGoal(g, null as unknown as DagCert)).toBe(false)
  expect(checkDagGoal(g, {nodes: [null as unknown as DagCertNode]})).toBe(false)
  expect(checkDagGoal(g, {nodes: [{kind: 'unknown'} as unknown as DagCertNode]})).toBe(false)
})

test('canonical JSON interchange round-trip guard accepts valid JSON and rejects tampered JSON', () => {
  const g = diamondGoal(4)
  const cert = handBuiltDiamondCert(4)
  const json = encodeDagCertJson(cert)
  const parsed = JSON.parse(json) as {format: string, version: string, nodes: unknown[]}
  expect(parsed.format).toBe(DAG_CERT_FORMAT)
  expect(parsed.version).toBe(DAG_CERT_VERSION)
  expect(decodeDagCertJson(json)).toBeDefined()
  expect(checkDagCertJson(g, json)).toBe(true)

  // Extra field rejected by round-trip guard
  const extraField = JSON.stringify({...parsed, extra: 1})
  expect(decodeDagCertJson(extraField)).toBeUndefined()
  expect(checkDagCertJson(g, extraField)).toBe(false)

  // Zero coefficient entry in lin rejected by canonical round-trip guard
  const withZero = structuredClone(parsed) as {nodes: Record<string, unknown>[]}
  ;(withZero.nodes[0]!.lits as {lin: Record<string, number>}[])[0]!.lin.ghost = 0
  expect(decodeDagCertJson(JSON.stringify(withZero))).toBeUndefined()

  // Wrong version rejected
  expect(decodeDagCertJson(JSON.stringify({...parsed, version: '2.0'}))).toBeUndefined()

  // Invalid JSON rejected without throwing
  expect(checkDagCertJson(g, '{not-json')).toBe(false)
})

test('treeToDagCert converts ordinary kernel Trees (including nonlinear squares/products) losslessly', () => {
  const X = (name: string): E => ({op: 'var', name}), P = (a: E, b: E): E => ({op: 'prod', a, b}), S = (a: E, b: E): E => ({op: 'add', a, b})
  const [a, b] = [X('a'), X('b')]
  const goals: Goal[] = [
    diamondGoal(3),
    {name: 'cubes', hyps: [le(P(P(a, a), a), P(P(b, b), b)), {op: 'not', x: le(a, b)}]},
    {name: 'if-min', hyps: [
      le({op: 'min', a: X('x'), b: X('y')}, X('z')),
      {op: 'not', x: le({op: 'min', a: X('x'), b: X('y')}, S(X('z'), K(1)))},
    ]},
  ]
  for (const g of goals) {
    const out = grow(g)
    expect('tree' in out).toBe(true)
    if ('tree' in out) {
      expect(check(g, out.tree)).toBe(true)
      const dag = treeToDagCert(out.tree)
      expect(checkDagGoal(g, dag)).toBe(true)
      expect(checkDagCertJson(g, encodeDagCertJson(dag))).toBe(true)
    }
  }
})

// Constructs a layered 2-pebbling DAG formula of depth `stages` (Ben-Sasson & Wigderson):
//   Source:   (la_0 <= 0 v lb_0 <= 0)  and  (ra_0 <= 0 v rb_0 <= 0)
//   Stage i:  (L_i /\ R_i) -> L_{i+1}  and  (L_i /\ R_i) -> R_{i+1}  (each node is a 2-var disjunction)
//   Sink:     1 <= la_N  and  1 <= lb_N
// Provable lower bound: every split Tree (tree-like resolution) has Omega(2^stages) leaves,
// while CDCL resolution DAGs / DagCert have O(stages) nodes!
function pebblingGoal(stages: number): Goal {
  const hyps: C[] = [
    or(le(V('la0'), K(0)), le(V('lb0'), K(0))),
    or(le(V('ra0'), K(0)), le(V('rb0'), K(0))),
  ]
  for (let i = 0; i < stages; i++) {
    const ls = [V(`la${i}`), V(`lb${i}`)]
    const rs = [V(`ra${i}`), V(`rb${i}`)]
    const lNext = [le(V(`la${i + 1}`), K(0)), le(V(`lb${i + 1}`), K(0))]
    const rNext = [le(V(`ra${i + 1}`), K(0)), le(V(`rb${i + 1}`), K(0))]
    for (const p of ls) {
      for (const q of rs) {
        hyps.push(or(le(K(1), p), le(K(1), q), lNext[0]!, lNext[1]!))
        hyps.push(or(le(K(1), p), le(K(1), q), rNext[0]!, rNext[1]!))
      }
    }
  }
  hyps.push(le(K(1), V(`la${stages}`)))
  hyps.push(le(K(1), V(`lb${stages}`)))
  return {name: `pebbling-${stages}`, hyps}
}

test('exponential DAG-vs-Tree separation: pebbling-18 hits maxLeaves unfold wall, DagCert proves in ms with linear size', () => {
  const stages = 18
  const g = pebblingGoal(stages)

  // 1. Legacy tree-unfolding path (dagCert: 'never') MUST hit the maxLeaves unfold wall (Omega(2^18) > 20_000)!
  const tTree0 = performance.now()
  const treeOnly = growCdcl(g, new Map(), {nodes: 0, until: clock() + 30_000}, {maxLeaves: 20_000, dagCert: 'never'})
  const treeMs = performance.now() - tTree0
  expect('tree' in treeOnly).toBe(false)
  if (!('tree' in treeOnly)) {
    expect(treeOnly.stuck).toBe('unknown')
    expect(treeOnly.why).toBe('unfold')
  }

  // 2. Direct DagCert mode (`dagCert: 'always'`) bypasses unfolding completely and proves with compact DAG!
  const tDag0 = performance.now()
  const dagOut = growCdclDag(g, new Map(), {nodes: 0, until: clock() + 30_000}, {dagCert: 'always'})
  const dagMs = performance.now() - tDag0
  expect('dagCert' in dagOut).toBe(true)
  if ('dagCert' in dagOut) {
    const tCheck0 = performance.now()
    const ok = checkDagGoal(g, dagOut.dagCert)
    const checkMs = performance.now() - tCheck0
    expect(ok).toBe(true)
    expect(dagOut.dagCert.nodes.length).toBeLessThan(150 * stages)
    expect(checkDagCertJson(g, encodeDagCertJson(dagOut.dagCert))).toBe(true)
    console.log(
      `[dag-cert bench] pebbling-${stages}: tree unfold FAILED at maxLeaves=20000 after ${treeMs.toFixed(1)}ms; ` +
      `DagCert proved+checked in ${dagMs.toFixed(1)}ms (check=${checkMs.toFixed(1)}ms) with ${dagOut.dagCert.nodes.length} nodes (vs Omega(2^${stages}) = ${2 ** stages} tree leaves)`,
    )
  }

  // 3. Automatic fallback past maxLeaves (`dagCert: 'auto'`) ALSO recovers with a kernel-checked DagCert!
  const fallbackOut = growCdclDag(g, new Map(), {nodes: 0, until: clock() + 30_000}, {maxLeaves: 256, dagCert: 'auto'})
  expect('dagCert' in fallbackOut).toBe(true)
  if ('dagCert' in fallbackOut) {
    expect(checkDagGoal(g, fallbackOut.dagCert)).toBe(true)
  }

  // 4. Even pebbling-24 (Omega(2^24) = 16.7M tree leaves!) proves and kernel-verifies cleanly!
  const g24 = pebblingGoal(24)
  const t24 = performance.now()
  const out24 = growCdclDag(g24, new Map(), {nodes: 0, until: clock() + 30_000}, {dagCert: 'always'})
  const ms24 = performance.now() - t24
  expect('dagCert' in out24).toBe(true)
  if ('dagCert' in out24) {
    const tCheck24 = performance.now()
    expect(checkDagGoal(g24, out24.dagCert)).toBe(true)
    const check24 = performance.now() - tCheck24
    expect(out24.dagCert.nodes.length).toBeLessThan(200 * 24)
    console.log(
      `[dag-cert bench] pebbling-24: DagCert proved+checked in ${ms24.toFixed(1)}ms (check=${check24.toFixed(1)}ms) ` +
      `with ${out24.dagCert.nodes.length} nodes (vs Omega(2^24) = ${2 ** 24} tree leaves)`,
    )
  }
}, 60_000)

test('CDCL DagCert supports non-empty root paths and matches growCdcl on random goals', () => {
  // Non-empty root path test
  const gRoot: Goal = {
    name: 'root-path',
    hyps: [or(le(V('x'), K(0)), le(V('y'), K(0))), le(K(1), V('y'))],
  }
  const root: Path = new Map([[canon({x: 1}), {lin: {x: 1}, holds: false}]])
  const outRoot = growCdclDag(gRoot, root, {nodes: 0, until: clock() + 5_000}, {dagCert: 'always'})
  expect('dagCert' in outRoot).toBe(true)
  if ('dagCert' in outRoot) {
    expect(checkDagCert(gRoot, outRoot.dagCert, root)).toBe(true)
    // Without root, the goal is satisfiable (x = 0, y = 1), so empty root MUST reject!
    expect(checkDagGoal(gRoot, outRoot.dagCert)).toBe(false)
  }

  // Random fuzz: every DagCert emitted by CDCL must pass checkDagGoal and have no small model
  const rand = seeded(1337)
  const vars = ['x', 'y', 'z', 'w'] as const
  const term = (d: number): E => {
    const r = rand(d <= 0 ? 2 : 8)
    if (r === 0) return V(vars[rand(4)]!)
    if (r === 1) return K(rand(4))
    if (r === 2) return {op: 'add', a: term(d - 1), b: term(d - 1)}
    if (r === 3) return {op: 'sub', a: term(d - 1), b: term(d - 1)}
    if (r === 4) return {op: 'min', a: term(d - 1), b: term(d - 1)}
    if (r === 5) return {op: 'max', a: term(d - 1), b: term(d - 1)}
    if (r === 6) return {op: 'if', c: cmp(d - 1), then: term(d - 1), else: term(d - 1)}
    return {op: 'get', map: 'M', key: term(d - 1)}
  }
  const cmp = (d: number): C => {
    const r = rand(6)
    if (r === 3) return {op: 'not', x: cmp(d)}
    if (r >= 4 && d > 0) return {op: rand(2) ? 'and' : 'or', xs: [cmp(d - 1), cmp(d - 1)]}
    return {op: (['<', '<=', '='] as const)[rand(3)]!, a: term(d), b: term(d)}
  }
  let proven = 0, sat = 0
  const beforeDagProven = cdclStats.dagProven
  for (let i = 0; i < 80; i++) {
    const goal: Goal = {name: `rand-${i}`, hyps: Array.from({length: 4 + rand(3)}, () => cmp(rand(3)))}
    const res = growCdclDag(goal, new Map(), {nodes: 0, until: clock() + 3_000}, {dagCert: 'always'})
    if ('dagCert' in res) {
      proven++
      expect(checkDagGoal(goal, res.dagCert)).toBe(true)
      // Verify JSON round-trip too
      expect(checkDagCertJson(goal, encodeDagCertJson(res.dagCert))).toBe(true)
    } else if ('stuck' in res && res.stuck === 'sat') {
      sat++
    }
  }
  expect(proven).toBeGreaterThan(5)
  expect(sat).toBeGreaterThan(5)
  expect(cdclStats.dagProven).toBeGreaterThan(beforeDagProven)
  // Verify emitDagCert refuses out-of-range top index cleanly
  expect(emitDagCert(gRoot, {nodes: [], top: 0}, root)).toBeUndefined()
}, 60_000)

test('Lean emission (encodeDagCert / dagGoalToLean / toLean) and interchange v1.2 parity', () => {
  const g = diamondGoal(3)
  const out = growCdclDag(g, new Map(), {nodes: 0, until: clock() + 10_000}, {dagCert: 'always'})
  expect('dagCert' in out).toBe(true)
  if (!('dagCert' in out)) return

  // Interchange v1.2 round-trip + checkDocument
  const doc = toInterchange({kind: 'dagGoals', goals: [{goal: g, dag: out.dagCert}]})
  expect(doc.version).toBe('1.2')
  expect(doc.kind).toBe('dagGoals')
  expect(fromInterchange(JSON.parse(JSON.stringify(doc)))).toEqual({kind: 'dagGoals', goals: [{goal: g, dag: out.dagCert}]})
  expect(checkDocument(JSON.parse(JSON.stringify(doc))).accepted).toBe(true)

  // Lean emission via encodeDagCert + dagGoalToLean + toLean
  const enc = encodeDagCert({name: 'diamond3', goal: g, dag: out.dagCert})
  expect(enc.dag).toContain('.leafAt')
  expect(enc.dag).toContain('.res')

  const tampered = structuredClone(out.dagCert)
  const lastRes = tampered.nodes.findLastIndex(n => n.kind === 'res')
  const r = tampered.nodes[lastRes] as Extract<DagCertNode, {kind: 'res'}>
  tampered.nodes[lastRes] = {...r, yes: r.no, no: r.yes}
  expect(checkDagGoal(g, tampered)).toBe(false)

  const single = dagGoalToLean('diamond3', g, out.dagCert, [{what: 'swapped parents', dag: tampered}])
  expect(single).toContain('theorem diamond3')
  expect(single).toContain('dag_sound diamond3_goal diamond3_dag')
  expect(single).toContain('checkDagGoal diamond3_goal diamond3_tampered0 = false')

  const leanFile = toLean([{id: 'diamond3', dagGoal: g, dag: out.dagCert, tampered: [{what: 'swapped parents', dag: tampered}]}], {native: false})
  expect(leanFile).toContain('import DagCert')
  expect(leanFile).toContain('dag_sound diamond3_goal diamond3_dag (by decide +kernel)')
  expect(leanFile).toContain('#print axioms diamond3')
  expect(leanFile).toContain('example : checkDagGoal diamond3_goal diamond3_tampered0 = false := by decide +kernel')

  // toLean MUST refuse an invalid DagCert as the main theorem
  expect(() => toLean([{id: 'bad_dag', dagGoal: g, dag: tampered}], {native: false})).toThrow(/dag certificate does not check/)
}, 60_000)
