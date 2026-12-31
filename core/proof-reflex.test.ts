import {createHash} from 'node:crypto'
import {expect, test} from 'bun:test'
import {
  BASELINE_PROOF_REFLEX_TABLE,
  DEFAULT_PROOF_REFLEX_TABLE,
  DEFAULT_PROTOCOL_TUNING,
  PROOF_REFLEX_SCHEMA,
  type SplitAtomKind,
  canonicalTableJson,
  classifySplitAtom,
  distillProofReflexTable,
  extractDagCertFeatures,
  extractLawCandidateFeatures,
  extractProofTrace,
  extractTreeFeatures,
  getProtocolTuning,
  parseProofReflexTable,
  proofReflexTableHash,
  scoreCandidateFeatures,
  scoreCubeCandidate,
  scoreLawCandidate,
  scoreSplitAtom,
  sha256Hex,
  withProofReflexTable,
} from './proof-reflex.ts'
import {type Goal, type Tree, check, obligations} from '../kernel/kernel.ts'
import {growCdcl, growCdclDag} from '../kernel/cdcl.ts'
import {clock} from '../kernel/prove.ts'
import {type Law, all, any, atMost, get, n, not, plus, same, times, x} from './machine.ts'
import {work} from './solver.ts'
import {inferLaws} from './infer.ts'
import {accounts, accountsLaw, bucket, bucketLaw, lease, leaseLaw, pool, poolLaw} from '../examples/infer.ts'

test('pure browser-safe sha256Hex matches node:crypto sha256 bit-for-bit', () => {
  const vectors = ['', 'abc', 'gdp-wired/proof-reflex/v1', 'λ ∀ x ≤ y ⟦0⟧', canonicalTableJson(DEFAULT_PROOF_REFLEX_TABLE)]
  for (const s of vectors) {
    const expected = createHash('sha256').update(s, 'utf8').digest('hex')
    expect(sha256Hex(s)).toBe(expected)
  }
})

test('canonical JSON round-trip and table hash stability (1:1 TS/Rust SHA-256 twin)', () => {
  const json = canonicalTableJson(DEFAULT_PROOF_REFLEX_TABLE)
  const parsed = parseProofReflexTable(json)
  expect(parsed.schema).toBe(PROOF_REFLEX_SCHEMA)
  expect(proofReflexTableHash(parsed)).toBe(proofReflexTableHash(DEFAULT_PROOF_REFLEX_TABLE))
  // Pinned cross-language SHA-256 also asserted in rust/crates/gdp-wired-discover/src/proof_reflex.rs
  expect(proofReflexTableHash(DEFAULT_PROOF_REFLEX_TABLE)).toBe(
    'bde05878c66277801e0390e3d0efdf380e1a1fd8f5e3ab2633497352357c303f',
  )
  // Baseline SHA-256 must stay immutable across generations for continuous lineage.csv compatibility.
  expect(proofReflexTableHash(BASELINE_PROOF_REFLEX_TABLE)).toBe(
    'fc3d1def353226b02f461866b77ce96e8997d5030f9e044ba9cd9c832e953065',
  )
  expect(getProtocolTuning(BASELINE_PROOF_REFLEX_TABLE)).toEqual(DEFAULT_PROTOCOL_TUNING)
  expect(parsed.protocolTuning).toEqual(DEFAULT_PROOF_REFLEX_TABLE.protocolTuning)
  expect(scoreCubeCandidate(2, 2, true, true, DEFAULT_PROOF_REFLEX_TABLE)).toBeGreaterThan(
    scoreCubeCandidate(3, 3, false, false, DEFAULT_PROOF_REFLEX_TABLE),
  )
  expect(scoreCubeCandidate(2, 2, true, true, BASELINE_PROOF_REFLEX_TABLE)).toBe(0)
  expect(scoreSplitAtom({x: 1}, [['x', 1]], false, false, BASELINE_PROOF_REFLEX_TABLE)).toBe(0)
  expect(() => parseProofReflexTable(JSON.stringify({schema: 'bogus'}))).toThrow()
})

test('extractLawCandidateFeatures classifies shapes, key arities, guards, and cut divisors', () => {
  const m = pool().machine
  const cases: [Law, string, string, string][] = [
    [{name: 'c1', holds: atMost(x('inUse'), n(10))}, 'var_le_const', 'k0', 'none'],
    [{name: 'c2', holds: atMost(x('inUse'), x('size'))}, 'var_le_param', 'k0', 'none'],
    [{name: 'c3', holds: atMost(x('released'), x('acquired'))}, 'var_le_var', 'k0', 'none'],
    [{name: 'c4', holds: atMost(plus(x('inUse'), x('released')), x('acquired'))}, 'sum2_le_var', 'k0', 'none'],
    [{name: 'c5', holds: atMost(plus(plus(x('a'), x('b')), x('c')), x('total'))}, 'sum3_plus', 'k0', 'none'],
    [{name: 'c6', holds: atMost(times(3, x('released')), x('acquired'))}, 'scaled_linear', 'k0', 'none'],
    [{name: 'c7', forall: 'k', holds: atMost(get('Expiry', x('k')), x('until'))}, 'cell_bound', 'k1', 'none'],
    [{name: 'c8', forall: 'k', holds: any(same(x('k'), x('owner')), atMost(get('Expiry', x('k')), x('now')))}, 'cell_bound', 'k1', 'key_neq'],
    [{name: 'c9', forall: 'k', holds: atMost(get('A', x('k')), get('B', x('k')))}, 'cell_relation', 'k1', 'none'],
    [{name: 'c10', forall: 'k1', keys: ['k2'], holds: not(all(same(get('H', x('k1')), n(1)), same(get('H', x('k2')), n(1))))}, 'relational_cube', 'k2', 'none'],
    [{name: 'c11', holds: same(get('mod$4', x('inUse')), n(0))}, 'mod_remainder', 'k0', 'none'],
    [{name: 'c12', holds: not(same(x('inUse'), n(9)))}, 'unreachable_mode', 'k0', 'none'],
    [{name: 'c13', holds: any(not(same(x('inUse'), n(0))), atMost(x('released'), x('acquired')))}, 'var_le_var', 'k0', 'mode_eq'],
  ]
  for (const [law, shape, arity, guard] of cases) {
    const f = extractLawCandidateFeatures(law, m)
    expect([law.name, f.shape, f.keyArity, f.guard]).toEqual([law.name, shape, arity, guard])
  }
  expect(extractLawCandidateFeatures(cases[10]![0], m).cutDivisor).toBe(4)
})

test('extractTreeFeatures and extractDagCertFeatures enforce zero-solver-trust kernel gating', () => {
  const r = pool()
  const l1 = poolLaw(r)
  const l2 = r.law('inUse + released <= acquired', ({inUse, released, acquired}) => inUse.plus(released).atMost(acquired))
  const goals = obligations(r.machine, [l1, l2])
  const stepGoal = goals.find(g => g.name.endsWith('@step'))!

  // 1. Valid CDCL tree + redundant synthetic outer split (shifting input indices by +1 for the added path atom)
  //    to verify pruned-split detection via `compressSplitTree`.
  const out = growCdcl(stepGoal, new Map(), {nodes: 0, until: clock() + 5000})
  expect('tree' in out).toBe(true)
  if (!('tree' in out)) throw new Error('expected tree')
  expect(check(stepGoal, out.tree)).toBe(true)

  const simpleGoal: Goal = {
    name: 'simple-redundant-split',
    hyps: [
      {op: '<=', a: x('a'), b: n(0)},
      {op: '<=', a: n(1), b: x('a')},
    ],
  }
  const simpleLeaf = growCdcl(simpleGoal, new Map(), {nodes: 0, until: clock() + 1000})
  expect('tree' in simpleLeaf).toBe(true)
  if (!('tree' in simpleLeaf) || !('leaf' in simpleLeaf.tree)) throw new Error('expected leaf')
  const shiftedSteps = simpleLeaf.tree.leaf.map(st => (st.kind === 'input' ? {...st, index: st.index + 1} : st))
  const redundantSplit: Tree = {split: {unused: 5, 1: -999}, yes: {leaf: shiftedSteps}, no: {leaf: shiftedSteps}}
  expect(check(simpleGoal, redundantSplit)).toBe(true)
  const tf = extractTreeFeatures(simpleGoal, redundantSplit)
  expect(tf.kernelChecked).toBe(true)
  expect(tf.compressedNodes).toBeLessThan(tf.originalNodes)
  expect(tf.prunedSplits.some(s => s.kind === 'unary_bound' && s.constBucket === 3)).toBe(true)

  // 2. Bogus / tampered proof tree MUST be refused by kernel gate.
  const bogus: Tree = {leaf: []}
  const badTf = extractTreeFeatures(stepGoal, bogus)
  expect(badTf.kernelChecked).toBe(false)
  expect(badTf.survivingSplits).toEqual([])

  // 3. Valid DagCert extraction + tampered DagCert refusal.
  const dagOut = growCdclDag(stepGoal, new Map(), {nodes: 0, until: clock() + 5000}, {dagCert: 'always'})
  expect('dagCert' in dagOut).toBe(true)
  if (!('dagCert' in dagOut)) throw new Error('expected dagCert')
  const df = extractDagCertFeatures(stepGoal, dagOut.dagCert)
  expect(df.kernelChecked).toBe(true)
  expect(df.compressedNodes).toBeGreaterThan(0)
  const badDf = extractDagCertFeatures(stepGoal, {nodes: []})
  expect(badDf.kernelChecked).toBe(false)
})

test('classifySplitAtom and scoreSplitAtom stay deterministic and strictly below VSIDS inc=1', () => {
  const atoms: {lin: Record<string, number>, isPair?: boolean, kind: SplitAtomKind}[] = [
    {lin: {x: 1}, kind: 'unary_zero'},
    {lin: {x: 1, 1: -100}, kind: 'unary_bound'},
    {lin: {a: 1, b: -1}, kind: 'binary_diff'},
    {lin: {k1: 1, k2: -1}, isPair: true, kind: 'binary_key_diff'},
    {lin: {a: 1, b: 1, 1: -5}, kind: 'binary_sum'},
    {lin: {a: 2, b: -3}, kind: 'scaled_split'},
    {lin: {'⟦0⟧': 1, x: -1}, kind: 'term_col'},
    {lin: {'M[k:1]': 1, 1: -1}, kind: 'map_cell'},
    {lin: {'a*b': 1, 1: -2}, kind: 'monomial'},
  ]
  for (const tc of atoms) {
    const f = classifySplitAtom(tc.lin, undefined, undefined, !!tc.isPair)
    expect(f.kind).toBe(tc.kind)
    const s = scoreSplitAtom(tc.lin, undefined, undefined, !!tc.isPair, DEFAULT_PROOF_REFLEX_TABLE)
    expect(s).toBeGreaterThanOrEqual(0)
    expect(s).toBeLessThanOrEqual(DEFAULT_PROOF_REFLEX_TABLE.splitMaxInitAct)
    expect(s).toBeLessThan(0.5)
  }
  const sZero = scoreSplitAtom({x: 1}, undefined, undefined, false, DEFAULT_PROOF_REFLEX_TABLE)
  const sMono = scoreSplitAtom({'a*b': 1, 1: -50}, undefined, undefined, false, DEFAULT_PROOF_REFLEX_TABLE)
  expect(sZero).toBeGreaterThan(sMono)
})

test('distillProofReflexTable learns survival-vs-waste contrast and preserves kernel soundness on inferLaws', () => {
  const r = pool()
  const law = poolLaw(r)
  let observed: {surviving: Law[], wasted: Law[]} | undefined
  const w0 = work.n
  const v = withProofReflexTable(DEFAULT_PROOF_REFLEX_TABLE, () =>
    inferLaws(r, [law], [], {
      ms: 15_000,
      wall: Infinity,
      reflexObserver: ev => { observed = ev },
    }),
  )
  const workReflex = work.n - w0
  expect(v.proven && v.checked).toBe(true)
  expect(v.found.length).toBeGreaterThan(0)
  expect(observed).toBeDefined()
  expect(observed!.surviving.length).toBeGreaterThan(0)
  expect(observed!.wasted.length).toBeGreaterThan(0)
  expect(workReflex).toBeGreaterThan(0)

  const goals = obligations(r.machine, [law, ...observed!.surviving])
  const goalEntries = goals.map(g => {
    const res = growCdcl(g, new Map(), {nodes: 0, until: clock() + 5000})
    return 'tree' in res ? {goal: g, tree: res.tree} : {goal: g}
  })
  const summary = extractProofTrace({
    id: 'pool-unit',
    machine: r.machine,
    goals: goalEntries,
    survivingHelpers: observed!.surviving,
    wastedCandidates: observed!.wasted,
  })
  expect(summary.verifiedGoals).toBe(goals.length)
  expect(summary.rejectedGoals).toBe(0)

  const distilled = distillProofReflexTable([summary], {version: 'unit-distilled', alpha: 1.5})
  expect(distilled.enabled).toBe(true)
  expect(distilled.splitMaxInitAct).toBeLessThan(0.5)
  expect(scoreLawCandidate(observed!.surviving[0]!, r.machine, distilled)).toBeGreaterThan(
    scoreCandidateFeatures({
      shape: 'scaled_linear',
      keyArity: 'k3p',
      guard: 'compound',
      termCount: 4,
      maxAbsCoef: 5,
      hasParam: false,
      hasConstOffset: true,
    }, distilled),
  )

  // Verify bucket, lease, and accounts all prove cleanly under both baseline and distilled tables.
  for (const [ruleObj, targetLaw] of [[bucket(), bucketLaw()], [lease(), leaseLaw()], [accounts(), accountsLaw()]] as const) {
    const vDist = withProofReflexTable(distilled, () => inferLaws(ruleObj as never, [targetLaw], [], {ms: 15_000, wall: Infinity}))
    expect(vDist.proven && vDist.checked).toBe(true)
  }
}, 60_000)

test('integer cut divisors are extracted from verified kernel proofs', () => {
  // 2x <= 1 and 2x >= 1 (i.e. -2x + 1 <= 0) requires an integer cut with divisor g = 2.
  const goal: Goal = {
    name: 'parity-cut-2',
    hyps: [
      {op: '<=', a: {op: 'mul', k: 2, a: x('z')}, b: n(1)},
      {op: '<=', a: n(1), b: {op: 'mul', k: 2, a: x('z')}},
    ],
  }
  const out = growCdcl(goal, new Map(), {nodes: 0, until: clock() + 5000})
  expect('tree' in out).toBe(true)
  if (!('tree' in out)) throw new Error('expected tree')
  const tf = extractTreeFeatures(goal, out.tree)
  expect(tf.kernelChecked).toBe(true)
  expect(tf.survivingCutDivisors).toContain(2)
})
