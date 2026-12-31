import {expect, test} from 'bun:test'
import {nat, proveRule, rule, when} from './dsl.ts'
import {proveLaws, proveStepLaws} from '../kernel/prove.ts'
import {check, checkLaws, checkStepLaws, leafConstraints, obligations, type Goal, type Tree} from '../kernel/kernel.ts'
import {
  PROOF_SUMMARY_SCHEMA,
  compressLawsProof,
  compressSplitTree,
  compressStepProof,
  formatCond,
  formatExpr,
  formatLaw,
  formatLinLeZero,
  summarizeGoalProof,
  summarizeProof,
} from './proof-summary.ts'

test('compressSplitTree prunes dead split branches, dead steps, duplicate inputs, and unused squares/products', () => {
  // Goal: x <= 5 and x >= 6 (already contradictory without any splits!)
  const goal: Goal = {
    name: 'direct_contra',
    hyps: [
      {op: '<=', a: {op: 'var', name: 'x'}, b: {op: 'const', value: 5}},
      {op: '<=', a: {op: 'const', value: 6}, b: {op: 'var', name: 'x'}},
    ],
  }

  // Construct a bloated ("leanslop") split tree with two useless splits, dead steps,
  // duplicate inputs, and an unused SOS square.
  const makeBloatedLeaf = (pathOffset: number): Tree => ({
    squares: [{x: 1, '1': -2}],
    leaf: [
      {kind: 'input', index: pathOffset + 0}, // x - 5 <= 0 (used)
      {kind: 'input', index: pathOffset + 0}, // duplicate input (should be deduplicated)
      {kind: 'input', index: pathOffset + 1}, // 6 - x <= 0 (used)
      {kind: 'combine', a: 0, b: 1, ma: 2, mb: 3}, // dead step!
      {kind: 'combine', a: 1, b: 2, ma: 1, mb: 1}, // 1 <= 0 (actual contradiction!)
    ],
  })

  // Depth-2 bloated tree (3 internal splits? 2 splits -> 3 leaves, 15 steps)
  const bloated: Tree = {
    split: {x: 1, '1': -3},
    yes: {
      split: {x: 1, '1': -1},
      yes: makeBloatedLeaf(2),
      no: makeBloatedLeaf(2),
    },
    no: makeBloatedLeaf(1),
  }

  // Confirm bloated tree is valid in the kernel first.
  expect(check(goal, bloated)).toBe(true)

  const compressed = compressSplitTree(goal, bloated)
  expect(compressed.checked).toBe(true)
  expect(check(goal, compressed.tree)).toBe(true)

  // Both dead splits should be eliminated, leaving a single 1-node leaf with 3 steps and 0 squares!
  expect('leaf' in compressed.tree).toBe(true)
  expect(compressed.stats.originalNodes).toBe(5)
  expect(compressed.stats.compressedNodes).toBe(1)
  expect(compressed.stats.originalLeaves).toBe(3)
  expect(compressed.stats.compressedLeaves).toBe(1)
  expect(compressed.stats.prunedBranches).toBe(2)
  expect(compressed.stats.originalSteps).toBe(15)
  expect(compressed.stats.compressedSteps).toBe(3)
  expect(compressed.stats.prunedSteps).toBe(12)
  expect(compressed.stats.prunedSquares).toBeGreaterThanOrEqual(1)
  expect(compressed.stats.nodeReductionRatio).toBe(0.8)
})

test('compressSplitTree preserves essential splits and refuses tampered/invalid trees', () => {
  // Goal: (x <= 2 or x >= 5) and x = 3 -> needs a genuine split on x <= 2!
  const goal: Goal = {
    name: 'needs_split',
    hyps: [
      {op: 'or', xs: [
        {op: '<=', a: {op: 'var', name: 'x'}, b: {op: 'const', value: 2}},
        {op: '<=', a: {op: 'const', value: 5}, b: {op: 'var', name: 'x'}},
      ]},
      {op: '=', a: {op: 'var', name: 'x'}, b: {op: 'const', value: 3}},
    ],
  }
  const baseYes = leafConstraints(goal, new Map([['1:-2,x:1', {lin: {x: 1, '1': -2}, holds: true}]]))
  const baseNo = leafConstraints(goal, new Map([['1:-2,x:1', {lin: {x: 1, '1': -2}, holds: false}]]))
  const findRow = (rows: ReturnType<typeof leafConstraints>, match: (lin: Record<string, number>) => boolean) => {
    const idx = rows.findIndex(r => match(r.lin))
    if (idx < 0) throw new Error('row not found')
    return idx
  }

  // Yes branch (x <= 2): x - 2 <= 0 and 3 - x <= 0 -> 1 <= 0
  const y0 = findRow(baseYes, l => l.x === 1 && l['1'] === -2)
  const y1 = findRow(baseYes, l => l.x === -1 && l['1'] === 3)
  // No branch (x >= 3, so second disjunct 5 - x <= 0 activates): 5 - x <= 0 and x - 3 <= 0 -> 2 <= 0
  const n0 = findRow(baseNo, l => l.x === -1 && l['1'] === 5)
  const n1 = findRow(baseNo, l => l.x === 1 && l['1'] === -3)

  const validTree: Tree = {
    split: {x: 1, '1': -2},
    yes: {leaf: [{kind: 'input', index: y0}, {kind: 'input', index: y1}, {kind: 'combine', a: 0, b: 1, ma: 1, mb: 1}]},
    no: {leaf: [{kind: 'input', index: n0}, {kind: 'input', index: n1}, {kind: 'combine', a: 0, b: 1, ma: 1, mb: 1}]},
  }
  expect(check(goal, validTree)).toBe(true)

  const res = compressSplitTree(goal, validTree)
  expect(res.checked).toBe(true)
  expect(check(goal, res.tree)).toBe(true)
  expect('split' in res.tree).toBe(true)
  expect(res.stats.compressedNodes).toBe(3)

  // Tampered tree (missing final combine step) MUST be refused (checked: false).
  const tampered: Tree = {
    split: {x: 1, '1': -2},
    yes: {leaf: [{kind: 'input', index: y0}]},
    no: validTree.no,
  }
  const badRes = compressSplitTree(goal, tampered)
  expect(badRes.checked).toBe(false)
})

test('summarizeGoalProof extracts exact Farkas multipliers, integer cuts, and concise markdown', () => {
  // Parity contradiction via Chvatal-Gomory cut: 2*x <= 1 and -2*x <= -1? No, 2*x = 1 => 2x - 1 <= 0 and 1 - 2x <= 0.
  // Cut on 2x - 1 <= 0 by g=2 gives x + ceil(-1/2)=x <= 0; cut on 1 - 2x <= 0 by g=2 gives -x + ceil(1/2) = 1 - x <= 0; sum = 1 <= 0!
  const goal: Goal = {
    name: 'parity_cut',
    hyps: [
      {op: '=', a: {op: 'mul', k: 2, a: {op: 'var', name: 'x'}}, b: {op: 'const', value: 1}},
    ],
  }
  const tree: Tree = {
    leaf: [
      {kind: 'input', index: 0}, // 2x - 1 <= 0
      {kind: 'input', index: 1}, // 1 - 2x <= 0
      {kind: 'cut', of: 0, g: 2}, // x <= 0
      {kind: 'cut', of: 1, g: 2}, // 1 - x <= 0
      {kind: 'combine', a: 2, b: 3, ma: 1, mb: 1}, // 1 <= 0
    ],
  }
  expect(check(goal, tree)).toBe(true)

  const {summary} = summarizeGoalProof(goal, tree)
  expect(summary.kernelChecked).toBe(true)
  expect(summary.leaves).toHaveLength(1)
  const leaf = summary.leaves[0]!
  expect(leaf.contradiction).toBe('1 ≤ 0')
  expect(leaf.cuts).toHaveLength(2)
  expect(leaf.cuts[0]!.divisor).toBe(2)
  expect(leaf.farkasCore).toHaveLength(2)
  expect(leaf.farkasCore.map(r => r.multiplier)).toEqual(['1/2', '1/2'])
  expect(summary.markdown).toContain('KERNEL-CHECKED')
  expect(summary.markdown).toContain('integer cut `÷ 2`')
  expect(summary.markdown).toContain('1 ≤ 0')
})

test('summarizeProof & compressLawsProof / compressStepProof produce verified reviewer-readable audits for rules', () => {
  const budget = rule('budget_cap')
    .params({cap: nat})
    .pre(({cap}) => cap.atLeast(1))
    .inputs({amt: nat})
    .assume(({amt}) => amt.atLeast(1))
    .state({spent: 0})
    .step(({cap, amt, spent}) => ({
      spent: when(spent.plus(amt).atMost(cap), spent.plus(amt), spent),
    }))
  const inv = budget.law('spent stays within cap', ({spent, cap}) => spent.atMost(cap))
  const mono = budget.stepLaw('spent never decreases', ({spent}, next) => spent.atMost(next.spent))

  // 1. Full LawsProof via proveLaws
  const lawsRes = proveLaws(budget.machine, [inv])
  expect(lawsRes.proven && lawsRes.checked && Boolean(lawsRes.proof)).toBe(true)

  const compressedLaws = compressLawsProof(budget.machine, [inv], lawsRes.proof!)
  expect(compressedLaws.checked).toBe(true)
  expect(checkLaws(budget.machine, [inv], compressedLaws.proof)).toBe(true)

  const audit = summarizeProof({
    machine: budget.machine,
    laws: [inv],
    proof: lawsRes.proof!,
    assumptions: ['lean:external-lib:PaperLib'],
  })
  expect(audit.summary.schema).toBe(PROOF_SUMMARY_SCHEMA)
  expect(audit.summary.ruleName).toBe('budget_cap')
  expect(audit.summary.kernelChecked).toBe(true)
  expect(audit.summary.invariants).toEqual([
    {name: 'spent stays within cap', kind: 'invariant', statement: 'spent ≤ cap'},
  ])
  expect(audit.summary.preconditions).toEqual(['pre: 1 ≤ cap', 'assume: 1 ≤ amt'])
  expect(audit.summary.assumptions).toContain('lean:external-lib:PaperLib')
  expect(audit.summary.totals.totalObligations).toBe(obligations(budget.machine, [inv], lawsRes.proof!.instances).length)
  expect(audit.summary.totals.totalFarkasCoreRows).toBeGreaterThan(0)
  expect(audit.summary.markdown).toContain('# Proof Audit Summary: `budget_cap` [CHECKED]')
  expect(audit.summary.markdown).toContain('spent ≤ cap')
  expect(audit.summary.markdown).toContain('Minimal Farkas Cores')

  // 2. StepProof via proveStepLaws
  const stepRes = proveStepLaws(budget.machine, [inv], [mono])
  expect(stepRes.proven && stepRes.checked && Boolean(stepRes.proof)).toBe(true)
  const compressedSteps = compressStepProof(budget.machine, [inv], [mono], stepRes.proof!)
  expect(compressedSteps.checked).toBe(true)
  expect(checkStepLaws(budget.machine, [inv], [mono], compressedSteps.proof)).toBe(true)

  const stepAudit = summarizeProof({
    machine: budget.machine,
    laws: [inv],
    stepLaws: [mono],
    proof: stepRes.proof!,
  })
  expect(stepAudit.summary.kernelChecked).toBe(true)
  expect(stepAudit.summary.invariants.some(i => i.kind === 'step-law')).toBe(true)

  // 3. Verdict with attached trees + verdict.assumes re-checks through kernel.ts;
  // a bare verdict with no certificate trees fails closed (`kernelChecked: false`).
  const verdict = proveRule(budget, [inv])
  expect(verdict.proven && verdict.checked).toBe(true)
  const bareAudit = summarizeProof({machine: budget.machine, laws: [inv], verdict})
  expect(bareAudit.summary.kernelChecked).toBe(false)

  const verdictWithTrees = {
    ...verdict,
    trees: lawsRes.proof!.trees,
    assumes: {states: 'reachable' as const, laws: ['spent <= cap']},
  }
  const verdictAudit = summarizeProof({machine: budget.machine, laws: [inv], verdict: verdictWithTrees})
  expect(verdictAudit.summary.kernelChecked).toBe(true)
  expect(verdictAudit.summary.obligations.length).toBeGreaterThan(0)
  expect(verdictAudit.summary.assumptions).toContain('verdict.assumes(reachable): spent <= cap')
})

test('plain math formatters render clean expressions, implications, inequalities, and quantifiers', () => {
  expect(formatLinLeZero({s: 1, c: 1, cap: -1})).toBe('c + s ≤ cap')
  expect(formatLinLeZero({x: -1})).toBe('x ≥ 0')
  expect(formatLinLeZero({'1': 1})).toBe('1 ≤ 0')
  expect(formatExpr({op: 'sub', a: {op: 'var', name: 'a'}, b: {op: 'const', value: 1}})).toBe('a ∸ 1')
  expect(formatCond({op: 'or', xs: [{op: 'not', x: {op: '<=', a: {op: 'var', name: 'a'}, b: {op: 'var', name: 'b'}}}, {op: '<=', a: {op: 'var', name: 'c'}, b: {op: 'var', name: 'd'}}]})).toBe('a ≤ b → c ≤ d')
  expect(formatLaw({name: 'keyed', forall: 'k', holds: {op: '<=', a: {op: 'get', map: 'M', key: {op: 'var', name: 'k'}}, b: {op: 'var', name: 'cap'}}})).toBe('∀ k, M[k] ≤ cap')
})
