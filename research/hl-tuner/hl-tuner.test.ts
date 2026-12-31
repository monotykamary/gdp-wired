import {expect, test} from 'bun:test'
import {mkdtempSync, readFileSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {
  BASELINE_PROOF_REFLEX_TABLE,
  DEFAULT_PROOF_REFLEX_TABLE,
  proofReflexTableHash,
} from '../../core/proof-reflex.ts'
import {
  ALL_FAMILIES,
  ALL_SPLITS,
  BENCHMARK_TASKS,
  assertDisjointSplits,
  splitsManifestSha256,
  tasksForSplit,
} from './splits.ts'
import {assertFitSplitOnly} from './extract-traces.ts'
import {scoreVerificationRun} from './verify.ts'
import {appendLineageRows, emitSupercomputerJobs, ingestReceipts, proposeMutations} from './tournament.ts'

test('frozen fit/dev/heldout splits are strictly disjoint and cover all 5 benchmark families', () => {
  expect(() => assertDisjointSplits(BENCHMARK_TASKS)).not.toThrow()
  const sha1 = splitsManifestSha256(BENCHMARK_TASKS)
  const sha2 = splitsManifestSha256(BENCHMARK_TASKS)
  expect(sha1).toBe(sha2)
  expect(sha1.length).toBe(64)

  for (const sp of ALL_SPLITS) {
    const list = tasksForSplit(sp)
    expect(list.length).toBeGreaterThanOrEqual(20)
    for (const fam of ALL_FAMILIES) {
      expect(list.some(t => t.family === fam)).toBe(true)
    }
    expect(list.some(t => t.expected === 'refused')).toBe(true)
  }

  // Zero-leakage refusal for duplicate ref across splits
  const leaked = [...BENCHMARK_TASKS, {...BENCHMARK_TASKS[0]!, id: 'dup-leak', split: 'heldout' as const}]
  expect(() => assertDisjointSplits(leaked)).toThrow(/data leakage/i)
})

test('extract-traces strictly refuses dev and heldout splits (Weng Appendix A.3)', () => {
  expect(() => assertFitSplitOnly('fit')).not.toThrow()
  expect(() => assertFitSplitOnly('dev')).toThrow(/ZERO-LEAKAGE/i)
  expect(() => assertFitSplitOnly('heldout')).toThrow(/ZERO-LEAKAGE/i)
})

test('proposeMutations, emitSupercomputerJobs, and SHA-256 lineage ingestion enforce soundness gating', () => {
  const props = proposeMutations(DEFAULT_PROOF_REFLEX_TABLE, 'test-s2', {seed: 123})
  expect(props.length).toBeGreaterThanOrEqual(5)
  const hashes = new Set(props.map(p => proofReflexTableHash(p.table)))
  expect(hashes.size).toBe(props.length)
  expect(hashes.has(proofReflexTableHash(DEFAULT_PROOF_REFLEX_TABLE))).toBe(false)

  const jobs = emitSupercomputerJobs({
    split: 'dev',
    policies: [{name: 'baseline', policySpec: 'baseline'}, {name: 'default', policySpec: 'default'}],
    repoRoot: process.cwd(),
  })
  expect(jobs.length).toBe(2)
  expect(jobs[0]!.cmd).toContain('verify.ts --split dev --policy "baseline"')

  const baseReceipt = scoreVerificationRun('dev', BASELINE_PROOF_REFLEX_TABLE, [
    {id: 'a', family: 'duoai', split: 'dev', expected: 'proven', proven: true, checked: true, falsePositive: false, workDelta: 1000, fullWorkDelta: 2000, wallMs: 50, foundCount: 1, status: 'ok'},
    {id: 'b', family: 'chc', split: 'dev', expected: 'refused', proven: false, checked: false, falsePositive: false, workDelta: 200, fullWorkDelta: 300, wallMs: 10, foundCount: 0, status: 'ok'},
  ], {budgetScale: 1})

  const betterReceipt = scoreVerificationRun('dev', DEFAULT_PROOF_REFLEX_TABLE, [
    {id: 'a', family: 'duoai', split: 'dev', expected: 'proven', proven: true, checked: true, falsePositive: false, workDelta: 750, fullWorkDelta: 1600, wallMs: 40, foundCount: 1, status: 'ok'},
    {id: 'b', family: 'chc', split: 'dev', expected: 'refused', proven: false, checked: false, falsePositive: false, workDelta: 200, fullWorkDelta: 300, wallMs: 10, foundCount: 0, status: 'ok'},
  ], {budgetScale: 1, baseline: baseReceipt})

  const unsoundReceipt = scoreVerificationRun('dev', props[0]!.table, [
    {id: 'a', family: 'duoai', split: 'dev', expected: 'proven', proven: true, checked: true, falsePositive: false, workDelta: 100, fullWorkDelta: 200, wallMs: 5, foundCount: 1, status: 'ok'},
    {id: 'b', family: 'chc', split: 'dev', expected: 'refused', proven: true, checked: true, falsePositive: true, workDelta: 100, fullWorkDelta: 200, wallMs: 5, foundCount: 0, status: 'false_positive'},
  ], {budgetScale: 1, baseline: baseReceipt})

  expect(unsoundReceipt.disqualified).toBe(true)

  const {rows, champion} = ingestReceipts({
    sessionId: 'unit-s1',
    generation: 1,
    baseline: baseReceipt,
    receipts: [
      {candidateId: 'default', parentId: 'baseline', mutationKind: 'prior', receipt: betterReceipt},
      {candidateId: 'unsound', parentId: 'baseline', mutationKind: 'bad', receipt: unsoundReceipt},
    ],
  })
  expect(champion?.candidateId).toBe('default')
  expect(rows.find(r => r.candidate_id === 'default')?.promoted).toBe(true)
  expect(rows.find(r => r.candidate_id === 'unsound')?.promoted).toBe(false)

  const tmp = mkdtempSync(join(tmpdir(), 'hl-tuner-'))
  const csv = join(tmp, 'lineage.csv')
  appendLineageRows(csv, rows)
  const text = readFileSync(csv, 'utf8')
  expect(text).toContain('table_sha256')
  expect(text).toContain(betterReceipt.policySha256)
})
