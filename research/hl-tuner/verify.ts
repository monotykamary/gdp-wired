// Standalone Zero-Trust HL Solver-Tournament Verifier & Scorer (Weng's Appendix A.3 / A.5).
//
// Usage:
//   bun research/hl-tuner/verify.ts \
//     --split <fit|dev|heldout> \
//     --policy <baseline|default|/path/to/table.json> \
//     [--baseline /path/to/baseline-receipt.json] \
//     [--families duoai,ic3syn,chc,termcomp,realworld] \
//     [--budget-scale 1.0] \
//     [--out /path/to/receipt.json]
//
// Discipline:
//   - Completely decoupled from trace extraction and mutation/search code.
//   - Enforces frozen split disjointness and pins `splitsSha256` + `policySha256`.
//   - Primary objective is STRICTLY kernel-checked `provenCount` and counted solver work (`work.n`);
//     any false positive on a negative/broken soundness-gate task immediately disqualifies the policy.
import {mkdirSync, readFileSync, writeFileSync} from 'node:fs'
import {dirname, resolve} from 'node:path'
import {
  BASELINE_PROOF_REFLEX_TABLE,
  DEFAULT_PROOF_REFLEX_TABLE,
  type ProofReflexTable,
  canonicalTableJson,
  parseProofReflexTable,
  proofReflexTableHash,
  withProofReflexTable,
} from '../../core/proof-reflex.ts'
import {
  ALL_FAMILIES,
  type CorpusFamily,
  type SplitName,
  type TaskExecutionResult,
  assertDisjointSplits,
  runBenchmarkTask,
  splitsManifestSha256,
  tasksForSplit,
} from './splits.ts'

export const VERIFY_RECEIPT_SCHEMA = 'gdp-wired/hl-verify-receipt/v1' as const

export type FamilyBreakdown = Readonly<{
  family: CorpusFamily
  positiveTotal: number
  proven: number
  refusedTotal: number
  refusedCorrect: number
  falsePositives: number
  totalWork: number
  totalFullWork: number
  totalWallMs: number
}>

export type BaselineComparison = Readonly<{
  baselinePolicySha256: string
  commonProven: number
  gainedProofs: readonly string[]
  lostProofs: readonly string[]
  commonWorkBaseline: number
  commonWorkCandidate: number
  commonWorkRatio: number
  workReductionPct: number
  geomMeanWorkRatio: number
  totalWorkBaseline: number
  totalWorkCandidate: number
}>

export type VerifyReceipt = Readonly<{
  schema: typeof VERIFY_RECEIPT_SCHEMA
  split: SplitName
  splitsSha256: string
  policyVersion: string
  policySha256: string
  policyCanonicalJson: string
  budgetScale: number
  positiveTotal: number
  provenCount: number
  refusedTotal: number
  refusedCorrect: number
  falsePositives: number
  errorCount: number
  totalWork: number
  totalFullWork: number
  totalWallMs: number
  hlScore: number
  disqualified: boolean
  byFamily: readonly FamilyBreakdown[]
  comparison?: BaselineComparison
  tasks: readonly TaskExecutionResult[]
}>

export function loadPolicyArg(policySpec: string): ProofReflexTable {
  if (policySpec === 'baseline') return BASELINE_PROOF_REFLEX_TABLE
  if (policySpec === 'default') return DEFAULT_PROOF_REFLEX_TABLE
  if (policySpec === 'env') {
    const rawEnv = process.env.GDP_PROOF_REFLEX_TABLE
    if (!rawEnv) throw new Error('--policy env requires GDP_PROOF_REFLEX_TABLE to be set')
    return parseProofReflexTable(rawEnv)
  }
  if (policySpec.trim().startsWith('{')) return parseProofReflexTable(policySpec)
  const raw = readFileSync(resolve(policySpec), 'utf8')
  return parseProofReflexTable(raw)
}

export function compareAgainstBaseline(
  tasks: readonly TaskExecutionResult[],
  baseline: VerifyReceipt,
): BaselineComparison {
  const baseById = new Map(baseline.tasks.map(t => [t.id, t]))
  let commonProven = 0
  let commonWorkBaseline = 0
  let commonWorkCandidate = 0
  let logRatioSum = 0
  let logRatioCount = 0
  const gainedProofs: string[] = []
  const lostProofs: string[] = []

  for (const t of tasks) {
    if (t.expected !== 'proven') continue
    const b = baseById.get(t.id)
    if (!b) continue
    if (t.proven && !b.proven) gainedProofs.push(t.id)
    if (!t.proven && b.proven) lostProofs.push(t.id)
    if (t.proven && b.proven) {
      commonProven++
      commonWorkBaseline += b.workDelta
      commonWorkCandidate += t.workDelta
      if (b.workDelta > 0 && t.workDelta > 0) {
        logRatioSum += Math.log(t.workDelta / b.workDelta)
        logRatioCount++
      }
    }
  }

  const commonWorkRatio = commonWorkBaseline > 0 ? commonWorkCandidate / commonWorkBaseline : 1
  const geomMeanWorkRatio = logRatioCount > 0 ? Math.exp(logRatioSum / logRatioCount) : 1
  const workReductionPct = (1 - commonWorkRatio) * 100
  const totalWorkCandidate = tasks.reduce((acc, t) => acc + t.workDelta, 0)

  return {
    baselinePolicySha256: baseline.policySha256,
    commonProven,
    gainedProofs,
    lostProofs,
    commonWorkBaseline,
    commonWorkCandidate,
    commonWorkRatio: Math.round(commonWorkRatio * 10_000) / 10_000,
    workReductionPct: Math.round(workReductionPct * 100) / 100,
    geomMeanWorkRatio: Math.round(geomMeanWorkRatio * 10_000) / 10_000,
    totalWorkBaseline: baseline.totalWork,
    totalWorkCandidate,
  }
}

export function scoreVerificationRun(
  split: SplitName,
  table: ProofReflexTable,
  tasks: readonly TaskExecutionResult[],
  opts: {budgetScale: number, baseline?: VerifyReceipt},
): VerifyReceipt {
  const splitsSha = splitsManifestSha256()
  const positiveTasks = tasks.filter(t => t.expected === 'proven')
  const refusedTasks = tasks.filter(t => t.expected === 'refused')
  const provenCount = positiveTasks.filter(t => t.proven && t.checked).length
  const refusedCorrect = refusedTasks.filter(t => !t.proven).length
  const falsePositives = tasks.filter(t => t.falsePositive).length
  const errorCount = tasks.filter(t => t.status === 'error').length
  const totalWork = tasks.reduce((acc, t) => acc + t.workDelta, 0)
  const totalFullWork = tasks.reduce((acc, t) => acc + t.fullWorkDelta, 0)
  const totalWallMs = tasks.reduce((acc, t) => acc + t.wallMs, 0)

  const byFamily: FamilyBreakdown[] = ALL_FAMILIES.map(family => {
    const fTasks = tasks.filter(t => t.family === family)
    const fPos = fTasks.filter(t => t.expected === 'proven')
    const fRef = fTasks.filter(t => t.expected === 'refused')
    return {
      family,
      positiveTotal: fPos.length,
      proven: fPos.filter(t => t.proven && t.checked).length,
      refusedTotal: fRef.length,
      refusedCorrect: fRef.filter(t => !t.proven).length,
      falsePositives: fTasks.filter(t => t.falsePositive).length,
      totalWork: fTasks.reduce((acc, t) => acc + t.workDelta, 0),
      totalFullWork: fTasks.reduce((acc, t) => acc + t.fullWorkDelta, 0),
      totalWallMs: fTasks.reduce((acc, t) => acc + t.wallMs, 0),
    }
  })

  const comparison = opts.baseline ? compareAgainstBaseline(tasks, opts.baseline) : undefined
  const workRatioTerm = comparison ? comparison.commonWorkRatio * 100 : 100
  const disqualified = falsePositives > 0
  // Lexicographic HL score: zero false positives >> proven count >> lower counted work.n
  // (baseline has workRatioTerm = 100, so any candidate with commonWorkRatio < 1.0 strictly beats baseline).
  const hlScore = Math.round(
    (provenCount * 1000 - falsePositives * 1_000_000 - workRatioTerm) * 1000,
  ) / 1000

  return {
    schema: VERIFY_RECEIPT_SCHEMA,
    split,
    splitsSha256: splitsSha,
    policyVersion: table.version,
    policySha256: proofReflexTableHash(table),
    policyCanonicalJson: canonicalTableJson(table),
    budgetScale: opts.budgetScale,
    positiveTotal: positiveTasks.length,
    provenCount,
    refusedTotal: refusedTasks.length,
    refusedCorrect,
    falsePositives,
    errorCount,
    totalWork,
    totalFullWork,
    totalWallMs,
    hlScore,
    disqualified,
    byFamily,
    ...(comparison ? {comparison} : {}),
    tasks,
  }
}

export function verifySplit(
  split: SplitName,
  table: ProofReflexTable,
  opts: {families?: readonly CorpusFamily[], budgetScale?: number, baseline?: VerifyReceipt} = {},
): VerifyReceipt {
  assertDisjointSplits()
  const budgetScale = opts.budgetScale ?? 1
  const list = tasksForSplit(split, opts.families)
  const results: TaskExecutionResult[] = withProofReflexTable(table, () =>
    list.map(task => runBenchmarkTask(task, {budgetScale})),
  )
  return scoreVerificationRun(split, table, results, {
    budgetScale,
    ...(opts.baseline ? {baseline: opts.baseline} : {}),
  })
}

export function formatReceiptSummary(r: VerifyReceipt): string {
  const lines = [
    `[hl-verify] split=${r.split} policy=${r.policyVersion} sha256=${r.policySha256.slice(0, 12)}`,
    `  proven: ${r.provenCount}/${r.positiveTotal} | soundness refused: ${r.refusedCorrect}/${r.refusedTotal} | falsePositives: ${r.falsePositives} | errors: ${r.errorCount}`,
    `  counted work.n: ${r.totalWork} | fullWork: ${r.totalFullWork} | wallMs: ${r.totalWallMs} | hlScore: ${r.hlScore}`,
  ]
  if (r.comparison) {
    lines.push(
      `  vs baseline (${r.comparison.baselinePolicySha256.slice(0, 12)}): common=${r.comparison.commonProven} workRatio=${r.comparison.commonWorkRatio} (${r.comparison.workReductionPct >= 0 ? '-' : '+'}${Math.abs(r.comparison.workReductionPct)}%) geomRatio=${r.comparison.geomMeanWorkRatio} gained=[${r.comparison.gainedProofs.join(',')}] lost=[${r.comparison.lostProofs.join(',')}]`,
    )
  }
  for (const fb of r.byFamily) {
    if (fb.positiveTotal + fb.refusedTotal === 0) continue
    lines.push(
      `    ${fb.family.padEnd(10)} proven=${fb.proven}/${fb.positiveTotal} refused=${fb.refusedCorrect}/${fb.refusedTotal} work=${fb.totalWork} full=${fb.totalFullWork}`,
    )
  }
  return lines.join('\n')
}

if (import.meta.main) {
  const arg = (flag: string): string | undefined => {
    const idx = process.argv.indexOf(flag)
    return idx >= 0 ? process.argv[idx + 1] : undefined
  }
  const splitArg = (arg('--split') ?? 'dev') as SplitName
  if (splitArg !== 'fit' && splitArg !== 'dev' && splitArg !== 'heldout') {
    throw new Error(`--split must be fit, dev, or heldout (got ${String(splitArg)})`)
  }
  const policyArg = arg('--policy') ?? 'default'
  const outArg = arg('--out')
  const baselineArg = arg('--baseline')
  const familiesArg = arg('--families')
  const budgetScale = Number(arg('--budget-scale') ?? '1')

  const table = loadPolicyArg(policyArg)
  const baseline = baselineArg ? (JSON.parse(readFileSync(resolve(baselineArg), 'utf8')) as VerifyReceipt) : undefined
  const families = familiesArg
    ? (familiesArg.split(',').filter(Boolean) as CorpusFamily[])
    : undefined

  const receipt = verifySplit(splitArg, table, {
    ...(families ? {families} : {}),
    budgetScale,
    ...(baseline ? {baseline} : {}),
  })

  if (outArg) {
    const target = resolve(outArg)
    mkdirSync(dirname(target), {recursive: true})
    writeFileSync(target, JSON.stringify(receipt, null, 2) + '\n', 'utf8')
  }
  console.log(formatReceiptSummary(receipt))
  if (receipt.disqualified) {
    console.error(`FATAL: policy ${receipt.policyVersion} produced ${receipt.falsePositives} false positive(s)!`)
    process.exit(2)
  }
}
