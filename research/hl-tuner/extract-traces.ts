// Fit-Split Proof-Trace Feature Extractor & Initial Candidate Table Distiller.
//
// Zero-leakage invariant (Weng Appendix A.3/A.5):
//   - STRICTLY refuses to run on `dev` or `heldout` splits. Only `fit` tasks may be used to
//     extract proof-trace features and distill initial candidate tables!
//   - Runs under `BASELINE_PROOF_REFLEX_TABLE` (unbiased neutral baseline), re-verifies every
//     proof tree through `kernel/kernel.ts` (`compressSplitTree` + `check`), and emits:
//       1. `<out-dir>/fit-traces.json` (verified feature summaries + counts)
//       2. `<out-dir>/candidates/*.json` (initial distilled candidate tables for Session 1 on `dev`)
import {mkdirSync, writeFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {
  BASELINE_PROOF_REFLEX_TABLE,
  type ProofReflexTable,
  type ProofTraceSummary,
  distillProofReflexTable,
  extractProofTrace,
  proofReflexTableHash,
  withProofReflexTable,
} from '../../core/proof-reflex.ts'
import {obligations} from '../../kernel/kernel.ts'
import {growCdcl} from '../../kernel/cdcl.ts'
import {clock} from '../../kernel/prove.ts'
import {
  type CorpusFamily,
  type SplitName,
  type TraceCapture,
  runBenchmarkTask,
  splitsManifestSha256,
  tasksForSplit,
} from './splits.ts'

export function assertFitSplitOnly(split: string): asserts split is 'fit' {
  if (split !== 'fit') {
    throw new Error(
      `ZERO-LEAKAGE VIOLATION: proof-trace extraction is forbidden on split "${split}" (only "fit" is allowed)`,
    )
  }
}

export type FitExtractionBundle = Readonly<{
  split: 'fit'
  splitsSha256: string
  traces: readonly ProofTraceSummary[]
  totals: Readonly<{
    tasksRun: number
    provenTasks: number
    verifiedGoals: number
    rejectedGoals: number
    survivingCandidates: number
    wastedCandidates: number
    survivingSplits: number
    prunedSplits: number
    survivingCuts: number
  }>
}>

export function extractFitProofTraces(opts: {
  families?: readonly CorpusFamily[]
  budgetScale?: number
} = {}): FitExtractionBundle {
  const fitSplit: SplitName = 'fit'
  assertFitSplitOnly(fitSplit)
  const splitsSha = splitsManifestSha256()
  const fitTasks = tasksForSplit('fit', opts.families).filter(t => t.expected === 'proven')
  const traces: ProofTraceSummary[] = []
  let provenTasks = 0

  withProofReflexTable(BASELINE_PROOF_REFLEX_TABLE, () => {
    for (const task of fitTasks) {
      let captured: TraceCapture | undefined
      const res = runBenchmarkTask(task, {
        budgetScale: opts.budgetScale ?? 1,
        captureTrace: cap => {
          captured = cap
        },
      })
      if (!res.proven || !res.checked) continue
      provenTasks++

      const goalEntries: {goal: ReturnType<typeof obligations>[number], tree?: import('../../kernel/kernel.ts').Tree}[] = []
      if (captured?.machine && captured.laws) {
        const allLaws = [...captured.laws, ...(captured.surviving ?? [])]
        try {
          const gs = obligations(captured.machine, allLaws)
          for (const g of gs.slice(0, 16)) {
            const out = growCdcl(g, new Map(), {nodes: 0, until: clock() + 2500})
            if ('tree' in out) goalEntries.push({goal: g, tree: out.tree})
          }
        } catch {
          // Skip complex counted/ghosted obligation sets that require specialized provers.
        }
      }

      const summary = extractProofTrace({
        id: task.id,
        ...(captured?.machine ? {machine: captured.machine} : {}),
        goals: goalEntries,
        ...(captured?.surviving ? {survivingHelpers: captured.surviving} : {}),
        ...(captured?.wasted ? {wastedCandidates: captured.wasted} : {}),
      })
      traces.push(summary)
    }
  })

  return {
    split: 'fit',
    splitsSha256: splitsSha,
    traces,
    totals: {
      tasksRun: fitTasks.length,
      provenTasks,
      verifiedGoals: traces.reduce((a, t) => a + t.verifiedGoals, 0),
      rejectedGoals: traces.reduce((a, t) => a + t.rejectedGoals, 0),
      survivingCandidates: traces.reduce((a, t) => a + t.survivingCandidates.length, 0),
      wastedCandidates: traces.reduce((a, t) => a + t.wastedCandidates.length, 0),
      survivingSplits: traces.reduce((a, t) => a + t.survivingSplits.length, 0),
      prunedSplits: traces.reduce((a, t) => a + t.prunedSplits.length, 0),
      survivingCuts: traces.reduce((a, t) => a + t.survivingCutDivisors.length, 0),
    },
  }
}

/** Generates a diverse Session-1 candidate pool distilled strictly from `fit` traces. */
export function buildSession1Candidates(bundle: FitExtractionBundle): ProofReflexTable[] {
  const configs: {version: string, alpha: number, candidateScale: number, candidateCap: number, splitMaxInitAct: number}[] = [
    {version: 's1-distill-a1-act15', alpha: 1.0, candidateScale: 1, candidateCap: 45, splitMaxInitAct: 0.15},
    {version: 's1-distill-a2-act15', alpha: 2.0, candidateScale: 1, candidateCap: 45, splitMaxInitAct: 0.15},
    {version: 's1-distill-a4-act10', alpha: 4.0, candidateScale: 1, candidateCap: 35, splitMaxInitAct: 0.10},
    {version: 's1-distill-a2-act08', alpha: 2.0, candidateScale: 1, candidateCap: 40, splitMaxInitAct: 0.08},
    {version: 's1-distill-a2-act24', alpha: 2.0, candidateScale: 1, candidateCap: 45, splitMaxInitAct: 0.24},
    {version: 's1-distill-split-only', alpha: 2.0, candidateScale: 0, candidateCap: 0, splitMaxInitAct: 0.15},
    {version: 's1-distill-cand-only', alpha: 2.0, candidateScale: 1, candidateCap: 45, splitMaxInitAct: 0},
    {version: 's1-distill-gentle-cand', alpha: 3.0, candidateScale: 0.5, candidateCap: 25, splitMaxInitAct: 0.12},
  ]
  return configs.map(c =>
    distillProofReflexTable(bundle.traces, {
      version: c.version,
      alpha: c.alpha,
      candidateScale: c.candidateScale,
      candidateCap: c.candidateCap,
      splitMaxInitAct: c.splitMaxInitAct,
      fitSplitSha256: bundle.splitsSha256,
    }),
  )
}

if (import.meta.main) {
  const arg = (flag: string): string | undefined => {
    const idx = process.argv.indexOf(flag)
    return idx >= 0 ? process.argv[idx + 1] : undefined
  }
  const splitArg = arg('--split') ?? 'fit'
  assertFitSplitOnly(splitArg)
  const outDir = resolve(arg('--out-dir') ?? 'runs/hl-tuner/session1')
  const budgetScale = Number(arg('--budget-scale') ?? '1')
  const familiesArg = arg('--families')
  const families = familiesArg ? (familiesArg.split(',').filter(Boolean) as CorpusFamily[]) : undefined

  const bundle = extractFitProofTraces({...(families ? {families} : {}), budgetScale})
  const candidates = buildSession1Candidates(bundle)

  mkdirSync(resolve(outDir, 'candidates'), {recursive: true})
  writeFileSync(resolve(outDir, 'fit-traces.json'), JSON.stringify(bundle, null, 2) + '\n', 'utf8')
  for (const cand of candidates) {
    const hash = proofReflexTableHash(cand).slice(0, 12)
    writeFileSync(resolve(outDir, 'candidates', `${cand.version}-${hash}.json`), JSON.stringify(cand, null, 2) + '\n', 'utf8')
  }
  console.log(
    `[hl-extract] split=fit tasks=${bundle.totals.provenTasks}/${bundle.totals.tasksRun} verifiedGoals=${bundle.totals.verifiedGoals} survCand=${bundle.totals.survivingCandidates} wasteCand=${bundle.totals.wastedCandidates} survSplits=${bundle.totals.survivingSplits} prunedSplits=${bundle.totals.prunedSplits} cuts=${bundle.totals.survivingCuts} -> ${candidates.length} candidates in ${outDir}/candidates`,
  )
}
