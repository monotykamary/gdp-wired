// Multi-Session HL Solver-Tournament Orchestrator (`research/hl-tuner/tournament.ts`).
//
// Subcommands:
//   propose     Generate deterministic heuristic mutations from a parent champion table.
//   emit-jobs   Emit a `supercomputer` `jobs.json` batch running standalone `verify.ts` per candidate.
//   ingest      Ingest finished `supercomputer` receipts into SHA-256 tracked `lineage.csv` and select dev champion.
//   report      Render a dev + held-out verification summary comparing baseline vs promoted champion.
import {existsSync, mkdirSync, readdirSync, readFileSync, writeFileSync} from 'node:fs'
import {basename, dirname, relative, resolve} from 'node:path'
import {
  COMPARISON_SHAPES,
  DEFAULT_PROTOCOL_TUNING,
  GUARD_TEMPLATES,
  KEY_ARITY_BUCKETS,
  type ProofReflexTable,
  type ProtocolTuning,
  SPLIT_ATOM_KINDS,
  canonicalTableJson,
  parseProofReflexTable,
  proofReflexTableHash,
} from '../../core/proof-reflex.ts'
import {seeded} from '../../core/machine.ts'
import {type SplitName, splitsManifestSha256} from './splits.ts'
import {type VerifyReceipt, compareAgainstBaseline} from './verify.ts'

export const LINEAGE_HEADER = [
  'session_id',
  'generation',
  'candidate_id',
  'parent_id',
  'table_sha256',
  'splits_sha256',
  'split',
  'mutation_kind',
  'proven',
  'positive_total',
  'refused_ok',
  'false_positives',
  'total_work',
  'common_work_ratio',
  'geom_work_ratio',
  'hl_score',
  'promoted',
  'notes',
].join(',')

export type LineageRow = Readonly<{
  session_id: string
  generation: number
  candidate_id: string
  parent_id: string
  table_sha256: string
  splits_sha256: string
  split: SplitName
  mutation_kind: string
  proven: number
  positive_total: number
  refused_ok: number
  false_positives: number
  total_work: number
  common_work_ratio: number
  geom_work_ratio: number
  hl_score: number
  promoted: boolean
  notes: string
}>

export type ProposedCandidate = Readonly<{
  mutationKind: string
  parentId: string
  table: ProofReflexTable
}>

function csvEscape(s: string): string {
  return /[",\n]/.test(s) ? `"${s.replaceAll('"', '""')}"` : s
}

export function formatLineageRow(r: LineageRow): string {
  return [
    r.session_id,
    String(r.generation),
    r.candidate_id,
    r.parent_id,
    r.table_sha256,
    r.splits_sha256,
    r.split,
    r.mutation_kind,
    String(r.proven),
    String(r.positive_total),
    String(r.refused_ok),
    String(r.false_positives),
    String(r.total_work),
    String(r.common_work_ratio),
    String(r.geom_work_ratio),
    String(r.hl_score),
    r.promoted ? '1' : '0',
    r.notes,
  ].map(csvEscape).join(',')
}

export function appendLineageRows(csvPath: string, rows: readonly LineageRow[]): void {
  mkdirSync(dirname(csvPath), {recursive: true})
  const exists = existsSync(csvPath) && readFileSync(csvPath, 'utf8').trim().length > 0
  const prefix = exists ? readFileSync(csvPath, 'utf8').trimEnd() + '\n' : LINEAGE_HEADER + '\n'
  const body = rows.map(formatLineageRow).join('\n') + '\n'
  writeFileSync(csvPath, prefix + body, 'utf8')
}

function clamp(v: number, lo: number, hi: number): number {
  return Math.max(lo, Math.min(hi, v))
}

/** Deterministic code-level heuristic mutation operators for multi-session HL tournaments. */
export function proposeMutations(
  parent: ProofReflexTable,
  sessionTag: string,
  opts: {seed?: number, secondParent?: ProofReflexTable} = {},
): ProposedCandidate[] {
  const rand = seeded(opts.seed ?? 701)
  const parentId = `${parent.version}@${proofReflexTableHash(parent).slice(0, 8)}`
  const out: ProposedCandidate[] = []

  // 1. L1-sparsified compact zero-token table (prunes weak weights |w| <= 3 to 0 — Weng's simplicity bias)
  {
    const prune = (w: number, thr = 3) => (Math.abs(w) <= thr ? 0 : w)
    const sparse: ProofReflexTable = {
      ...parent,
      version: `${sessionTag}-sparse`,
      shapeWeights: Object.fromEntries(COMPARISON_SHAPES.map(k => [k, prune(parent.shapeWeights[k])])) as ProofReflexTable['shapeWeights'],
      keyArityWeights: Object.fromEntries(KEY_ARITY_BUCKETS.map(k => [k, prune(parent.keyArityWeights[k], 2)])) as ProofReflexTable['keyArityWeights'],
      guardWeights: Object.fromEntries(GUARD_TEMPLATES.map(k => [k, prune(parent.guardWeights[k], 2)])) as ProofReflexTable['guardWeights'],
    }
    out.push({mutationKind: 'sparsify_l1', parentId, table: sparse})
  }

  // 2. Lower CDCL initial split activity (more conservative VSIDS tie-break)
  {
    const lowAct = Math.round(clamp(parent.splitMaxInitAct * 0.6, 0.04, 0.35) * 1000) / 1000
    out.push({
      mutationKind: 'scale_split_act_down',
      parentId,
      table: {...parent, version: `${sessionTag}-act-lo`, splitMaxInitAct: lowAct},
    })
  }

  // 3. Higher CDCL initial split activity (stronger initial split preference, still < 0.35 << inc=1.0)
  {
    const hiAct = Math.round(clamp(Math.max(0.08, parent.splitMaxInitAct * 1.45), 0.08, 0.32) * 1000) / 1000
    out.push({
      mutationKind: 'scale_split_act_up',
      parentId,
      table: {...parent, version: `${sessionTag}-act-hi`, splitMaxInitAct: hiAct},
    })
  }

  // 4. Coordinate perturbation on top split-atom priorities (unary_zero, binary_key_diff, binary_diff, map_cell)
  {
    const sw = {...parent.splitKindWeights}
    const keys = ['unary_zero', 'binary_key_diff', 'binary_diff', 'map_cell', 'term_col'] as const
    for (const k of keys) {
      const delta = (rand(3) - 1) * 4
      sw[k] = clamp(sw[k] + delta, 0, 32)
    }
    out.push({
      mutationKind: 'perturb_split_weights',
      parentId,
      table: {...parent, version: `${sessionTag}-split-mut`, splitKindWeights: sw},
    })
  }

  // 5. Coordinate perturbation on candidate comparison shapes & guard templates
  {
    const sh = {...parent.shapeWeights}
    const gw = {...parent.guardWeights}
    for (const k of COMPARISON_SHAPES) {
      if (rand(3) === 0) sh[k] = clamp(sh[k] + (rand(2) === 0 ? 4 : -4), -24, 24)
    }
    for (const k of GUARD_TEMPLATES) {
      if (rand(2) === 0) gw[k] = clamp(gw[k] + (rand(2) === 0 ? 3 : -3), -16, 16)
    }
    out.push({
      mutationKind: 'perturb_cand_weights',
      parentId,
      table: {...parent, version: `${sessionTag}-cand-mut`, shapeWeights: sh, guardWeights: gw},
    })
  }

  // 6. Stronger key-diff / zero-guard emphasis for protocol & relational CDCL goals
  {
    const sw = {
      ...parent.splitKindWeights,
      unary_zero: clamp(parent.splitKindWeights.unary_zero + 4, 0, 32),
      binary_key_diff: clamp(parent.splitKindWeights.binary_key_diff + 6, 0, 32),
      binary_diff: clamp(parent.splitKindWeights.binary_diff + 3, 0, 32),
      term_col: clamp(parent.splitKindWeights.term_col - 3, 0, 32),
      monomial: 0,
    }
    out.push({
      mutationKind: 'emphasize_key_zero_splits',
      parentId,
      table: {...parent, version: `${sessionTag}-keyzero`, splitKindWeights: sw},
    })
  }

  // 7. Protocol & relational engine budget/routing mutation (multi-key Houdini, vacuous-join exit, cube/arity weights)
  {
    const pt0: ProtocolTuning = parent.protocolTuning ?? DEFAULT_PROTOCOL_TUNING
    const round3 = (v: number) => Math.round(v * 1000) / 1000
    const pt: ProtocolTuning = {
      houdiniMultiKeyShare: round3(clamp(pt0.houdiniMultiKeyShare <= 0.12 ? pt0.houdiniMultiKeyShare * (rand(2) === 0 ? 0.75 : 1.3) : 0.04, 0.02, 0.15)),
      engineJoinShare: round3(clamp(pt0.engineJoinShare >= 0.55 ? 0.4 : pt0.engineJoinShare + (rand(3) - 1) * 0.08, 0.2, 0.6)),
      joinMaxVacuousDrops: clamp(pt0.joinMaxVacuousDrops === 0 ? 3 : pt0.joinMaxVacuousDrops + (rand(3) - 1), 2, 6),
      tdQueryRatio: round3(clamp(pt0.tdQueryRatio + (rand(3) - 1) * 0.025, 0.08, 0.2)),
      tdMaxPool: clamp(pt0.tdMaxPool + (rand(3) - 1) * 16, 48, 96),
      cdclTierMargin: round3(clamp(pt0.cdclTierMargin + (rand(3) - 1) * 0.05, 0.1, 0.45)),
      cubeNearCallerBonus: clamp(pt0.cubeNearCallerBonus + (rand(3) - 1) * 2, 2, 12),
      cubeMapReadBonus: clamp(pt0.cubeMapReadBonus + (rand(3) - 1) * 2, 1, 8),
    }
    const sh = {...parent.shapeWeights, relational_cube: clamp((parent.shapeWeights.relational_cube || 6) + (rand(3) - 1) * 2, 0, 18)}
    const ka = {
      ...parent.keyArityWeights,
      k1: clamp(parent.keyArityWeights.k1 + (rand(2) ? 2 : 0), -8, 12),
      k2: clamp(parent.keyArityWeights.k2 + (rand(2) ? 4 : 2), -8, 12),
      k3p: clamp(parent.keyArityWeights.k3p - (rand(2) ? 2 : 0), -8, 12),
    }
    const ct = {
      ...parent.candidateTuning,
      cubeLen2Bonus: clamp((parent.candidateTuning.cubeLen2Bonus || 4) + (rand(3) - 1) * 2, 0, 14),
      cubeLen3Penalty: clamp((parent.candidateTuning.cubeLen3Penalty || 2) + (rand(3) - 1), 0, 10),
    }
    out.push({
      mutationKind: 'perturb_protocol_tuning',
      parentId,
      table: {...parent, version: `${sessionTag}-proto-mut`, shapeWeights: sh, keyArityWeights: ka, candidateTuning: ct, protocolTuning: pt},
    })
  }

  // 8. Optional crossover with second dev parent
  if (opts.secondParent) {
    const p2 = opts.secondParent
    const avgInt = (a: number, b: number) => Math.round((a + b) / 2)
    const avg3 = (a: number, b: number) => Math.round(((a + b) / 2) * 1000) / 1000
    const hasPt = Boolean(parent.protocolTuning || p2.protocolTuning)
    const pt1 = parent.protocolTuning ?? DEFAULT_PROTOCOL_TUNING
    const pt2 = p2.protocolTuning ?? DEFAULT_PROTOCOL_TUNING
    const crossPt: ProtocolTuning | undefined = hasPt
      ? {
          houdiniMultiKeyShare: avg3(pt1.houdiniMultiKeyShare, pt2.houdiniMultiKeyShare),
          engineJoinShare: avg3(pt1.engineJoinShare, pt2.engineJoinShare),
          joinMaxVacuousDrops: avgInt(pt1.joinMaxVacuousDrops, pt2.joinMaxVacuousDrops),
          tdQueryRatio: avg3(pt1.tdQueryRatio, pt2.tdQueryRatio),
          tdMaxPool: avgInt(pt1.tdMaxPool, pt2.tdMaxPool),
          cdclTierMargin: avg3(pt1.cdclTierMargin, pt2.cdclTierMargin),
          cubeNearCallerBonus: avgInt(pt1.cubeNearCallerBonus, pt2.cubeNearCallerBonus),
          cubeMapReadBonus: avgInt(pt1.cubeMapReadBonus, pt2.cubeMapReadBonus),
        }
      : undefined
    const cross: ProofReflexTable = {
      ...parent,
      version: `${sessionTag}-cross`,
      candidateScale: Math.round(((parent.candidateScale + p2.candidateScale) / 2) * 100) / 100,
      candidateCap: avgInt(parent.candidateCap, p2.candidateCap),
      splitMaxInitAct: Math.round(((parent.splitMaxInitAct + p2.splitMaxInitAct) / 2) * 1000) / 1000,
      shapeWeights: Object.fromEntries(COMPARISON_SHAPES.map(k => [k, avgInt(parent.shapeWeights[k], p2.shapeWeights[k])])) as ProofReflexTable['shapeWeights'],
      keyArityWeights: Object.fromEntries(KEY_ARITY_BUCKETS.map(k => [k, avgInt(parent.keyArityWeights[k], p2.keyArityWeights[k])])) as ProofReflexTable['keyArityWeights'],
      guardWeights: Object.fromEntries(GUARD_TEMPLATES.map(k => [k, avgInt(parent.guardWeights[k], p2.guardWeights[k])])) as ProofReflexTable['guardWeights'],
      splitKindWeights: Object.fromEntries(SPLIT_ATOM_KINDS.map(k => [k, avgInt(parent.splitKindWeights[k], p2.splitKindWeights[k])])) as ProofReflexTable['splitKindWeights'],
      ...(crossPt ? {protocolTuning: crossPt} : {}),
    }
    out.push({mutationKind: 'crossover', parentId, table: cross})
  }

  // Deduplicate by SHA-256 against parent and each other
  const seen = new Set<string>([proofReflexTableHash(parent)])
  return out.filter(item => {
    const h = proofReflexTableHash(item.table)
    if (seen.has(h)) return false
    seen.add(h)
    return true
  })
}

export type SupercomputerJob = Readonly<{
  name: string
  cmd: string
  cpu: number
  memory: number
  timeout: number
  env?: Readonly<Record<string, string>>
}>

export function emitSupercomputerJobs(opts: {
  split: SplitName
  policies: readonly {name: string, policySpec: string}[]
  budgetScale?: number
  repoRoot: string
}): SupercomputerJob[] {
  const pathPrefix = 'export PATH="$HOME/.bun/bin:$HOME/.cargo/bin:$HOME/.elan/bin:/opt/node/bin:/usr/local/bin:$PATH"; command -v bun >/dev/null || (curl -fsSL https://github.com/oven-sh/bun/releases/download/bun-v1.5.0/bun-linux-x64.zip -o /tmp/bun-$$.zip && python3 -c "import zipfile; zipfile.ZipFile(\'/tmp/bun-$$.zip\').extractall(\'/tmp/bun-$$\')" && mkdir -p "$HOME/.bun/bin" && mv -f /tmp/bun-$$/bun-linux-x64/bun "$HOME/.bun/bin/bun" && chmod +x "$HOME/.bun/bin/bun")'
  const scaleArg = opts.budgetScale && opts.budgetScale !== 1 ? ` --budget-scale ${opts.budgetScale}` : ''
  return opts.policies.map(p => {
    if (p.policySpec === 'baseline' || p.policySpec === 'default') {
      return {
        name: p.name.replace(/[^a-zA-Z0-9._-]/g, '_'),
        cmd: `${pathPrefix}; bun install --frozen-lockfile && bun research/hl-tuner/verify.ts --split ${opts.split} --policy "${p.policySpec}"${scaleArg} --out "$SUPERCOMPUTER_OUTPUT_DIR/receipt.json"`,
        cpu: 2,
        memory: 4096,
        timeout: 900,
      }
    }
    const table = parseProofReflexTable(readFileSync(resolve(p.policySpec), 'utf8'))
    return {
      name: p.name.replace(/[^a-zA-Z0-9._-]/g, '_'),
      cmd: `${pathPrefix}; bun install --frozen-lockfile && bun research/hl-tuner/verify.ts --split ${opts.split} --policy env${scaleArg} --out "$SUPERCOMPUTER_OUTPUT_DIR/receipt.json"`,
      cpu: 2,
      memory: 4096,
      timeout: 900,
      env: {GDP_PROOF_REFLEX_TABLE: canonicalTableJson(table)},
    }
  })
}

export function ingestReceipts(opts: {
  sessionId: string
  generation: number
  receipts: readonly {candidateId: string, parentId: string, mutationKind: string, receipt: VerifyReceipt}[]
  baseline: VerifyReceipt
  currentBestScore?: number
}): {rows: LineageRow[], champion?: {candidateId: string, receipt: VerifyReceipt, score: number}} {
  const expectedSplitsSha = splitsManifestSha256()
  let bestScore = opts.currentBestScore ?? opts.baseline.hlScore
  let champion: {candidateId: string, receipt: VerifyReceipt, score: number} | undefined
  const scored = opts.receipts.map(item => {
    if (item.receipt.splitsSha256 !== expectedSplitsSha) {
      throw new Error(`splitsSha256 mismatch on ${item.candidateId}: got ${item.receipt.splitsSha256}, expected ${expectedSplitsSha}`)
    }
    const cmp = compareAgainstBaseline(item.receipt.tasks, opts.baseline)
    const hlScore = Math.round(
      (item.receipt.provenCount * 1000 - item.receipt.falsePositives * 1_000_000 - cmp.commonWorkRatio * 100) * 1000,
    ) / 1000
    return {...item, cmp, hlScore}
  })

  // Find strictly best eligible (0 false positives, 0 lost proofs vs baseline, improved hlScore)
  const eligible = scored
    .filter(s => s.receipt.falsePositives === 0 && s.cmp.lostProofs.length === 0)
    .sort((a, b) => b.hlScore - a.hlScore)

  const winner = eligible[0]
  const promotedId = winner && winner.hlScore > bestScore ? winner.candidateId : undefined
  if (winner && promotedId) {
    bestScore = winner.hlScore
    champion = {candidateId: winner.candidateId, receipt: winner.receipt, score: winner.hlScore}
  }

  const rows: LineageRow[] = scored.map(s => ({
    session_id: opts.sessionId,
    generation: opts.generation,
    candidate_id: s.candidateId,
    parent_id: s.parentId,
    table_sha256: s.receipt.policySha256,
    splits_sha256: s.receipt.splitsSha256,
    split: s.receipt.split,
    mutation_kind: s.mutationKind,
    proven: s.receipt.provenCount,
    positive_total: s.receipt.positiveTotal,
    refused_ok: s.receipt.refusedCorrect,
    false_positives: s.receipt.falsePositives,
    total_work: s.receipt.totalWork,
    common_work_ratio: s.cmp.commonWorkRatio,
    geom_work_ratio: s.cmp.geomMeanWorkRatio,
    hl_score: s.hlScore,
    promoted: s.candidateId === promotedId,
    notes: `gained=${s.cmp.gainedProofs.length} lost=${s.cmp.lostProofs.length} red=${s.cmp.workReductionPct}%`,
  }))

  return {rows, ...(champion ? {champion} : {})}
}

if (import.meta.main) {
  const cmd = process.argv[2]
  const arg = (flag: string): string | undefined => {
    const idx = process.argv.indexOf(flag)
    return idx >= 0 ? process.argv[idx + 1] : undefined
  }
  const repoRoot = process.cwd()

  if (cmd === 'propose') {
    const parentPath = resolve(arg('--parent')!)
    const sessionTag = arg('--session') ?? 's2'
    const outDir = resolve(arg('--out-dir')!)
    const seed = Number(arg('--seed') ?? '701')
    const secondPath = arg('--second-parent')
    const parent = parseProofReflexTable(readFileSync(parentPath, 'utf8'))
    const secondParent = secondPath ? parseProofReflexTable(readFileSync(resolve(secondPath), 'utf8')) : undefined
    const props = proposeMutations(parent, sessionTag, {seed, ...(secondParent ? {secondParent} : {})})
    mkdirSync(outDir, {recursive: true})
    const manifest = []
    for (const p of props) {
      const hash = proofReflexTableHash(p.table).slice(0, 12)
      const file = resolve(outDir, `${p.table.version}-${hash}.json`)
      writeFileSync(file, JSON.stringify(p.table, null, 2) + '\n', 'utf8')
      manifest.push({
        candidateId: p.table.version,
        parentId: p.parentId,
        mutationKind: p.mutationKind,
        sha256: proofReflexTableHash(p.table),
        file: relative(repoRoot, file),
      })
    }
    writeFileSync(resolve(outDir, 'manifest.json'), JSON.stringify(manifest, null, 2) + '\n', 'utf8')
    console.log(`[hl-propose] wrote ${props.length} mutations from ${parent.version} to ${outDir}`)
  } else if (cmd === 'emit-jobs') {
    const split = (arg('--split') ?? 'dev') as SplitName
    const candDir = arg('--candidates-dir')
    const outJobs = resolve(arg('--out-jobs')!)
    const includeBaseline = process.argv.includes('--include-baseline')
    const budgetScale = Number(arg('--budget-scale') ?? '1')
    const policies: {name: string, policySpec: string}[] = []
    if (includeBaseline) policies.push({name: `baseline-${split}`, policySpec: 'baseline'})
    if (candDir) {
      const files = readdirSync(resolve(candDir)).filter(f => f.endsWith('.json') && f !== 'manifest.json').sort()
      for (const f of files) {
        policies.push({name: `${split}-${basename(f, '.json')}`, policySpec: resolve(candDir, f)})
      }
    }
    const jobs = emitSupercomputerJobs({split, policies, budgetScale, repoRoot})
    mkdirSync(dirname(outJobs), {recursive: true})
    writeFileSync(outJobs, JSON.stringify(jobs, null, 2) + '\n', 'utf8')
    console.log(`[hl-jobs] wrote ${jobs.length} supercomputer jobs for split=${split} -> ${outJobs}`)
  } else if (cmd === 'ingest') {
    const sessionId = arg('--session') ?? 's1'
    const generation = Number(arg('--generation') ?? '1')
    const resultsDir = resolve(arg('--results-dir')!)
    const baselinePath = resolve(arg('--baseline')!)
    const lineagePath = resolve(arg('--lineage') ?? 'research/hl-tuner/lineage.csv')
    const parentId = arg('--parent-id') ?? 'baseline@00000000'
    const baseline = JSON.parse(readFileSync(baselinePath, 'utf8')) as VerifyReceipt

    const entries = readdirSync(resultsDir).filter(d => d.endsWith('.files')).sort()
    const loaded: {candidateId: string, parentId: string, mutationKind: string, receipt: VerifyReceipt}[] = []
    for (const d of entries) {
      const rpath = resolve(resultsDir, d, 'receipt.json')
      if (!existsSync(rpath)) continue
      const receipt = JSON.parse(readFileSync(rpath, 'utf8')) as VerifyReceipt
      if (receipt.policySha256 === baseline.policySha256 && d.includes('baseline')) continue
      loaded.push({
        candidateId: receipt.policyVersion,
        parentId,
        mutationKind: receipt.policyVersion,
        receipt,
      })
    }
    const {rows, champion} = ingestReceipts({sessionId, generation, receipts: loaded, baseline})
    appendLineageRows(lineagePath, rows)
    console.log(`[hl-ingest] recorded ${rows.length} rows to ${lineagePath}; champion=${champion?.candidateId ?? 'none'}`)
  } else {
    console.error('Usage: bun research/hl-tuner/tournament.ts <propose|emit-jobs|ingest> ...')
    process.exit(1)
  }
}
