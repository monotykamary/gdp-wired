// Frozen stratified Fit / Dev-Selection / Held-Out benchmark splits for HL Solver-Tournaments
// (Weng's Appendix A.3/A.5 zero-leakage discipline across DuoAI, IC3Syn, CHC-COMP, TermComp,
// and the real-world corpus).
//
// Invariants enforced programmatically:
//   - Disjointness: fit ∩ dev = ∅, fit ∩ heldout = ∅, dev ∩ heldout = ∅.
//   - Stratification: every split covers all 5 benchmark families AND includes negative/broken
//     soundness-gate tasks whose expected verdict is `refused` (0 false positives allowed).
//   - Canonical SHA-256 digest (`splitsManifestSha256`) pinned in every verification receipt and
//     `lineage.csv` row.
import {readFileSync} from 'node:fs'
import {fileURLToPath} from 'node:url'
import {dirname, resolve} from 'node:path'
import {inferLaws} from '../../core/infer.ts'
import {findRank} from '../../core/cycles.ts'
import type {Law, Machine} from '../../core/machine.ts'
import {work as solverWork} from '../../core/solver.ts'
import {check, loopObligations} from '../../kernel/kernel.ts'
import {fullWork} from '../../kernel/prove.ts'
import {sha256Hex} from '../../core/proof-reflex.ts'
import {protocols as duoaiProtocols} from '../protocols/models.ts'
import {protocols as ic3synProtocols} from '../protocols/ic3syn/models.ts'
import {corpus as realworldCorpus} from '../realworld/corpus.ts'
import {parseChc} from '../../compare/chc/chc.ts'
import {build as buildChc} from '../../compare/chc/translate.ts'
import {parseAri} from '../../compare/term/ari.ts'
import {build as buildTerm} from '../../compare/term/translate.ts'
import {accounts, accountsLaw, bucket, bucketLaw, lease, leaseLaw, pool, poolLaw} from '../../examples/infer.ts'

export type SplitName = 'fit' | 'dev' | 'heldout'
export type CorpusFamily = 'duoai' | 'ic3syn' | 'chc' | 'termcomp' | 'realworld'
export type ExpectedVerdict = 'proven' | 'refused'

export type TaskRef =
  | {kind: 'duoai', protocolId: string, broken?: boolean}
  | {kind: 'ic3syn', protocolId: string, broken?: boolean}
  | {kind: 'chc', file: string}
  | {kind: 'termcomp', source: 'its' | 'adv', file: string}
  | {kind: 'realworld', itemId: string, lawIndex?: number}
  | {kind: 'example_infer', example: 'pool' | 'bucket' | 'lease' | 'accounts' | 'pool_broken'}

export type BenchmarkTask = Readonly<{
  id: string
  family: CorpusFamily
  split: SplitName
  expected: ExpectedVerdict
  budgetMs: number
  ref: TaskRef
}>

export const ALL_SPLITS: readonly SplitName[] = ['fit', 'dev', 'heldout'] as const
export const ALL_FAMILIES: readonly CorpusFamily[] = ['duoai', 'ic3syn', 'chc', 'termcomp', 'realworld'] as const

const HERE = dirname(fileURLToPath(import.meta.url))
const REPO_ROOT = resolve(HERE, '../..')

// Frozen stratified task table: 72 tasks total (24 fit / 24 dev / 24 heldout),
// every split spanning DuoAI, IC3Syn, CHC-COMP, TermComp, and real-world corpus.
export const BENCHMARK_TASKS: readonly BenchmarkTask[] = [
  // ===================== FIT SPLIT (24 tasks) — feature extraction & distillation ONLY =====================
  // DuoAI (4 positive + 1 soundness gate)
  {id: 'duoai/lock_server_sync', family: 'duoai', split: 'fit', expected: 'proven', budgetMs: 8000, ref: {kind: 'duoai', protocolId: 'lock_server_sync'}},
  {id: 'duoai/lock_server_async', family: 'duoai', split: 'fit', expected: 'proven', budgetMs: 8000, ref: {kind: 'duoai', protocolId: 'lock_server_async'}},
  {id: 'duoai/decentralized_lock', family: 'duoai', split: 'fit', expected: 'proven', budgetMs: 8000, ref: {kind: 'duoai', protocolId: 'decentralized_lock'}},
  {id: 'duoai/ticket_lock', family: 'duoai', split: 'fit', expected: 'proven', budgetMs: 10000, ref: {kind: 'duoai', protocolId: 'ticket_lock'}},
  {id: 'duoai/lock_server_sync#broken', family: 'duoai', split: 'fit', expected: 'refused', budgetMs: 5000, ref: {kind: 'duoai', protocolId: 'lock_server_sync', broken: true}},

  // IC3Syn (4 positive)
  {id: 'ic3syn/consensus', family: 'ic3syn', split: 'fit', expected: 'proven', budgetMs: 8000, ref: {kind: 'ic3syn', protocolId: 'consensus'}},
  {id: 'ic3syn/tcommit', family: 'ic3syn', split: 'fit', expected: 'proven', budgetMs: 8000, ref: {kind: 'ic3syn', protocolId: 'tcommit'}},
  {id: 'ic3syn/lock_server', family: 'ic3syn', split: 'fit', expected: 'proven', budgetMs: 8000, ref: {kind: 'ic3syn', protocolId: 'lock_server'}},
  {id: 'ic3syn/simple_decentralized_lock', family: 'ic3syn', split: 'fit', expected: 'proven', budgetMs: 8000, ref: {kind: 'ic3syn', protocolId: 'simple_decentralized_lock'}},

  // CHC-COMP (3 positive + 1 soundness gate)
  {id: 'chc/015-horn', family: 'chc', split: 'fit', expected: 'proven', budgetMs: 10000, ref: {kind: 'chc', file: '015-horn_000.smt2'}},
  {id: 'chc/break_safe.c-1', family: 'chc', split: 'fit', expected: 'proven', budgetMs: 10000, ref: {kind: 'chc', file: 'break_safe.c-1_000.smt2'}},
  {id: 'chc/simple.c', family: 'chc', split: 'fit', expected: 'proven', budgetMs: 10000, ref: {kind: 'chc', file: 'simple.c_000.smt2'}},
  {id: 'chc/015-horn#broken', family: 'chc', split: 'fit', expected: 'refused', budgetMs: 5000, ref: {kind: 'chc', file: '015-horn_000.broken.smt2'}},

  // TermComp (4 positive + 1 soundness gate)
  {id: 'termcomp/Continue1', family: 'termcomp', split: 'fit', expected: 'proven', budgetMs: 6000, ref: {kind: 'termcomp', source: 'its', file: 'Continue1.jar-obl-8.ari'}},
  {id: 'termcomp/p-60', family: 'termcomp', split: 'fit', expected: 'proven', budgetMs: 6000, ref: {kind: 'termcomp', source: 'its', file: 'p-60.t2_fixed.ari'}},
  {id: 'termcomp/t01_up_from_negative', family: 'termcomp', split: 'fit', expected: 'proven', budgetMs: 5000, ref: {kind: 'termcomp', source: 'adv', file: 't01_up_from_negative.ari'}},
  {id: 'termcomp/t02_down_to_neg10', family: 'termcomp', split: 'fit', expected: 'proven', budgetMs: 5000, ref: {kind: 'termcomp', source: 'adv', file: 't02_down_to_neg10.ari'}},
  {id: 'termcomp/n01_sub_neg#nonterm', family: 'termcomp', split: 'fit', expected: 'refused', budgetMs: 3000, ref: {kind: 'termcomp', source: 'adv', file: 'n01_sub_neg.ari'}},

  // Real-world corpus + core infer benchmarks (5 positive + 1 soundness gate)
  {id: 'realworld/example-pool', family: 'realworld', split: 'fit', expected: 'proven', budgetMs: 10000, ref: {kind: 'example_infer', example: 'pool'}},
  {id: 'realworld/example-pool#broken', family: 'realworld', split: 'fit', expected: 'refused', budgetMs: 5000, ref: {kind: 'example_infer', example: 'pool_broken'}},
  {id: 'realworld/RefundEscrow', family: 'realworld', split: 'fit', expected: 'proven', budgetMs: 8000, ref: {kind: 'realworld', itemId: 'ledger/openzeppelin/RefundEscrow', lawIndex: 0}},
  {id: 'realworld/blnk-balances', family: 'realworld', split: 'fit', expected: 'proven', budgetMs: 8000, ref: {kind: 'realworld', itemId: 'ledger/blnk/balances', lawIndex: 0}},
  {id: 'realworld/TimelockController', family: 'realworld', split: 'fit', expected: 'proven', budgetMs: 8000, ref: {kind: 'realworld', itemId: 'approval/openzeppelin/TimelockController', lawIndex: 0}},
  {id: 'realworld/upstash-tokenBucket', family: 'realworld', split: 'fit', expected: 'proven', budgetMs: 8000, ref: {kind: 'realworld', itemId: 'rate limit/upstash-ratelimit/tokenBucket', lawIndex: 0}},

  // ===================== DEV-SELECTION SPLIT (24 tasks) — tournament ranking ONLY =====================
  // DuoAI (3 positive + 1 soundness gate)
  {id: 'duoai/two_phase_commit', family: 'duoai', split: 'dev', expected: 'proven', budgetMs: 8000, ref: {kind: 'duoai', protocolId: 'two_phase_commit'}},
  {id: 'duoai/toy_consensus_forall', family: 'duoai', split: 'dev', expected: 'proven', budgetMs: 8000, ref: {kind: 'duoai', protocolId: 'toy_consensus_forall'}},
  {id: 'duoai/distributed_lock', family: 'duoai', split: 'dev', expected: 'proven', budgetMs: 10000, ref: {kind: 'duoai', protocolId: 'distributed_lock'}},
  {id: 'duoai/two_phase_commit#broken', family: 'duoai', split: 'dev', expected: 'refused', budgetMs: 5000, ref: {kind: 'duoai', protocolId: 'two_phase_commit', broken: true}},

  // IC3Syn (4 positive)
  {id: 'ic3syn/lockserv_automaton', family: 'ic3syn', split: 'dev', expected: 'proven', budgetMs: 8000, ref: {kind: 'ic3syn', protocolId: 'lockserv_automaton'}},
  {id: 'ic3syn/lockserv', family: 'ic3syn', split: 'dev', expected: 'proven', budgetMs: 8000, ref: {kind: 'ic3syn', protocolId: 'lockserv'}},
  {id: 'ic3syn/twophase', family: 'ic3syn', split: 'dev', expected: 'proven', budgetMs: 8000, ref: {kind: 'ic3syn', protocolId: 'twophase'}},
  {id: 'ic3syn/simple_election', family: 'ic3syn', split: 'dev', expected: 'proven', budgetMs: 8000, ref: {kind: 'ic3syn', protocolId: 'simple_election'}},

  // CHC-COMP (4 positive + 1 soundness gate)
  {id: 'chc/hysteresis_2', family: 'chc', split: 'dev', expected: 'proven', budgetMs: 10000, ref: {kind: 'chc', file: 'hysteresis_2_000.smt2'}},
  {id: 'chc/gulwani_fig1a', family: 'chc', split: 'dev', expected: 'proven', budgetMs: 10000, ref: {kind: 'chc', file: 'gulwani_fig1a.c_000.smt2'}},
  {id: 'chc/loop2', family: 'chc', split: 'dev', expected: 'proven', budgetMs: 10000, ref: {kind: 'chc', file: 'loop__loop2_000.smt2'}},
  {id: 'chc/s_split_34', family: 'chc', split: 'dev', expected: 'proven', budgetMs: 10000, ref: {kind: 'chc', file: 's_split_34_000.smt2'}},
  {id: 'chc/s_split_34#broken', family: 'chc', split: 'dev', expected: 'refused', budgetMs: 5000, ref: {kind: 'chc', file: 's_split_34_000.broken.smt2'}},

  // TermComp (4 positive + 1 soundness gate)
  {id: 'termcomp/AckR', family: 'termcomp', split: 'dev', expected: 'proven', budgetMs: 6000, ref: {kind: 'termcomp', source: 'its', file: 'AckR.jar-obl-8.ari'}},
  {id: 'termcomp/toy3', family: 'termcomp', split: 'dev', expected: 'proven', budgetMs: 6000, ref: {kind: 'termcomp', source: 'its', file: 'toy3.t2.ari'}},
  {id: 'termcomp/t03_sub_pos_input', family: 'termcomp', split: 'dev', expected: 'proven', budgetMs: 5000, ref: {kind: 'termcomp', source: 'adv', file: 't03_sub_pos_input.ari'}},
  {id: 'termcomp/t04_up_to_param', family: 'termcomp', split: 'dev', expected: 'proven', budgetMs: 5000, ref: {kind: 'termcomp', source: 'adv', file: 't04_up_to_param.ari'}},
  {id: 'termcomp/n02_down_negative#nonterm', family: 'termcomp', split: 'dev', expected: 'refused', budgetMs: 3000, ref: {kind: 'termcomp', source: 'adv', file: 'n02_down_negative.ari'}},

  // Real-world corpus (6 positive)
  {id: 'realworld/example-bucket', family: 'realworld', split: 'dev', expected: 'proven', budgetMs: 10000, ref: {kind: 'example_infer', example: 'bucket'}},
  {id: 'realworld/example-lease', family: 'realworld', split: 'dev', expected: 'proven', budgetMs: 10000, ref: {kind: 'example_infer', example: 'lease'}},
  {id: 'realworld/ERC20', family: 'realworld', split: 'dev', expected: 'proven', budgetMs: 8000, ref: {kind: 'realworld', itemId: 'ledger/openzeppelin/ERC20', lawIndex: 0}},
  {id: 'realworld/medusa-captureRefund', family: 'realworld', split: 'dev', expected: 'proven', budgetMs: 8000, ref: {kind: 'realworld', itemId: 'payment/medusa/captureRefund', lawIndex: 0}},
  {id: 'realworld/medusa-reservations', family: 'realworld', split: 'dev', expected: 'proven', budgetMs: 8000, ref: {kind: 'realworld', itemId: 'inventory/medusa/reservations', lawIndex: 0}},
  {id: 'realworld/gitea-reviews', family: 'realworld', split: 'dev', expected: 'proven', budgetMs: 8000, ref: {kind: 'realworld', itemId: 'approval/gitea/reviews', lawIndex: 0}},

  // ===================== HELD-OUT SPLIT (24 tasks) — FROZEN final verification ONLY =====================
  // DuoAI (3 positive + 1 soundness gate)
  {id: 'duoai/consensus_wo_decide', family: 'duoai', split: 'heldout', expected: 'proven', budgetMs: 10000, ref: {kind: 'duoai', protocolId: 'consensus_wo_decide'}},
  {id: 'duoai/ring_leader_election', family: 'duoai', split: 'heldout', expected: 'proven', budgetMs: 10000, ref: {kind: 'duoai', protocolId: 'ring_leader_election'}},
  {id: 'duoai/sharded_key_value_store', family: 'duoai', split: 'heldout', expected: 'proven', budgetMs: 10000, ref: {kind: 'duoai', protocolId: 'sharded_key_value_store'}},
  {id: 'duoai/ticket_lock#broken', family: 'duoai', split: 'heldout', expected: 'refused', budgetMs: 5000, ref: {kind: 'duoai', protocolId: 'ticket_lock', broken: true}},

  // IC3Syn (4 positive)
  {id: 'ic3syn/two_phase_commit', family: 'ic3syn', split: 'heldout', expected: 'proven', budgetMs: 8000, ref: {kind: 'ic3syn', protocolId: 'two_phase_commit'}},
  {id: 'ic3syn/naive_consensus', family: 'ic3syn', split: 'heldout', expected: 'proven', budgetMs: 10000, ref: {kind: 'ic3syn', protocolId: 'naive_consensus'}},
  {id: 'ic3syn/toy_consensus_epr', family: 'ic3syn', split: 'heldout', expected: 'proven', budgetMs: 8000, ref: {kind: 'ic3syn', protocolId: 'toy_consensus_epr'}},
  {id: 'ic3syn/firewall', family: 'ic3syn', split: 'heldout', expected: 'proven', budgetMs: 10000, ref: {kind: 'ic3syn', protocolId: 'firewall'}},

  // CHC-COMP (4 positive + 1 soundness gate)
  {id: 'chc/three_dots_moving_2', family: 'chc', split: 'heldout', expected: 'proven', budgetMs: 10000, ref: {kind: 'chc', file: 'three_dots_moving_2_000.smt2'}},
  {id: 'chc/HOLA-38', family: 'chc', split: 'heldout', expected: 'proven', budgetMs: 10000, ref: {kind: 'chc', file: '38.c_000.smt2'}},
  {id: 'chc/durationThm_1', family: 'chc', split: 'heldout', expected: 'proven', budgetMs: 10000, ref: {kind: 'chc', file: 'durationThm_1_000.smt2'}},
  {id: 'chc/O0_terminator_safe', family: 'chc', split: 'heldout', expected: 'proven', budgetMs: 10000, ref: {kind: 'chc', file: 'O0_terminator_01_false-unreach-call_true-termination_000.broken.smt2'}},
  {id: 'chc/hysteresis_2#broken', family: 'chc', split: 'heldout', expected: 'refused', budgetMs: 5000, ref: {kind: 'chc', file: 'hysteresis_2_000.broken.smt2'}},

  // TermComp (4 positive + 1 soundness gate)
  {id: 'termcomp/AProVEMath', family: 'termcomp', split: 'heldout', expected: 'proven', budgetMs: 6000, ref: {kind: 'termcomp', source: 'its', file: 'AProVEMath.jar-obl-8.ari'}},
  {id: 'termcomp/polyrank1', family: 'termcomp', split: 'heldout', expected: 'proven', budgetMs: 6000, ref: {kind: 'termcomp', source: 'its', file: 'polyrank1.t2.ari'}},
  {id: 'termcomp/t07_sum_down', family: 'termcomp', split: 'heldout', expected: 'proven', budgetMs: 5000, ref: {kind: 'termcomp', source: 'adv', file: 't07_sum_down.ari'}},
  {id: 'termcomp/t08_y_down', family: 'termcomp', split: 'heldout', expected: 'proven', budgetMs: 5000, ref: {kind: 'termcomp', source: 'adv', file: 't08_y_down.ari'}},
  {id: 'termcomp/n05_sum_grows#nonterm', family: 'termcomp', split: 'heldout', expected: 'refused', budgetMs: 3000, ref: {kind: 'termcomp', source: 'adv', file: 'n05_sum_grows.ari'}},

  // Real-world corpus (6 positive)
  {id: 'realworld/example-accounts', family: 'realworld', split: 'heldout', expected: 'proven', budgetMs: 12000, ref: {kind: 'example_infer', example: 'accounts'}},
  {id: 'realworld/tigerbeetle-transfers', family: 'realworld', split: 'heldout', expected: 'proven', budgetMs: 8000, ref: {kind: 'realworld', itemId: 'ledger/tigerbeetle/transfers', lawIndex: 0}},
  {id: 'realworld/solidus-Payment', family: 'realworld', split: 'heldout', expected: 'proven', budgetMs: 8000, ref: {kind: 'realworld', itemId: 'payment/solidus/Payment', lawIndex: 0}},
  {id: 'realworld/saleor-allocations', family: 'realworld', split: 'heldout', expected: 'proven', budgetMs: 8000, ref: {kind: 'realworld', itemId: 'inventory/saleor/allocations', lawIndex: 0}},
  {id: 'realworld/oz-Governor', family: 'realworld', split: 'heldout', expected: 'proven', budgetMs: 8000, ref: {kind: 'realworld', itemId: 'approval/openzeppelin/Governor', lawIndex: 0}},
  {id: 'realworld/effect-Semaphore', family: 'realworld', split: 'heldout', expected: 'proven', budgetMs: 8000, ref: {kind: 'realworld', itemId: 'concurrency/effect/Semaphore', lawIndex: 0}},
] as const

export function assertDisjointSplits(tasks: readonly BenchmarkTask[] = BENCHMARK_TASKS): void {
  const seenIds = new Map<string, SplitName>()
  const seenRefs = new Map<string, SplitName>()
  const bySplitFamily = new Map<string, number>()
  const negativeBySplit = new Map<SplitName, number>([['fit', 0], ['dev', 0], ['heldout', 0]])

  for (const t of tasks) {
    const prevId = seenIds.get(t.id)
    if (prevId !== undefined) {
      throw new Error(`duplicate task id "${t.id}" across splits (${prevId}, ${t.split})`)
    }
    seenIds.set(t.id, t.split)

    const refKey = JSON.stringify(t.ref)
    const prevRef = seenRefs.get(refKey)
    if (prevRef !== undefined) {
      throw new Error(`data leakage: task ref ${refKey} appears in both ${prevRef} and ${t.split}`)
    }
    seenRefs.set(refKey, t.split)

    const sfKey = `${t.split}:${t.family}`
    bySplitFamily.set(sfKey, (bySplitFamily.get(sfKey) ?? 0) + 1)
    if (t.expected === 'refused') {
      negativeBySplit.set(t.split, (negativeBySplit.get(t.split) ?? 0) + 1)
    }
  }

  for (const sp of ALL_SPLITS) {
    for (const fam of ALL_FAMILIES) {
      if ((bySplitFamily.get(`${sp}:${fam}`) ?? 0) === 0) {
        throw new Error(`split "${sp}" is missing benchmark family "${fam}"`)
      }
    }
    if ((negativeBySplit.get(sp) ?? 0) === 0) {
      throw new Error(`split "${sp}" has no negative soundness-gate tasks`)
    }
  }
}

export function splitsManifestSha256(tasks: readonly BenchmarkTask[] = BENCHMARK_TASKS): string {
  assertDisjointSplits(tasks)
  return sha256Hex(JSON.stringify(tasks))
}

export function tasksForSplit(
  split: SplitName,
  families?: readonly CorpusFamily[],
): BenchmarkTask[] {
  assertDisjointSplits(BENCHMARK_TASKS)
  const famSet = families?.length ? new Set(families) : undefined
  return BENCHMARK_TASKS.filter(t => t.split === split && (!famSet || famSet.has(t.family)))
}

export type TaskExecutionResult = Readonly<{
  id: string
  family: CorpusFamily
  split: SplitName
  expected: ExpectedVerdict
  proven: boolean
  checked: boolean
  falsePositive: boolean
  workDelta: number
  fullWorkDelta: number
  wallMs: number
  foundCount: number
  status: 'ok' | 'missed' | 'false_positive' | 'error'
  detail?: string
}>

export type TraceCapture = {
  machine?: Machine
  laws?: Law[]
  surviving?: Law[]
  wasted?: Law[]
}

/** Runs one benchmark task with exact counted-work (`work.n` & `fullWork`) accounting and strict kernel checks. */
export function runBenchmarkTask(
  task: BenchmarkTask,
  opts: {budgetScale?: number, captureTrace?: (cap: TraceCapture) => void} = {},
): TaskExecutionResult {
  const budgetMs = Math.max(500, Math.round(task.budgetMs * (opts.budgetScale ?? 1)))
  const w0 = solverWork.n
  const fw0 = fullWork()
  const t0 = performance.now()

  let proven = false
  let checked = false
  let foundCount = 0
  let detail: string | undefined
  let errored = false

  try {
    const ref = task.ref
    switch (ref.kind) {
      case 'duoai': {
        const proto = duoaiProtocols.find(p => p.id === ref.protocolId)
        if (!proto) throw new Error(`unknown DuoAI protocol: ${ref.protocolId}`)
        const r = ref.broken ? proto.make(proto.bug) : proto.make()
        const laws = proto.laws(r)
        const v = inferLaws(r as never, laws, [], {
          ms: budgetMs,
          wall: Infinity,
          watchdogMs: budgetMs * 6,
          ...(opts.captureTrace
            ? {
                reflexObserver: ev => {
                  opts.captureTrace?.({machine: r.machine, laws, surviving: ev.surviving, wasted: ev.wasted})
                },
              }
            : {}),
        })
        proven = Boolean(v.proven && v.checked)
        checked = Boolean(v.checked)
        foundCount = 'found' in v && Array.isArray(v.found) ? v.found.length : (v.found && 'laws' in v.found && Array.isArray(v.found.laws) ? v.found.laws.length : 0)
        if (!proven) detail = v.why ?? v.goal ?? v.stuck ?? 'unproven'
        break
      }
      case 'ic3syn': {
        const proto = ic3synProtocols.find(p => p.id === ref.protocolId)
        if (!proto) throw new Error(`unknown IC3Syn protocol: ${ref.protocolId}`)
        const r = ref.broken ? proto.make(proto.bug) : proto.make()
        const laws = proto.laws(r)
        const v = inferLaws(r as never, laws, [], {
          ms: budgetMs,
          wall: Infinity,
          watchdogMs: budgetMs * 6,
          ...(opts.captureTrace
            ? {
                reflexObserver: ev => {
                  opts.captureTrace?.({machine: r.machine, laws, surviving: ev.surviving, wasted: ev.wasted})
                },
              }
            : {}),
        })
        proven = Boolean(v.proven && v.checked)
        checked = Boolean(v.checked)
        foundCount = 'found' in v && Array.isArray(v.found) ? v.found.length : (v.found && 'laws' in v.found && Array.isArray(v.found.laws) ? v.found.laws.length : 0)
        if (!proven) detail = v.why ?? v.goal ?? v.stuck ?? 'unproven'
        break
      }
      case 'chc': {
        const fullPath = resolve(REPO_ROOT, 'research/frontier2/tasks/chc', ref.file)
        const chc = parseChc(readFileSync(fullPath, 'utf8'))
        const built = buildChc(chc, ref.file.replace(/\.smt2$/, ''))
        const v = inferLaws(built.rule, [built.law], [], {
          ms: budgetMs,
          wall: Infinity,
          watchdogMs: budgetMs * 4,
          ...(opts.captureTrace
            ? {
                reflexObserver: ev => {
                  opts.captureTrace?.({machine: built.rule.machine, laws: [built.law], surviving: ev.surviving, wasted: ev.wasted})
                },
              }
            : {}),
        })
        proven = Boolean(v.proven && v.checked)
        checked = Boolean(v.checked)
        foundCount = v.found.length
        if (!proven) detail = v.why ?? v.goal ?? v.stuck ?? 'unproven'
        break
      }
      case 'termcomp': {
        const baseDir = ref.source === 'its'
          ? resolve(REPO_ROOT, 'research/frontier2/tasks/its')
          : resolve(REPO_ROOT, 'compare/term/adversarial')
        const fullPath = resolve(baseDir, ref.file)
        const ari = parseAri(readFileSync(fullPath, 'utf8'))
        const built = buildTerm(ari, ref.file)
        const f = findRank(built.loop, [], {ms: budgetMs})
        if (f.proven && f.checked && f.rank && f.trees) {
          const goals = loopObligations(built.loop, f.laws ?? [], f.rank)
          const rechecked = goals.every(g => {
            const tr = f.trees?.[g.name]
            return tr !== undefined && check(g, tr)
          })
          proven = rechecked
          checked = rechecked
          foundCount = f.laws?.length ?? 0
          if (!rechecked) detail = 'kernel recheck refused rank tree'
        } else {
          proven = false
          checked = false
          detail = f.why ?? f.goal ?? f.stuck ?? 'no rank'
        }
        break
      }
      case 'realworld': {
        const item = realworldCorpus.find(it => it.id === ref.itemId)
        if (!item) throw new Error(`unknown realworld item: ${ref.itemId}`)
        const law = item.laws[ref.lawIndex ?? 0]
        if (!law) throw new Error(`missing law index ${ref.lawIndex ?? 0} on ${ref.itemId}`)
        const v = law.prove(budgetMs)
        proven = Boolean(v.proven && v.checked)
        checked = Boolean(v.checked)
        foundCount = v.found && 'laws' in v.found && Array.isArray(v.found.laws) ? v.found.laws.length : 0
        if (!proven) detail = v.why ?? v.goal ?? v.stuck ?? 'unproven'
        break
      }
      case 'example_infer': {
        const pair = (() => {
          switch (ref.example) {
            case 'pool': { const r = pool(); return [r, poolLaw(r)] as const }
            case 'pool_broken': { const r = pool('release unchecked'); return [r, poolLaw(r)] as const }
            case 'bucket': { const r = bucket(); return [r, bucketLaw(r)] as const }
            case 'lease': { const r = lease(); return [r, leaseLaw(r)] as const }
            case 'accounts': { const r = accounts(); return [r, accountsLaw(r)] as const }
          }
        })()
        const [r, law] = pair
        const v = inferLaws(r as never, [law], [], {
          ms: budgetMs,
          wall: Infinity,
          watchdogMs: budgetMs * 4,
          ...(opts.captureTrace
            ? {
                reflexObserver: ev => {
                  opts.captureTrace?.({machine: r.machine, laws: [law], surviving: ev.surviving, wasted: ev.wasted})
                },
              }
            : {}),
        })
        proven = Boolean(v.proven && v.checked)
        checked = Boolean(v.checked)
        foundCount = v.found.length
        if (!proven) detail = v.why ?? v.goal ?? v.stuck ?? 'unproven'
        break
      }
    }
  } catch (err) {
    errored = true
    detail = err instanceof Error ? err.message.slice(0, 240) : String(err).slice(0, 240)
  }

  const workDelta = Math.max(0, solverWork.n - w0)
  const fullWorkDelta = Math.max(0, Math.round(fullWork() - fw0))
  const wallMs = Math.round(performance.now() - t0)
  const falsePositive = task.expected === 'refused' && proven
  const status: TaskExecutionResult['status'] = errored
    ? 'error'
    : falsePositive
      ? 'false_positive'
      : (task.expected === 'proven' ? proven : !proven)
        ? 'ok'
        : 'missed'

  return {
    id: task.id,
    family: task.family,
    split: task.split,
    expected: task.expected,
    proven,
    checked,
    falsePositive,
    workDelta,
    fullWorkDelta,
    wallMs,
    foundCount,
    status,
    ...(detail ? {detail} : {}),
  }
}
