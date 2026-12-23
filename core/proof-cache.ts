// Shared Incremental Proof Invalidation & Zero-Trust Certificate Cache + Unified Project Verifier (`core/proof-cache.ts`).
//
// Mirrors Rust's `proof_cache.rs` & `trust_report.rs`:
//   - Level A — Dependency Graph & Contract/Effect Early Cutoff (`DefRecord`, `DepGraph`, `InvalidationPlan`,
//     `computeInvalidation`): editing a callee's body without changing its `contractHash` or `effectHash`
//     triggers early cutoff so callers remain clean; changing either transitively dirties callers (cycle-safe).
//   - Level B — Content-Addressed Canonical Goal-Hash -> Proof Cache (`ProofCache`, `loadProofCache`,
//     `saveProofCache`, `hashGoal`, `hashMachineLaws`): supports both `FastSkip` and `ZeroTrustReplay` modes.
//     In `ZeroTrustReplay`, every cache hit is replayed through `kernel/kernel.ts`'s `check` / `checkLaws`;
//     tampered or stale entries increment `stats.replayRejectedTampered`, re-prove, and replace the entry.
//   - Unified Project Driver (`verifyTsProject`): wires `ts-effects.ts` + `ts-fn-verify.ts` + `ProofCache`
//     and emits a 5-bucket `TsTrustReport` (`proved`, `runtimeChecked`, `testedOnly`, `trusted`, `unproved`, `isClean`).

import {createHash, randomBytes} from 'node:crypto'
import * as fs from 'node:fs'
import * as path from 'node:path'
import {type Goal, type Instances, type Tree, check, checkLaws} from '../kernel/kernel.ts'
import {proveLaws} from '../kernel/prove.ts'
import type {Law, Machine} from './machine.ts'
import {
  type TsEffectLocation,
  type TsEffectPolicy,
  type TsEffectReport,
  type TsFilesInput,
  analyzeTsEffects,
} from './ts-effects.ts'
import {
  type FastDischargeStrategy,
  type GoalProofResult,
  type ObligationKind,
  type TsFnContract,
  type TsFnVerifyResult,
  type TsObligationResult,
  type TsVerifyOptions,
  type TsVerifyReport,
  extractTsFnMetadata,
  proveGoalFast,
  verifyTsFunctions,
} from './ts-fn-verify.ts'

export const PROOF_CACHE_SCHEMA_VERSION = 1
export const DEFAULT_VERSION_SALT = 'gdp-wired@0.74.0'

// ====================================================================================================================
// Canonical Hashing
// ====================================================================================================================

export function canonicalJson(value: unknown): string {
  if (value === null || typeof value !== 'object') {
    return JSON.stringify(value)
  }
  if (Array.isArray(value)) {
    return `[${value.map(item => (item === undefined ? 'null' : canonicalJson(item))).join(',')}]`
  }
  const obj = value as Record<string, unknown>
  const keys = Object.keys(obj).sort()
  const parts: string[] = []
  for (const key of keys) {
    const v = obj[key]
    if (v === undefined) continue
    parts.push(`${JSON.stringify(key)}:${canonicalJson(v)}`)
  }
  return `{${parts.join(',')}}`
}

export function sha256Hex(input: string): string {
  return createHash('sha256').update(input).digest('hex')
}

/** Content-addressed canonical SHA-256 hash of a `Goal` (by logical hypotheses & wordDivision flag). */
export function hashGoal(goal: Goal): string {
  return sha256Hex(canonicalJson({
    hyps: goal.hyps,
    wordDivision: goal.wordDivision === true,
  }))
}

/** Content-addressed canonical SHA-256 hash of a `Machine` + `Law[]` pair. */
export function hashMachineLaws(machine: Machine, laws: readonly Law[]): string {
  return sha256Hex(canonicalJson({machine, laws}))
}

// ====================================================================================================================
// Level A: Dependency Graph & Contract/Effect Early Cutoff
// ====================================================================================================================

export type DefRecord = {
  defId: string
  bodyHash: string
  contractHash: string
  effectHash: string
  callees: string[]
}

export type DepGraph = {
  defs: Record<string, DefRecord>
}

export type DirtyReason =
  | {kind: 'added'}
  | {kind: 'body-changed'}
  | {kind: 'contract-changed'}
  | {kind: 'effect-changed'}
  | {kind: 'callee-contract-changed', via: string[]}
  | {kind: 'callee-effect-changed', via: string[]}
  | {kind: 'callee-removed', via: string[]}

export type InvalidationPlan = {
  dirtyDefs: string[]
  cutoffDefs: string[]
  cleanDefs: string[]
  removedDefs: string[]
  reasons: Record<string, DirtyReason[]>
}

export function emptyDepGraph(): DepGraph {
  return {defs: {}}
}

export function buildDepGraph(records: readonly DefRecord[]): DepGraph {
  const defs: Record<string, DefRecord> = {}
  for (const rec of records) {
    defs[rec.defId] = {
      defId: rec.defId,
      bodyHash: rec.bodyHash,
      contractHash: rec.contractHash,
      effectHash: rec.effectHash,
      callees: [...new Set(rec.callees)].sort(),
    }
  }
  return {defs}
}

export function computeInvalidation(prev: DepGraph, next: DepGraph): InvalidationPlan {
  const dirtySet = new Set<string>()
  const cutoffSet = new Set<string>()
  const removedDefs: string[] = []
  const reasonsMap = new Map<string, DirtyReason[]>()

  const addReason = (defId: string, reason: DirtyReason): void => {
    dirtySet.add(defId)
    let list = reasonsMap.get(defId)
    if (!list) {
      list = []
      reasonsMap.set(defId, list)
    }
    list.push(reason)
  }

  for (const oldId of Object.keys(prev.defs)) {
    if (!(oldId in next.defs)) {
      removedDefs.push(oldId)
    }
  }
  removedDefs.sort()

  // Reverse adjacency map in `next`: callee -> sorted callers
  const callersOf = new Map<string, string[]>()
  for (const def of Object.values(next.defs)) {
    for (const callee of def.callees) {
      let callers = callersOf.get(callee)
      if (!callers) {
        callers = []
        callersOf.set(callee, callers)
      }
      callers.push(def.defId)
    }
  }
  for (const list of callersOf.values()) list.sort()

  type PropagationKind = 'callee-contract-changed' | 'callee-effect-changed' | 'callee-removed'
  const queue: {sourceId: string, kind: PropagationKind, via: string[]}[] = []

  // Step 1: Classify direct changes per definition
  const nextIds = Object.keys(next.defs).sort()
  for (const id of nextIds) {
    const nextDef = next.defs[id]!
    const prevDef = prev.defs[id]
    if (!prevDef) {
      addReason(id, {kind: 'added'})
      continue
    }

    const bodyChanged = prevDef.bodyHash !== nextDef.bodyHash
    const contractChanged = prevDef.contractHash !== nextDef.contractHash
    const effectChanged = prevDef.effectHash !== nextDef.effectHash

    if (bodyChanged) addReason(id, {kind: 'body-changed'})
    if (contractChanged) {
      addReason(id, {kind: 'contract-changed'})
      queue.push({sourceId: id, kind: 'callee-contract-changed', via: [id]})
    }
    if (effectChanged) {
      addReason(id, {kind: 'effect-changed'})
      queue.push({sourceId: id, kind: 'callee-effect-changed', via: [id]})
    }
    // Early cutoff: body changed, but neither contract nor effect summary changed!
    if (bodyChanged && !contractChanged && !effectChanged) {
      cutoffSet.add(id)
    }
  }

  for (const removedId of removedDefs) {
    queue.push({sourceId: removedId, kind: 'callee-removed', via: [removedId]})
  }

  // Step 2: Cycle-safe BFS upstream propagation along reverse call edges
  const visitedProp = new Set<string>()
  let head = 0
  while (head < queue.length) {
    const item = queue[head++]!
    const callers = callersOf.get(item.sourceId) ?? []
    for (const callerId of callers) {
      const visitKey = `${callerId}\u0000${item.kind}`
      if (visitedProp.has(visitKey)) continue
      visitedProp.add(visitKey)
      // Do not propagate a self-change back onto the originating node as a callee reason
      if (item.via.includes(callerId)) continue

      addReason(callerId, {kind: item.kind, via: [...item.via]})
      // A caller whose own contract/effect didn't change still must be re-verified because its callee's
      // contract/effect changed; transitively, callers of callers may also depend on propagated effects.
      queue.push({
        sourceId: callerId,
        kind: item.kind,
        via: [callerId, ...item.via],
      })
    }
  }

  const dirtyDefs = [...dirtySet].sort()
  const cutoffDefs = [...cutoffSet].sort()
  const cleanDefs = nextIds.filter(id => !dirtySet.has(id))
  const reasons: Record<string, DirtyReason[]> = {}
  for (const id of dirtyDefs) {
    reasons[id] = reasonsMap.get(id) ?? []
  }

  return {
    dirtyDefs,
    cutoffDefs,
    cleanDefs,
    removedDefs,
    reasons,
  }
}

// ====================================================================================================================
// Level B: Content-Addressed Canonical Goal & Machine-Laws Proof Cache
// ====================================================================================================================

export type ProofCacheMode = 'FastSkip' | 'ZeroTrustReplay'

export type LawsProof = {
  instances: Record<string, Instances>
  trees: Record<string, Tree>
}

export type GoalCacheEntry = {
  goalHash: string
  tree: Tree
  fastPath: boolean
  provedAtMs: number
}

export type MachineLawsCacheEntry = {
  keyHash: string
  proof: LawsProof
  provedAtMs: number
}

export type CachedObligationRecord = {
  id: string
  kind: ObligationKind
  description: string
  location: TsEffectLocation
  goal: Goal
  goalHash: string
  proven: boolean
  fastPath: boolean
  strategy?: FastDischargeStrategy
  counterexample?: Record<string, number>
  why?: string
}

export type CachedDefResult = {
  defId: string
  fnName: string
  file: string
  line: number
  column: number
  contract: TsFnContract
  bodyHash: string
  contractHash: string
  callees: string[]
  unsupported: string[]
  obligations: CachedObligationRecord[]
}

export type ProofCacheData = {
  schemaVersion: number
  versionSalt: string
  depGraph: DepGraph
  goals: Record<string, GoalCacheEntry>
  machineLaws: Record<string, MachineLawsCacheEntry>
  defResults: Record<string, CachedDefResult>
}

export type ProofCacheStats = {
  goalHits: number
  goalMisses: number
  lawsHits: number
  lawsMisses: number
  replayVerified: number
  replayRejectedTampered: number
  fastSkips: number
}

export type CachedGoalProofResult = GoalProofResult & {
  goalHash: string
  fromCache: boolean
  replayed: boolean
  tamperedRejected?: boolean
}

export type CachedLawsProofResult = {
  proven: boolean
  checked: boolean
  fromCache: boolean
  replayed: boolean
  tamperedRejected?: boolean
  keyHash: string
  proof?: LawsProof
  failed?: {goal: string, stuck: string, witness?: Record<string, number>, why?: string}
}

export class ProofCache {
  readonly schemaVersion = PROOF_CACHE_SCHEMA_VERSION
  readonly versionSalt: string
  depGraph: DepGraph
  readonly goals: Map<string, GoalCacheEntry>
  readonly machineLaws: Map<string, MachineLawsCacheEntry>
  readonly defResults: Map<string, CachedDefResult>
  readonly stats: ProofCacheStats

  constructor(versionSalt = DEFAULT_VERSION_SALT, initial?: Partial<ProofCacheData>) {
    this.versionSalt = versionSalt
    this.depGraph = initial?.depGraph ? {defs: {...initial.depGraph.defs}} : emptyDepGraph()
    this.goals = new Map(Object.entries(initial?.goals ?? {}))
    this.machineLaws = new Map(Object.entries(initial?.machineLaws ?? {}))
    this.defResults = new Map(Object.entries(initial?.defResults ?? {}))
    this.stats = {
      goalHits: 0,
      goalMisses: 0,
      lawsHits: 0,
      lawsMisses: 0,
      replayVerified: 0,
      replayRejectedTampered: 0,
      fastSkips: 0,
    }
  }

  getOrProveGoal(goal: Goal, mode: ProofCacheMode = 'ZeroTrustReplay'): CachedGoalProofResult {
    const goalHash = hashGoal(goal)
    const entry = this.goals.get(goalHash)

    if (entry) {
      if (mode === 'FastSkip') {
        this.stats.goalHits++
        this.stats.fastSkips++
        return {
          proven: true,
          checked: false,
          fromCache: true,
          replayed: false,
          fastPath: entry.fastPath,
          tree: entry.tree,
          nodes: 0,
          goalHash,
        }
      }

      // ZeroTrustReplay: MUST replay through `kernel/kernel.ts`'s `check(goal, tree)`
      let ok = false
      try {
        ok = check(goal, entry.tree)
      } catch {
        ok = false
      }
      if (ok) {
        this.stats.goalHits++
        this.stats.replayVerified++
        return {
          proven: true,
          checked: true,
          fromCache: true,
          replayed: true,
          fastPath: entry.fastPath,
          tree: entry.tree,
          nodes: 0,
          goalHash,
        }
      }

      // Tampered or stale certificate rejected by kernel! Evict, re-prove, and replace.
      this.stats.replayRejectedTampered++
      this.stats.goalMisses++
      this.goals.delete(goalHash)

      const fresh = proveGoalFast(goal)
      if (fresh.proven && fresh.checked && fresh.tree) {
        this.goals.set(goalHash, {
          goalHash,
          tree: fresh.tree,
          fastPath: fresh.fastPath,
          provedAtMs: Date.now(),
        })
      }
      return {
        ...fresh,
        goalHash,
        fromCache: false,
        replayed: false,
        tamperedRejected: true,
      }
    }

    this.stats.goalMisses++
    const fresh = proveGoalFast(goal)
    if (fresh.proven && fresh.checked && fresh.tree) {
      this.goals.set(goalHash, {
        goalHash,
        tree: fresh.tree,
        fastPath: fresh.fastPath,
        provedAtMs: Date.now(),
      })
    }
    return {
      ...fresh,
      goalHash,
      fromCache: false,
      replayed: false,
    }
  }

  getOrProveMachineLaws(
    machine: Machine,
    laws: Law[],
    mode: ProofCacheMode = 'ZeroTrustReplay',
  ): CachedLawsProofResult {
    const keyHash = hashMachineLaws(machine, laws)
    const entry = this.machineLaws.get(keyHash)

    if (entry) {
      if (mode === 'FastSkip') {
        this.stats.lawsHits++
        this.stats.fastSkips++
        return {
          proven: true,
          checked: false,
          fromCache: true,
          replayed: false,
          keyHash,
          proof: entry.proof,
        }
      }

      // ZeroTrustReplay: replay through `kernel/kernel.ts`'s `checkLaws`
      let ok = false
      try {
        ok = checkLaws(machine, laws, entry.proof)
      } catch {
        ok = false
      }
      if (ok) {
        this.stats.lawsHits++
        this.stats.replayVerified++
        return {
          proven: true,
          checked: true,
          fromCache: true,
          replayed: true,
          keyHash,
          proof: entry.proof,
        }
      }

      // Tampered or stale laws proof rejected by kernel! Evict, re-prove, and replace.
      this.stats.replayRejectedTampered++
      this.stats.lawsMisses++
      this.machineLaws.delete(keyHash)

      const rep = proveLaws(machine, laws)
      const verified = rep.proven && rep.checked && rep.proof !== undefined && checkLaws(machine, laws, rep.proof)
      if (verified && rep.proof) {
        this.machineLaws.set(keyHash, {
          keyHash,
          proof: rep.proof,
          provedAtMs: Date.now(),
        })
        return {
          proven: true,
          checked: true,
          fromCache: false,
          replayed: false,
          tamperedRejected: true,
          keyHash,
          proof: rep.proof,
        }
      }
      return {
        proven: false,
        checked: false,
        fromCache: false,
        replayed: false,
        tamperedRejected: true,
        keyHash,
        ...(rep.failed ? {failed: {goal: rep.failed.goal, stuck: rep.failed.stuck, ...(rep.failed.witness ? {witness: rep.failed.witness} : {}), ...(rep.failed.why ? {why: rep.failed.why} : {})}} : {}),
      }
    }

    this.stats.lawsMisses++
    const rep = proveLaws(machine, laws)
    const verified = rep.proven && rep.checked && rep.proof !== undefined && checkLaws(machine, laws, rep.proof)
    if (verified && rep.proof) {
      this.machineLaws.set(keyHash, {
        keyHash,
        proof: rep.proof,
        provedAtMs: Date.now(),
      })
      return {
        proven: true,
        checked: true,
        fromCache: false,
        replayed: false,
        keyHash,
        proof: rep.proof,
      }
    }
    return {
      proven: false,
      checked: false,
      fromCache: false,
      replayed: false,
      keyHash,
      ...(rep.failed ? {failed: {goal: rep.failed.goal, stuck: rep.failed.stuck, ...(rep.failed.witness ? {witness: rep.failed.witness} : {}), ...(rep.failed.why ? {why: rep.failed.why} : {})}} : {}),
    }
  }

  toJSON(): ProofCacheData {
    return {
      schemaVersion: this.schemaVersion,
      versionSalt: this.versionSalt,
      depGraph: this.depGraph,
      goals: Object.fromEntries(this.goals),
      machineLaws: Object.fromEntries(this.machineLaws),
      defResults: Object.fromEntries(this.defResults),
    }
  }

  save(filePath: string): void {
    saveProofCache(this, filePath)
  }
}

export function loadProofCache(filePath: string, versionSalt = DEFAULT_VERSION_SALT): ProofCache {
  if (!fs.existsSync(filePath)) {
    return new ProofCache(versionSalt)
  }
  try {
    const raw = fs.readFileSync(filePath, 'utf8')
    const parsed = JSON.parse(raw) as Partial<ProofCacheData>
    if (
      !parsed
      || typeof parsed !== 'object'
      || parsed.schemaVersion !== PROOF_CACHE_SCHEMA_VERSION
      || parsed.versionSalt !== versionSalt
    ) {
      return new ProofCache(versionSalt)
    }
    return new ProofCache(versionSalt, parsed)
  } catch {
    return new ProofCache(versionSalt)
  }
}

export function saveProofCache(cache: ProofCache, filePath: string): void {
  const dir = path.dirname(filePath)
  fs.mkdirSync(dir, {recursive: true})
  const nonce = randomBytes(6).toString('hex')
  const tmpPath = `${filePath}.${process.pid}.${nonce}.tmp`
  const content = JSON.stringify(cache.toJSON(), null, 2)
  fs.writeFileSync(tmpPath, content, 'utf8')
  fs.renameSync(tmpPath, filePath)
}

// ====================================================================================================================
// Unified 5-Bucket TrustReport & Project Driver (`verifyTsProject`)
// ====================================================================================================================

export type TsTrustEntry = {
  name: string
  scope: string
  detail: string
  digest?: string
}

export type TsTrustReport = {
  proved: TsTrustEntry[]
  runtimeChecked: TsTrustEntry[]
  testedOnly: TsTrustEntry[]
  trusted: TsTrustEntry[]
  unproved: TsTrustEntry[]
  isClean: boolean
}

export type TsProjectVerifyOptions = {
  cache?: ProofCache
  cachePath?: string
  mode?: ProofCacheMode
  effectPolicy?: TsEffectPolicy
  verifyOptions?: Omit<TsVerifyOptions, 'onlyDefs' | 'proveGoal'>
  versionSalt?: string
  /** Optional explicit runtime checks or test-only evidence to include in the unified TrustReport. */
  runtimeChecks?: readonly TsTrustEntry[]
  testedOnlyEntries?: readonly TsTrustEntry[]
}

export type TsProjectVerificationReport = {
  effects: TsEffectReport
  verification: TsVerifyReport
  invalidation: InvalidationPlan
  cacheStats: ProofCacheStats
  trustReport: TsTrustReport
  skippedCleanDefs: string[]
  verifiedDefs: string[]
  cache: ProofCache
}

function toCachedDefResult(fn: TsFnVerifyResult): CachedDefResult {
  return {
    defId: fn.defId,
    fnName: fn.fnName,
    file: fn.file,
    line: fn.line,
    column: fn.column,
    contract: fn.contract,
    bodyHash: fn.bodyHash,
    contractHash: fn.contractHash,
    callees: fn.callees,
    unsupported: fn.unsupported,
    obligations: fn.obligations.map(ob => ({
      id: ob.id,
      kind: ob.kind,
      description: ob.description,
      location: ob.location,
      goal: ob.goal,
      goalHash: hashGoal(ob.goal),
      proven: ob.proven,
      fastPath: ob.fastPath,
      ...(ob.strategy ? {strategy: ob.strategy} : {}),
      ...(ob.counterexample ? {counterexample: ob.counterexample} : {}),
      ...(ob.why ? {why: ob.why} : {}),
    })),
  }
}

export function verifyTsProject(
  files: TsFilesInput,
  options: TsProjectVerifyOptions = {},
): TsProjectVerificationReport {
  const mode: ProofCacheMode = options.mode ?? 'ZeroTrustReplay'
  const versionSalt = options.versionSalt ?? DEFAULT_VERSION_SALT
  const cache = options.cache ?? (options.cachePath ? loadProofCache(options.cachePath, versionSalt) : new ProofCache(versionSalt))

  // 1. Analyze effects + extract function body/contract metadata
  const effects = analyzeTsEffects(files, options.effectPolicy)
  const metadata = extractTsFnMetadata(files)

  // 2. Build next dependency graph & compute incremental invalidation plan
  const records: DefRecord[] = metadata.map(m => {
    const effSummary = effects.byDefId[m.defId]
    const mergedCallees = new Set<string>(m.callees)
    if (effSummary) {
      for (const c of effSummary.callees) mergedCallees.add(c)
    }
    return {
      defId: m.defId,
      bodyHash: m.bodyHash,
      contractHash: m.contractHash,
      effectHash: effSummary?.effectDigest ?? sha256Hex(''),
      callees: [...mergedCallees].sort(),
    }
  })
  const nextGraph = buildDepGraph(records)
  const invalidation = computeInvalidation(cache.depGraph, nextGraph)

  // Prune removed defs from defResults
  for (const removedId of invalidation.removedDefs) {
    cache.defResults.delete(removedId)
  }

  // Partition defs into those we can skip (clean + cached) vs those needing full verification
  const defsToVerify: string[] = []
  const skippedCleanDefs: string[] = []

  for (const id of invalidation.dirtyDefs) {
    defsToVerify.push(id)
  }
  for (const id of invalidation.cleanDefs) {
    const cached = cache.defResults.get(id)
    if (cached && cached.obligations.every(ob => ob.proven)) {
      skippedCleanDefs.push(id)
    } else {
      defsToVerify.push(id)
    }
  }
  defsToVerify.sort()
  skippedCleanDefs.sort()

  // 3. Verify dirty defs (with Level-B goal cache hooked in!)
  const verifyReportDirty = defsToVerify.length > 0
    ? verifyTsFunctions(files, {
        ...options.verifyOptions,
        onlyDefs: defsToVerify,
        proveGoal: (goal) => cache.getOrProveGoal(goal, mode),
      })
    : {
        functions: [],
        totalObligations: 0,
        provedObligations: 0,
        fastDischarged: 0,
        failedObligations: 0,
        allProved: true,
        allChecked: true,
      }

  const fnResultByDefId = new Map<string, TsFnVerifyResult>()
  for (const fnRes of verifyReportDirty.functions) {
    fnResultByDefId.set(fnRes.defId, fnRes)
    cache.defResults.set(fnRes.defId, toCachedDefResult(fnRes))
  }

  // 4. Reconstruct clean defs (replaying certificates in ZeroTrustReplay, or skipping in FastSkip)
  for (const cleanId of skippedCleanDefs) {
    const cached = cache.defResults.get(cleanId)!
    const obligations: TsObligationResult[] = cached.obligations.map(ob => {
      const res = cache.getOrProveGoal(ob.goal, mode)
      return {
        id: ob.id,
        kind: ob.kind,
        description: ob.description,
        location: ob.location,
        goal: ob.goal,
        proven: res.proven,
        checked: res.checked,
        fastPath: res.fastPath,
        ...(ob.strategy ? {strategy: ob.strategy} : {}),
        ...(res.tree ? {tree: res.tree} : {}),
        ...(ob.counterexample ? {counterexample: ob.counterexample} : {}),
        ...(res.why ? {why: res.why} : {}),
      }
    })
    const fnRes: TsFnVerifyResult = {
      defId: cached.defId,
      fnName: cached.fnName,
      file: cached.file,
      line: cached.line,
      column: cached.column,
      contract: cached.contract,
      bodyHash: cached.bodyHash,
      contractHash: cached.contractHash,
      callees: cached.callees,
      obligations,
      allProved: obligations.every(o => o.proven),
      allChecked: obligations.every(o => o.checked),
      unsupported: cached.unsupported,
    }
    fnResultByDefId.set(cleanId, fnRes)
  }

  // Assemble combined verification report in deterministic metadata order
  const allFunctions: TsFnVerifyResult[] = []
  let totalObligations = 0
  let provedObligations = 0
  let fastDischarged = 0
  let failedObligations = 0

  for (const m of metadata) {
    const res = fnResultByDefId.get(m.defId)
    if (!res) continue
    allFunctions.push(res)
    for (const ob of res.obligations) {
      totalObligations++
      if (ob.proven) {
        provedObligations++
        if (ob.fastPath) fastDischarged++
      } else {
        failedObligations++
      }
    }
  }

  const verification: TsVerifyReport = {
    functions: allFunctions,
    totalObligations,
    provedObligations,
    fastDischarged,
    failedObligations,
    allProved: allFunctions.every(f => f.allProved),
    allChecked: allFunctions.every(f => f.allChecked),
  }

  // 5. Update dependency graph & persist cache atomically if `cachePath` provided
  cache.depGraph = nextGraph
  if (options.cachePath) {
    saveProofCache(cache, options.cachePath)
  }

  // 6. Build unified 5-bucket TrustReport (NEVER admits unchecked/failed verdicts into `proved`!)
  const proved: TsTrustEntry[] = []
  const runtimeChecked: TsTrustEntry[] = [...(options.runtimeChecks ?? [])]
  const testedOnly: TsTrustEntry[] = [...(options.testedOnlyEntries ?? [])]
  const trusted: TsTrustEntry[] = [
    {
      name: 'kernel/kernel.ts',
      scope: 'tcb:kernel',
      detail: 'Trusted linear/integer/split-tree proof checker (`check`, `checkLaws`)',
    },
    {
      name: 'core/check.ts',
      scope: 'tcb:refutation',
      detail: 'Trusted Farkas combination & integer GCD cut refutation checker (`checkRefutation`)',
    },
    {
      name: 'typescript / runtime',
      scope: 'tcb:compiler',
      detail: 'TypeScript AST/TypeChecker front-end and JavaScript runtime semantics',
    },
  ]
  const unproved: TsTrustEntry[] = []

  // Record every verification obligation
  for (const fn of allFunctions) {
    for (const ob of fn.obligations) {
      const gHash = hashGoal(ob.goal)
      if (ob.proven && ob.checked) {
        proved.push({
          name: ob.id,
          scope: `verify:${ob.kind}`,
          detail: `${ob.description}${ob.fastPath ? ` [fast:${ob.strategy ?? 'cached'}]` : ' [kernel]'}`,
          digest: gHash,
        })
      } else if (ob.proven && !ob.checked && mode === 'FastSkip') {
        trusted.push({
          name: ob.id,
          scope: 'cache:fast-skip',
          detail: `${ob.description} (accepted from content-addressed cache without kernel replay in FastSkip mode)`,
          digest: gHash,
        })
      } else {
        const cx = ob.counterexample ? ` counterexample=${JSON.stringify(ob.counterexample)}` : ''
        const why = ob.why ? ` (${ob.why})` : ''
        unproved.push({
          name: ob.id,
          scope: `verify:${ob.kind}`,
          detail: `${ob.description} failed${cx}${why}`,
          digest: gHash,
        })
      }
    }
  }

  // Record effect audit findings
  const violationsByDef = new Map<string, number>()
  for (const v of effects.violations) {
    violationsByDef.set(v.defId, (violationsByDef.get(v.defId) ?? 0) + 1)
    unproved.push({
      name: `${v.defId}:${v.effect}`,
      scope: `effect-policy:${v.rule}`,
      detail: v.message,
      digest: effects.byDefId[v.defId]?.effectDigest,
    })
  }
  for (const fnEff of effects.functions) {
    if ((violationsByDef.get(fnEff.defId) ?? 0) === 0) {
      proved.push({
        name: fnEff.defId,
        scope: 'effect-audit',
        detail: `effect lattice audit clean (${fnEff.effects.length === 0 ? 'pure' : fnEff.effects.join(', ')})`,
        digest: fnEff.effectDigest,
      })
    }
  }

  const trustReport: TsTrustReport = {
    proved,
    runtimeChecked,
    testedOnly,
    trusted,
    unproved,
    isClean: unproved.length === 0,
  }

  return {
    effects,
    verification,
    invalidation,
    cacheStats: {...cache.stats},
    trustReport,
    skippedCleanDefs,
    verifiedDefs: defsToVerify,
    cache,
  }
}
