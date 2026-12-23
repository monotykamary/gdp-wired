import {describe, expect, test} from 'bun:test'
import * as fs from 'node:fs'
import * as os from 'node:os'
import * as path from 'node:path'
import {type Goal, check, checkLaws} from '../kernel/kernel.ts'
import {type Law, type Machine, atMost, ite, less, n, plus, x} from './machine.ts'
import {
  ProofCache,
  buildDepGraph,
  computeInvalidation,
  hashGoal,
  hashMachineLaws,
  loadProofCache,
  saveProofCache,
  verifyTsProject,
} from './proof-cache.ts'

describe('core/proof-cache: Level A Dependency Graph & Contract/Effect Early Cutoff', () => {
  test('body-only edit triggers early cutoff while contract or effect edits transitively dirty callers (cycle-safe)', () => {
    const prev = buildDepGraph([
      {defId: 'leaf', bodyHash: 'b1', contractHash: 'c1', effectHash: 'e1', callees: []},
      {defId: 'mid', bodyHash: 'b2', contractHash: 'c2', effectHash: 'e2', callees: ['leaf']},
      {defId: 'top', bodyHash: 'b3', contractHash: 'c3', effectHash: 'e3', callees: ['mid']},
      {defId: 'other', bodyHash: 'b4', contractHash: 'c4', effectHash: 'e4', callees: []},
    ])

    // 1. Edit leaf body ONLY -> early cutoff: mid, top, other stay clean!
    const bodyOnly = buildDepGraph([
      {defId: 'leaf', bodyHash: 'b1_v2', contractHash: 'c1', effectHash: 'e1', callees: []},
      {defId: 'mid', bodyHash: 'b2', contractHash: 'c2', effectHash: 'e2', callees: ['leaf']},
      {defId: 'top', bodyHash: 'b3', contractHash: 'c3', effectHash: 'e3', callees: ['mid']},
      {defId: 'other', bodyHash: 'b4', contractHash: 'c4', effectHash: 'e4', callees: []},
    ])
    const plan1 = computeInvalidation(prev, bodyOnly)
    expect(plan1.dirtyDefs).toEqual(['leaf'])
    expect(plan1.cutoffDefs).toEqual(['leaf'])
    expect(plan1.cleanDefs).toEqual(['mid', 'other', 'top'])

    // 2. Edit leaf contractHash -> transitively dirties mid and top, other stays clean!
    const contractEdit = buildDepGraph([
      {defId: 'leaf', bodyHash: 'b1', contractHash: 'c1_v2', effectHash: 'e1', callees: []},
      {defId: 'mid', bodyHash: 'b2', contractHash: 'c2', effectHash: 'e2', callees: ['leaf']},
      {defId: 'top', bodyHash: 'b3', contractHash: 'c3', effectHash: 'e3', callees: ['mid']},
      {defId: 'other', bodyHash: 'b4', contractHash: 'c4', effectHash: 'e4', callees: []},
    ])
    const plan2 = computeInvalidation(prev, contractEdit)
    expect(plan2.dirtyDefs).toEqual(['leaf', 'mid', 'top'])
    expect(plan2.cutoffDefs).toEqual([])
    expect(plan2.cleanDefs).toEqual(['other'])
    expect(plan2.reasons.top!.some(r => r.kind === 'callee-contract-changed')).toBe(true)

    // 3. Edit leaf effectHash -> transitively dirties mid and top!
    const effectEdit = buildDepGraph([
      {defId: 'leaf', bodyHash: 'b1', contractHash: 'c1', effectHash: 'e1_v2', callees: []},
      {defId: 'mid', bodyHash: 'b2', contractHash: 'c2', effectHash: 'e2', callees: ['leaf']},
      {defId: 'top', bodyHash: 'b3', contractHash: 'c3', effectHash: 'e3', callees: ['mid']},
      {defId: 'other', bodyHash: 'b4', contractHash: 'c4', effectHash: 'e4', callees: []},
    ])
    const plan3 = computeInvalidation(prev, effectEdit)
    expect(plan3.dirtyDefs).toEqual(['leaf', 'mid', 'top'])
    expect(plan3.reasons.mid!.some(r => r.kind === 'callee-effect-changed')).toBe(true)

    // 4. Mutual recursion cycle terminates cleanly
    const cycPrev = buildDepGraph([
      {defId: 'a', bodyHash: '1', contractHash: 'c1', effectHash: 'e1', callees: ['b']},
      {defId: 'b', bodyHash: '1', contractHash: 'c2', effectHash: 'e2', callees: ['a']},
    ])
    const cycNext = buildDepGraph([
      {defId: 'a', bodyHash: '2', contractHash: 'c1_new', effectHash: 'e1', callees: ['b']},
      {defId: 'b', bodyHash: '1', contractHash: 'c2', effectHash: 'e2', callees: ['a']},
    ])
    const planCyc = computeInvalidation(cycPrev, cycNext)
    expect(planCyc.dirtyDefs).toEqual(['a', 'b'])
    expect(planCyc.cleanDefs).toEqual([])
  })
})

describe('core/proof-cache: Level B Content-Addressed Cache, Persistence & Zero-Trust Tamper Detection', () => {
  test('content-addresses goals, persists atomically, replays via kernel.check, and catches tampered certificates', () => {
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'gdp-proof-cache-'))
    try {
      const cacheFile = path.join(tmpDir, 'cache.json')
      const goal1: Goal = {
        name: 'fnA: bounds',
        hyps: [atMost(x('a'), x('b')), atMost(x('b'), x('c')), less(x('c'), x('a'))],
      }
      const goalSameContent: Goal = {
        name: 'fnB: identical logical goal',
        hyps: [atMost(x('a'), x('b')), atMost(x('b'), x('c')), less(x('c'), x('a'))],
      }
      expect(hashGoal(goal1)).toBe(hashGoal(goalSameContent))

      const cache = new ProofCache()
      const miss = cache.getOrProveGoal(goal1, 'ZeroTrustReplay')
      expect(miss.proven).toBe(true)
      expect(miss.checked).toBe(true)
      expect(miss.fromCache).toBe(false)
      expect(cache.stats.goalMisses).toBe(1)

      // Hit on renamed goal with identical hypotheses in ZeroTrustReplay mode
      const hitReplay = cache.getOrProveGoal(goalSameContent, 'ZeroTrustReplay')
      expect(hitReplay.proven).toBe(true)
      expect(hitReplay.checked).toBe(true)
      expect(hitReplay.fromCache).toBe(true)
      expect(hitReplay.replayed).toBe(true)
      expect(cache.stats.goalHits).toBe(1)
      expect(cache.stats.replayVerified).toBe(1)

      // Hit in FastSkip mode does NOT replay kernel.check and honestly marks checked: false
      const hitSkip = cache.getOrProveGoal(goal1, 'FastSkip')
      expect(hitSkip.proven).toBe(true)
      expect(hitSkip.checked).toBe(false)
      expect(hitSkip.fromCache).toBe(true)
      expect(hitSkip.replayed).toBe(false)
      expect(cache.stats.fastSkips).toBe(1)

      // Persist atomically to disk, tamper with the cached proof tree on disk, and reload!
      saveProofCache(cache, cacheFile)
      const onDisk = JSON.parse(fs.readFileSync(cacheFile, 'utf8')) as {
        goals: Record<string, {tree: unknown}>
      }
      onDisk.goals[miss.goalHash]!.tree = {leaf: [{kind: 'input', index: 0}]} // bogus non-refutation!
      fs.writeFileSync(cacheFile, JSON.stringify(onDisk), 'utf8')

      const reloaded = loadProofCache(cacheFile)
      const recovered = reloaded.getOrProveGoal(goal1, 'ZeroTrustReplay')
      expect(recovered.proven).toBe(true)
      expect(recovered.checked).toBe(true)
      expect(recovered.tamperedRejected).toBe(true)
      expect(recovered.fromCache).toBe(false)
      expect(reloaded.stats.replayRejectedTampered).toBe(1)
      expect(check(goal1, recovered.tree!)).toBe(true)

      // Subsequent replay uses the healed entry cleanly!
      const healedHit = reloaded.getOrProveGoal(goal1, 'ZeroTrustReplay')
      expect(healedHit.fromCache).toBe(true)
      expect(healedHit.replayed).toBe(true)
      expect(healedHit.checked).toBe(true)
      expect(reloaded.stats.replayRejectedTampered).toBe(1)

      // Version salt mismatch fails closed to empty cache
      const wrongSalt = loadProofCache(cacheFile, 'gdp-wired@999.0.0')
      expect(wrongSalt.goals.size).toBe(0)
    } finally {
      fs.rmSync(tmpDir, {recursive: true, force: true})
    }
  })

  test('caches Machine + Law[] proofs, replays via kernel.checkLaws, and rejects tampered LawsProof', () => {
    const machine: Machine = {
      name: 'budget-cap',
      params: ['cap'],
      inputs: ['amt'],
      state: {spent: n(0)},
      step: {
        state: {
          spent: ite(atMost(plus(x('spent'), x('amt')), x('cap')), plus(x('spent'), x('amt')), x('spent')),
        },
      },
    }
    const laws: Law[] = [
      {name: 'never-over-cap', holds: atMost(x('spent'), x('cap'))},
    ]

    const cache = new ProofCache()
    const keyHash = hashMachineLaws(machine, laws)

    const r1 = cache.getOrProveMachineLaws(machine, laws, 'ZeroTrustReplay')
    expect(r1.proven).toBe(true)
    expect(r1.checked).toBe(true)
    expect(r1.fromCache).toBe(false)
    expect(r1.keyHash).toBe(keyHash)
    expect(checkLaws(machine, laws, r1.proof!)).toBe(true)

    const r2 = cache.getOrProveMachineLaws(machine, laws, 'ZeroTrustReplay')
    expect(r2.proven).toBe(true)
    expect(r2.checked).toBe(true)
    expect(r2.fromCache).toBe(true)
    expect(r2.replayed).toBe(true)
    expect(cache.stats.lawsHits).toBe(1)
    expect(cache.stats.replayVerified).toBe(1)

    // Tamper with cached LawsProof tree -> ZeroTrustReplay rejects, re-proves, and replaces!
    const cachedEntry = cache.machineLaws.get(keyHash)!
    const firstGoalName = Object.keys(cachedEntry.proof.trees)[0]!
    cachedEntry.proof.trees[firstGoalName] = {leaf: []}

    const r3 = cache.getOrProveMachineLaws(machine, laws, 'ZeroTrustReplay')
    expect(r3.proven).toBe(true)
    expect(r3.checked).toBe(true)
    expect(r3.tamperedRejected).toBe(true)
    expect(cache.stats.replayRejectedTampered).toBe(1)
    expect(checkLaws(machine, laws, r3.proof!)).toBe(true)
  })
})

describe('core/proof-cache: Unified verifyTsProject & 5-Bucket TrustReport', () => {
  test('runs incremental early-cutoff workflow, zero-trust replay, effect-policy audit, and 5-bucket TrustReport', () => {
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'gdp-ts-project-'))
    try {
      const cachePath = path.join(tmpDir, 'project-cache.json')

      const filesV1 = {
        'math.ts': `
          /**
           * @effects pure
           * @requires lo <= hi
           * @ensures result >= lo && result <= hi
           */
          export function clamp(x: number, lo: number, hi: number): number {
            if (x < lo) return lo
            if (x > hi) return hi
            return x
          }
        `,
        'service.ts': `
          import { clamp } from './math.ts'

          /**
           * @effects pure
           * @requires arr.length > 0
           * @ensures result >= 0 && result < arr.length
           */
          export function safeIndex(idx: number, arr: number[]): number {
            const i = clamp(idx, 0, arr.length - 1)
            return arr[i]! >= 0 ? i : i
          }
        `,
      }

      // Run 1: Cold verification -> all proved & checked, TrustReport clean, cache saved to disk
      const run1 = verifyTsProject(filesV1, {
        cachePath,
        mode: 'ZeroTrustReplay',
        runtimeChecks: [{name: 'api-schema', scope: 'runtime:input', detail: 'zod request validator'}],
        testedOnlyEntries: [{name: 'fuzz-10k', scope: 'test:fuzz', detail: '10k random inputs'}],
      })
      expect(run1.effects.clean).toBe(true)
      expect(run1.verification.allProved).toBe(true)
      expect(run1.verification.allChecked).toBe(true)
      expect(run1.trustReport.isClean).toBe(true)
      expect(run1.trustReport.unproved).toEqual([])
      expect(run1.trustReport.proved.length).toBeGreaterThanOrEqual(4)
      expect(run1.trustReport.runtimeChecked).toHaveLength(1)
      expect(run1.trustReport.testedOnly).toHaveLength(1)
      expect(run1.trustReport.trusted.length).toBeGreaterThanOrEqual(3)
      expect(fs.existsSync(cachePath)).toBe(true)

      // Run 2: Refactor `clamp` body ONLY (same contract, still pure) -> EARLY CUTOFF!
      // `service.ts::safeIndex` stays clean and is skipped (replayed from disk cache in ZeroTrustReplay)!
      const filesV2 = {
        ...filesV1,
        'math.ts': `
          /**
           * @effects pure
           * @requires lo <= hi
           * @ensures result >= lo && result <= hi
           */
          export function clamp(x: number, lo: number, hi: number): number {
            return Math.min(hi, Math.max(lo, x))
          }
        `,
      }
      const run2 = verifyTsProject(filesV2, {cachePath, mode: 'ZeroTrustReplay'})
      expect(run2.invalidation.dirtyDefs).toEqual(['math.ts::clamp'])
      expect(run2.invalidation.cutoffDefs).toEqual(['math.ts::clamp'])
      expect(run2.invalidation.cleanDefs).toEqual(['service.ts::safeIndex'])
      expect(run2.skippedCleanDefs).toEqual(['service.ts::safeIndex'])
      expect(run2.verifiedDefs).toEqual(['math.ts::clamp'])
      expect(run2.cacheStats.replayVerified).toBeGreaterThan(0)
      expect(run2.trustReport.isClean).toBe(true)
      expect(run2.verification.allChecked).toBe(true)

      // Run 3: FastSkip mode on identical project skips kernel replay honestly (records cache:fast-skip in trusted)
      const run3Skip = verifyTsProject(filesV2, {cachePath, mode: 'FastSkip'})
      expect(run3Skip.skippedCleanDefs).toEqual(['math.ts::clamp', 'service.ts::safeIndex'])
      expect(run3Skip.cacheStats.fastSkips).toBeGreaterThan(0)
      expect(run3Skip.trustReport.trusted.some(e => e.scope === 'cache:fast-skip')).toBe(true)
      expect(run3Skip.trustReport.isClean).toBe(true)

      // Run 4: Inject sneaky `Date.now()` into `clamp` -> effectHash changes -> transitively dirties `safeIndex` -> UNCLEAN TrustReport!
      const filesV4 = {
        ...filesV2,
        'math.ts': `
          /**
           * @effects nondet
           * @requires lo <= hi
           * @ensures result >= lo && result <= hi
           */
          export function clamp(x: number, lo: number, hi: number): number {
            const _t = Date.now()
            return Math.min(hi, Math.max(lo, x))
          }
        `,
      }
      const run4 = verifyTsProject(filesV4, {cachePath, mode: 'ZeroTrustReplay'})
      expect(run4.invalidation.dirtyDefs).toEqual(['math.ts::clamp', 'service.ts::safeIndex'])
      expect(run4.effects.clean).toBe(false)
      expect(run4.effects.violations.some(v => v.defId === 'service.ts::safeIndex' && v.effect === 'Nondet')).toBe(true)
      expect(run4.trustReport.isClean).toBe(false)
      expect(run4.trustReport.unproved.some(e => e.scope.startsWith('effect-policy:'))).toBe(true)
    } finally {
      fs.rmSync(tmpDir, {recursive: true, force: true})
    }
  })

  test('failing contract puts counterexample into TrustReport.unproved (never into proved)', () => {
    const rep = verifyTsProject({
      'pages.ts': `
        /**
         * @requires rows >= 0
         * @ensures result * 25 >= rows
         */
        export function pagesBuggy(rows: number): number {
          return Math.floor(rows / 25)
        }
      `,
    })
    expect(rep.verification.allProved).toBe(false)
    expect(rep.trustReport.isClean).toBe(false)
    expect(rep.trustReport.unproved).toHaveLength(1)
    expect(rep.trustReport.unproved[0]!.detail).toContain('counterexample=')
    expect(rep.trustReport.proved.some(e => e.scope.startsWith('verify:'))).toBe(false)
  })
})
