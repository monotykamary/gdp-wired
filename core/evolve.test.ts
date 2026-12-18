import {describe, expect, test} from 'bun:test'
import {nat, rule, when} from './dsl.ts'
import {diffRules, proveMigration} from './evolve.ts'

describe('core/evolve: semantic rule diffing and live-state migration proofs', () => {
  const quotaV1 = rule('quota-v1')
    .params({cap: nat})
    .inputs({cost: nat})
    .state({used: 0})
    .flags(({used, cost, cap}) => ({allow: used.plus(cost).atMost(cap)}))
    .step(({used, cost, allow}) => ({used: when(allow, used.plus(cost), used)}))

  const quotaV2Burst = rule('quota-v2-burst')
    .params({cap: nat, maxBurst: nat})
    .inputs({cost: nat})
    .state({remaining: ({cap}) => cap})
    .flags(({remaining, cost, maxBurst}) => ({allow: cost.atMost(remaining).and(cost.atMost(maxBurst))}))
    .step(({remaining, cost, allow}) => ({remaining: when(allow, remaining.minus(cost), remaining)}))

  const quotaV2Refactor = rule('quota-v2-refactor')
    .params({cap: nat})
    .inputs({cost: nat})
    .state({remaining: ({cap}) => cap})
    .flags(({remaining, cost}) => ({allow: cost.atMost(remaining)}))
    .step(({remaining, cost, allow}) => ({remaining: when(allow, remaining.minus(cost), remaining)}))

  const v1Inv = quotaV1.law('used <= cap', ({used, cap}) => used.atMost(cap))
  const v2BurstInv = quotaV2Burst.law('remaining <= cap', ({remaining, cap}) => remaining.atMost(cap))
  const v2RefactorInv = quotaV2Refactor.law('remaining <= cap', ({remaining, cap}) => remaining.atMost(cap))

  test('diffRules proves strictly_tighter with stateMap and returns concrete newlyDenied witness', () => {
    const diff = diffRules(quotaV1, quotaV2Burst, {
      compare: 'allow',
      oldLaws: [v1Inv],
      stateMap: ({used, cap}) => ({remaining: cap!.minus(used!)}),
    })
    expect(diff.relation).toBe('strictly_tighter')
    expect(diff.newlyAllowed.possible).toBe(false)
    expect(diff.newlyAllowed.proven).toBe(true)
    expect(diff.newlyAllowed.checked).toBe(true)
    expect(diff.newlyDenied.possible).toBe(true)
    expect(diff.newlyDenied.witness).toBeDefined()
    const w = diff.newlyDenied.witness!
    expect(w.input.cost!).toBeGreaterThan(w.params.maxBurst!)
    expect(w.state.used! + w.input.cost!).toBeLessThanOrEqual(w.params.cap!)
  })

  test('diffRules proves equivalent on pure state refactor', () => {
    const diff = diffRules(quotaV1, quotaV2Refactor, {
      compare: 'allow',
      oldLaws: [v1Inv],
      stateMap: ({used, cap}) => ({remaining: cap!.minus(used!)}),
    })
    expect(diff.relation).toBe('equivalent')
    expect(diff.newlyAllowed.proven).toBe(true)
    expect(diff.newlyDenied.proven).toBe(true)
  })

  test('diffRules detects strictly_looser (same-state & trace-wise) and incomparable policies', () => {
    // At the same state, ignoring `cost` is strictly looser; over multi-step traces it is incomparable
    // because admitting an oversized spend on step 1 exhausts `used > cap` and causes step 2 to be denied!
    const overshoot = rule('quota-overshoot')
      .params({cap: nat})
      .inputs({cost: nat})
      .state({used: 0})
      .flags(({used, cap}) => ({allow: used.atMost(cap)}))
      .step(({used, cost, allow}) => ({used: when(allow, used.plus(cost), used)}))

    const dSameState = diffRules(quotaV1, overshoot, {
      compare: 'allow',
      oldLaws: [v1Inv],
      stateMap: ({used}) => ({used: used!}),
    })
    expect(dSameState.relation).toBe('strictly_looser')
    expect(dSameState.newlyDenied.proven).toBe(true)
    expect(dSameState.newlyAllowed.possible).toBe(true)
    expect(dSameState.newlyAllowed.witness).toBeDefined()

    const dMultiStep = diffRules(quotaV1, overshoot, {compare: 'allow', oldLaws: [v1Inv]})
    expect(dMultiStep.relation).toBe('incomparable')
    expect(dMultiStep.newlyAllowed.possible).toBe(true)
    expect(dMultiStep.newlyDenied.possible).toBe(true)

    // Trace-wise strictly looser: always allows (same state transition when allowed, never blocks future steps)
    const alwaysAllow = rule('quota-always-allow')
      .params({cap: nat})
      .inputs({cost: nat})
      .state({used: 0})
      .flags(({used, cost, cap}) => ({allow: used.plus(cost).atMost(cap).or(used.atMost(cap.plus(100)))}))
      .step(({used, cost}) => ({used: used.plus(cost)}))
    const unconditional = rule('quota-unconditional')
      .params({cap: nat})
      .inputs({cost: nat})
      .state({used: 0})
      .flags(({used}) => ({allow: used.atLeast(0)}))
      .step(({used, cost}) => ({used: used.plus(cost)}))

    const dTraceLoose = diffRules(quotaV1, unconditional, {compare: 'allow', oldLaws: [v1Inv]})
    expect(dTraceLoose.relation).toBe('strictly_looser')
    expect(dTraceLoose.newlyDenied.proven).toBe(true)
    expect(dTraceLoose.newlyAllowed.possible).toBe(true)
    void alwaysAllow

    const strictA = rule('strict-a')
      .params({cap: nat})
      .inputs({cost: nat})
      .state({used: 0})
      .flags(({used, cost, cap}) => ({allow: used.plus(cost).atMost(cap).and(cost.atLeast(2))}))
      .step(({used, cost, allow}) => ({used: when(allow, used.plus(cost), used)}))

    const strictB = rule('strict-b')
      .params({cap: nat})
      .inputs({cost: nat})
      .state({used: 0})
      .flags(({used, cost, cap}) => ({allow: used.plus(cost).atMost(cap).and(cost.atMost(3))}))
      .step(({used, cost, allow}) => ({used: when(allow, used.plus(cost), used)}))

    const dInc = diffRules(strictA, strictB, {compare: 'allow'})
    expect(dInc.relation).toBe('incomparable')
    expect(dInc.newlyAllowed.possible).toBe(true)
    expect(dInc.newlyDenied.possible).toBe(true)
  })

  test('proveMigration proves safe live-state migration and catches broken migrations', () => {
    const ok = proveMigration(quotaV1, quotaV2Burst, {
      v1Laws: [v1Inv],
      v2Laws: [v2BurstInv],
      migrate: ({used, cap}) => ({remaining: cap!.minus(used!)}),
      preserves: ({used, cap}, next) => next.remaining!.plus(used!).eq(cap!),
    })
    expect(ok.proven).toBe(true)
    expect(ok.checked).toBe(true)
    expect(ok.v1Inductive.checked).toBe(true)
    expect(ok.migrationLands.checked).toBe(true)
    expect(ok.v2Inductive.checked).toBe(true)

    // Broken migration: sets remaining = cap + 1, violating v2's invariant remaining <= cap!
    const bad = proveMigration(quotaV1, quotaV2Refactor, {
      v1Laws: [v1Inv],
      v2Laws: [v2RefactorInv],
      migrate: ({cap}) => ({remaining: cap!.plus(1)}),
    })
    expect(bad.proven).toBe(false)
    expect(bad.v1Inductive.checked).toBe(true)
    expect(bad.migrationLands.proven).toBe(false)
    expect(bad.v2Inductive.checked).toBe(true)
  })
})
