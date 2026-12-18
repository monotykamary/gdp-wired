import {describe, expect, test} from 'bun:test'
import {bool, forall, min, nat, proveRule, proveSteps, rule, when, yes} from './dsl.ts'
import {repairRule, synthesizeGuard} from './synth.ts'

describe('core/synth: guard synthesis and rule repair', () => {
  test('synthesizes weakest budget guard s <= b when cost c is hidden', () => {
    const draft = rule('budget')
      .params({b: nat, m: nat})
      .inputs({c: nat})
      .state({s: 0})
      .flags(() => ({admit: yes}))
      .step(({m, c, s, admit}) => ({s: when(admit, s.plus(min(c, m)), s)}))

    const bounded = draft.law('spend stays within b + m', ({s, b, m}) => s.atMost(b.plus(m)))
    expect(proveRule(draft, [bounded], {search: false}).proven).toBe(false)

    const res = draft.synthesizeGuard('admit', [bounded], {reads: ['s', 'b', 'm']})
    expect(res.proven).toBe(true)
    expect(res.checked).toBe(true)
    expect(res.weakest).toBe(true)
    expect(res.guardSource).toContain('s.atMost(b)')
    expect(res.tightWitness).toBeDefined()
    expect(res.rule).toBeDefined()

    // Re-check repaired rule directly with proveRule and run it at boundary s = b (admitted!) vs s = b + 1 (denied).
    const check = proveRule(res.rule!, [bounded], {search: false})
    expect(check.proven).toBe(true)
    expect(check.checked).toBe(true)

    const run = res.rule!.interpreter()
    let st = run.init({b: 10, m: 4})
    st = run.step({b: 10, m: 4}, st, {c: 10}) // s = 4 (capped by m = 4)
    st = run.step({b: 10, m: 4}, st, {c: 10}) // s = 8
    st = run.step({b: 10, m: 4}, st, {c: 2})  // s = 10 == b
    expect(st.scalars.s).toBe(10)
    st = run.step({b: 10, m: 4}, st, {c: 4})  // admitted at s == b -> s = 14 == b + m
    expect(st.scalars.s).toBe(14)
    st = run.step({b: 10, m: 4}, st, {c: 1})  // refused at s > b -> stays 14
    expect(st.scalars.s).toBe(14)
  })

  test('synthesizes per-key caps guard over maps and forall invariants', () => {
    const draftCaps = rule('caps')
      .params({d: nat})
      .inputs({acct: nat, day: nat, ok: bool})
      .maps({Acct: 0, Day: 0})
      .flags(() => ({granted: yes}))
      .step(({acct, day, granted, Acct, Day}) => ({
        Acct: Acct.bump(acct, granted),
        Day: Day.bump(day, granted),
      }))

    const acctCap = draftCaps.law('acct cap', ({Acct}) => forall(k => Acct.at(k).atMost(1)))
    const dayCap = draftCaps.law('day cap', ({Day, d}) => forall(k => Day.at(k).atMost(d)))
    const onlyWhenOk = draftCaps.stepLaw('only grant when ok', ({ok, granted}) => granted.implies(ok))

    const res = synthesizeGuard(draftCaps, 'granted', [acctCap, dayCap], {
      reads: ['ok', 'Acct', 'Day', 'd'],
      stepLaws: [onlyWhenOk],
    })

    expect(res.proven).toBe(true)
    expect(res.checked).toBe(true)
    expect(res.weakest).toBe(true)
    expect(res.guardSource).toMatch(/Acct\.at\(acct\)\.(atMost\(0\)|lt\(1\))/)
    expect(res.guardSource).toContain('Day.at(day).lt(d)')
    expect(res.guardSource).toContain('ok')

    const verified = proveSteps(res.rule!, [acctCap, dayCap], [onlyWhenOk], {search: false})
    expect(verified.proven).toBe(true)
    expect(verified.checked).toBe(true)
  })

  test('synthesizes exact guard when incoming request cost is visible', () => {
    const draft = rule('strict-budget')
      .params({cap: nat})
      .inputs({cost: nat})
      .state({used: 0})
      .flags(() => ({allow: yes}))
      .step(({used, cost, allow}) => ({used: when(allow, used.plus(cost), used)}))

    const law = draft.law('used <= cap', ({used, cap}) => used.atMost(cap))
    const repaired = draft.repairGuard('allow', [law], {reads: ['used', 'cost', 'cap']})
    expect(repairRule(draft, 'allow', [law], {reads: ['used', 'cost', 'cap']}).machine.step.flags).toEqual(repaired.machine.step.flags)

    expect(proveRule(repaired, [law], {search: false}).checked).toBe(true)
    const run = repaired.interpreter()
    let st = run.init({cap: 10})
    st = run.step({cap: 10}, st, {cost: 7})
    expect(st.scalars.used).toBe(7)
    st = run.step({cap: 10}, st, {cost: 4}) // 7 + 4 > 10 -> denied
    expect(st.scalars.used).toBe(7)
    st = run.step({cap: 10}, st, {cost: 3}) // 7 + 3 <= 10 -> allowed
    expect(st.scalars.used).toBe(10)
  })

  test('handles trivially safe and impossible-to-admit rules cleanly', () => {
    const safe = rule('already-safe')
      .params({cap: nat})
      .inputs({c: nat})
      .state({s: 0})
      .flags(() => ({go: yes}))
      .step(({s, cap, c, go}) => ({s: when(go, min(s.plus(c), cap), s)}))
    const safeLaw = safe.law('s <= cap', ({s, cap}) => s.atMost(cap))
    const rSafe = synthesizeGuard(safe, 'go', [safeLaw])
    expect(rSafe.proven).toBe(true)
    expect(rSafe.checked).toBe(true)
    expect(rSafe.guardSource).toBe('() => yes')

    const unsafe = rule('always-breaks')
      .inputs({c: nat})
      .state({s: 0})
      .flags(() => ({go: yes}))
      .step(({s, go}) => ({s: when(go, s.plus(1), s)}))
    const zeroLaw = unsafe.law('s == 0', ({s}) => s.eq(0))
    const rZero = synthesizeGuard(unsafe, 'go', [zeroLaw], {reads: ['s']})
    expect(rZero.proven).toBe(true)
    expect(rZero.checked).toBe(true)
    expect(rZero.weakest).toBe(true)
    expect(rZero.rule!.interpreter().step({}, rZero.rule!.interpreter().init({}), {c: 1}).scalars.s).toBe(0)
  })

  test('refuses missing flag, empty laws, or unknown read cleanly', () => {
    const r = rule('r').inputs({c: nat}).state({s: 0}).flags(() => ({go: yes})).step(({s}) => ({s}))
    const law = r.law('s == 0', ({s}) => s.eq(0))
    expect(synthesizeGuard(r, 'nope', [law]).proven).toBe(false)
    expect(synthesizeGuard(r, 'go', []).proven).toBe(false)
    expect(synthesizeGuard(r, 'go', [law], {reads: ['ghost']}).proven).toBe(false)
  })
})
