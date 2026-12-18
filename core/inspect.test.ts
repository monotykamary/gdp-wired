import {describe, expect, test} from 'bun:test'
import {min, nat, oneOf, rule, when} from './dsl.ts'
import {auditRule, boundsOf} from './inspect.ts'

describe('core/inspect: rule hygiene audits and tight extremal bounds', () => {
  test('auditRule detects dead flags, vacuous step laws, shadowed arms, and unsatisfiable preconditions', () => {
    const pricing = rule('discount-policy')
      .params({maxDiscount: nat})
      .inputs({tier: oneOf('free', 'pro', 'enterprise'), coupon: nat})
      .state({applied: 0})
      .flags(({tier, coupon}) => ({
        isVip: tier.is('enterprise').and(coupon.gt(50)),
        unreachablePromo: tier.is('free').and(tier.is('pro')),
      }))
      .step(({coupon, maxDiscount, isVip}) => ({
        // Inner `isVip` arm in the else branch is shadowed because outer `when(isVip, ...)` already handled it!
        applied: when(
          isVip,
          maxDiscount,
          when(isVip, 0, when(coupon.atMost(maxDiscount), coupon, maxDiscount)),
        ),
      }))

    const law = pricing.law('discount capped', ({applied, maxDiscount}) => applied.atMost(maxDiscount))
    const vacStep = pricing.stepLaw(
      'promo never triggers',
      ({applied}, after) => after.applied.eq(applied),
      ({unreachablePromo}) => unreachablePromo,
    )

    const report = auditRule(pricing, [law], {stepLaws: [vacStep]})
    expect(report.clean).toBe(false)
    expect(report.preUnsatisfiable).toBe(false)
    expect(report.deadFlags.map(f => f.name)).toEqual(['unreachablePromo'])
    expect(report.vacuousStepLaws.map(s => s.name)).toEqual(['promo never triggers'])
    expect(report.shadowedArms.length).toBeGreaterThanOrEqual(1)

    // Unsatisfiable precondition caught
    const badPre = rule('bad-pre')
      .params({a: nat, b: nat})
      .pre(({a, b}) => a.lt(b).and(b.lt(a)))
      .inputs({c: nat})
      .state({s: 0})
      .step(({s}) => ({s}))
    expect(auditRule(badPre).preUnsatisfiable).toBe(true)

    // Clean healthy rule passes with clean: true
    const clean = rule('clean-counter')
      .params({cap: nat})
      .inputs({c: nat})
      .state({s: 0})
      .flags(({s, c, cap}) => ({fits: s.plus(c).atMost(cap)}))
      .step(({s, c, fits}) => ({s: when(fits, s.plus(c), s)}))
    const cleanReport = auditRule(clean, [clean.law('s <= cap', ({s, cap}) => s.atMost(cap))])
    expect(cleanReport.clean).toBe(true)
    expect(cleanReport.deadFlags).toEqual([])
    expect(cleanReport.shadowedArms).toEqual([])
  })

  test('boundsOf finds exact tight upper bound b + m on budget rule with witness', () => {
    const budget = rule('budget')
      .params({b: nat, m: nat})
      .inputs({c: nat})
      .state({s: 0})
      .step(({b, m, c, s}) => ({s: when(s.lt(b), s.plus(min(c, m)), s)}))

    const report = boundsOf(budget, ({s}) => s!, {over: ({b, m}) => [b!, m!]})
    expect(report.upper).toBeDefined()
    expect(report.upper!.proven).toBe(true)
    expect(report.upper!.checked).toBe(true)
    expect(report.upper!.text).toBe('b + m')
    expect(report.upper!.tight).toBe(true)
    expect(report.upper!.tightWitness).toBeDefined()
    expect(report.upper!.tightWitness!.value).toBe(report.upper!.tightWitness!.boundValue)
  })

  test('boundsOf finds both tight lower and upper bounds on a floored counter', () => {
    const floored = rule('floored')
      .params({floor: nat, span: nat})
      .inputs({delta: nat})
      .state({x: ({floor}) => floor})
      .step(({x, floor, span, delta}) => ({
        x: when(x.plus(delta).atMost(floor.plus(span)), x.plus(delta), x),
      }))

    const report = boundsOf(floored, ({x}) => x!, {
      over: ({floor, span}) => [floor!, span!],
      direction: 'both',
    })
    expect(report.lower?.proven).toBe(true)
    expect(report.lower?.text).toBe('floor')
    expect(report.lower?.tight).toBe(true)
    expect(report.upper?.proven).toBe(true)
    expect(report.upper?.text).toBe('floor + span')
    expect(report.upper?.tight).toBe(true)
  })
})
