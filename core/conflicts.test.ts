import {describe, expect, test} from 'bun:test'
import {decimal, forall, nat, rule, when} from './dsl.ts'
import {checkConflicts} from './conflicts.ts'

describe('core/conflicts: codebase-wide multi-rule conflict detection', () => {
  test('Pass 1: detects kind mismatch (decimal(2) vs decimal(6)), init mismatch, and scalar/map collision', () => {
    const billing = rule('billing')
      .params({limit: decimal(2)})
      .inputs({amt: nat})
      .state({balance: 0})
      .step(({balance}) => ({balance}))

    const refund = rule('refund')
      .params({limit: decimal(6)})
      .inputs({amt: nat})
      .state({balance: 100})
      .step(({balance}) => ({balance}))

    const report = checkConflicts([
      {name: 'billing', rule: billing},
      {name: 'refund', rule: refund},
    ])
    expect(report.conflictFree).toBe(false)
    expect(report.schemaConflicts.some(c => c.kind === 'kind-mismatch' && c.symbol === 'limit')).toBe(true)
    expect(report.schemaConflicts.some(c => c.kind === 'init-mismatch' && c.symbol === 'balance')).toBe(true)

    const mapRule = rule('as-map').inputs({k: nat}).maps({balance: 0}).step(({k, balance}) => ({balance: balance.set(k, 1)}))
    const colReport = checkConflicts([
      {name: 'billing', rule: billing},
      {name: 'as-map', rule: mapRule},
    ])
    expect(colReport.schemaConflicts.some(c => c.kind === 'scalar-map-collision' && c.symbol === 'balance')).toBe(true)
  })

  test('Pass 2: detects mutually unsatisfiable preconditions and contradictory invariants across rules', () => {
    const ruleA = rule('service-a')
      .params({cap: nat})
      .pre(({cap}) => cap.atMost(100))
      .inputs({c: nat})
      .state({x: 0})
      .step(({x}) => ({x}))
    const ruleB = rule('service-b')
      .params({cap: nat})
      .pre(({cap}) => cap.atLeast(200))
      .inputs({c: nat})
      .state({x: 0})
      .step(({x}) => ({x}))

    const preRep = checkConflicts([
      {name: 'service-a', rule: ruleA},
      {name: 'service-b', rule: ruleB},
    ])
    expect(preRep.conflictFree).toBe(false)
    expect(preRep.satisfiabilityConflicts.some(c => c.kind === 'unsatisfiable-pre' && c.proven && c.checked)).toBe(true)

    // Contradictory invariants on shared scalar `x`: x <= 5 vs x >= 10
    const lowRule = rule('low').inputs({c: nat}).state({x: 0}).step(({x}) => ({x}))
    const highRule = rule('high').inputs({c: nat}).state({x: 0}).step(({x}) => ({x}))
    const lawRep = checkConflicts([
      {name: 'low', rule: lowRule, laws: [lowRule.law('x <= 5', ({x}) => x.atMost(5))]},
      {name: 'high', rule: highRule, laws: [highRule.law('x >= 10', ({x}) => x.atLeast(10))]},
    ])
    expect(lawRep.conflictFree).toBe(false)
    expect(lawRep.satisfiabilityConflicts.some(c => c.kind === 'contradictory-laws' && c.proven && c.checked)).toBe(true)
  })

  test('Pass 3 (Owicki-Gries): catches mutual-writer interference (refund breaking checkout) and proves conflict-free fix (with bindings)', () => {
    // Checkout reserves from `balance[acct]` and deposits into `balance[acct]`, maintaining `reserved[a] <= balance[a]`.
    const checkout = rule('checkout')
      .inputs({acct: nat, amt: nat, op: nat})
      .maps({balance: 0, reserved: 0})
      .step(({acct, amt, op, balance, reserved}) => ({
        balance: balance.set(acct, when(op.eq(0), balance.at(acct).plus(amt), balance.at(acct))),
        reserved: reserved.set(
          acct,
          when(
            op.eq(1).and(reserved.at(acct).plus(amt).atMost(balance.at(acct))),
            reserved.at(acct).plus(amt),
            reserved.at(acct),
          ),
        ),
      }))
    const checkoutLaw = checkout.law('reserved <= balance', ({reserved, balance}) =>
      forall(a => reserved.at(a).atMost(balance.at(a))),
    )

    // Buggy refund (in another file, using local alias `acctBal`!) deducts from `acctBal` without checking `reserved`.
    const buggyRefund = rule('refund-buggy')
      .inputs({acct: nat, amt: nat})
      .maps({acctBal: 0})
      .step(({acct, amt, acctBal}) => ({
        acctBal: acctBal.set(acct, when(amt.atMost(acctBal.at(acct)), acctBal.at(acct).minus(amt), acctBal.at(acct))),
      }))

    const bad = checkConflicts([
      {name: 'checkout', rule: checkout, laws: [checkoutLaw]},
      {name: 'refund', rule: buggyRefund, bindings: {acctBal: 'balance'}},
    ])
    expect(bad.conflictFree).toBe(false)
    expect(bad.interferenceConflicts.length).toBe(1)
    expect(bad.interferenceConflicts[0]!.writer).toBe('refund')
    expect(bad.interferenceConflicts[0]!.target).toBe('checkout')
    expect(bad.interferenceConflicts[0]!.law).toBe('reserved <= balance')
    expect(bad.interferenceConflicts[0]!.sharedSymbols).toEqual(['balance'])
    expect(bad.interferenceConflicts[0]!.interleavedRun).toBeDefined()

    // Fixed mutual writer: refund checks `balance[acct] - amt >= reserved[acct]` before deducting!
    const safeRefund = rule('refund-safe')
      .inputs({acct: nat, amt: nat})
      .maps({acctBal: 0, reserved: 0})
      .step(({acct, amt, acctBal, reserved}) => ({
        acctBal: acctBal.set(
          acct,
          when(reserved.at(acct).plus(amt).atMost(acctBal.at(acct)), acctBal.at(acct).minus(amt), acctBal.at(acct)),
        ),
      }))

    const ok = checkConflicts([
      {name: 'checkout', rule: checkout, laws: [checkoutLaw]},
      {name: 'refund', rule: safeRefund, bindings: {acctBal: 'balance'}},
    ])
    expect(ok.conflictFree).toBe(true)
    expect(ok.provenConflictFree).toBe(true)
    expect(ok.checked).toBe(true)
  })

  test('Pass 4: detects cross-rule decision disagreements on shared flag names', () => {
    const gateway = rule('api-gateway')
      .params({cap: nat})
      .inputs({cost: nat})
      .state({used: 0})
      .flags(({used, cost, cap}) => ({allow: used.plus(cost).atMost(cap)}))
      .step(({used, cost, allow}) => ({used: when(allow, used.plus(cost), used)}))

    const service = rule('billing-service')
      .params({cap: nat})
      .inputs({cost: nat})
      .state({used: 0})
      .flags(({used, cost, cap}) => ({allow: used.plus(cost).atMost(cap).and(cost.atMost(5))}))
      .step(({used, cost, allow}) => ({used: when(allow, used.plus(cost), used)}))

    const report = checkConflicts(
      [
        {name: 'api-gateway', rule: gateway},
        {name: 'billing-service', rule: service},
      ],
      {checkInterference: false},
    )
    expect(report.conflictFree).toBe(false)
    expect(report.decisionConflicts.length).toBe(1)
    expect(report.decisionConflicts[0]!.flag).toBe('allow')
    expect(report.decisionConflicts[0]!.diff.relation).toBe('strictly_tighter')
  })

  test('Pass 5: detects cross-rule disabled transitions when another rule invariant kills a live flag', () => {
    // Rule A holds `frozen == 1` as an invariant (e.g., compliance lock)
    const freezeRule = rule('compliance-lock')
      .inputs({op: nat})
      .state({frozen: 1})
      .step(({frozen}) => ({frozen}))
    const frozenInv = freezeRule.law('account stays frozen', ({frozen}) => frozen.eq(1))

    // Rule B expects `frozen == 0` to fire `canWithdraw` (alive on its own, dead once compliance-lock invariant holds!)
    const withdrawRule = rule('withdraw-service')
      .inputs({amt: nat})
      .state({frozen: 1})
      .flags(({frozen, amt}) => ({canWithdraw: frozen.eq(0).and(amt.gt(0))}))
      .step(({frozen}) => ({frozen}))

    const report = checkConflicts([
      {name: 'compliance-lock', rule: freezeRule, laws: [frozenInv]},
      {name: 'withdraw-service', rule: withdrawRule},
    ])
    expect(report.conflictFree).toBe(false)
    expect(report.deadTransitionConflicts.length).toBe(1)
    expect(report.deadTransitionConflicts[0]!).toEqual({
      flag: 'canWithdraw',
      disabledRule: 'withdraw-service',
      disabledBy: 'compliance-lock',
      provenUnreachable: true,
    })
  })
})
