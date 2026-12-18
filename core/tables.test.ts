import {describe, expect, test} from 'bun:test'
import {forall, nat, oneOf, proveRule} from './dsl.ts'
import {countBy, relationalRule, sumBy, table} from './tables.ts'

describe('core/tables: relational tables, foreign keys, and grouped aggregates', () => {
  const orderStatus = oneOf('open', 'closed')

  const makeBilling = (bug?: 'missing-fk' | 'no-cap') => {
    const billing = relationalRule('orders-and-payments')
      .inputs({
        op: oneOf('createOrder', 'pay', 'closeOrder'),
        orderId: nat,
        payId: nat,
        total: nat,
        amount: nat,
      })
      .tables({
        orders: table({total: nat, status: orderStatus}),
        payments: table({orderId: nat, amount: nat}).foreignKey('orderId', 'orders'),
      })
      .aggregates(({payments}) => ({
        paidFor: payments.sumBy('orderId', row => row.amount),
        paymentCount: payments.countBy('orderId'),
      }))
      .step(({op, orderId, payId, total, amount, orders, payments, paidFor}) => {
        const ord = orders.at(orderId)
        const canCreate = op.is('createOrder')
        const canPay = op.is('pay')
          .and(bug === 'missing-fk' ? op.is('pay') : orders.has(orderId))
          .and(ord.status.is('open'))
          .and(bug === 'no-cap' ? op.is('pay') : paidFor.at(orderId).plus(amount).atMost(ord.total))
        return {
          orders: orders.insert(orderId, {total, status: 'open'}, canCreate),
          payments: payments.insert(payId, {orderId, amount}, canPay),
        }
      })

    const noGhostPaid = billing.law('absent orders have zero paid', ({orders, paidFor}) =>
      forall(id => orders.has(id).not().implies(paidFor.at(id).eq(0))),
    )
    const noOverpay = billing.law('no order is overpaid', ({orders, paidFor}) =>
      forall(id => orders.has(id).implies(paidFor.at(id).atMost(orders.at(id).total))),
    )
    return {billing, noGhostPaid, noOverpay}
  }

  test('proves referential integrity and grouped-sum cap, and executes accurately at runtime', () => {
    const {billing, noGhostPaid, noOverpay} = makeBilling()
    const verdict = billing.prove([noGhostPaid, noOverpay])
    expect(verdict.proven).toBe(true)
    expect(verdict.checked).toBe(true)

    // Ergonomic typed runtime tracks rows, kind decoding, and grouped aggregates cleanly
    const rt = billing.runtime()
    expect(rt.has('orders', 1)).toBe(false)
    expect(rt.row('orders', 1)).toBeUndefined()

    rt.step({op: 'createOrder', orderId: 1, payId: 0, total: 100, amount: 0})
    expect(rt.has('orders', 1)).toBe(true)
    expect(rt.row('orders', 1)).toEqual({total: 100, status: 'open'})

    rt.step({op: 'pay', orderId: 1, payId: 10, total: 0, amount: 40})
    rt.step({op: 'pay', orderId: 1, payId: 11, total: 0, amount: 35})
    // Duplicate payId 10 ignored; overpaying by 30 (75 + 30 > 100) ignored
    rt.step({op: 'pay', orderId: 1, payId: 10, total: 0, amount: 10})
    rt.step({op: 'pay', orderId: 1, payId: 12, total: 0, amount: 30})
    expect(rt.has('payments', 10)).toBe(true)
    expect(rt.has('payments', 12)).toBe(false)
    expect(rt.row('payments', 10)).toEqual({orderId: 1, amount: 40})
    expect(rt.aggregate('paidFor', 1)).toBe(75)
    expect(rt.aggregate('paymentCount', 1)).toBe(2)

    // Backwards-compatible standalone countBy/sumBy object form still works too
    const legacy = relationalRule('legacy-agg')
      .inputs({id: nat, grp: nat, amt: nat})
      .tables({items: table({grp: nat, amt: nat})})
      .aggregates({cnt: countBy('items', 'grp'), tot: sumBy('items', 'grp', r => r.amt!)})
      .step(({id, grp, amt, items}) => ({items: items.insert(id, {grp, amt})}))
    const lrt = legacy.runtime()
    lrt.step({id: 1, grp: 7, amt: 12})
    expect(lrt.aggregate('cnt', 7)).toBe(1)
    expect(lrt.aggregate('tot', 7)).toBe(12)
  })

  test('refutes missing foreign-key check and missing overpayment cap', () => {
    const badFk = makeBilling('missing-fk')
    const fkVerdict = proveRule(badFk.billing.rule, [...badFk.billing.integrityLaws], {search: false})
    expect(fkVerdict.proven).toBe(false)

    const badCap = makeBilling('no-cap')
    const capVerdict = proveRule(
      badCap.billing.rule,
      [...badCap.billing.integrityLaws, badCap.noGhostPaid, badCap.noOverpay],
      {search: false},
    )
    expect(capVerdict.proven).toBe(false)
  })

  test('validates table foreign keys and aggregate definitions eagerly', () => {
    expect(() =>
      relationalRule('bad-fk').tables({
        child: table({parentId: nat}).foreignKey('parentId', 'missingParent'),
      }),
    ).toThrow(/unknown table/)

    expect(() =>
      relationalRule('bad-agg')
        .tables({orders: table({total: nat})})
        .aggregates({bad: sumBy('orders', 'nonexistent', r => r.total!)}),
    ).toThrow(/groupBy column/)
  })
})
