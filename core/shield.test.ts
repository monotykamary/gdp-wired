import {describe, expect, test} from 'bun:test'
import {defineProof, name} from '@gdp-ts/core'
import {bool, nat, no, oneOf, rule, Unproven, when, yes} from './dsl.ts'
import {conformTrace} from './trace.ts'
import {ShieldDenied, createShield, redTeam} from './shield.ts'

describe('core/shield: provable TypeScript runtime policy shields', () => {
  const makeAgentPolicy = (leaky = false) => {
    const policy = rule('agent-tool-policy')
      .params({budget: nat})
      .inputs({
        tool: oneOf('readSecret', 'webPost', 'pay', 'approve'),
        cost: nat,
        humanApproved: bool,
      })
      .state({spent: 0, sawSecret: bool.from(false), approved: bool.from(false)})
      .flags(({tool, cost, budget, spent, sawSecret, approved}) => ({
        allowPay: tool.is('pay').and(approved, leaky ? yes : spent.plus(cost).atMost(budget)),
        allowPost: tool.is('webPost').and(sawSecret.not()),
      }))
      .step(({tool, cost, humanApproved, spent, sawSecret, approved, allowPay}) => ({
        spent: when(allowPay, spent.plus(cost), spent),
        sawSecret: when(tool.is('readSecret'), yes, sawSecret),
        approved: when(
          tool.is('approve').and(humanApproved),
          yes,
          when(allowPay, no, approved),
        ),
      }))
    const laws = [
      policy.law('never overspend', ({spent, budget}) => spent.atMost(budget)),
    ]
    const stepLaws = [
      policy.stepLaw('no webPost after reading secret', ({sawSecret, allowPost}) => sawSecret.implies(allowPost.not())),
      policy.stepLaw('every payment consumes approval', ({approved, allowPay}, after) =>
        allowPay.implies(approved.and(after.approved.not())),
      ),
    ]
    return {policy, laws, stepLaws}
  }

  test('enforces multi-flag policy, mints gdp-ts proofs, snapshots state, and conforms with trace', () => {
    const {policy, laws, stepLaws} = makeAgentPolicy(false)
    const shield = createShield(policy, {laws, stepLaws, params: {budget: 100}})

    // Payment without approval is denied and callback never executes.
    let paid = 0
    expect(() =>
      shield.enforce('allowPay', {tool: 'pay', cost: 40, humanApproved: false}, () => { paid += 40 }),
    ).toThrow(ShieldDenied)
    expect(paid).toBe(0)

    // Approve, then mint a gdp-ts proof and execute payment.
    expect(shield.evaluate({tool: 'approve', cost: 0, humanApproved: true}).allowed).toBe(true)
    const PayPermitted = defineProof('PayPermitted')
    const proofKind = name({id: 'req-1', amount: 40}, req =>
      shield.mint(PayPermitted, 'allowPay', {tool: 'pay', cost: 40, humanApproved: false}, req)?.kind ?? null,
    )
    expect(proofKind).toBe('PayPermitted')
    expect(shield.values().spent).toBe(40)
    expect(shield.values().approved).toBe(false)

    // Second payment without fresh approval fails closed.
    const secondKind = name({id: 'req-2', amount: 10}, req =>
      shield.mint(PayPermitted, 'allowPay', {tool: 'pay', cost: 10, humanApproved: false}, req)?.kind ?? null,
    )
    expect(secondKind).toBeNull()

    // Snapshot & restore round-trip through plain JSON.
    const jsonSnap = JSON.parse(JSON.stringify(shield.snapshot()))
    const resumed = createShield(policy, {laws, stepLaws, params: {budget: 100}, state: jsonSnap})
    expect(resumed.values().spent).toBe(40)

    // Reading secret permanently blocks webPost.
    expect(shield.evaluate({tool: 'webPost', cost: 0, humanApproved: false}, 'allowPost').allowed).toBe(true)
    shield.evaluate({tool: 'readSecret', cost: 0, humanApproved: false})
    expect(shield.evaluate({tool: 'webPost', cost: 0, humanApproved: false}, 'allowPost').allowed).toBe(false)

    // Invalid negative input fails closed without mutating state.
    const invalid = shield.evaluate({tool: 'pay', cost: -5, humanApproved: false}, 'allowPay')
    expect(invalid.allowed).toBe(false)
    expect(invalid.decision).toBe('invalid-input')
    expect(shield.values().spent).toBe(40)

    // Exported JSONL trace conforms cleanly against the rule and its laws.
    const traceResult = conformTrace(policy, shield.toTraceJsonl(), {laws: [...laws, ...stepLaws]})
    expect(traceResult.ok).toBe(true)
    expect(traceResult.steps).toBeGreaterThanOrEqual(6)
  })

  test('refuses to boot on broken policy and redTeam surfaces minimized attack trace', () => {
    const {policy, laws, stepLaws} = makeAgentPolicy(true)
    expect(() => createShield(policy, {laws, stepLaws, params: {budget: 10}})).toThrow(Unproven)

    const report = redTeam(policy, laws, stepLaws, {search: false})
    expect(report.safe).toBe(false)
    expect(report.attacks.length).toBe(1)
    expect(report.attacks[0]!.law).toBe('never overspend')
    expect(report.attacks[0]!.trace.length).toBeGreaterThanOrEqual(2)
  })
})
