import {describe, expect, test} from 'bun:test'
import {forall, nat, rule, when} from './dsl.ts'
import {contract, proveContract, proveWithContracts} from './contracts.ts'

describe('core/contracts: modular assume-guarantee compositional contracts', () => {
  const ledger = rule('ledger')
    .params({maxHold: nat})
    .inputs({acct: nat, amt: nat})
    .state({ops: 0, rejected: 0}) // private internal state erased from the contract
    .maps({held: 0})
    .flags(({acct, amt, maxHold, held}) => ({
      canHold: held.at(acct).plus(amt).atMost(maxHold),
    }))
    .step(({acct, amt, ops, rejected, held, canHold}) => ({
      ops: ops.plus(1),
      rejected: when(canHold, rejected, rejected.plus(1)),
      held: held.set(acct, when(canHold, held.at(acct).plus(amt), held.at(acct))),
    }))

  const ledgerContract = contract('ledger', {
    params: ['maxHold'],
    exports: {maps: ['held']},
    invariants: [
      ledger.law('per-account hold cap', ({held, maxHold}) => forall(a => held.at(a).atMost(maxHold))),
    ],
    stepGuarantees: [
      ledger.stepLaw('holds never shrink', ({held}, after) =>
        forall(a => held.at(a).atMost(after.held.at(a))),
      ),
    ],
  })

  const settlement = rule('settlement')
    .params({maxHold: nat})
    .inputs({acct: nat, capture: nat})
    .assumesContract(ledgerContract)
    .maps({captured: 0})
    .step(({acct, capture, held, captured}) => ({
      captured: captured.set(
        acct,
        when(
          captured.at(acct).plus(capture).atMost(held.at(acct)),
          captured.at(acct).plus(capture),
          captured.at(acct),
        ),
      ),
    }))

  test('proves downstream settlement invariants against ledgerContract alone without ledger internals', () => {
    const certA = proveContract(ledger, ledgerContract)
    expect(certA.verified).toBe(true)
    expect(certA.proven).toBe(true)
    expect(certA.checked).toBe(true)

    const capturedUnderHeld = settlement.law('captured <= held', ({captured, held}) =>
      forall(a => captured.at(a).atMost(held.at(a))),
    )
    const capturedUnderMax = settlement.law('captured <= maxHold', ({captured, maxHold}) =>
      forall(a => captured.at(a).atMost(maxHold)),
    )

    const res = proveWithContracts(settlement, [capturedUnderHeld, capturedUnderMax], [certA])
    expect(res.proven).toBe(true)
    expect(res.checked).toBe(true)
    expect(res.contractsChecked).toEqual(['ledger'])
    // Provider's private state (`ops`, `rejected`) is completely absent from the abstract machine!
    expect('ops' in res.abstractMachine.state).toBe(false)
    expect('rejected' in res.abstractMachine.state).toBe(false)
  })

  test('refuses consumer law when provider contract drops monotonicity stepGuarantee', () => {
    const weakContract = contract('ledger-weak', {
      params: ['maxHold'],
      exports: {maps: ['held']},
      invariants: [
        ledger.law('per-account hold cap', ({held, maxHold}) => forall(a => held.at(a).atMost(maxHold))),
      ],
      // No `holds never shrink` stepGuarantee: an abstract provider step could drop held[a] to 0!
    })
    const certWeak = proveContract(ledger, weakContract)
    expect(certWeak.verified).toBe(true)

    const capturedUnderHeld = settlement.law('captured <= held', ({captured, held}) =>
      forall(a => captured.at(a).atMost(held.at(a))),
    )
    const res = proveWithContracts(settlement, [capturedUnderHeld], [certWeak])
    expect(res.proven).toBe(false)
    expect(res.checked).toBe(false)
  })

  test('fails closed on unverified/tampered certificates, write conflicts, and scope leaks', () => {
    // 1) Unverified certificate rejected
    const badContract = contract('bad-ledger', {
      params: ['maxHold'],
      exports: {maps: ['held']},
      invariants: [ledger.law('impossible', ({held}) => forall(a => held.at(a).eq(0)))],
    })
    const failedCert = proveContract(ledger, badContract, {search: false})
    expect(failedCert.verified).toBe(false)

    const capturedUnderMax = settlement.law('captured <= maxHold', ({captured, maxHold}) =>
      forall(a => captured.at(a).atMost(maxHold)),
    )
    expect(proveWithContracts(settlement, [capturedUnderMax], [failedCert]).proven).toBe(false)

    // 2) Tampered digest rejected
    const certA = proveContract(ledger, ledgerContract)
    const tampered = {...certA, digest: '0'.repeat(64)}
    expect(proveWithContracts(settlement, [capturedUnderMax], [tampered]).proven).toBe(false)

    // 3) Consumer mutating contract-owned map rejected
    const rogue = rule('rogue')
      .params({maxHold: nat})
      .inputs({acct: nat})
      .maps({held: 0})
      .step(({acct, held}) => ({held: held.set(acct, 999)}))
    const rogueRes = proveWithContracts(rogue, [rogue.law('ok', ({held, maxHold}) => forall(a => held.at(a).atMost(maxHold)))], [certA])
    expect(rogueRes.proven).toBe(false)
    expect(rogueRes.why).toContain('mutates contract-owned map')

    // 4) Contract referencing unexported map throws
    expect(() =>
      contract('leaky', {
        exports: {scalars: ['ops']},
        invariants: [ledger.law('leaks held', ({held, maxHold}) => forall(a => held.at(a).atMost(maxHold)))],
      }),
    ).toThrow(/unexported map/)

    // 5) Compile-time safety: contract-owned maps from `.assumesContract(...)` are read-only in `.step()`
    const _readonlyContractTypeCheck = () =>
      rule('cannot-mutate-contract')
        .inputs({acct: nat})
        .assumesContract(ledgerContract)
        .step(({acct, held}) => ({
          // @ts-expect-error held is read-only from ledgerContract
          held: held.set(acct, 1),
        }))
    void _readonlyContractTypeCheck
  })
})
