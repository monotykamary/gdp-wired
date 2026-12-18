# Multi-Rule Systems: Conflicts, Contracts, Relational Tables, Keyed Liveness & Quorums

Read this when verifying multiple interacting rules across a TypeScript codebase, modeling multi-table relational state with grouped aggregates, proving per-key liveness, or verifying quorum/multisig/BFT protocols.

All APIs below are exported from `'gdp-wired'` and their dedicated subpaths, with zero new trusted kernel code.

---

## 1. Codebase-wide multi-rule conflict detection (`gdp-wired/conflicts`)

Check a registry of rules across files for five conflict classes without flattening all $N$ rules into one monolithic machine:

1. **Schema / kind / initial-state mismatches** (`decimal(2)` vs `decimal(6)`, init disagreements, scalar vs map collisions).
2. **Contradictory preconditions or invariants** (`pre_1 ∧ ... ∧ pre_N ⇒ false` or `L_1 ∧ ... ∧ L_N ⇒ false`, kernel-proven).
3. **Owicki–Gries pairwise cross-rule step interference** (handles mutual writers on shared mutable state!). Passing all pairs proves the conjunction of laws across all interleavings.
4. **Decision disagreements** on shared flags (via `diffRules`).
5. **Cross-rule disabled transitions** (another rule's invariants permanently killing a live flag).

```ts
import {checkConflicts} from 'gdp-wired/conflicts'

const report = checkConflicts([
  {rule: checkout, laws: [reservedUnderBalance]}, // `name` defaults to `rule.name`
  // Use `bindings` to link rules that name the same underlying store differently:
  {rule: refund, bindings: {acctBal: 'balance'}},
])

// report: {
//   conflictFree, provenConflictFree, checked,
//   schemaConflicts, satisfiabilityConflicts, interferenceConflicts,
//   decisionConflicts, deadTransitionConflicts,
// }
```

Use `checkMachineConflicts(entries)` for data-only `Machine` ASTs (also exposed as `check_conflicts` in `gdp-wired-agent-consult`).

---

## 2. Modular assume-guarantee contracts (`gdp-wired/contracts`)

Scale past flattened composition when one module owns shared state and downstream modules read it. Providers prove a digest-pinned interface contract once; consumers verify against a contract-abstracted machine where provider internals are erased.

```ts
import {contract, forall, proveContract, proveWithContracts} from 'gdp-wired'

const ledgerContract = contract('ledger', {
  params: ['maxHold'],
  exports: {maps: ['held']},
  invariants: [ledger.law('per-account cap', ({held, maxHold}) => forall(a => held.at(a).atMost(maxHold)))],
  stepGuarantees: [
    ledger.stepLaw('holds never shrink', ({held}, after) => forall(a => held.at(a).atMost(after.held.at(a)))),
  ],
})

const certA = proveContract(ledger, ledgerContract) // proved once in isolation

// Consumer imports exported maps/scalars as read-only via `.assumesContract(...)` (mutating them in `.step()` is a TS error):
const settlement = rule('settlement')
  .params({maxHold: nat})
  .inputs({acct: nat, capture: nat})
  .assumesContract(ledgerContract)
  .maps({captured: 0})
  .step(({acct, capture, held, captured}) => ({
    captured: captured.set(acct, when(captured.at(acct).plus(capture).atMost(held.at(acct)), captured.at(acct).plus(capture), captured.at(acct))),
  }))

const res = proveWithContracts(settlement, [capturedUnderHeld, capturedUnderMax], [certA])
// Fails closed on unverified/tampered certificates, scope leaks, or consumer mutations of owned state.
```

---

## 3. Relational tables, foreign keys & grouped aggregates (`gdp-wired/tables`)

Model normalized multi-table state (`orders`, `payments`, `holds`) with automatic foreign-key referential integrity laws and atomic `sumBy` / `countBy` grouped aggregates—compiling cleanly to a standard `Rule`.

```ts
import {forall, nat, oneOf, relationalRule, table} from 'gdp-wired'

const billing = relationalRule('orders-and-payments')
  .inputs({op: oneOf('createOrder', 'pay'), orderId: nat, payId: nat, total: nat, amount: nat})
  .tables({
    orders: table({total: nat, status: oneOf('open', 'closed')}),
    payments: table({orderId: nat, amount: nat}).foreignKey('orderId', 'orders'),
  })
  .aggregates(({payments}) => ({
    paidFor: payments.sumBy('orderId', row => row.amount),
    paymentCount: payments.countBy('orderId'),
  }))
  .step(({op, orderId, payId, total, amount, orders, payments, paidFor}) => ({
    orders: orders.insert(orderId, {total, status: 'open'}, op.is('createOrder')),
    payments: payments.insert(
      payId,
      {orderId, amount},
      op.is('pay').and(orders.has(orderId), paidFor.at(orderId).plus(amount).atMost(orders.at(orderId).total)),
    ),
  }))

const noOverpay = billing.law('no overpay', ({orders, paidFor}) =>
  forall(id => orders.has(id).implies(paidFor.at(id).atMost(orders.at(id).total))),
)
billing.prove([noGhostPaid, noOverpay]) // proves FK integrity + grouped-sum laws together

// Typed runtime wrapper with automatic kind decoding (no internal `$has`/`agg$` map names):
const rt = billing.runtime()
rt.step({op: 'createOrder', orderId: 1, payId: 0, total: 100, amount: 0})
rt.row('orders', 1)          // { total: 100, status: 'open' }
rt.aggregate('paidFor', 1)   // 0
```

---

## 4. Parameterized per-key liveness (`gdp-wired/keyed-live`)

Prove `∀k: from(k) ~> to(k)` under per-key fairness without manually polluting the rule's params with a dummy observer variable. Discharged through the existing `proveLeadsTo` kernel (`Live.lean`).

```ts
import {proveLeadsToForAll} from 'gdp-wired/keyed-live'

const allJobsSettle = jobQueue.leadsToForAll('every queued job settles', {
  from: (k, {status}) => status.at(k).is('queued'),
  to: (k, {status}) => status.at(k).is('done').or(status.at(k).is('dead')),
  rank: (k, {maxRetries, retries}) => maxRetries.plus(1).minus(retries.at(k)),
  helpful: k => ({op: 1, jobId: k}),
})

proveLeadsToForAll(allJobsSettle, [retriesBound])
```

---

## 5. Quorum & threshold counting theories (`gdp-wired/quorum`)

Verify majority (`2|Q| > n`), general threshold (`|Q| >= k`, `2k > n`), and Byzantine (`n > 3f`, `|Q| >= n - f`) protocols with kernel-checked pigeonhole intersection proofs (`proveQuorumPigeonhole`) and carried-set helpers (`quorumTheory`).

```ts
import {quorum, quorumTheory, proveQuorumPigeonhole} from 'gdp-wired/quorum'

const qt = quorumTheory(quorum.majority('n'))       // or quorum.threshold('n', 'k'), quorum.byzantine('n', 'f')
// qt.pigeonholeProof: kernel-checked proof that any two quorums intersect (at an honest node for BFT)

// Inside a rule with `.carries('Q')` and intersection witness input `inter`:
//   .assume(({Q, hasDecided, decidedQ, inter}) =>
//     qt.isSet(Q).and(hasDecided.implies(qt.intersects(decidedQ, Q, inter))))
//   .flags(({Q, inter, voted, voteVal, proposal}) => ({
//     canDecide: qt.allMembers(Q, s => voted.at(s).eq(1).and(voteVal.at(s).eq(proposal)), inter),
//   }))
```
