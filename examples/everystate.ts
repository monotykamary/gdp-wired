// TLA+ and Everystate integration (`gdp-wired/tla`): unbounded proofs in gdp-wired beside bounded TLA+ model checking,
// temporal liveness, simulation and JSONL trace conformance in `everystate` (no Java required).
//   bun examples/everystate.ts
import {check, conform} from 'everystate'
import {min, nat, proveRule, rule, when} from '../core/dsl.ts'
import {checkWithEverystate, conformWithEverystate, traceToJsonl} from '../core/tla.ts'
import {order, orderLaws} from './charts.ts'

// 1. Unbounded proof in gdp-wired, plus bounded exhaustive check & conformance in everystate.
const budget = rule('budget')
  .params({b: nat, m: nat})
  .inputs({c: nat})
  .state({s: 0})
  .step(({b, m, c, s}) => ({s: when(s.lt(b), s.plus(min(c, m)), s)}))
const bounded = budget.law('spend stays within b + m', ({s, b, m}) => s.atMost(b.plus(m)))
const uncapped = budget.step(({b, c, s}) => ({s: when(s.lt(b), s.plus(c), s)}))

// 2. Statechart with named TLA+ actions (pay, fail, hold, resume, ship, refund, deliver) and action properties.
const o = order()
const oLaws = orderLaws(o)

// 3. Hand-written outer TLA+ spec checked against concrete compiled runs of the proven gdp-wired rule.
const OuterBudgetTla = `---- MODULE OuterBudget ----
EXTENDS Naturals
CONSTANTS B, M, MaxC
VARIABLE spent
Init == spent = 0
Charge == \\E c \\in 0..MaxC :
  spent' = IF spent < B THEN spent + (IF c < M THEN c ELSE M) ELSE spent
Next == Charge
WithinCap == spent <= B + M
====`
const OuterBudgetCfg = 'INIT Init\nNEXT Next\nCONSTANTS B = 5 M = 2 MaxC = 4\nINVARIANT WithinCap\n'

if (import.meta.main) {
  const results: [string, boolean, boolean][] = []
  const ok = proveRule(budget, [bounded])
  results.push(['budget: unbounded proof (gdp-wired)', ok.proven && ok.checked, true])

  const esOk = checkWithEverystate(budget, check, {params: {b: 5, m: 2}, inputs: {c: 4}, laws: [bounded]})
  results.push(['budget: bounded model check (everystate)', esOk.ok, true])

  const esBad = checkWithEverystate(uncapped, check, {params: {b: 5, m: 2}, inputs: {c: 4}, laws: [bounded]})
  results.push(['uncapped: invariant violation caught (everystate)', esBad.result.status === 'invariant', true])

  const esOrder = checkWithEverystate(o, check, {params: {tries: 2}, laws: oLaws.laws, stepLaws: [oLaws.stepLaws[0]!], deadlock: false})
  results.push(['order chart: invariants & action property (everystate)', esOrder.ok, true])

  const esOrderBad = checkWithEverystate(order('refunds a shipped order'), check, {params: {tries: 2}, laws: oLaws.laws, stepLaws: [oLaws.stepLaws[0]!], deadlock: false})
  results.push(['order chart (broken): action property caught (everystate)', esOrderBad.result.status === 'action-property', true])

  const trace = traceToJsonl(budget, {b: 5, m: 2}, [{c: 3}, {c: 2}, {c: 4}, {c: 1}], {
    compiled: true,
    project: ({s}) => ({spent: s}),
    action: () => 'Charge',
  })
  const outer = conform({root: 'OuterBudget', modules: {OuterBudget: OuterBudgetTla}, config: OuterBudgetCfg, trace})
  results.push(['budget compiled trace conforms to hand-written OuterBudget.tla', outer.status === 'conforms', true])

  const diff = conformWithEverystate(o, conform, {params: {tries: 2}, compiled: true, runs: 20, depth: 12})
  results.push(['order chart: 20 random compiled runs conform to emitted TLA+', diff.ok, true])

  for (const [name, got, want] of results) console.log(`${got === want ? 'ok  ' : 'FAIL'} ${name}: ${got}`)
  if (results.some(([, got, want]) => got !== want)) process.exit(1)
}
