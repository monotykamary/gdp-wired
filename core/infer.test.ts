// Invariants nobody wrote (core/infer.ts): a law that holds but isn't inductive alone is proven with the laws the search
// finds, checked by the kernel as laws of the same rule; what it found reads as a builder call that states the same law;
// a false law is answered with the run that breaks it; a law already proven needs nothing found.
import {expect, test} from 'bun:test'
import {tripwireGate} from './clock-tripwire-preload.ts'
import {forall, proveRule} from './dsl.ts'
import {constantsOf, inferLaws} from './infer.ts'
import {type Machine, get, n, same} from './machine.ts'
import {inflight, inflightLoss} from './models.ts'
import {proveLaws} from '../kernel/prove.ts'
import {accounts, accountsLaw, bucket, bucketLaw, lease, leaseLaw, pool, poolLaw} from '../examples/infer.ts'

test('constants under tuple constructors and projections are sampled, not the selector', () => {
  const m: Machine = {name: 'tuple constants', params: [], inputs: [], maps: {M: 0},
    state: {v: {op: 'proj', k: 1, a: {op: 'tup', a: n(7), b: {op: 'mul', k: 5, a: n(13)}}}},
    step: {state: {v: n(7)}}}
  expect(constantsOf(m, [{name: 'tuple read', holds: same(get('M', {op: 'tup', a: n(23), b: n(31)}), n(0))}]).sort((a, b) => a - b)).toEqual([0, 5, 7, 13, 23, 31])
})

test('a law that needs an invariant: not proven alone, proven with what the search finds, and the set checks', () => {
  for (const [r, law] of [[pool(), poolLaw()], [bucket(), bucketLaw()], [lease(), leaseLaw()]] as const) {
    expect(proveRule(r as never, [law], {search: false}).proven).toBe(false)
    const v = inferLaws(r as never, [law], [], {ms: 15000, wall: Infinity})
    expect(v).toMatchObject({proven: true, checked: true})
    expect(v.found.length).toBeGreaterThan(0)
    // Ended by its counted budgets, never by its wall-clock stop: what it found is the same on any machine.
    expect(v.stats.stopped).toBe(false)
    // The rule's own prover, on the law and what was found: the same verdict.
    expect(proveRule(r as never, [law, ...v.found.map(f => f.law)])).toMatchObject({proven: true, checked: true})
  }
}, 60_000)

test('what was found reads as the builder call that states it, and that call, written out, proves the law again', () => {
  const r = pool(), v = inferLaws(r, [poolLaw(r)], [], {ms: 15000, wall: Infinity})
  expect(v.stats.stopped).toBe(false)
  expect(v.found.map(f => f.source)).toEqual(["r.law('inUse + released <= acquired', ({inUse, acquired, released}) => inUse.plus(released).atMost(acquired))"])
  const pasted = r.law('inUse + released <= acquired', ({inUse, acquired, released}) => inUse.plus(released).atMost(acquired))
  expect(proveRule(r, [poolLaw(r), pasted])).toMatchObject({proven: true, checked: true})
  const l = lease(), w = inferLaws(l, [leaseLaw(l)], [], {ms: 15000, wall: Infinity})
  expect(w.stats.stopped).toBe(false)
  expect(w.found.map(f => f.source)).toEqual(["r.law('every k: Expiry[k] <= until', ({until, Expiry}) => forall(k => Expiry.at(k).atMost(until)))"])
  const leased = l.law('every k: Expiry[k] <= until', ({until, Expiry}) => forall(k => Expiry.at(k).atMost(until)))
  expect(proveRule(l, [leaseLaw(l), leased])).toMatchObject({proven: true, checked: true})
}, 60_000)

// Full-file runs measured 68/82s for these counted cases; the outer watchdog is not their 20k work limit.
test('an invariant over four values (the join: the samples\' hull, made inductive): one account within the total paid in', () => {
  const r = accounts(), law = accountsLaw(r)
  expect(proveRule(r, [law], {search: false}).proven).toBe(false)
  // Prior batch 20261116-185315-7lgr6t measured 11_555.5607 full-work units.
  // This cap is a measured work margin, not a millisecond conversion.
  const v = inferLaws(r, [law], [], {work: 20_000})
  expect(v).toMatchObject({proven: true, checked: true, stats: {stopped: false}})
  expect(v.found.map(f => f.source)).toEqual(["r.law('a + b + c <= total', ({a, b, c, total}) => a.plus(b).plus(c).atMost(total))"])
  expect(proveRule(r, [law, ...v.found.map(f => f.law)])).toMatchObject({proven: true, checked: true})
}, 120_000)

test('explicit inference work rejects mixed clocks and reports exhaustion without a wall read', () => {
  const r = accounts(), law = accountsLaw(r)
  for (const incompatible of [{ms: 1}, {wall: Infinity}, {timed: true}, {runsMs: 0}]) {
    expect(() => inferLaws(r, [law], [], {work: 20_000, ...incompatible})).toThrow('choose an explicit work budget')
  }
  tripwireGate.active = true
  try {
    const v = inferLaws(r, [law], [], {work: 20_000})
    expect(v).toMatchObject({proven: true, checked: true, stats: {stopped: false}})
    expect(v.stats.work).toBeLessThanOrEqual(20_000)
    expect(v.found.map(f => f.source)).toEqual(["r.law('a + b + c <= total', ({a, b, c, total}) => a.plus(b).plus(c).atMost(total))"])
    const exhausted = inferLaws(r, [law], [], {work: 0})
    expect(exhausted).toMatchObject({proven: false, checked: false, stuck: 'unknown', termination: {kind: 'work-exhausted'}, stats: {stopped: true, termination: {kind: 'work-exhausted'}}})
    expect(exhausted.why).toContain('counted work exhausted')
  } finally { tripwireGate.active = false }
}, 120_000)

test('a machine with no rule: the in-flight bound needs s + 50·p <= b + 150 or tighter', () => {
  expect(proveLaws(inflight, [inflightLoss]).proven).toBe(false)
  const v = inferLaws(inflight, [inflightLoss], [], {ms: 15000, wall: Infinity})
  expect(v).toMatchObject({proven: true, checked: true, stats: {stopped: false}})
  expect(proveLaws(inflight, [inflightLoss, ...v.found.map(f => f.law)])).toMatchObject({proven: true, checked: true})
})

test('a false law is answered with the run that breaks it; a law proven alone needs nothing found', () => {
  for (const marked of [false, true]) {
    const bad = pool('release unchecked')
    if (marked) Object.defineProperty(bad, Symbol.for('gdp-wired.source-proof.v1'), {value: true})
    const v = inferLaws(bad, [poolLaw(bad)], [], {wall: Infinity})
    expect(v.stats.stopped).toBe(false)
    expect(v.proven).toBe(false)
    expect(v.run).toBeDefined()
    expect(v.found).toEqual([])
  }
  const r = pool(), alone = r.law('in use <= size', ({inUse, size}) => inUse.atMost(size)), w = inferLaws(r, [alone], [], {wall: Infinity})
  expect(w).toMatchObject({proven: true, checked: true, found: [], stats: {stopped: false}})
})

test('four-term conservation also works without affine joins', () => {
  const r = accounts(), law = accountsLaw(r)
  const v = inferLaws(r, [law], [], {join: 0, work: 60_000})
  expect(v).toMatchObject({proven: true, checked: true})
  expect(v.found.map(f => f.text)).toContain('a + b + c <= total')
  expect(proveRule(r, [law, ...v.found.map(f => f.law)], {search: false})).toMatchObject({proven: true, checked: true})
}, 120_000)
