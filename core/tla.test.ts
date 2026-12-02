// TLA+ and Everystate integration tests (`core/tla.ts`), exercised end-to-end against `everystate`'s WASM engine.
import {expect, test} from 'bun:test'
import {execFileSync} from 'node:child_process'
import {check, conform} from 'everystate'
import type {StepLaw} from '../kernel/kernel.ts'
import {type Term, bool, everyKey, fn, forall, loop, min, nat, no, oneOf, proveLeadsTo, proveNeverEnds, proveRule, proveSteps, recur, refuteLeadsTo, rule, when, yes} from './dsl.ts'
import {chart} from './chart.ts'
import {bmcFits} from './bmc.ts'
import {inferLaws} from './infer.ts'
import {searchCounted} from './counts.ts'
import {product} from './compose.ts'
import {asRule, system} from './system.ts'
import {checkWithEverystate, conformLogWithEverystate, conformWithEverystate, createTraceRecorder, encodePartialObservation, falsifyWithEverystate, findLassoWithEverystate, findLoopLassoWithEverystate, replayEverystateTrace, sampleStatesWithEverystate, toTla, traceToJsonl, traceToObservations, vetCandidatesWithEverystate} from './tla.ts'
import {checkout, checkoutLaws, order, orderLaws} from '../examples/charts.ts'

test('budget rule: unbounded proof, bounded check, broken variant caught, and differential conformance', () => {
  const budget = rule('budget')
    .params({b: nat, m: nat})
    .inputs({c: nat})
    .state({s: 0})
    .step(({b, m, c, s}) => ({s: when(s.lt(b), s.plus(min(c, m)), s)}))
  const bounded = budget.law('spend stays within b + m', ({s, b, m}) => s.atMost(b.plus(m)))
  const mono = budget.stepLaw('spend never decreases', (before, after) => before.s.atMost(after.s))

  expect(proveRule(budget, [bounded])).toMatchObject({proven: true, checked: true})

  const ok = checkWithEverystate(budget, check, {
    params: {b: 5, m: 2},
    inputs: {c: 4},
    laws: [bounded],
    stepLaws: [mono],
  })
  expect(ok.ok).toBe(true)
  expect(ok.result.status).toBe('ok')
  expect(ok.result.distinct).toBeGreaterThan(1)
  expect(ok.emitted.module).toBe('budget')

  // Uncapped variant: both gdp-wired and everystate reject it.
  const uncapped = budget.step(({b, c, s}) => ({s: when(s.lt(b), s.plus(c), s)}))
  expect(proveRule(uncapped, [bounded]).proven).toBe(false)
  const bad = checkWithEverystate(uncapped, check, {
    params: {b: 5, m: 2},
    inputs: {c: 4},
    laws: [bounded],
  })
  expect(bad.ok).toBe(false)
  expect(bad.result.status).toBe('invariant')
  expect(bad.result.name).toBe(bad.emitted.names.invariants[bounded.name])

  // Seeded differential conformance of both interpreter and compiled JS against the emitted TLA+.
  const conf = conformWithEverystate(budget, conform, {
    params: {b: 5, m: 2},
    tla: {inputs: {c: 4}, laws: [bounded]},
    compiled: true,
    runs: 25,
    depth: 10,
    seed: 17,
  })
  expect(conf.ok).toBe(true)
  expect(conf.runs).toBe(25)
  expect(conf.checked).toBe(25 * 11)
})

test('statecharts: automatic named TLA+ actions, state-only action properties, broken variant and conformance', () => {
  const o = order()
  const {laws, stepLaws} = orderLaws(o)
  const neverRefundShipped = stepLaws[0]!

  const ok = checkWithEverystate(o, check, {
    params: {tries: 2},
    laws,
    stepLaws: [neverRefundShipped],
    deadlock: false,
  })
  expect(ok.ok).toBe(true)
  expect(ok.emitted.actions).toEqual(['pay', 'fail', 'hold', 'resume', 'ship', 'refund', 'deliver'])
  expect(ok.emitted.actionSplit?.input).toBe('event')

  const bad = checkWithEverystate(order('refunds a shipped order'), check, {
    params: {tries: 2},
    laws,
    stepLaws: [neverRefundShipped],
    deadlock: false,
  })
  expect(bad.ok).toBe(false)
  expect(bad.result.status).toBe('action-property')

  // Parallel regions checkout chart: good passes, broken fails invariant in everystate.
  const k = checkout()
  expect(checkWithEverystate(k, check, {laws: checkoutLaws(k), deadlock: false}).ok).toBe(true)
  const bk = checkout('ships unpaid')
  expect(checkWithEverystate(bk, check, {laws: checkoutLaws(bk), deadlock: false}).result.status).toBe('invariant')

  // Differential conformance on the order chart with named actions.
  const conf = conformWithEverystate(o, conform, {params: {tries: 2}, compiled: true, runs: 20, depth: 12, seed: 3})
  expect(conf.ok).toBe(true)
  expect(conf.trace).toContain('"action":')
})

test('maps, everyKey, forall laws, each-writes, and sums', () => {
  const ledger = rule('ledger')
    .params({cap: nat})
    .inputs({op: oneOf('add', 'clear'), k: nat, v: nat})
    .maps({Bal: 0})
    .assume(({k, v}) => k.lt(3).and(v.atMost(2)))
    .flags(({op, k, v, cap, Bal}) => ({
      canAdd: op.is('add').and(Bal.at(k).plus(v).atMost(cap)),
      allZero: everyKey(j => Bal.at(j).eq(0)),
    }))
    .step(({op, k, v, canAdd, Bal}) => ({
      Bal: op.is('clear').c
        ? Bal.each(j => when(op.is('clear'), 0, when(canAdd.and(j.eq(k)), Bal.at(j).plus(v), Bal.at(j))))
        : Bal.set(k, when(canAdd, Bal.at(k).plus(v), Bal.at(k))),
    }))
  const perKeyCap = ledger.law('each key stays within cap', ({cap, Bal}) => forall(k => Bal.at(k).atMost(cap)))
  const totalBound = ledger.law('total stays within 3 * cap', ({cap, Bal}) => Bal.sum().atMost(cap.times(3)))

  const ok = checkWithEverystate(ledger, check, {
    params: {cap: 2},
    keys: 3,
    laws: [perKeyCap],
  })
  expect(ok.ok).toBe(true)
  expect(ok.emitted.actions).toEqual(['add', 'clear'])

  // Rule that declares and uses `.sum()` directly inside its own machine (sumRuntime).
  const summed = rule('summed')
    .params({cap: nat})
    .inputs({k: nat})
    .maps({Used: 0})
    .assume(({k}) => k.lt(2))
    .step(({k, cap, Used}) => ({Used: Used.set(k, when(Used.sum().lt(cap), Used.at(k).plus(1), Used.at(k)))}))
  const sumBounded = summed.law('sum stays within cap', ({cap, Used}) => Used.sum().atMost(cap))
  expect(proveRule(summed, [sumBounded])).toMatchObject({proven: true, checked: true})
  expect(checkWithEverystate(summed, check, {params: {cap: 3}, keys: 2, laws: [sumBounded]}).ok).toBe(true)
  expect(conformWithEverystate(summed, conform, {params: {cap: 3}, tla: {keys: 2, laws: [sumBounded]}, runs: 15, depth: 8}).ok).toBe(true)
  expect(totalBound.name).toBe('total stays within 3 * cap')
})

test('carried sets (.carries) and .counts (majority quorum election)', () => {
  const election = rule('quorum election')
    .params({size: nat})
    .inputs({op: oneOf('vote', 'elect'), i: nat, j: nat})
    .carries('Q')
    .counts({members: ({Q, size}) => ({below: size, body: (_x, k) => Q.has(k)})})
    .assume(({op, i, j, size, Q, members}) =>
      i.lt(size).and(
        j.lt(size),
        op.is('elect').implies(everyKey(k => Q.has(k).implies(k.lt(size))).and(members.at(0).times(2).gt(size))),
      ),
    )
    .maps({Voted: 0, Leader: 0})
    .flags(({i, Q, Voted}) => ({allVoted: everyKey(k => Q.has(k).implies(Voted.at(k).eq(i.plus(1))))}))
    .flags(({op, i, allVoted, Voted}) => ({
      votes: op.is('vote').and(Voted.at(i).eq(0)),
      elects: op.is('elect').and(allVoted),
    }))
    .step(({i, j, votes, elects, Voted, Leader}) => ({
      Voted: Voted.set(i, when(votes, j.plus(1), Voted.at(i))),
      Leader: Leader.set(i, when(elects, 1, Leader.at(i))),
    }))
  const uniqueLeader = election.law('at most one leader', ({Leader}) =>
    forall((a, b) => Leader.at(a).eq(1).and(Leader.at(b).eq(1)).implies(a.eq(b))),
  )

  const ok = checkWithEverystate(election, check, {params: {size: 3}, keys: 3, laws: [uniqueLeader]})
  expect(ok.ok).toBe(true)
  expect(ok.result.distinct).toBeGreaterThan(10)

  // Broken variant (allows re-voting) fails the invariant in everystate.
  const broken = election.flags(({op}) => ({votes: op.is('vote')}))
  const bad = checkWithEverystate(broken, check, {params: {size: 3}, keys: 3, laws: [uniqueLeader]})
  expect(bad.ok).toBe(false)
  expect(bad.result.status).toBe('invariant')
})

test('tuple-keyed .relations (tup/proj and eachParts) and conformance', () => {
  const graph = rule('route table')
    .sorts('Node')
    .inputs({op: oneOf('add', 'clear'), a: nat, b: nat})
    .assume(({a, b}) => a.lt(2).and(b.lt(2)))
    .relations({Edge: ['Node', 'Node']})
    .step(({op, a, b, Edge}) => ({
      Edge: op.is('clear').c
        ? Edge.each((x, y) => when(op.is('clear'), no, when(x.eq(a).and(y.eq(b)), yes, Edge.has(x, y))))
        : Edge.add([a, b]),
    }))
  const zeroOrOne = graph.law('edge cells are 0 or 1', ({Edge}) =>
    forall((x, y) => Edge.has(x, y).or(Edge.has(x, y).not())),
  )
  const ok = checkWithEverystate(graph, check, {keys: 2, laws: [zeroOrOne]})
  expect(ok.ok).toBe(true)
  expect(ok.result.distinct).toBe(16) // 2^(2*2) possible directed graphs over 2 nodes
  const conf = conformWithEverystate(graph, conform, {tla: {keys: 2, laws: [zeroOrOne]}, runs: 15, depth: 8, seed: 9})
  expect(conf.ok).toBe(true)
})

test('divBy, modBy, recur functions, and tabulated fnBounds', () => {
  const tri = recur('tri', {zero: 0, next: (x, prev) => prev.plus(x).plus(1)}, {
    'at least x': (x, fx) => x.atMost(fx),
  })
  const custom = fn(1, k => k * k + 1)
  const calc = rule('calc')
    .inputs({n: nat})
    .assume(({n}) => n.atMost(3))
    .fns({tri, custom})
    .state({half: 0, rem: 0, t: 0, c: 0})
    .step(({n, tri: fTri, custom: fCust}) => ({
      half: n.divBy(2),
      rem: n.modBy(2),
      t: fTri(n),
      c: fCust(n),
    }))
  const euclid = calc.law('rem < 2 and c >= 1 or init', ({rem, t}) => rem.lt(2).and(t.atMost(10)))

  // Without fnBounds, opaque JS function `custom` is refused cleanly rather than silently approximated.
  expect(() => toTla(calc, {laws: [euclid]})).toThrow(/opaque JS function custom/)

  const ok = checkWithEverystate(calc, check, {fnBounds: {custom: 3}, laws: [euclid]})
  expect(ok.ok).toBe(true)
  const conf = conformWithEverystate(calc, conform, {tla: {fnBounds: {custom: 3}, laws: [euclid]}, runs: 10, depth: 6})
  expect(conf.ok).toBe(true)
})

test('liveness (leadsTo) and custom TLA+ temporal properties + random simulation', () => {
  const queue = rule('ticket queue')
    .inputs({op: oneOf('issue', 'serve')})
    .state({waiting: 0})
    .step(({op, waiting}) => ({
      waiting: when(op.is('issue').and(waiting.lt(2)), waiting.plus(1), when(op.is('serve').and(waiting.gt(0)), waiting.minus(1), waiting)),
    }))
  const drained = queue.leadsTo('waiting tickets are served', {
    from: ({waiting}) => waiting.gt(0),
    to: ({waiting}) => waiting.eq(0),
    rank: ({waiting}) => waiting,
    helpful: () => ({op: 1}),
  })

  // Under per-action weak fairness, `serve` is taken whenever waiting > 0, and `issue` can starve it unless capped,
  // so check a draining rule (serve always lowers, issue only fires from 0) where waiting > 0 ~> waiting = 0 holds.
  const drain = rule('batch drain')
    .inputs({op: oneOf('fill', 'serve')})
    .state({waiting: 0})
    .step(({op, waiting}) => ({
      waiting: when(op.is('fill').and(waiting.eq(0)), 2, when(op.is('serve').and(waiting.gt(0)), waiting.minus(1), waiting)),
    }))
  const batchDrained = drain.leadsTo('every batch drains', {
    from: ({waiting}) => waiting.gt(0),
    to: ({waiting}) => waiting.eq(0),
    rank: ({waiting}) => waiting,
    helpful: () => ({op: 1}),
  })
  const liveOk = checkWithEverystate(drain, check, {
    liveness: [batchDrained],
    fairness: 'weak-actions',
    extraProperties: ['AlwaysEventuallyEmpty == []<>(waiting = 0)'],
    deadlock: false,
  })
  expect(liveOk.ok).toBe(true)

  // Without fairness, stuttering violates `waiting > 0 ~> waiting = 0`.
  const liveNoFair = checkWithEverystate(drain, check, {
    liveness: [batchDrained],
    fairness: 'none',
    deadlock: false,
  })
  expect(liveNoFair.ok).toBe(false)
  expect(liveNoFair.result.status).toBe('liveness')

  // Unbounded queue with issue always enabled violates `waiting > 0 ~> waiting = 0` under plain weak fairness on serve
  // because `issue` can repeatedly refill waiting=1 -> 2 -> 1 -> 2.
  const starved = checkWithEverystate(queue, check, {
    liveness: [drained],
    fairness: 'weak-actions',
    deadlock: false,
  })
  expect(starved.ok).toBe(false)
  expect(starved.result.status).toBe('liveness')

  // Random simulation mode (`everystate`'s `-simulate`).
  const sim = checkWithEverystate(queue, check, {
    laws: [queue.law('waiting <= 2', ({waiting}) => waiting.atMost(2))],
    simulate: {traces: 50, depth: 12, seed: 42},
  })
  expect(sim.ok).toBe(true)
  expect(sim.result.mode).toBe('simulate')
  expect(sim.result.traces).toBe(50)
})

test('hand-written external TLA+ spec conformance (including hidden steps, stutter, and mismatch detection)', () => {
  const limiter = rule('limiter')
    .params({cap: nat})
    .inputs({take: bool})
    .state({used: 0, internalClicks: 0})
    .step(({cap, take, used, internalClicks}) => ({
      used: when(take.and(used.lt(cap)), used.plus(1), used),
      internalClicks: internalClicks.plus(1),
    }))

  // Hand-written higher-level spec that knows only `used` (and abstracts away `internalClicks`).
  const OuterTla = `---- MODULE OuterLimiter ----
EXTENDS Naturals
CONSTANTS Cap
VARIABLE used
Init == used = 0
Take == used < Cap /\\ used' = used + 1
Idle == used' = used
Next == Take \\/ Idle
WithinCap == used <= Cap
====`
  const OuterCfg = 'INIT Init\nNEXT Next\nCONSTANTS Cap = 2\nINVARIANT WithinCap\n'
  const spec = {root: 'OuterLimiter', modules: {OuterLimiter: OuterTla}, config: OuterCfg}

  // Compiled gdp-wired rule conforms to the hand-written spec via custom projection & action naming.
  const ok = conformWithEverystate(limiter, conform, {
    spec,
    params: {cap: 2},
    requests: [{take: true}, {take: false}, {take: true}, {take: true}],
    compiled: true,
    project: ({used}) => ({used}),
    action: (req, _raw, before, after) => ((req as {take: boolean}).take && after.scalars.used !== before.scalars.used ? 'Take' : 'Idle'),
  })
  expect(ok.ok).toBe(true)
  expect(ok.checked).toBe(5)

  // Broken rule variant jumps by 2, which the hand-written TLA+ spec catches as a mismatch.
  const broken = limiter.step(({take, used, internalClicks}) => ({
    used: when(take, used.plus(2), used),
    internalClicks: internalClicks.plus(1),
  }))
  const bad = conformWithEverystate(broken, conform, {
    spec,
    params: {cap: 2},
    requests: [{take: true}],
    compiled: true,
    project: ({used}) => ({used}),
    action: () => 'Take',
  })
  expect(bad.ok).toBe(false)
  expect(bad.result.status).toBe('mismatch')
  expect(bad.failure).toMatch(/mismatch at line 2/)
})

test('composed machines (product and system) and reserved TLA+ names', () => {
  const a = rule('a').inputs({inc: bool}).state({IF: 0}).step(({inc, IF}) => ({IF: when(inc.and(IF.lt(2)), IF.plus(1), IF)}))
  const b = rule('b').inputs({inc: bool}).state({THEN: 0}).step(({inc, THEN}) => ({THEN: when(inc.and(THEN.lt(2)), THEN.plus(1), THEN)}))
  const both = asRule(product(a.machine, b.machine))
  const inv = {name: 'sides stay equal', holds: {op: '=' as const, a: {op: 'var' as const, name: 'a_IF'}, b: {op: 'var' as const, name: 'b_THEN'}}}
  expect(checkWithEverystate(both, check, {laws: [inv]}).ok).toBe(true)

  // Reserved TLA+ keyword `IF` alone is cleanly renamed without syntax error.
  const reserved = checkWithEverystate(a, check, {laws: [a.law('bounded', ({IF}) => IF.atMost(2))]})
  expect(reserved.ok).toBe(true)
  expect(reserved.emitted.names.scalars.IF).not.toBe('IF')
  expect(conformWithEverystate(a, conform, {runs: 10, depth: 6}).ok).toBe(true)

  // `system(...)` with explicit actionNames splits `Next` into named parts.
  const sys = system('pair', {
    incA: rule('incA').state({x: 0}).step(({x}) => ({x: when(x.lt(2), x.plus(1), x)})),
    decA: rule('decA').state({x: 0}).step(({x}) => ({x: x.minus(1)})),
  })
  const sysRes = checkWithEverystate(sys, check, {
    actionNames: {input: 'act', names: ['incA', 'decA']},
    laws: [sys.law('x <= 2', (env: Record<string, Term>) => env.x!.atMost(2))],
  })
  expect(sysRes.ok).toBe(true)
  expect(sysRes.emitted.actions).toEqual(['incA', 'decA'])
})

test('out-of-domain map writes are guarded and never silently dropped', () => {
  const writer = rule('writer')
    .inputs({k: nat})
    .maps({M: 0})
    .step(({k, M}) => ({M: M.set(k, 1)}))
  // With keys=2 (domain 0..1) and input k up to 3, writing M[2]=1 is guarded so M never silently stays unchanged on k=2.
  const emitted = toTla(writer, {keys: 2, inputs: {k: 3}})
  expect(emitted.tla).toContain('DOMAIN M')
  expect(checkWithEverystate(writer, check, {keys: 2, inputs: {k: 3}}).ok).toBe(true)
  // A trace writing k=2 (outside 0..1) cannot falsely conform as a no-op when M[2] changed to 1.
  const obs = traceToObservations(writer, {}, [{k: 0}, {k: 1}], {emitted})
  expect(obs).toHaveLength(3)
  expect(conform({root: emitted.module, modules: {[emitted.module]: emitted.tla}, config: emitted.cfg, trace: obs}).status).toBe('conforms')
})

test('unsupported constructs and invalid options are refused loudly', () => {
  // Histories (.log)
  const logged = rule('logged').inputs({x: nat}).log('x').sums({total: r => r.x}).state({n: 0}).step(({n}) => ({n: n.plus(1)}))
  expect(() => toTla(logged)).toThrow(/\.log histories are not supported/)

  // Missing concrete params
  const paramed = rule('paramed').params({b: nat}).state({s: 0}).step(({s}) => ({s}))
  expect(() => toTla(paramed)).toThrow(/provide concrete values for params \(b\)/)

  // Multi-step step law is still refused loudly (TLA+ only supports 1-step laws).
  const simple = rule('simple').inputs({x: nat}).state({s: 0}).step(({s, x}) => ({s: s.plus(x)}))
  const twoStep = simple.stepsLaw('two steps', 2, (before, after) => before.s.atMost(after.s))
  expect(() => toTla(simple, {stepLaws: [twoStep]})).toThrow(/spans 2 steps/)

  // Disallowed request throws by default, skipped when onDisallowed='skip'
  const guarded = rule('guarded').inputs({x: nat}).assume(({x}) => x.lt(2)).state({s: 0}).step(({s, x}) => ({s: s.plus(x)}))
  expect(() => traceToJsonl(guarded, {}, [{x: 5}])).toThrow(/disallowed by the rule's assumption/)
  expect(traceToObservations(guarded, {}, [{x: 5}, {x: 1}], {onDisallowed: 'skip'})).toHaveLength(2)

  // Bad bounds
  expect(() => toTla(simple, {bound: -1})).toThrow(/natural number/)
  expect(() => toTla(simple, {keys: 0})).toThrow(/at least 1/)
  expect(() => toTla(simple, {inputs: {x: {min: 5, max: 2}}})).toThrow(/exceeds max/)
})

test('falsifyWithEverystate & replayEverystateTrace: independently verified counterexamples (maps, carried quorums, VIEW deduplication, and liveness lassos)', () => {
  // 1. Uncapped budget: VIEW keeps distinct state count identical to recordInputs=false while trace replays exact inputs.
  const budget = rule('budget')
    .params({b: nat, m: nat})
    .inputs({c: nat})
    .state({s: 0})
    .step(({b, c, s}) => ({s: when(s.lt(b), s.plus(c), s)}))
  const bounded = budget.law('spend stays within b + m', ({s, b, m}) => s.atMost(b.plus(m)))
  const plainCheck = checkWithEverystate(budget, check, {params: {b: 5, m: 2}, inputs: {c: 4}, laws: [bounded]})
  const falsified = falsifyWithEverystate(budget, check, {params: {b: 5, m: 2}, inputs: {c: 4}, laws: [bounded]})
  expect(falsified.refuted).toBe(true)
  expect(falsified.verified).toBe(true)
  expect(falsified.law).toBe(bounded.name)
  expect(falsified.result.distinct).toBe(plainCheck.result.distinct)
  expect(falsified.emitted.cfg).toContain('VIEW GdpView')
  expect(falsified.requests!.length).toBeGreaterThan(0)
  expect(falsified.states!.at(-1)!.scalars.s).toBeGreaterThan(7)

  // 2. Broken quorum election (maps + carried set Q + .counts + quantified flags — outside core/bmc.ts):
  //    everystate finds a trace and gdp-wired independently replays & confirms the broken ∀-law.
  const brokenElection = rule('broken quorum election')
    .params({size: nat})
    .inputs({op: oneOf('vote', 'elect'), i: nat, j: nat})
    .carries('Q')
    .counts({members: ({Q, size}) => ({below: size, body: (_x, k) => Q.has(k)})})
    .assume(({op, i, j, size, Q, members}) =>
      i.lt(size).and(
        j.lt(size),
        op.is('elect').implies(everyKey(k => Q.has(k).implies(k.lt(size))).and(members.at(0).times(2).gt(size))),
      ),
    )
    .maps({Voted: 0, Leader: 0})
    .flags(({i, Q, Voted}) => ({allVoted: everyKey(k => Q.has(k).implies(Voted.at(k).eq(i.plus(1))))}))
    .flags(({op, allVoted}) => ({votes: op.is('vote'), elects: op.is('elect').and(allVoted)}))
    .step(({i, j, votes, elects, Voted, Leader}) => ({
      Voted: Voted.set(i, when(votes, j.plus(1), Voted.at(i))),
      Leader: Leader.set(i, when(elects, 1, Leader.at(i))),
    }))
  const uniqueLeader = brokenElection.law('at most one leader', ({Leader}) =>
    forall((a, b) => Leader.at(a).eq(1).and(Leader.at(b).eq(1)).implies(a.eq(b))),
  )
  const qFalsified = falsifyWithEverystate(brokenElection, check, {params: {size: 3}, keys: 3, laws: [uniqueLeader]})
  expect(qFalsified.refuted).toBe(true)
  expect(qFalsified.verified).toBe(true)
  expect(qFalsified.law).toBe(uniqueLeader.name)
  expect(qFalsified.requests!.length).toBeGreaterThanOrEqual(4)

  // 3. Liveness counterexample lasso extraction (stem + cycle replayed cleanly on interpret(m)).
  const drain = rule('batch drain')
    .inputs({op: oneOf('fill', 'serve')})
    .state({waiting: 0})
    .step(({op, waiting}) => ({
      waiting: when(op.is('fill').and(waiting.eq(0)), 2, when(op.is('serve').and(waiting.gt(0)), waiting.minus(1), waiting)),
    }))
  const batchDrained = drain.leadsTo('every batch drains', {
    from: ({waiting}) => waiting.gt(0),
    to: ({waiting}) => waiting.eq(0),
    rank: ({waiting}) => waiting,
    helpful: () => ({op: 1}),
  })
  const lassoRes = falsifyWithEverystate(drain, check, {liveness: [batchDrained], fairness: 'none', deadlock: false})
  expect(lassoRes.verified).toBe(true)
  expect(lassoRes.refuted).toBe(false) // liveness lasso, not an invariant violation
  expect(lassoRes.result.status).toBe('liveness')
  expect(lassoRes.lasso).toBeDefined()
  expect(lassoRes.lasso!.stuttering).toBe(true)
  expect(lassoRes.lasso!.loopTo).toBe(-1)
  expect(lassoRes.lasso!.stem.length).toBe(lassoRes.requests!.length)

  // Non-stuttering cyclic lasso: issue/serve oscillation under weak-actions fairness.
  const queue = rule('ticket queue')
    .inputs({op: oneOf('issue', 'serve')})
    .state({waiting: 0})
    .step(({op, waiting}) => ({
      waiting: when(op.is('issue').and(waiting.lt(2)), waiting.plus(1), when(op.is('serve').and(waiting.gt(0)), waiting.minus(1), waiting)),
    }))
  const qDrained = queue.leadsTo('waiting tickets are served', {
    from: ({waiting}) => waiting.gt(0),
    to: ({waiting}) => waiting.eq(0),
    rank: ({waiting}) => waiting,
    helpful: () => ({op: 1}),
  })
  const cyclicLasso = falsifyWithEverystate(queue, check, {liveness: [qDrained], fairness: 'weak-actions', deadlock: false})
  expect(cyclicLasso.verified).toBe(true)
  expect(cyclicLasso.result.status).toBe('liveness')
  expect(cyclicLasso.lasso).toBeDefined()
  expect(cyclicLasso.lasso!.stuttering).toBe(false)
  expect(cyclicLasso.lasso!.loopTo).toBeGreaterThanOrEqual(0)
  expect(cyclicLasso.lasso!.stem.length + cyclicLasso.lasso!.cycle.length).toBe(cyclicLasso.requests!.length)

  // 4. replayEverystateTrace refuses emissions made without recordInputs: true.
  const withoutRec = checkWithEverystate(budget, check, {params: {b: 5, m: 2}, inputs: {c: 4}, laws: [bounded]})
  expect(() => replayEverystateTrace(budget, withoutRec.emitted, withoutRec)).toThrow(/without recordInputs: true/)
})

test('Phase 1.1: optional replay-verified finite falsification in proveRule, proveSteps, inferLaws, and searchCounted', () => {
  // Multi-step map + quantified flag + forall law (core/bmc.ts refuses maps and forall laws).
  const vault = rule('staged vault')
    .inputs({k: nat, step: nat})
    .assume(({k, step}) => k.lt(3).and(step.atMost(1)))
    .maps({Stage: 0})
    .state({armed: 0, leaked: 0})
    .flags(({Stage}) => ({allReady: everyKey(j => j.lt(3).implies(Stage.at(j).eq(1)))}))
    .step(({k, step, armed, leaked, allReady, Stage}) => ({
      Stage: Stage.set(k, when(step.eq(0), 1, Stage.at(k))),
      armed: when(step.eq(1).and(allReady), 1, armed),
      leaked: when(step.eq(1).and(armed.eq(1)), 1, leaked),
    }))
  const noLeak = vault.law('never leaks', ({leaked}) => leaked.eq(0))
  const neverArmedForall = vault.law('never armed with all stages ready', ({armed, Stage}) =>
    forall(j => armed.eq(0).or(Stage.at(j).eq(0))),
  )
  const monoStage = vault.stepLaw('no leak transition', (before, after) => before.leaked.eq(0).implies(after.leaked.eq(0)))

  expect(bmcFits(vault.machine, [noLeak])).toBe(false)

  // proveRule with everystate refutes via replay-verified trace.
  const pr = proveRule(vault, [noLeak], {everystate: {check, keys: 3, bound: 2}, search: {ms: 3000}})
  expect(pr.proven).toBe(false)
  expect(pr.stuck).toBe('sat')
  expect(pr.run).toBeDefined()
  expect(pr.run!.trace.length).toBeGreaterThanOrEqual(5)

  // proveSteps with everystate catches 1-step state action property violations too.
  const ps = proveSteps(vault, [], [monoStage], {everystate: {check, keys: 3, bound: 2}, search: false})
  expect(ps.proven).toBe(false)
  expect(ps.run).toBeDefined()

  // inferLaws with everystate fails fast on a broken forall law.
  const inf = inferLaws(vault, [neverArmedForall], [], {everystate: {check, keys: 3, bound: 2}, ms: 3000})
  expect(inf.proven).toBe(false)
  expect(inf.run).toBeDefined()

  // searchCounted with everystate refutes a broken carried-quorum protocol with replay-verified trace.
  const brokenQuorum = rule('broken quorum counted')
    .params({size: nat})
    .inputs({op: oneOf('vote', 'elect'), i: nat, j: nat})
    .carries('Q')
    .counts({members: ({Q, size}) => ({below: size, body: (_x, k) => Q.has(k)})})
    .assume(({op, i, j, size, Q, members}) =>
      i.lt(size).and(
        j.lt(size),
        op.is('elect').implies(everyKey(k => Q.has(k).implies(k.lt(size))).and(members.at(0).times(2).gt(size))),
      ),
    )
    .maps({Voted: 0, Leader: 0})
    .flags(({i, Q, Voted}) => ({allVoted: everyKey(k => Q.has(k).implies(Voted.at(k).eq(i.plus(1))))}))
    .flags(({op, allVoted}) => ({votes: op.is('vote'), elects: op.is('elect').and(allVoted)}))
    .step(({i, j, votes, elects, Voted, Leader}) => ({
      Voted: Voted.set(i, when(votes, j.plus(1), Voted.at(i))),
      Leader: Leader.set(i, when(elects, 1, Leader.at(i))),
    }))
  const uniqueLeader = brokenQuorum.law('at most one leader', ({Leader}) =>
    forall((a, b) => Leader.at(a).eq(1).and(Leader.at(b).eq(1)).implies(a.eq(b))),
  )
  const sc = searchCounted(brokenQuorum.machine, [uniqueLeader], 3000, {everystate: {check, params: [{size: 3}], keys: 3}})
  expect(sc.proven).toBe(false)
  expect(sc.run).toBeDefined()
  expect(sc.run!.trace.length).toBeGreaterThanOrEqual(4)

  // Trust boundary: `status: 'ok'` from everystate NEVER proves a false/uninductive law, and a forged trace NEVER refutes.
  const fakeOkCheck = () => ({result: {status: 'ok' as const, generated: 1, distinct: 1, queue: 0, depth: 0}, model: {vars: []}})
  const notProven = proveRule(vault, [noLeak], {everystate: fakeOkCheck, search: false})
  expect(notProven.proven).toBe(false)

  const forgedCheck = (input: Parameters<typeof check>[0]) => {
    const real = check(input)
    if (!real.result.trace?.length) return real
    const tampered = real.result.trace.map((step, idx) => idx === real.result.trace!.length - 1 ? {...step, state: step.state.map(() => '999')} : step)
    return {...real, result: {...real.result, trace: tampered}}
  }
  const forged = falsifyWithEverystate(vault, forgedCheck, {keys: 3, bound: 2, laws: [noLeak]})
  expect(forged.verified).toBe(false)
  expect(forged.refuted).toBe(false)
})

test('Phase 1.2: lasso seeding into core/live.ts (proveLeadsTo / refuteLeadsTo) and core/nonterm.ts (proveNeverEnds)', () => {
  // Liveness: an oscillating ticket queue where `issue` can repeatedly refill waiting=1 -> 2 -> 1 -> 2,
  // even while helpful `serve` is taken infinitely often.
  const queue = rule('oscillating queue')
    .inputs({op: oneOf('issue', 'serve')})
    .state({waiting: 0})
    .step(({op, waiting}) => ({
      waiting: when(op.is('issue').and(waiting.lt(2)), waiting.plus(1), when(op.is('serve').and(waiting.gt(0)), waiting.minus(1), waiting)),
    }))
  const drained = queue.leadsTo('waiting tickets eventually drain', {
    from: ({waiting}) => waiting.gt(0),
    to: ({waiting}) => waiting.eq(0),
    helpful: () => ({op: 1}),
  })

  const lassos = findLassoWithEverystate(queue, drained, check)
  expect(lassos.length).toBeGreaterThan(0)
  expect(lassos[0]!.cycle.length).toBeGreaterThan(0)

  const ring = refuteLeadsTo(queue, [], drained, {everystate: check, ms: 4000})
  expect(ring?.verdict.refuted).toBe(true)

  const liveVerdict = proveLeadsTo(queue, [], drained, {everystate: check, ms: 4000})
  expect(liveVerdict.proven).toBe(false)
  expect(liveVerdict.stuck).toBe('sat')
  expect(liveVerdict.why).toMatch(/fair ring/)

  // Nontermination: a loop that only stays alive when taking a narrow branch back into a 2-state cycle (x=2 <-> x=3).
  const cycleLoop = loop('narrow cyclic loop')
    .inputs({pick: nat})
    .state({x: 1})
    .while(({x}) => x.gt(0))
    .assume(({pick}) => pick.atMost(4))
    .body(({x, pick}) => ({
      x: when(x.eq(1).and(pick.eq(3)), 2,
        when(x.eq(2).and(pick.eq(4)), 3,
          when(x.eq(3).and(pick.eq(2)), 2, 0))),
    }))
  const loopLassos = findLoopLassoWithEverystate(cycleLoop.loop, check)
  expect(loopLassos.length).toBeGreaterThan(0)
  expect(loopLassos[0]!.cycle.length).toBeGreaterThanOrEqual(2)

  // Kernel-certified Recur (`checkRecur` passes!).
  const nt = proveNeverEnds(cycleLoop, {everystate: check, ms: 4000})
  expect(nt.proven).toBe(true)
  expect(nt.checked).toBe(true)
  expect(nt.recur).toBeDefined()
})

test('Phase 1.3: raw external/production JSONL & Observation[] log conformance (partial state, hidden, stutter, behavior, recorder)', () => {
  // 1. Raw JSONL with readable string-enum states + partial state + hidden transitions + stuttering + behavior reconstruction.
  const o = order()
  const rawPartialJsonl = [
    JSON.stringify({state: {state: 'new'}}), // omits retries and history variables!
    JSON.stringify({state: {state: 'new'}}), // stuttered snapshot
    JSON.stringify({action: 'ship', state: {state: 'active.shipped'}}), // skipped hidden `pay` transition (`hidden: 1`)
    JSON.stringify({action: 'deliver', state: {state: 'delivered'}}), // delivered
  ].join('\n')

  const okLog = conformLogWithEverystate(o, conform, rawPartialJsonl, {
    params: {tries: 2},
    hidden: 1,
    stutter: true,
    behavior: true,
  })
  expect(okLog.ok).toBe(true)
  expect(okLog.checked).toBe(4)
  expect(okLog.result.behavior?.length).toBeGreaterThanOrEqual(4)

  // Legacy integer JSONL still conforms cleanly when `enumStyle: 'constants'` or `'integers'` is requested.
  const rawIntJsonl = [
    JSON.stringify({state: {state: 0}}),
    JSON.stringify({action: 'ship', state: {state: 2}}),
    JSON.stringify({action: 'deliver', state: {state: 5}}),
  ].join('\n')
  expect(conformLogWithEverystate(o, conform, rawIntJsonl, {
    params: {tries: 2},
    tla: {enumStyle: 'constants'},
    hidden: 1,
  }).ok).toBe(true)

  // 2. Partial map observation using `"...": true` rest marker directly against an emitted map rule.
  const ledger = rule('partial map log')
    .params({cap: nat})
    .inputs({op: oneOf('add'), k: nat})
    .maps({Bal: 0})
    .assume(({k}) => k.lt(3))
    .step(({k, cap, Bal}) => ({Bal: Bal.set(k, when(Bal.at(k).lt(cap), Bal.at(k).plus(1), Bal.at(k)))}))
  const partialMapObs = [
    {state: {Bal: {'0': 0, '...': true}}},
    {action: 'add', state: {Bal: {'0': 1, '...': true}}},
    {action: 'add', state: {Bal: {'0': 2, '...': true}}},
  ]
  const mapOk = conformLogWithEverystate(ledger, conform, partialMapObs, {
    params: {cap: 2},
    tla: {keys: 3},
  })
  expect(mapOk.ok).toBe(true)
  expect(mapOk.checked).toBe(3)

  // 3. `encodePartialObservation` + `createTraceRecorder` for an async Effect-style service using decoded domain values.
  const recorder = createTraceRecorder(o, {tla: {params: {tries: 2}}})
  recorder.observe({state: 'new'})
  recorder.observe({state: 'active.paid'}, 'pay')
  recorder.observe({state: 'active.paid'}) // stutter
  recorder.observe({state: 'delivered'}, 'deliver') // 1 hidden step (`ship`)
  const recOk = recorder.conform(conform, {hidden: 1, stutter: true, behavior: true})
  expect(recOk.ok).toBe(true)
  expect(recOk.checked).toBe(4)

  // Encoded observation helper emits string enum values under default `enumStyle: 'strings'`, and integer indices under `'integers'`.
  const encodedObs = encodePartialObservation(o, recorder.emitted!, {action: 'pay', state: {state: 'active.paid'}})
  expect(encodedObs.state).toEqual({state: 'active.paid'})
  const intEmitted = toTla(o, {params: {tries: 2}, enumStyle: 'integers'})
  expect(encodePartialObservation(o, intEmitted, {action: 'pay', state: {state: 'active.paid'}}).state).toEqual({state: 1})

  // 4. Drift in production log produces structured `nearest`/`enabled`/`failed` diagnostics.
  const drifted = createTraceRecorder(o, {tla: {params: {tries: 2}}})
  drifted.observe({state: 'new'})
  drifted.observe({state: 'delivered'}, 'deliver') // impossible in 1 step from 'new'
  const bad = drifted.conform(conform)
  expect(bad.ok).toBe(false)
  expect(bad.result.status).toBe('mismatch')
  expect(bad.result.line).toBe(2)
  expect(bad.result.enabled?.length).toBeGreaterThan(0)
  expect(bad.failure).toMatch(/mismatch at line 2/)

  // 5. Raw Observation[] with `encodeObservations: true` directly via conformWithEverystate.
  const directEnc = conformWithEverystate(o, conform, {
    params: {tries: 2},
    trace: [{state: {state: 'new'}}, {action: 'pay', state: {state: 'active.paid'}}],
    encodeObservations: true,
  })
  expect(directEnc.ok).toBe(true)
})

test('Phase 1.4: chart deeper reachability, runtime deadlock detection, DOT export, and ic3syn tlc.py everystate mode', () => {
  // 1. Deeper reachability beyond JS BFS maxStates cap.
  const counterChart = chart('deep unlock')
    .context({n: 0})
    .states({locked: {}, unlocked: {final: true}})
    .on('inc', {from: 'locked', when: ({n}) => n.lt(5), set: ({n}) => ({n: n.plus(1)})})
    .on('open', {from: 'locked', to: 'unlocked', when: ({n}) => n.eq(5)})

  // Capped JS BFS cannot reach `unlocked`, leaving it `unknown`.
  const shallow = counterChart.check({maxStates: 3})
  expect(shallow.reached.unlocked).toBe('unknown')
  expect(shallow.ok).toBe(false)

  // Passing `everystate` finds and independently replays the 6-step path to `unlocked`!
  const deep = counterChart.check({maxStates: 3, everystate: check, dot: true})
  expect(deep.ok).toBe(true)
  expect(typeof deep.reached.unlocked).toBe('object')
  expect((deep.reached.unlocked as {run: unknown[]}).run.length).toBe(6)
  expect(deep.dot).toContain('digraph "deep unlock"')
  expect(deep.dot).toContain('->')

  // 2. Runtime guard deadlock detection on a chart where every non-final state syntactically has an outgoing transition.
  const deadlockingChart = chart('guard deadlock')
    .context({tries: 0})
    .states({open: {}, done: {final: true}})
    .on('retry', {from: 'open', when: ({tries}) => tries.lt(2), set: ({tries}) => ({tries: tries.plus(1)})})
    .on('finish', {from: 'open', to: 'done', when: ({tries}) => tries.eq(0)})

  const dl = deadlockingChart.check({everystate: check, deadlock: true})
  expect(dl.stuck).toEqual([]) // syntactically not stuck!
  expect(dl.deadlock?.found).toBe(true)
  expect(dl.deadlock?.verified).toBe(true)
  expect(dl.deadlock?.run?.length).toBe(2)
  expect(dl.ok).toBe(false)

  // Deadlock-free chart (`order`) passes runtime deadlock check cleanly.
  const orderDl = order().check({params: {tries: 1}, everystate: check, deadlock: true, dot: true})
  expect(orderDl.deadlock?.found).toBe(false)
  expect(orderDl.dot).toContain('shape=doublecircle')

  // 3. research/protocols/ic3syn/tlc.py no-JVM everystate mode (runs directly without Java!).
  const repoRoot = new URL('../', import.meta.url).pathname
  const ic3synDir = new URL('../research/protocols/ic3syn', import.meta.url).pathname
  const pyOut = execFileSync('python3', ['-c', `
import json, pathlib, sys, tempfile
sys.path.insert(0, ${JSON.stringify(ic3synDir)})
import tlc
with tempfile.TemporaryDirectory() as d:
    p = pathlib.Path(d)
    (p / 'Ring.tla').write_text("---- MODULE Ring ----\\nEXTENDS Naturals\\nVARIABLE x\\nInit == x = 0\\nNext == x' = (x + 1) % 4\\nSafe == x < 4\\n====\\n")
    (p / 'Ring.cfg').write_text("INIT Init\\nNEXT Next\\nINVARIANT Safe\\n")
    res = tlc.run_everystate(d, 'Ring', str(p / 'Ring.cfg'), ${JSON.stringify(repoRoot)}, dot_prefix=str(p / 'g'))
    print(json.dumps(res))
`], {encoding: 'utf8'})
  const parsed = JSON.parse(pyOut.trim()) as {states: number, depth: number, edges: number, violated: boolean, exit: number}
  expect(parsed.exit).toBe(0)
  expect(parsed.states).toBe(4)
  expect(parsed.depth).toBe(4)
  expect(parsed.edges).toBe(4)
  expect(parsed.violated).toBe(false)
})

test('Phase 1.5: targeted deep / symmetry-reduced finite sampling and candidate vetting for infer/counts', () => {
  const votes = rule('sym votes')
    .inputs({k: nat})
    .assume(({k}) => k.lt(4))
    .maps({A: 0, B: 0})
    .step(({k, A, B}) => ({
      A: A.set(k, when(A.at(k).eq(0), 1, A.at(k))),
      B: B.set(k, when(A.at(k).eq(1).and(B.at(k).eq(0)), 1, B.at(k))),
    }))

  // Symmetry VIEW reduces 3^4 = 81 states down to C(6, 2) = 15 canonical profiles!
  const plainCheck = checkWithEverystate(votes, check, {keys: 4, deadlock: false})
  const symCheck = checkWithEverystate(votes, check, {keys: 4, deadlock: false, symmetryView: true})
  expect(plainCheck.result.distinct).toBe(81)
  expect(symCheck.result.distinct).toBe(15)

  const sampled = sampleStatesWithEverystate(votes, {check, keys: 4}, {symmetryView: true})
  expect(sampled.length).toBe(15)
  // Deepest state (all 4 keys have A=1, B=1) is among the 15 symmetry representatives!
  expect(sampled.some(({st}) => st.maps.B!.size === 4)).toBe(true)

  // Candidate vetting drops spurious laws (replay-verified) while retaining valid invariants.
  const validLaw = votes.law('B implies A', ({A, B}) => forall(k => B.at(k).atMost(A.at(k))))
  const spuriousLaw = votes.law('not all B', ({B}) => forall(k => B.at(k).eq(0)))
  const vetted = vetCandidatesWithEverystate(votes, [validLaw, spuriousLaw], {check, keys: 4})
  expect(vetted.kept.map(l => l.name)).toEqual([validLaw.name])
  expect(vetted.dropped.map(d => d.law.name)).toEqual([spuriousLaw.name])
  expect(vetted.dropped[0]!.run.trace.length).toBeGreaterThanOrEqual(2)

  // inferLaws with `everystate` proves a valid non-inductive law cleanly.
  const counter = rule('two phase')
    .inputs({op: oneOf('up', 'lock')})
    .state({x: 0, locked: 0})
    .step(({op, x, locked}) => ({
      x: when(op.is('up').and(locked.eq(0)).and(x.lt(3)), x.plus(1), x),
      locked: when(op.is('lock'), 1, locked),
    }))
  const okInf = inferLaws(counter, [counter.law('x <= 3', ({x}) => x.atMost(3))], [], {everystate: check, ms: 3000})
  expect(okInf.proven).toBe(true)
  expect(okInf.checked).toBe(true)
})

test('TLA+ emitter quality: constant folding, dead-input pruning, UNCHANGED, guard separation, and readable enums', () => {
  // Multi-action lifecycle modeled after a real workflow (pick -> claim -> decide -> dm / reply),
  // where `why` (7 enum values) is only read by `decide` and unused by every other action.
  const clean = rule('intent workflow')
    .inputs({
      op: oneOf('pick', 'claim', 'decide', 'dm', 'reply'),
      why: oneOf('allows', 'declines', 'cta', 'keyword', 'spam', 'muted', 'dup'),
    })
    .state({
      pc: oneOf('idle', 'picked', 'claimed', 'decided', 'sent').from('idle'),
      reason: oneOf('allows', 'declines', 'cta', 'keyword', 'spam', 'muted', 'dup', 'unset').from('unset'),
      dms: 0,
      replies: 0,
    })
    .flags(({op, pc, dms, replies}) => ({
      picks: op.is('pick').and(pc.is('idle')),
      claims: op.is('claim').and(pc.is('picked')),
      decides: op.is('decide').and(pc.is('claimed')),
      dmsOk: op.is('dm').and(pc.is('decided')).and(dms.eq(0)),
      repliesOk: op.is('reply').and(pc.is('decided')).and(replies.eq(0)),
    }))
    .step(({picks, claims, decides, dmsOk, repliesOk, pc, reason, why, dms, replies}) => ({
      pc: when(picks, pc.of('picked'),
        when(claims, pc.of('claimed'),
          when(decides, pc.of('decided'),
            when(dmsOk.or(repliesOk), pc.of('sent'), pc)))),
      reason: when(decides,
        when(why.is('allows'), reason.of('allows'),
          when(why.is('declines'), reason.of('declines'),
            when(why.is('cta'), reason.of('cta'),
              when(why.is('keyword'), reason.of('keyword'),
                when(why.is('spam'), reason.of('spam'),
                  when(why.is('muted'), reason.of('muted'), reason.of('dup'))))))),
        reason),
      dms: when(dmsOk, dms.plus(1), dms),
      replies: when(repliesOk, replies.plus(1), replies),
    }))

  const atMostOneDm = clean.law('at most one DM', ({dms}) => dms.atMost(1))
  const atMostOneReply = clean.law('at most one public reply', ({replies}) => replies.atMost(1))

  // 1. Default emission: folded constants (no `0 = 0` or `0 < 0`), string enums, UNCHANGED, dead inputs pruned.
  const emitted = toTla(clean, {laws: [atMostOneDm, atMostOneReply], deadlock: false})
  expect(emitted.tla).not.toMatch(/0\s*=\s*0|0\s*<\s*0/)
  expect(emitted.tla).toContain('pc = "idle"')
  expect(emitted.tla).toContain('reason = "unset"')
  expect(emitted.tla).toContain('UNCHANGED')
  // `claim` does NOT read `why`, so `\E why` must be pruned from `claim`!
  const claimBlock = emitted.tla.slice(emitted.tla.indexOf('claim =='), emitted.tla.indexOf('decide =='))
  expect(claimBlock).not.toContain('\\E why')
  expect(claimBlock).not.toContain('f_picks')
  expect(claimBlock).not.toContain('f_dmsOk')
  // `decide` DOES read `why` with string enum domain.
  const decideBlock = emitted.tla.slice(emitted.tla.indexOf('decide =='), emitted.tla.indexOf('dm =='))
  expect(decideBlock).toContain('\\E why \\in {"allows", "declines", "cta", "keyword", "spam", "muted", "dup"}')

  // Exhaustive model check passes with minimal generated states (1 idle + 1 picked + 1 claimed + 7 decided + 7 dm + 7 reply = 24).
  const res = checkWithEverystate(clean, check, {laws: [atMostOneDm, atMostOneReply], deadlock: false})
  expect(res.ok).toBe(true)
  expect(res.result.distinct).toBe(24)
  // Differential conformance passes on the string-enum spec.
  expect(conformWithEverystate(clean, conform, {runs: 20, depth: 8, seed: 5}).ok).toBe(true)

  // 2. `guardActions: true`: idiomatic guarded actions with no disabled no-op disjunct.
  const guarded = toTla(clean, {laws: [atMostOneDm, atMostOneReply], guardActions: true, deadlock: false})
  const guardedClaim = guarded.tla.slice(guarded.tla.indexOf('claim =='), guarded.tla.indexOf('decide =='))
  expect(guardedClaim).not.toContain('\\/')
  expect(guardedClaim).toContain('pc = "picked"')
  expect(guardedClaim).toContain('pc\' = "claimed"')
  expect(guardedClaim).toContain('UNCHANGED <<reason, dms, replies>>')
  const guardedRes = checkWithEverystate(clean, check, {laws: [atMostOneDm, atMostOneReply], guardActions: true, deadlock: false})
  expect(guardedRes.ok).toBe(true)
  expect(guardedRes.result.distinct).toBe(res.result.distinct)
  // Guarded actions skip disabled branches completely, generating fewer transitions than total-step mode.
  expect(guardedRes.result.generated).toBeLessThan(res.result.generated)

  // 3. `enumStyle: 'constants'` keeps integer TLC traces while emitting named constants in `.tla`.
  const constEmitted = toTla(clean, {laws: [atMostOneDm], enumStyle: 'constants', deadlock: false})
  expect(constEmitted.tla).toContain('Pc_idle == 0')
  expect(constEmitted.tla).toContain('Reason_unset == 7')
  expect(checkWithEverystate(clean, check, {laws: [atMostOneDm], enumStyle: 'constants', deadlock: false}).ok).toBe(true)

  // 4. Arithmetic enum fallback: a variable with `enums` that is incremented (`pc + 1`) automatically falls back to named integer constants.
  const stepper = rule('pc stepper')
    .state({pc: 0})
    .step(({pc}) => ({pc: when(pc.lt(2), pc.plus(1), pc)}))
  const stepEmitted = toTla(stepper, {enums: {pc: ['init', 'mid', 'done']}, deadlock: false})
  expect(stepEmitted.stringEnums).toBeUndefined()
  expect(stepEmitted.tla).toContain('Pc_init == 0')
  expect(checkWithEverystate(stepper, check, {enums: {pc: ['init', 'mid', 'done']}, deadlock: false}).ok).toBe(true)
})

test('input-reading and flag-reading stepLaws: monitor invariant (default, 0 state overhead) and action-property mode', () => {
  const simple = rule('simple')
    .inputs({x: nat})
    .state({s: 0})
    .step(({s, x}) => ({s: when(s.lt(4), s.plus(x), s)}))
  const addsX = simple.stepLaw('adds x when under 4', (before, after) =>
    before.s.lt(4).implies(after.s.eq(before.s.plus(before.x))),
  )
  const wrongStep = simple.stepLaw('always adds x', (before, after) => after.s.eq(before.s.plus(before.x)))

  // 1. Default (`stepLawMode: 'auto'`): compiles input-reading step law to zero-overhead monitor invariant.
  const plain = checkWithEverystate(simple, check, {inputs: {x: 2}, deadlock: false})
  const okMon = checkWithEverystate(simple, check, {inputs: {x: 2}, stepLaws: [addsX], deadlock: false})
  expect(okMon.ok).toBe(true)
  expect(okMon.emitted.names.monitoredStepLaws?.[addsX.name]).toBeDefined()
  // Zero extra distinct states when valid!
  expect(okMon.result.distinct).toBe(plain.result.distinct)

  // Broken input-reading step law is caught and replay-verified by falsifyWithEverystate & proveSteps!
  const badMon = falsifyWithEverystate(simple, check, {inputs: {x: 2}, stepLaws: [wrongStep], deadlock: false})
  expect(badMon.refuted).toBe(true)
  expect(badMon.verified).toBe(true)
  expect(badMon.law).toBe(wrongStep.name)

  // 2. Explicit `stepLawMode: 'action-property'`: emits genuine `[][P]_vars` referencing recorded inputs `gdp_in_x'`.
  const okProp = checkWithEverystate(simple, check, {inputs: {x: 2}, stepLaws: [addsX], stepLawMode: 'action-property', deadlock: false})
  expect(okProp.ok).toBe(true)
  expect(okProp.emitted.tla).toContain('[][')
  expect(okProp.emitted.tla).toContain("gdp_in_x'")
  expect(okProp.emitted.cfg).toContain('PROPERTY ')

  const badProp = falsifyWithEverystate(simple, check, {inputs: {x: 2}, stepLaws: [wrongStep], stepLawMode: 'action-property', deadlock: false})
  expect(badProp.refuted).toBe(true)
  expect(badProp.verified).toBe(true)
  expect(badProp.result.status).toBe('action-property')
  expect(badProp.law).toBe(wrongStep.name)

  // 3. Step law reading a step flag works in both monitor and action-property modes (and catches broken rules!).
  const flagged = rule('flagged')
    .inputs({x: nat})
    .state({s: 0})
    .flags(({x, s}) => ({pos: x.gt(0).and(s.lt(3))}))
    .step(({s, pos}) => ({s: when(pos, s.plus(1), s)}))
  const flagLaw = flagged.stepLaw('bumps when pos', (before, after) => before.pos.implies(after.s.eq(before.s.plus(1))))
  expect(checkWithEverystate(flagged, check, {inputs: {x: 2}, stepLaws: [flagLaw], deadlock: false}).ok).toBe(true)
  expect(checkWithEverystate(flagged, check, {inputs: {x: 2}, stepLaws: [flagLaw], stepLawMode: 'action-property', deadlock: false}).ok).toBe(true)

  const brokenFlagged = flagged.step(({s, pos}) => ({s: when(pos, s.plus(2), s)}))
  const brokenFlagLaw = brokenFlagged.stepLaw('bumps by 1 when pos', (before, after) => before.pos.implies(after.s.eq(before.s.plus(1))))
  const badFlag = falsifyWithEverystate(brokenFlagged, check, {inputs: {x: 2}, stepLaws: [brokenFlagLaw], deadlock: false})
  expect(badFlag.refuted).toBe(true)
  expect(badFlag.verified).toBe(true)

  // 4. `proveSteps` with `{everystate}` now refutes broken input-reading step laws on map rules (outside core/bmc.ts).
  const mapAdd = rule('map add')
    .inputs({k: nat, v: nat})
    .assume(({k, v}) => k.lt(2).and(v.atMost(2)))
    .maps({M: 0})
    .step(({k, v, M}) => ({M: M.set(k, when(M.at(k).lt(2), M.at(k).plus(v), M.at(k)))}))
  const badMapStep = mapAdd.stepLaw('always adds v to M[k]', (before, after) => after.M.at(before.k).eq(before.M.at(before.k).plus(before.v)))
  const ps = proveSteps(mapAdd, [], [badMapStep], {everystate: {check, keys: 2, bound: 2}, search: false})
  expect(ps.proven).toBe(false)
  expect(ps.run).toBeDefined()
})

test('multi-when stepLaws preserve parentheses around disjunctions and quantifiers (no SANY precedence conflicts)', () => {
  const stepRule = rule('multi-when')
    .inputs({x: nat})
    .state({s: 0})
    .step(({s, x}) => ({s: when(s.lt(3), s.plus(x), s)}))

  // True semantics: (s = 1) /\ ((x = 0) \/ (x = 2)) => (s' = 1 \/ s' = 3).
  // Without parentheses around the disjunction, `(s = 1 /\ (x = 0) \/ (x = 2))` misgroups left-to-right as
  // `((s = 1 /\ x = 0) \/ x = 2)` (falsely failing at s = 0, x = 2 -> s' = 2) and is a SANY precedence conflict.
  const multiOrInput: StepLaw = {
    name: 'from s=1 with x in {0, 2}',
    when: [
      {op: '=', a: {op: 'var', name: 's'}, b: {op: 'const', value: 1}},
      {op: 'or', xs: [
        {op: '=', a: {op: 'var', name: 'x'}, b: {op: 'const', value: 0}},
        {op: '=', a: {op: 'var', name: 'x'}, b: {op: 'const', value: 2}},
      ]},
    ],
    then: {op: 'or', xs: [
      {op: '=', a: {op: 'var', name: "s'"}, b: {op: 'const', value: 1}},
      {op: '=', a: {op: 'var', name: "s'"}, b: {op: 'const', value: 3}},
    ]},
  }

  const monRes = checkWithEverystate(stepRule, check, {inputs: {x: 2}, stepLaws: [multiOrInput], stepLawMode: 'monitor', deadlock: false})
  expect(monRes.ok).toBe(true)
  expect(monRes.emitted.tla).toContain('(((s = 1) /\\ ((x = 0) \\/ (x = 2))) =>')

  const propRes = checkWithEverystate(stepRule, check, {inputs: {x: 2}, stepLaws: [multiOrInput], stepLawMode: 'action-property', deadlock: false})
  expect(propRes.ok).toBe(true)
  expect(propRes.emitted.tla).toContain("[][(((s = 1) /\\ ((gdp_in_x' = 0) \\/ (gdp_in_x' = 2))) =>")

  // State-only multi-when with disjunction first (auto emits `[][P]_vars`) and universal quantifier in `when`.
  const mapRule = rule('multi-when map')
    .inputs({k: nat})
    .assume(({k}) => k.lt(2))
    .state({s: 0})
    .maps({M: 0})
    .step(({k, s, M}) => ({
      s: when(s.lt(2), s.plus(1), s),
      M: M.set(k, when(s.eq(0), 1, M.at(k))),
    }))
  const multiStateOr: StepLaw = {
    name: 'state-only or before eq',
    when: [
      {op: 'or', xs: [
        {op: '=', a: {op: 'var', name: 's'}, b: {op: 'const', value: 0}},
        {op: '=', a: {op: 'var', name: 's'}, b: {op: 'const', value: 1}},
      ]},
      {op: '<=', a: {op: 'var', name: 's'}, b: {op: 'const', value: 1}},
    ],
    then: {op: '<=', a: {op: 'var', name: "s'"}, b: {op: 'const', value: 2}},
  }
  const multiAll: StepLaw = {
    name: 'quantified when before eq',
    when: [
      {op: 'all', key: 'j', c: {op: '=', a: {op: 'get', map: 'M', key: {op: 'var', name: 'j'}}, b: {op: 'const', value: 0}}},
      {op: '=', a: {op: 'var', name: 's'}, b: {op: 'const', value: 0}},
    ],
    then: {op: '=', a: {op: 'var', name: "s'"}, b: {op: 'const', value: 1}},
  }

  const stateRes = checkWithEverystate(mapRule, check, {keys: 2, stepLaws: [multiStateOr, multiAll], deadlock: false})
  expect(stateRes.ok).toBe(true)
  expect(stateRes.emitted.tla).toContain('[][((((s = 0) \\/ (s = 1)) /\\ (s <= 1)) =>')
  expect(stateRes.emitted.tla).toContain('[][(((\\A j \\in 0..1 : GdpGet(M, j, 0) = 0) /\\ (s = 0)) =>')

  const monMapRes = checkWithEverystate(mapRule, check, {keys: 2, stepLaws: [multiAll], stepLawMode: 'monitor', deadlock: false})
  expect(monMapRes.ok).toBe(true)
  expect(monMapRes.emitted.tla).toContain('(((\\A j \\in 0..1 : GdpGet(M, j, 0) = 0) /\\ (s = 0)) =>')
})

test('conformWithEverystate accepts property-violation status (everystate >= 0.4.7)', () => {
  const simple = rule('conform property status')
    .state({s: 0})
    .step(({s}) => ({s: when(s.lt(2), s.plus(1), s)}))
  const fakeConform047 = () => ({
    status: 'property' as const,
    name: 'Step_mono',
    line: 2,
    message: 'Action property Step_mono is violated.',
    observations: 2,
    ignored: 0,
    matched: 1,
    candidates: 1,
  })
  const res = conformLogWithEverystate(simple, fakeConform047, [{state: {s: 0}}, {state: {s: 1}}])
  expect(res.ok).toBe(false)
  expect(res.result.status).toBe('property')
  expect(res.failure).toContain('property at line 2')
  expect(res.failure).toContain('Step_mono')
})
