// TLA+ and Everystate integration tests (`core/tla.ts`), exercised end-to-end against `everystate`'s WASM engine.
import {expect, test} from 'bun:test'
import {execFileSync} from 'node:child_process'
import {check, conform} from 'everystate'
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

  // Multi-step step law
  const simple = rule('simple').inputs({x: nat}).state({s: 0}).step(({s, x}) => ({s: s.plus(x)}))
  const twoStep = simple.stepsLaw('two steps', 2, (before, after) => before.s.atMost(after.s))
  expect(() => toTla(simple, {stepLaws: [twoStep]})).toThrow(/spans 2 steps/)

  // Step law reading request input
  const inputStep = simple.stepLaw('adds x', (before, after) => after.s.eq(before.s.plus(before.x)))
  expect(() => toTla(simple, {stepLaws: [inputStep]})).toThrow(/reads request input x/)

  // Step law reading flag
  const flagged = rule('flagged').inputs({x: nat}).state({s: 0}).flags(({x}) => ({pos: x.gt(0)})).step(({s, pos}) => ({s: when(pos, s.plus(1), s)}))
  const flagStep = flagged.stepLaw('bumps when pos', (before, after) => before.pos.implies(after.s.eq(before.s.plus(1))))
  expect(() => toTla(flagged, {stepLaws: [flagStep]})).toThrow(/reads step flag pos/)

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
  // 1. Raw JSONL with partial state + hidden transitions + stuttering + behavior reconstruction on a chart.
  const o = order()
  const rawPartialJsonl = [
    JSON.stringify({state: {state: 0}}), // new (omits retries and history variables!)
    JSON.stringify({state: {state: 0}}), // stuttered snapshot
    JSON.stringify({action: 'ship', state: {state: 2}}), // skipped hidden `pay` transition (`hidden: 1`)
    JSON.stringify({action: 'deliver', state: {state: 5}}), // delivered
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

  // Encoded observation helper directly maps decoded `oneOf` strings while omitting unmentioned fields.
  const encodedObs = encodePartialObservation(o, recorder.emitted!, {action: 'pay', state: {state: 'active.paid'}})
  expect(encodedObs.state).toEqual({state: 1})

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
