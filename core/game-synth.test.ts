import {describe, expect, test} from 'bun:test'
import {forall, loop, nat, oneOf, proveLeadsTo, proveRule, rule, when} from './dsl.ts'
import {checkRecur, loopObligations} from '../kernel/kernel.ts'
import {evalC, evalE, interpret, seeded} from './machine.ts'
import {allowed} from './watch.ts'
import {q, qeq} from './q.ts'
import {findRank} from './cycles.ts'
import {refutedBy} from './live.ts'
import {leadsToForAll, proveLeadsToForAll} from './keyed-live.ts'
import {
  type ParityEdge,
  type ParityGame,
  type Player,
  type SuccinctMeasure,
  type WeightedGame,
  buildPredicateTreeE,
  canonicalizePredicate,
  compareOrderedString,
  compareSuccinctMeasure,
  extractAdversaryCycle,
  findAdversaryRingWithGames,
  karpMinCycleMean,
  minePredicatesLoop,
  minePredicatesMachine,
  progSuccinct,
  solveEnergyGame,
  solveMeanPayoffGame,
  solveParityGame,
  synthesizeEnergyInvariant,
  synthesizeLoopNonTermWithGames,
  synthesizeLoopRankWithGames,
  verifyEnergySolution,
  verifyMeanPayoffSolution,
  verifyParitySolution,
} from './game-synth.ts'

describe('core/game-synth: quasi-polynomial parity game solver (Jurdziński–Lazić)', () => {
  test('ordered binary-tree string order and progSuccinct match exact 17-leaf enumeration of T_{2,2}', () => {
    const bits = ['00', '0', '01', '', '10', '1', '11']
    for (let i = 0; i < bits.length; i++) {
      for (let j = 0; j < bits.length; j++) {
        expect(compareOrderedString(bits[i]!, bits[j]!)).toBe(i < j ? -1 : i > j ? 1 : 0)
      }
    }

    // Enumerate all 17 valid pairs (m3, m1) with |m3| + |m1| <= 2 and sort under tree order.
    const all: string[][] = []
    for (const a of bits) for (const b of bits) if (a.length + b.length <= 2) all.push([a, b])
    all.sort((x, y) => compareSuccinctMeasure(x, y))
    expect(all.length).toBe(17)

    // Walking from bottom via progSuccinct(_, p=1, height=2, mu=2) must visit EVERY leaf in exact order!
    let cur: SuccinctMeasure = all[0]!
    for (let i = 1; i < all.length; i++) {
      cur = progSuccinct(cur, 1, 2, 2)
      expect(cur).toEqual(all[i]!)
    }
    expect(progSuccinct(cur, 1, 2, 2)).toBe('TOP')

    // Truncated odd progress at p=3 (only m3 must strictly increase, m1 reset to minimum for remaining budget).
    expect(progSuccinct(['00', ''], 3, 2, 2)).toEqual(['0', '0'])
    expect(progSuccinct(['0', '1'], 3, 2, 2)).toEqual(['01', ''])
    expect(progSuccinct(['01', ''], 3, 2, 2)).toEqual(['', '00'])
    expect(progSuccinct(['11', ''], 3, 2, 2)).toBe('TOP')

    // Even priority p=2 keeps m3 and resets m1 to minimum zeros for remaining budget.
    expect(progSuccinct(['0', '1'], 2, 2, 2)).toEqual(['0', '0'])
    expect(progSuccinct(['', '11'], 2, 2, 2)).toEqual(['', '00'])
  })

  test('multi-priority adversarial fairness parity game: message delivered => order settled', () => {
    // 6-vertex, 5-priority game:
    //   0 (P0, p=1 pending): choose 1 (dispatch) or 2 (fallback)
    //   1 (P1, p=2 msg delivered): adversary either settles -> 3 (p=4) or retries -> 0 (cycle max prio = 2 even -> P0 wins!)
    //   2 (P0, p=3 retry/reset): escape to 1, or fall into 4 (starving trap)
    //   3 (P0, p=4 order settled): self-loop
    //   4 (P1, p=3 starving trap): loops 4 <-> 5 with max prio 3 (odd -> P1 wins!)
    //   5 (P0, p=2): forced back to 4
    const game: ParityGame = {
      numVertices: 6,
      owner: [0, 1, 0, 0, 1, 0],
      priority: [1, 2, 3, 4, 3, 2],
      edges: [
        {from: 0, to: 1},
        {from: 0, to: 2},
        {from: 1, to: 3},
        {from: 1, to: 0},
        {from: 2, to: 1},
        {from: 2, to: 4},
        {from: 3, to: 3},
        {from: 4, to: 5},
        {from: 5, to: 4},
      ],
    }
    const sol = solveParityGame(game)
    expect(sol.winners).toEqual([0, 0, 0, 0, 1, 1])
    expect(sol.strategy0.get(0)).toBe(1)
    expect(sol.strategy0.get(2)).toBe(1)
    expect(verifyParitySolution(game, sol)).toEqual({valid: true})

    const cyc = extractAdversaryCycle(game, sol, 4)
    expect(cyc).toBeDefined()
    expect(cyc!.maxPriority % 2).toBe(1)
    expect(cyc!.cycle.sort((a, b) => a - b)).toEqual([4, 5])
  })

  test('certified correctness across randomized 2-player multi-priority parity games (up to 6 priorities)', () => {
    const rand = seeded(2026)
    for (let trial = 0; trial < 25; trial++) {
      const n = 5 + rand(8)
      const maxP = 2 + rand(5)
      const owner: Player[] = Array.from({length: n}, () => (rand(2) as Player))
      const priority = Array.from({length: n}, () => rand(maxP + 1))
      const edges: ParityEdge[] = []
      for (let u = 0; u < n; u++) {
        const deg = 1 + rand(3)
        for (let d = 0; d < deg; d++) edges.push({from: u, to: rand(n)})
      }
      const game: ParityGame = {numVertices: n, owner, priority, edges}
      const sol = solveParityGame(game)
      expect(verifyParitySolution(game, sol)).toEqual({valid: true})
      if (sol.winning1.length > 0) {
        expect(sol.adversaryCycle).toBeDefined()
        expect(sol.adversaryCycle!.maxPriority % 2).toBe(1)
      }
    }
  })
})

describe('core/game-synth: exact mean-payoff & energy game solvers', () => {
  test('Karp minimum cycle-mean extracts exact rational mean, tight cycle, and LP-dual potential', () => {
    const edges = [
      {from: 0, to: 1, weight: 4},
      {from: 1, to: 2, weight: -1},
      {from: 2, to: 0, weight: -1}, // mean = +2/3
      {from: 1, to: 0, weight: -3}, // 0->1->0 has mean +1/2 (smaller!)
    ]
    const karp = karpMinCycleMean(3, edges)!
    expect(karp).toBeDefined()
    expect(qeq(karp.mean, q(1, 2))).toBe(true)
    expect(karp.cycleEdges.length).toBe(2)
    // Verify LP dual potential inequality: q * w(u,v) + π[u] - π[v] >= p on all edges!
    const p = karp.mean.num, qDen = karp.mean.den
    for (const e of edges) {
      const lhs = qDen * BigInt(e.weight) + karp.potential[e.from]! - karp.potential[e.to]!
      expect(lhs >= p).toBe(true)
    }
  })

  test('Energy game computes exact minimum credits for token bucket and negative cycle for starving variant', () => {
    const safeBucket: WeightedGame = {
      numVertices: 3,
      owner: [1, 1, 1],
      edges: [
        {from: 0, to: 1, weight: 3},
        {from: 1, to: 2, weight: -2},
        {from: 2, to: 0, weight: -1},
      ],
    }
    const sol = solveEnergyGame(safeBucket)
    expect(sol.winners).toEqual([0, 0, 0])
    expect(sol.minCredit).toEqual([0n, 3n, 1n])
    expect(verifyEnergySolution(safeBucket, sol)).toEqual({valid: true})

    const starvingBucket: WeightedGame = {
      numVertices: 3,
      owner: [1, 1, 1],
      edges: [
        {from: 0, to: 1, weight: 2},
        {from: 1, to: 2, weight: -2},
        {from: 2, to: 0, weight: -1},
      ],
    }
    const bad = solveEnergyGame(starvingBucket)
    expect(bad.winners).toEqual([1, 1, 1])
    expect(bad.negativeCycle).toBeDefined()
    expect(qeq(bad.negativeCycle!.mean, q(-1, 3))).toBe(true)
    expect(bad.negativeCycle!.totalWeight).toBe(-1n)
  })

  test('2-player Mean-Payoff Game: policy-iteration and energy-binary-search agree identically & verify LP potentials', () => {
    // 2-player game with two distinct value classes:
    //   0 (P0): choose -> 1 (weight 2) or -> 3 (weight 0)
    //   1 (P1): choose -> 2 (weight -1) or -> 0 (weight 0)  [0->1->0 mean = 1; 0->1->2->0 mean = (2-1+0)/3 = 1/3 -> P1 picks 1->2!]
    //   2 (P0): forced -> 0 (weight 0)
    //   3 (P1): self-loop (weight -2) [mean = -2]
    // Optimal values: v(0)=v(1)=v(2)=1/3, v(3)=-2!
    const game: WeightedGame = {
      numVertices: 4,
      owner: [0, 1, 0, 1],
      edges: [
        {from: 0, to: 1, weight: 2},
        {from: 0, to: 3, weight: 0},
        {from: 1, to: 2, weight: -1},
        {from: 1, to: 0, weight: 0},
        {from: 2, to: 0, weight: 0},
        {from: 3, to: 3, weight: -2},
      ],
    }
    const pi = solveMeanPayoffGame(game)
    const bs = solveMeanPayoffGame(game, {maxIterations: 0})

    expect(pi.method).toBe('policy-iteration')
    expect(bs.method).toBe('energy-binary-search')
    expect(verifyMeanPayoffSolution(game, pi)).toEqual({valid: true})
    expect(verifyMeanPayoffSolution(game, bs)).toEqual({valid: true})

    const expected = [q(1, 3), q(1, 3), q(1, 3), q(-2, 1)]
    for (let v = 0; v < 4; v++) {
      expect(qeq(pi.values[v]!, expected[v]!)).toBe(true)
      expect(qeq(bs.values[v]!, expected[v]!)).toBe(true)
    }
    expect(pi.strategy0.get(0)).toBe(1)
    expect(pi.strategy1.get(1)).toBe(2)
    expect(pi.negativeCycle).toBeDefined()
    expect(qeq(pi.negativeCycle!.mean, q(-2, 1))).toBe(true)
  })
})

describe('core/game-synth: end-to-end trusted kernel verification (proven && checked)', () => {
  test('amortized burst-drain loop (+1, -1, -1 — no linear rank exists!): synthesized & kernel-proven', () => {
    const burstDrain = loop('amortized burst-drain')
      .params({n: nat})
      .state({mode: 0, work: ({n}) => n})
      .while(({work}) => work.gt(0))
      .body(({mode, work}) => ({
        mode: when(mode.eq(0), 1, when(mode.eq(1), 2, 0)),
        work: when(mode.eq(0), work.plus(1), work.minus(1)),
      }))

    const modeBound = {name: 'mode <= 2', holds: {op: '<=' as const, a: {op: 'var' as const, name: 'mode'}, b: {op: 'const' as const, value: 2}}}

    // Direct game-synth call:
    const direct = synthesizeLoopRankWithGames(burstDrain.loop, [modeBound], {ms: 5_000})
    expect(direct.proven).toBe(true)
    expect(direct.checked).toBe(true)
    expect(direct.gameMethod).toBe('mean-payoff')
    expect(direct.found?.rank).toMatch(/3·work/)

    // End-to-end through `findRank` / `proveLoop` (exercises core/cycles.ts hook!):
    const hooked = findRank(burstDrain.loop, [modeBound], {ms: 8_000})
    expect(hooked.proven).toBe(true)
    expect(hooked.checked).toBe(true)
    expect(loopObligations(burstDrain.loop, [modeBound], hooked.rank!).length).toBeGreaterThan(0)
  }, 30_000)

  test('amortized multi-mode retry liveness rule: synthesized & kernel-proven via proveLeadsTo', () => {
    const amortizedRetry = rule('amortized retry')
      .params({n: nat})
      .inputs({op: oneOf('idle', 'step')})
      .state({mode: oneOf('burst', 'drain1', 'drain2').from('burst'), work: ({n}) => n})
      .step(({op, mode, work}) => {
        const active = op.is('step').and(work.gt(0))
        return {
          mode: when(
            active,
            when(mode.is('burst'), mode.of('drain1'), when(mode.is('drain1'), mode.of('drain2'), mode.of('burst'))),
            mode,
          ),
          work: when(active, when(mode.is('burst'), work.plus(1), work.minus(1)), work),
        }
      })

    const drains = amortizedRetry.leadsTo('amortized work eventually drains', {
      from: ({work}) => work.gt(0),
      to: ({work}) => work.eq(0),
      helpful: () => ({op: 1}),
    })

    const verdict = proveLeadsTo(amortizedRetry, [], drains, {ms: 15_000})
    expect(verdict.proven).toBe(true)
    expect(verdict.checked).toBe(true)
    expect(verdict.found?.rank).toMatch(/3·work/)
  }, 30_000)

  test('per-key adversarial fairness ("every message delivered => every order settled") proven via proveLeadsToForAll with no manual rank', () => {
    const orderStatus = oneOf('idle', 'pending', 'delivering', 'retrying', 'settled')
    const orderFlow = rule('order-delivery-settlement')
      .params({maxRetries: nat})
      .inputs({op: oneOf('create', 'deliver', 'settle', 'drop'), orderId: nat})
      .maps({status: orderStatus.from('idle'), retries: 0})
      .step(({op, orderId, maxRetries, status, retries}) => {
        const cur = status.at(orderId)
        const r = retries.at(orderId)
        return {
          status: status.set(
            orderId,
            when(
              op.is('create').and(cur.is('idle')),
              'pending',
              when(
                op.is('deliver').and(cur.is('pending').or(cur.is('retrying'))),
                'delivering',
                when(
                  op.is('settle').and(cur.is('delivering')),
                  'settled',
                  when(
                    op.is('drop').and(cur.is('delivering'), r.lt(maxRetries)),
                    'retrying',
                    cur,
                  ),
                ),
              ),
            ),
          ),
          retries: retries.set(
            orderId,
            when(op.is('drop').and(cur.is('delivering'), r.lt(maxRetries)), r.plus(1), r),
          ),
        }
      })

    const retriesBound = orderFlow.law('retries <= maxRetries', ({retries, maxRetries}) =>
      forall(k => retries.at(k).atMost(maxRetries)),
    )

    // No explicit `rank` provided! Game-synth / liveness synthesis discovers the multi-mode per-key rank automatically.
    const spec = leadsToForAll(orderFlow, 'every pending order is eventually settled', {
      from: (k, {status}) => status.at(k).is('pending').or(status.at(k).is('delivering'), status.at(k).is('retrying')),
      to: (k, {status}) => status.at(k).is('settled'),
      helpful: [
        {when: (k, {status}) => status.at(k).is('pending').or(status.at(k).is('retrying')), request: k => ({op: 1, orderId: k})},
        {when: (k, {status}) => status.at(k).is('delivering'), request: k => ({op: 2, orderId: k})},
      ],
      fairness: 'strong',
    })

    const verdict = proveLeadsToForAll(spec, [retriesBound], {search: {ms: 15_000}})
    expect(verdict.proven).toBe(true)
    expect(verdict.checked).toBe(true)
    expect(verdict.keyParam).toBe('k$obs')
  }, 40_000)

  test('token-bucket & credit-based flow control: exact energy potential invariant proven in kernel, starving variant replayed', () => {
    const makeTokenBucket = (refill: number) =>
      rule(`token-bucket-r${refill}`)
        .params({init: nat})
        .inputs({op: oneOf('advance', 'heavy')})
        .state({mode: oneOf('refill', 'burst1', 'burst2').from('refill'), tokens: ({init}) => init})
        .step(({op, mode, tokens}) => ({
          mode: when(mode.is('refill'), mode.of('burst1'), when(mode.is('burst1'), mode.of('burst2'), mode.of('refill'))),
          tokens: when(
            mode.is('refill'),
            tokens.plus(refill),
            when(
              mode.is('burst1'),
              when(op.is('heavy'), tokens.minus(3), tokens.minus(2)),
              tokens.minus(1),
            ),
          ),
        }))

    // Safe credit flow: refill = +4 covers worst-case burst (-3 in burst1, -1 in burst2)!
    // Min credits: refill -> 0, burst1 -> 4, burst2 -> 1.
    const safe = makeTokenBucket(4)
    const safeRes = synthesizeEnergyInvariant(safe.machine, safe.kindLaws(), {
      resource: {op: 'var', name: 'tokens'},
      modeVar: 'mode',
      ms: 8_000,
    })
    expect(safeRes.proven).toBe(true)
    expect(safeRes.checked).toBe(true)
    expect(safeRes.minCredits?.get(0)).toBe(0n)
    expect(safeRes.minCredits?.get(1)).toBe(4n)
    expect(safeRes.minCredits?.get(2)).toBe(1n)
    expect(safeRes.law).toBeDefined()
    // Re-check directly via top-level `proveRule` to verify unmodified kernel accepts the synthesized law!
    const recheck = proveRule(safe, [safeRes.law!])
    expect(recheck.proven).toBe(true)
    expect(recheck.checked).toBe(true)

    // Broken starving variant: refill = +3, adversarial heavy burst drains -3 then -1 (net -1 per 3 steps)!
    const broken = makeTokenBucket(3)
    const badRes = synthesizeEnergyInvariant(broken.machine, broken.kindLaws(), {
      resource: {op: 'var', name: 'tokens'},
      modeVar: 'mode',
      ms: 8_000,
    })
    expect(badRes.proven).toBe(false)
    expect(badRes.counterexample).toBeDefined()
    expect(qeq(badRes.counterexample!.cycleMean, q(-1, 3))).toBe(true)
    expect(badRes.counterexample!.finalResource).toBe(0)
    expect(badRes.counterexample!.trace.length).toBeGreaterThan(0)
    // Independently replay counterexample trace on the machine interpreter!
    const run = interpret(broken.machine)
    let st = run.init(badRes.counterexample!.params)
    for (const req of badRes.counterexample!.trace) {
      expect(allowed(broken.machine, run, badRes.counterexample!.params, st, req)).toBe(true)
      st = run.step(badRes.counterexample!.params, st, req)
    }
    expect(st.scalars.tokens).toBe(0)
  }, 30_000)

  test('adversary winning cycle from parity game certifies fair starving ring (refutedBy) and nonterminating loop (checkRecur)', () => {
    // 1. Classic two-phase toggle machine: fair adversary sends toggle, act0, toggle, act1 forever!
    const toggle = rule('two-phase-toggle')
      .inputs({op: nat})
      .state({phase: 0, work: 2})
      .assume(({op}) => op.atMost(2))
      .step(({op, phase, work}) => ({
        phase: when(op.eq(0), when(phase.eq(0), 1, 0), phase),
        work: when(op.eq(1).and(phase.eq(0)).or(op.eq(2).and(phase.eq(1))), work.minus(1), work),
      }))
    const live = toggle.leadsTo('work drains', {
      from: ({work}) => work.gt(0),
      to: ({work}) => work.eq(0),
      helpful: [
        {when: ({phase}) => phase.eq(0), request: () => ({op: 1})},
        {when: ({phase}) => phase.eq(1), request: () => ({op: 2})},
      ],
    })
    const draws = {
      params: () => ({}),
      input: (rand: (k: number) => number) => ({op: rand(3)}),
      rule: toggle,
    }
    const advRing = findAdversaryRingWithGames(toggle.machine, toggle.kindLaws(), live, draws, refutedBy, {ms: 6_000})
    expect(advRing).toBeDefined()
    expect(advRing!.verdict.refuted).toBe(true)
    expect(refutedBy(toggle.machine, toggle.kindLaws(), live, advRing!.ring).refuted).toBe(true)

    // Verify stem + lap replay on interpreter stays pending forever:
    const run = interpret(toggle.machine)
    let st = run.init(advRing!.ring.params)
    for (const req of advRing!.ring.stem) st = run.step(advRing!.ring.params, st, req)
    for (let lap = 0; lap < 4; lap++) {
      for (const set of advRing!.ring.sets) {
        const req = Object.fromEntries(
          toggle.machine.inputs.map(i => [i, set.request[i] ? evalE(set.request[i]!, {...advRing!.ring.params, ...st.scalars}, st, toggle.machine) : 0]),
        )
        expect(allowed(toggle.machine, run, advRing!.ring.params, st, req)).toBe(true)
        st = run.step(advRing!.ring.params, st, req)
        expect(evalC(live.from, {...advRing!.ring.params, ...st.scalars}, st, toggle.machine)).toBe(true)
        expect(evalC(live.to, {...advRing!.ring.params, ...st.scalars}, st, toggle.machine)).toBe(false)
      }
    }

    // 2. Nonterminating adversarial loop -> Recur certified by kernel `checkRecur`!
    const starvingLoop = loop('starving-adversary-loop')
      .inputs({adv: nat})
      .assume(({adv}) => adv.atMost(1))
      .state({mode: 0, work: 2})
      .while(({work}) => work.gt(0))
      .body(({mode, work, adv}) => ({
        mode: when(mode.eq(0), 1, 0),
        work: when(adv.eq(1), work, work.minus(1)),
      }))
    const nt = synthesizeLoopNonTermWithGames(starvingLoop.loop, {ms: 6_000})
    expect(nt.proven).toBe(true)
    expect(nt.checked).toBe(true)
    expect(nt.recur).toBeDefined()
    expect(checkRecur(starvingLoop.loop, nt.recur!)).toBe(true)
    expect(nt.cycle?.cycle.length).toBeGreaterThan(0)
  }, 30_000)
})

describe('core/game-synth: predicate-abstracted mode extraction & CEGAR (zero explicit mode vars)', () => {
  test('predicate canonicalization, flag-inlined mining, and don\'t-care decision-tree lifting', () => {
    const x = {op: 'var' as const, name: 'x'}
    const hi = {op: 'var' as const, name: 'hi'}
    const lo = {op: 'var' as const, name: 'lo'}
    const k = (value: number) => ({op: 'const' as const, value})

    // Zero comparisons collapse to `x = 0`.
    const zEq = {op: '=' as const, a: x, b: k(0)}
    expect(canonicalizePredicate({op: '<', a: k(0), b: x})).toEqual(zEq)
    expect(canonicalizePredicate({op: '<=', a: k(1), b: x})).toEqual(zEq)
    expect(canonicalizePredicate({op: '<=', a: x, b: k(0)})).toEqual(zEq)
    expect(canonicalizePredicate({op: '<', a: x, b: k(1)})).toEqual(zEq)
    expect(canonicalizePredicate({op: '=', a: k(0), b: x})).toEqual(zEq)

    // Constant thresholds collapse (`x < 3`, `3 <= x`, `x <= 2` -> `x <= 2`).
    const le2 = {op: '<=' as const, a: x, b: k(2)}
    expect(canonicalizePredicate({op: '<', a: x, b: k(3)})).toEqual(le2)
    expect(canonicalizePredicate({op: '<=', a: k(3), b: x})).toEqual(le2)
    expect(canonicalizePredicate({op: '<=', a: x, b: k(2)})).toEqual(le2)

    // Symbolic thresholds collapse (`x < hi` and `hi <= x` -> `hi <= x`).
    expect(canonicalizePredicate({op: '<', a: x, b: hi})).toEqual({op: '<=', a: hi, b: x})
    expect(canonicalizePredicate({op: '<=', a: hi, b: x})).toEqual({op: '<=', a: hi, b: x})

    // Mining extracts guards through inlined step flags and ignores input-only guards.
    const flaggedMachine = {
      name: 'flagged',
      params: ['lo', 'hi'],
      inputs: ['op'],
      state: {load: k(0), tokens: k(10)},
      step: {
        flags: {
          lowLoad: {op: '<=' as const, a: {op: 'var' as const, name: 'load'}, b: lo},
          highLoad: {op: '<=' as const, a: hi, b: {op: 'var' as const, name: 'load'}},
          isStep: {op: '=' as const, a: {op: 'var' as const, name: 'op'}, b: k(1)},
        },
        state: {
          load: {
            op: 'if' as const,
            c: {op: 'and' as const, xs: [{op: 'flag' as const, name: 'isStep'}, {op: 'flag' as const, name: 'lowLoad'}]},
            then: hi,
            else: {op: 'var' as const, name: 'load'},
          },
          tokens: {
            op: 'if' as const,
            c: {op: 'flag' as const, name: 'highLoad'},
            then: {op: 'sub' as const, a: {op: 'var' as const, name: 'tokens'}, b: k(1)},
            else: {op: 'var' as const, name: 'tokens'},
          },
        },
      },
    }
    const mined = minePredicatesMachine(flaggedMachine, [])
    expect(mined).toContainEqual({op: '<=', a: {op: 'var', name: 'load'}, b: lo})
    expect(mined).toContainEqual({op: '<=', a: hi, b: {op: 'var', name: 'load'}})
    expect(mined.some(p => JSON.stringify(p).includes('"name":"op"'))).toBe(false)

    // Decision-tree lifting ignores unreachable masks and irrelevant predicates.
    const p0 = {op: '<=' as const, a: {op: 'var' as const, name: 'load'}, b: lo}
    const p1 = {op: '<=' as const, a: hi, b: {op: 'var' as const, name: 'load'}}
    const pUnused = {op: '=' as const, a: {op: 'var' as const, name: 'other'}, b: k(0)}
    const tree = buildPredicateTreeE([p0, p1, pUnused], [
      {mask: 0b001, value: 0}, // p0=T, p1=F -> 0
      {mask: 0b010, value: 4}, // p0=F, p1=T -> 4
      {mask: 0b000, value: 1}, // p0=F, p1=F -> 1
    ])
    expect(JSON.stringify(tree)).not.toContain('"other"')
    expect(tree).toEqual({
      op: 'if',
      c: p0,
      then: k(0),
      else: {op: 'if', c: p1, then: k(4), else: k(1)},
    })
  })

  test('hysteresis rate limiter (load <= lo / load >= hi, zero mode var): liveness + energy invariant proven, broken starving variant replayed', () => {
    // 1. Hysteresis rate-limiter liveness (symbolic thresholds `lo + 1 < hi`, ZERO mode variable!)
    const hysteresisLive = (broken = false) =>
      rule(`hysteresis-live-${broken ? 'bad' : 'ok'}`)
        .params({lo: nat, hi: nat, n: nat})
        .pre(({lo, hi}) => lo.plus(1).lt(hi))
        .inputs({op: oneOf('idle', 'step')})
        .state({load: 0, work: ({n}) => n})
        .step(({op, load, work, lo, hi}) => {
          const act = op.is('step').and(work.gt(0))
          return {
            load: when(
              act,
              when(load.atMost(lo), hi, when(load.atLeast(hi), lo.plus(1), lo)),
              load,
            ),
            work: when(
              act,
              when(load.atMost(lo), broken ? work.plus(2) : work.plus(1), work.minus(1)),
              work,
            ),
          }
        })

    const okLive = hysteresisLive(false)
    const drains = okLive.leadsTo('hysteresis workload drains', {
      from: ({work}) => work.gt(0),
      to: ({work}) => work.eq(0),
      helpful: () => ({op: 1}),
    })
    const liveVerdict = proveLeadsTo(okLive, [], drains, {ms: 15_000})
    expect(liveVerdict.proven).toBe(true)
    expect(liveVerdict.checked).toBe(true)
    expect(liveVerdict.found?.rank).toMatch(/3·work/)

    const badLive = hysteresisLive(true)
    const badDrains = badLive.leadsTo('broken hysteresis workload drains', {
      from: ({work}) => work.gt(0),
      to: ({work}) => work.eq(0),
      helpful: () => ({op: 1}),
    })
    const badLiveRes = proveLeadsTo(badLive, [], badDrains, {ms: 5_000})
    expect(badLiveRes.proven).toBe(false)
    const badLiveDraws = {
      params: (r: (k: number) => number, b: number) => ({lo: r(b + 1), hi: r(b + 1), n: 1 + r(b + 1)}),
      input: (r: (k: number) => number) => ({op: r(2)}),
      rule: badLive,
    }
    const badRefute = findAdversaryRingWithGames(badLive.machine, badLive.kindLaws(), badDrains, badLiveDraws, refutedBy, {ms: 8_000})
    expect(badRefute?.verdict.refuted).toBe(true)
    expect(refutedBy(badLive.machine, badLive.kindLaws(), badDrains, badRefute!.ring).refuted).toBe(true)

    // 2. Hysteresis rate-limiter energy invariant (NO `modeVar`, symbolic `lo + 1 < hi`!)
    const makeHysteresisEnergy = (refill: number) =>
      rule(`hysteresis-energy-r${refill}`)
        .params({lo: nat, hi: nat, init: nat})
        .pre(({lo, hi}) => lo.plus(1).lt(hi))
        .inputs({op: oneOf('normal', 'heavy')})
        .state({load: 0, tokens: ({init}) => init})
        .step(({op, load, tokens, lo, hi}) => ({
          load: when(load.atMost(lo), hi, when(load.atLeast(hi), lo.plus(1), lo)),
          tokens: when(
            load.atMost(lo),
            tokens.plus(refill),
            when(
              load.atLeast(hi),
              when(op.is('heavy'), tokens.minus(3), tokens.minus(2)),
              tokens.minus(1),
            ),
          ),
        }))

    const safeEnergy = makeHysteresisEnergy(4)
    const safeRes = synthesizeEnergyInvariant(safeEnergy.machine, safeEnergy.kindLaws(), {
      resource: {op: 'var', name: 'tokens'},
      ms: 10_000,
    })
    expect(safeRes.proven).toBe(true)
    expect(safeRes.checked).toBe(true)
    expect(safeRes.law).toBeDefined()
    expect((safeRes.predicates ?? []).length).toBeGreaterThanOrEqual(2)
    // Independently re-check in unmodified kernel via `proveRule`!
    const recheck = proveRule(safeEnergy, [safeRes.law!])
    expect(recheck.proven).toBe(true)
    expect(recheck.checked).toBe(true)

    const brokenEnergy = makeHysteresisEnergy(3)
    const badRes = synthesizeEnergyInvariant(brokenEnergy.machine, brokenEnergy.kindLaws(), {
      resource: {op: 'var', name: 'tokens'},
      ms: 10_000,
    })
    expect(badRes.proven).toBe(false)
    expect(badRes.counterexample).toBeDefined()
    expect(qeq(badRes.counterexample!.cycleMean, q(-1, 3))).toBe(true)
    expect(badRes.counterexample!.finalResource).toBe(0)
    expect(badRes.counterexample!.trace.length).toBeGreaterThan(0)
    const run = interpret(brokenEnergy.machine)
    let st = run.init(badRes.counterexample!.params)
    for (const req of badRes.counterexample!.trace) {
      expect(allowed(brokenEnergy.machine, run, badRes.counterexample!.params, st, req)).toBe(true)
      st = run.step(badRes.counterexample!.params, st, req)
    }
    expect(st.scalars.tokens).toBe(0)
  }, 45_000)

  test('multi-tier retry/backoff counter (attempts < 3 / cooldown == 0, unbounded backoff, zero mode var): proven & broken refuted', () => {
    const makeRetry = (broken = false) =>
      rule(`multi-tier-retry-${broken ? 'bad' : 'ok'}`)
        .params({n: nat, backoff: nat})
        .inputs({op: oneOf('idle', 'step')})
        .state({attempts: 0, cooldown: 0, work: ({n}) => n})
        .step(({op, attempts, cooldown, work, backoff}) => {
          const act = op.is('step').and(work.gt(0))
          const cooling = cooldown.gt(0)
          return {
            cooldown: when(
              act,
              when(cooling, cooldown.minus(1), when(attempts.lt(3), backoff, 0)),
              cooldown,
            ),
            attempts: when(
              act.and(cooling.not()),
              when(attempts.eq(0), 1, when(attempts.eq(1), 2, when(attempts.lt(3), 3, 0))),
              attempts,
            ),
            work: when(
              act.and(cooling.not()),
              when(attempts.eq(0), broken ? work.plus(3) : work.plus(1), work.minus(1)),
              work,
            ),
          }
        })

    const ok = makeRetry(false)
    const live = ok.leadsTo('retry backoff drains work', {
      from: ({work}) => work.gt(0),
      to: ({work}) => work.eq(0),
      helpful: () => ({op: 1}),
    })
    const verdict = proveLeadsTo(ok, [], live, {ms: 15_000})
    expect(verdict.proven).toBe(true)
    expect(verdict.checked).toBe(true)

    const bad = makeRetry(true)
    const badLive = bad.leadsTo('broken retry backoff drains work', {
      from: ({work}) => work.gt(0),
      to: ({work}) => work.eq(0),
      helpful: () => ({op: 1}),
    })
    expect(proveLeadsTo(bad, [], badLive, {ms: 5_000}).proven).toBe(false)
    const badRetryDraws = {
      params: (r: (k: number) => number, b: number) => ({n: 1 + r(b + 1), backoff: r(3)}),
      input: (r: (k: number) => number) => ({op: r(2)}),
      rule: bad,
    }
    const ref = findAdversaryRingWithGames(bad.machine, bad.kindLaws(), badLive, badRetryDraws, refutedBy, {ms: 8_000})
    expect(ref?.verdict.refuted).toBe(true)
    expect(refutedBy(bad.machine, bad.kindLaws(), badLive, ref!.ring).refuted).toBe(true)
  }, 45_000)

  test('spurious-cycle CEGAR refinement: symbolic cooldown-gated amortized loop & energy bucket (only 1 coarse guard in AST!)', () => {
    // 1. Loop with symbolic threshold `cooldown <= lo` (ONLY `cooldown <= lo` in AST, unbounded `lo`!):
    // Explicit discrete mode tables CANNOT prove it; initial 1-predicate abstraction `{cooldown <= lo}`
    // has a genuine spurious adversary cycle `M0 -> M1 -> M0`! CEGAR detects spuriousness via concrete
    // replay, synthesizes `cooldown <= lo + 1`, and proves termination with ZERO extra laws (`laws = []`)!
    const symCooldownLoop = loop('cegar-sym-cooldown-drain')
      .params({n: nat, lo: nat})
      .state({cooldown: ({lo}) => lo, work: ({n}) => n})
      .while(({work}) => work.gt(0))
      .body(({cooldown, work, lo}) => ({
        cooldown: when(cooldown.atMost(lo), lo.plus(2), cooldown.minus(1)),
        work: when(cooldown.atMost(lo), work.plus(1), work.minus(1)),
      }))

    expect(minePredicatesLoop(symCooldownLoop.loop, []).some(p => JSON.stringify(p).includes('"op":"add"'))).toBe(false)
    const direct = synthesizeLoopRankWithGames(symCooldownLoop.loop, [], {ms: 10_000})
    expect(direct.proven).toBe(true)
    expect(direct.checked).toBe(true)
    expect(direct.cegarRounds ?? 0).toBeGreaterThanOrEqual(1)
    expect(loopObligations(symCooldownLoop.loop, [], direct.rank!).length).toBeGreaterThan(0)

    // End-to-end through `findRank` / `proveLoop`:
    const hooked = findRank(symCooldownLoop.loop, [], {ms: 10_000})
    expect(hooked.proven).toBe(true)
    expect(hooked.checked).toBe(true)

    // Broken starving cooldown loop (`work += 2` at `cooldown == 0`, `-1, -1` -> net 0 forever!):
    const brokenCooldownLoop = loop('broken-cegar-cooldown')
      .params({n: nat})
      .state({cooldown: 0, work: ({n}) => n})
      .while(({work}) => work.gt(0))
      .body(({cooldown, work}) => ({
        cooldown: when(cooldown.eq(0), 2, cooldown.minus(1)),
        work: when(cooldown.eq(0), work.plus(2), work.minus(1)),
      }))
    const nt = synthesizeLoopNonTermWithGames(brokenCooldownLoop.loop, {ms: 8_000})
    expect(nt.proven).toBe(true)
    expect(nt.checked).toBe(true)
    expect(checkRecur(brokenCooldownLoop.loop, nt.recur!)).toBe(true)

    // 2. Energy invariant with ONLY `cooldown == 0` in AST: initial `{cooldown == 0}` has spurious
    // negative self-loop `M1 -> M1 (-1)`! CEGAR refines `cooldown <= 1`, `cooldown <= 2` and proves
    // the exact credit invariant (with inferred inductive bound `cooldown <= 3`)!
    const makeCooldownBucket = (refill: number) =>
      rule(`cegar-cooldown-bucket-r${refill}`)
        .params({init: nat})
        .inputs({op: oneOf('tick')})
        .state({cooldown: 0, tokens: ({init}) => init})
        .step(({cooldown, tokens}) => ({
          cooldown: when(cooldown.eq(0), 3, cooldown.minus(1)),
          tokens: when(cooldown.eq(0), tokens.plus(refill), tokens.minus(1)),
        }))

    const safeBucket = makeCooldownBucket(3)
    const safeBRes = synthesizeEnergyInvariant(safeBucket.machine, safeBucket.kindLaws(), {
      resource: {op: 'var', name: 'tokens'},
      ms: 12_000,
    })
    expect(safeBRes.proven).toBe(true)
    expect(safeBRes.checked).toBe(true)
    expect(safeBRes.cegarRounds ?? 0).toBeGreaterThanOrEqual(2)
    expect(safeBRes.law).toBeDefined()
    const allSafeLaws = [...(safeBRes.helperLaws ?? []), safeBRes.law!]
    const recheckB = proveRule(safeBucket, allSafeLaws)
    expect(recheckB.proven).toBe(true)
    expect(recheckB.checked).toBe(true)

    const badBucket = makeCooldownBucket(2)
    const badBRes = synthesizeEnergyInvariant(badBucket.machine, badBucket.kindLaws(), {
      resource: {op: 'var', name: 'tokens'},
      ms: 12_000,
    })
    expect(badBRes.proven).toBe(false)
    expect(badBRes.counterexample).toBeDefined()
    expect(qeq(badBRes.counterexample!.cycleMean, q(-1, 4))).toBe(true)
    expect(badBRes.counterexample!.finalResource).toBe(0)
    const runB = interpret(badBucket.machine)
    let stB = runB.init(badBRes.counterexample!.params)
    for (const req of badBRes.counterexample!.trace) {
      expect(allowed(badBucket.machine, runB, badBRes.counterexample!.params, stB, req)).toBe(true)
      stB = runB.step(badBRes.counterexample!.params, stB, req)
    }
    expect(stB.scalars.tokens).toBe(0)
  }, 45_000)

  test('dual-bucket credit drainer (zero mode var, symbolic tank capacities): energy invariant + amortized loop proven, broken replayed', () => {
    // 1. Dual-bucket energy invariant requiring BOTH `tankA == 0` AND `tankB == 0` predicates!
    const makeDualBucket = (refill: number) =>
      rule(`dual-bucket-r${refill}`)
        .params({init: nat, capA: nat, capB: nat})
        .pre(({capA, capB}) => capA.gt(0).and(capB.gt(0)))
        .inputs({op: oneOf('tick')})
        .state({credits: ({init}) => init, tankA: 0, tankB: 0})
        .step(({credits, tankA, tankB, capA, capB}) => {
          const bothEmpty = tankA.eq(0).and(tankB.eq(0))
          const aFull = tankA.gt(0)
          return {
            tankA: when(bothEmpty, capA, when(aFull, 0, tankA)),
            tankB: when(bothEmpty, capB, when(aFull, tankB, 0)),
            credits: when(bothEmpty, credits.plus(refill), credits.minus(3)),
          }
        })

    const safe = makeDualBucket(6)
    const safeRes = synthesizeEnergyInvariant(safe.machine, safe.kindLaws(), {
      resource: {op: 'var', name: 'credits'},
      ms: 10_000,
    })
    expect(safeRes.proven).toBe(true)
    expect(safeRes.checked).toBe(true)
    expect(safeRes.law).toBeDefined()
    const recheck = proveRule(safe, [safeRes.law!])
    expect(recheck.proven).toBe(true)
    expect(recheck.checked).toBe(true)

    const broken = makeDualBucket(5)
    const badRes = synthesizeEnergyInvariant(broken.machine, broken.kindLaws(), {
      resource: {op: 'var', name: 'credits'},
      ms: 10_000,
    })
    expect(badRes.proven).toBe(false)
    expect(badRes.counterexample).toBeDefined()
    expect(qeq(badRes.counterexample!.cycleMean, q(-1, 3))).toBe(true)
    expect(badRes.counterexample!.finalResource).toBe(0)
    const run = interpret(broken.machine)
    let st = run.init(badRes.counterexample!.params)
    for (const req of badRes.counterexample!.trace) {
      expect(allowed(broken.machine, run, badRes.counterexample!.params, st, req)).toBe(true)
      st = run.step(badRes.counterexample!.params, st, req)
    }
    expect(st.scalars.credits).toBe(0)

    // 2. Dual-bucket amortized loop drainer (no linear rank over `(primary, secondary)` exists!)
    const dualDrainLoop = loop('dual-bucket-amortized-drain')
      .params({a: nat, b: nat})
      .state({primary: ({a}) => a, secondary: ({b}) => b})
      .while(({primary, secondary}) => primary.gt(0).or(secondary.gt(0)))
      .body(({primary, secondary}) => ({
        primary: when(
          primary.eq(0),
          1,
          when(primary.eq(1).and(secondary.gt(0)), primary.plus(2), primary.minus(2)),
        ),
        secondary: when(primary.eq(1).and(secondary.gt(0)), secondary.minus(1), secondary),
      }))
    const loopRes = findRank(dualDrainLoop.loop, [], {ms: 12_000})
    expect(loopRes.proven).toBe(true)
    expect(loopRes.checked).toBe(true)
  }, 45_000)

  test('threshold-gated queue drain (inflight == 0 / inflight >= cap, zero mode var): liveness proven & broken refuted', () => {
    const makeQueueDrain = (broken = false) =>
      rule(`threshold-queue-drain-${broken ? 'bad' : 'ok'}`)
        .params({n: nat, cap: nat})
        .pre(({cap}) => cap.gt(1))
        .inputs({op: oneOf('idle', 'step')})
        .state({queued: ({n}) => n, inflight: 0})
        .step(({op, queued, inflight, cap}) => {
          const act = op.is('step').and(queued.gt(0))
          return {
            inflight: when(
              act,
              when(inflight.eq(0), cap, when(inflight.atLeast(cap), 1, 0)),
              inflight,
            ),
            queued: when(
              act,
              when(inflight.eq(0), broken ? queued.plus(2) : queued.plus(1), queued.minus(1)),
              queued,
            ),
          }
        })

    const okQ = makeQueueDrain(false)
    const drains = okQ.leadsTo('threshold-gated queue drains', {
      from: ({queued}) => queued.gt(0),
      to: ({queued}) => queued.eq(0),
      helpful: () => ({op: 1}),
    })
    const okRes = proveLeadsTo(okQ, [], drains, {ms: 15_000})
    expect(okRes.proven).toBe(true)
    expect(okRes.checked).toBe(true)

    const badQ = makeQueueDrain(true)
    const badDrains = badQ.leadsTo('broken threshold-gated queue drains', {
      from: ({queued}) => queued.gt(0),
      to: ({queued}) => queued.eq(0),
      helpful: () => ({op: 1}),
    })
    expect(proveLeadsTo(badQ, [], badDrains, {ms: 5_000}).proven).toBe(false)
    const badQDraws = {
      params: (r: (k: number) => number, b: number) => ({n: 1 + r(b + 1), cap: 2 + r(b + 1)}),
      input: (r: (k: number) => number) => ({op: r(2)}),
      rule: badQ,
    }
    const ref = findAdversaryRingWithGames(badQ.machine, badQ.kindLaws(), badDrains, badQDraws, refutedBy, {ms: 8_000})
    expect(ref?.verdict.refuted).toBe(true)
    expect(refutedBy(badQ.machine, badQ.kindLaws(), badDrains, ref!.ring).refuted).toBe(true)
  }, 45_000)
})
