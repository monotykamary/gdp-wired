import {describe, expect, test} from 'bun:test'
import {bool, forall, loop, nat, oneOf, proveLeadsTo, proveLoop, proveRule, refuteLeadsTo, rule, when, yes} from './dsl.ts'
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
  compareOrderedString,
  compareSuccinctMeasure,
  extractAdversaryCycle,
  findAdversaryRingWithGames,
  karpMinCycleMean,
  progSuccinct,
  solveEnergyGame,
  solveMeanPayoffGame,
  solveParityGame,
  synthesizeEnergyInvariant,
  synthesizeLivenessWithGames,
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
    expect(cyc!.cycle.sort()).toEqual([4, 5])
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
