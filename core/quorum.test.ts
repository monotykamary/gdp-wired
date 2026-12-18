import {describe, expect, test} from 'bun:test'
import {bool, forall, nat, oneOf, proveSteps, rule, when, yes} from './dsl.ts'
import {proveQuorumPigeonhole, quorum, quorumTheory} from './quorum.ts'

describe('core/quorum: quorum and threshold counting theories', () => {
  test('proves pigeonhole intersection theorems for majority, threshold, and byzantine quorums', () => {
    for (const spec of [
      quorum.majority('n'),
      quorum.threshold('n', 'k'),
      quorum.byzantine('n', 'f'),
    ]) {
      const v = proveQuorumPigeonhole(spec)
      expect(v.proven).toBe(true)
      expect(v.checked).toBe(true)
    }
  })

  test('proves multisig / single-decree agreement via majority quorum intersection and refutes double-voting bug', () => {
    const qt = quorumTheory(quorum.majority('n'))

    const makeMultisig = (allowDoubleVote = false) =>
      rule('treasury-multisig')
        .inputs({op: oneOf('vote', 'decide'), signer: nat, proposal: nat, inter: nat})
        .carries('Q')
        .state({hasDecided: bool.from(false), decidedVal: 0})
        .maps({voted: 0, voteVal: 0, decidedQ: 0})
        // Carried quorum Q is a 0/1 set, and once a quorum has decided, any new quorum Q intersects decidedQ at `inter`
        // (justified by `qt.pigeonholeProof`).
        .assume(({Q, hasDecided, decidedQ, inter}) =>
          qt.isSet(Q).and(hasDecided.implies(qt.intersects(decidedQ, Q, inter))),
        )
        .flags(({op, signer, proposal, inter, voted, voteVal, Q}) => ({
          canVote: op.is('vote').and(allowDoubleVote ? yes : voted.at(signer).eq(0)),
          canDecide: op.is('decide').and(
            qt.allMembers(Q, s => voted.at(s).eq(1).and(voteVal.at(s).eq(proposal)), inter),
          ),
        }))
        .step(({signer, proposal, Q, hasDecided, decidedVal, voted, voteVal, decidedQ, canVote, canDecide}) => ({
          hasDecided: when(canDecide, yes, hasDecided),
          decidedVal: when(canDecide.and(hasDecided.not()), proposal, decidedVal),
          voted: voted.set(signer, when(canVote, 1, voted.at(signer))),
          voteVal: voteVal.set(signer, when(canVote, proposal, voteVal.at(signer))),
          decidedQ: decidedQ.each(s => when(canDecide.and(hasDecided.not()), Q.at(s), decidedQ.at(s))),
        }))

    const safe = makeMultisig(false)
    const quorumBacked = safe.law('decided quorum members voted for decidedVal', ({hasDecided, decidedVal, decidedQ, voted, voteVal}) =>
      forall(s =>
        hasDecided.and(decidedQ.at(s).eq(1)).implies(voted.at(s).eq(1).and(voteVal.at(s).eq(decidedVal))),
      ),
    )
    const agreement = safe.stepLaw('no conflicting proposal can ever be decided', ({hasDecided, decidedVal, proposal, canDecide}) =>
      hasDecided.and(canDecide).implies(proposal.eq(decidedVal)),
    )

    const ok = proveSteps(safe, [quorumBacked], [agreement], {search: false})
    expect(ok.proven).toBe(true)
    expect(ok.checked).toBe(true)

    const broken = makeMultisig(true)
    const bad = proveSteps(broken, [quorumBacked], [agreement], {search: false})
    expect(bad.proven).toBe(false)
  })

  test('proves BFT agreement even when dishonest signers double-vote', () => {
    const bft = quorumTheory(quorum.byzantine('n', 'f'))

    const bftDecide = rule('bft-agreement')
      .inputs({op: oneOf('vote', 'decide'), signer: nat, proposal: nat, inter: nat})
      .carries('Q')
      .state({hasDecided: bool.from(false), decidedVal: 0})
      .maps({honest: 0, voted: 0, voteVal: 0, decidedQ: 0})
      .assume(({Q, hasDecided, decidedQ, inter, honest}) =>
        bft.isSet(Q).and(hasDecided.implies(bft.intersects(decidedQ, Q, inter, honest))),
      )
      .flags(({op, signer, proposal, inter, honest, voted, voteVal, Q}) => ({
        // Dishonest nodes (honest[s] == 0) may freely change their vote; honest nodes vote at most once!
        canVote: op.is('vote').and(honest.at(signer).eq(0).or(voted.at(signer).eq(0))),
        canDecide: op.is('decide').and(
          bft.allMembers(Q, s => voted.at(s).eq(1).and(voteVal.at(s).eq(proposal)), inter),
        ),
      }))
      .step(({signer, proposal, Q, hasDecided, decidedVal, voted, voteVal, decidedQ, canVote, canDecide}) => ({
        hasDecided: when(canDecide, yes, hasDecided),
        decidedVal: when(canDecide.and(hasDecided.not()), proposal, decidedVal),
        voted: voted.set(signer, when(canVote, 1, voted.at(signer))),
        voteVal: voteVal.set(signer, when(canVote, proposal, voteVal.at(signer))),
        decidedQ: decidedQ.each(s => when(canDecide.and(hasDecided.not()), Q.at(s), decidedQ.at(s))),
      }))

    const honestBacked = bftDecide.law('honest members of decided quorum voted for decidedVal', ({hasDecided, decidedVal, decidedQ, honest, voted, voteVal}) =>
      forall(s =>
        hasDecided.and(decidedQ.at(s).eq(1), honest.at(s).eq(1)).implies(
          voted.at(s).eq(1).and(voteVal.at(s).eq(decidedVal)),
        ),
      ),
    )
    const agreement = bftDecide.stepLaw('BFT agreement', ({hasDecided, decidedVal, proposal, canDecide}) =>
      hasDecided.and(canDecide).implies(proposal.eq(decidedVal)),
    )

    const verdict = proveSteps(bftDecide, [honestBacked], [agreement], {search: false})
    expect(verdict.proven).toBe(true)
    expect(verdict.checked).toBe(true)
  })
})
