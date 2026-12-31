// First-class quorum and threshold counting helpers (`quorum`, `quorumTheory`, `proveQuorumPigeonhole`).
//
// Gives TypeScript rules clean primitives for:
//   1. Exact arithmetic quorum predicates (`majority`, `threshold`, `byzantine`) and preconditions.
//   2. Kernel-checked pigeonhole intersection proofs (`proveQuorumPigeonhole`) for all unbounded `n`:
//        - majority:  2|Q1| > n ∧ 2|Q2| > n          ==>  |Q1 ∩ Q2| >= 1
//        - threshold: 2k > n ∧ |Q1| >= k ∧ |Q2| >= k ==>  |Q1 ∩ Q2| >= 1
//        - byzantine: n > 3f ∧ |Q1| >= n-f ∧ |Q2| >= n-f ==> |Q1 ∩ Q2| > f (at least one honest member)
//   3. Carried-set quorum helpers (`quorumTheory`) that wire quorum membership (`isSet`, `allMembers`) and
//      pigeonhole intersection assumptions (`intersects`) cleanly into `gdp-wired`'s native set/EPR fragment.
import {type Cond, type MapRef, type TermLike, Term, all, everyKey, nat, proveDecision, rule, yes} from './dsl.ts'
import type {Verdict} from './dsl.ts'
import {
  type ParametricPbVerdict,
  type PbQuorumCounterexample,
  type PbQuorumSpec,
  type PbQuorumVerdict,
  proveParametricPbQuorum,
  provePbQuorumAgreement,
  provePbQuorumIntersection,
} from './pb-quorum.ts'

export {
  type ParametricPbVerdict,
  type PbQuorumCounterexample,
  type PbQuorumSpec,
  type PbQuorumVerdict,
  proveParametricPbQuorum,
  provePbQuorumAgreement,
  provePbQuorumIntersection,
}

export type QuorumPolicyKind = 'majority' | 'threshold' | 'flexible' | 'byzantine'

export type QuorumSpec =
  | {readonly kind: 'majority', readonly total: string}
  | {readonly kind: 'threshold', readonly total: string, readonly required: string}
  | {readonly kind: 'flexible', readonly total: string, readonly q1: string, readonly q2: string}
  | {readonly kind: 'byzantine', readonly total: string, readonly faults: string}

const asTerm = (t: TermLike): Term => (t instanceof Term ? t : new Term({op: 'const', value: Number(t)}))

export const quorum = {
  // Strict majority: 2 * count > n (any two majorities share at least 1 member).
  majority(totalParam: string): QuorumSpec {
    return {kind: 'majority', total: totalParam}
  },
  // General k-of-n threshold: count >= k (intersects whenever 2 * k > n).
  threshold(totalParam: string, requiredParam: string): QuorumSpec {
    return {kind: 'threshold', total: totalParam, required: requiredParam}
  },
  // Flexible Paxos asymmetric quorums: phase-1 >= q1, phase-2 >= q2 (intersects whenever q1 + q2 > n).
  flexible(totalParam: string, q1Param: string, q2Param: string): QuorumSpec {
    return {kind: 'flexible', total: totalParam, q1: q1Param, q2: q2Param}
  },
  // Byzantine fault-tolerant quorum: n > 3f and count >= n - f (any two quorums share at least 1 honest member).
  byzantine(totalParam: string, faultsParam: string): QuorumSpec {
    return {kind: 'byzantine', total: totalParam, faults: faultsParam}
  },
  // Arithmetic condition checking that `votes` meets `spec` under `params`.
  met(spec: QuorumSpec, votes: TermLike, params: Record<string, Term>): Cond {
    const v = asTerm(votes)
    switch (spec.kind) {
      case 'majority': {
        const n = params[spec.total]
        if (!n) throw new Error(`quorum.met: missing total param "${spec.total}"`)
        return v.times(2).gt(n)
      }
      case 'threshold': {
        const k = params[spec.required]
        if (!k) throw new Error(`quorum.met: missing required param "${spec.required}"`)
        return v.atLeast(k)
      }
      case 'flexible': {
        const q1 = params[spec.q1]
        if (!q1) throw new Error(`quorum.met: missing q1 param "${spec.q1}"`)
        return v.atLeast(q1)
      }
      case 'byzantine': {
        const n = params[spec.total], f = params[spec.faults]
        if (!n || !f) throw new Error(`quorum.met: missing param "${spec.total}" or "${spec.faults}"`)
        return v.plus(f).atLeast(n)
      }
    }
  },
  // Parameter precondition guaranteeing every pair of quorums intersects (and contains an honest member for BFT).
  precondition(spec: QuorumSpec, params: Record<string, Term>): Cond {
    const n = params[spec.total]
    if (!n) throw new Error(`quorum.precondition: missing total param "${spec.total}"`)
    switch (spec.kind) {
      case 'majority': return n.gt(0)
      case 'threshold': {
        const k = params[spec.required]
        if (!k) throw new Error(`quorum.precondition: missing required param "${spec.required}"`)
        return k.times(2).gt(n).and(k.atMost(n))
      }
      case 'flexible': {
        const q1 = params[spec.q1], q2 = params[spec.q2]
        if (!q1 || !q2) throw new Error(`quorum.precondition: missing param "${spec.q1}" or "${spec.q2}"`)
        return q1.plus(q2).gt(n).and(q1.atMost(n), q2.atMost(n))
      }
      case 'byzantine': {
        const f = params[spec.faults]
        if (!f) throw new Error(`quorum.precondition: missing faults param "${spec.faults}"`)
        return n.gt(f.times(3))
      }
    }
  },
}

// Direct cutting-planes (`core/check.ts::checkRefutation`) proof for the parametric quorum intersection theorem.
export function proveQuorumCuttingPlanes(spec: QuorumSpec): ParametricPbVerdict {
  return proveParametricPbQuorum({kind: spec.kind})
}

// Kernel-checked arithmetic proof of the pigeonhole quorum intersection theorem for `spec`.
export function proveQuorumPigeonhole(spec: QuorumSpec): Verdict {
  if (spec.kind === 'majority') {
    const r = rule('quorum-pigeonhole-majority')
      .params({n: nat})
      .inputs({q1: nat, q2: nat, union: nat, inter: nat})
      .pre(({n}) => n.gt(0))
      .assume(({n, q1, q2, union, inter}) =>
        all(
          union.atMost(n),
          q1.plus(q2).eq(union.plus(inter)),
          q1.times(2).gt(n),
          q2.times(2).gt(n),
        ),
      )
    return proveDecision(r.decide('two majorities intersect', () => yes, ({inter}) => inter.atLeast(1)))
  }
  if (spec.kind === 'threshold') {
    const r = rule('quorum-pigeonhole-threshold')
      .params({n: nat, k: nat})
      .inputs({q1: nat, q2: nat, union: nat, inter: nat})
      .pre(({n, k}) => k.times(2).gt(n).and(k.atMost(n)))
      .assume(({n, k, q1, q2, union, inter}) =>
        all(
          union.atMost(n),
          q1.plus(q2).eq(union.plus(inter)),
          q1.atLeast(k),
          q2.atLeast(k),
        ),
      )
    return proveDecision(r.decide('two intersecting thresholds share a member', () => yes, ({inter}) => inter.atLeast(1)))
  }
  if (spec.kind === 'flexible') {
    const r = rule('quorum-pigeonhole-flexible')
      .params({n: nat, k1: nat, k2: nat})
      .inputs({q1: nat, q2: nat, union: nat, inter: nat})
      .pre(({n, k1, k2}) => k1.plus(k2).gt(n).and(k1.atMost(n), k2.atMost(n)))
      .assume(({n, k1, k2, q1, q2, union, inter}) =>
        all(
          union.atMost(n),
          q1.plus(q2).eq(union.plus(inter)),
          q1.atLeast(k1),
          q2.atLeast(k2),
        ),
      )
    return proveDecision(r.decide('two flexible quorums intersect', () => yes, ({inter}) => inter.atLeast(1)))
  }
  const r = rule('quorum-pigeonhole-byzantine')
    .params({n: nat, f: nat})
    .inputs({q1: nat, q2: nat, union: nat, inter: nat})
    .pre(({n, f}) => n.gt(f.times(3)))
    .assume(({n, f, q1, q2, union, inter}) =>
      all(
        union.atMost(n),
        q1.plus(q2).eq(union.plus(inter)),
        q1.plus(f).atLeast(n),
        q2.plus(f).atLeast(n),
      ),
    )
  return proveDecision(r.decide('two BFT quorums intersect at an honest node', () => yes, ({inter, f}) => inter.gt(f)))
}

export type QuorumTheory = {
  readonly spec: QuorumSpec
  // Kernel-checked arithmetic proof justifying quorum intersection via pigeonhole counting.
  readonly pigeonholeProof: Verdict
  // Assert that a carried map `Q` is a 0/1 membership indicator set (`∀s, Q[s] <= 1`).
  isSet(Q: MapRef): Cond
  // Assert that every member `s` of quorum set `Q` satisfies `pred(s)`. Passing an optional `witness` key
  // also instantiates the predicate at `witness` (logically redundant, helps the prover focus on the intersection key).
  allMembers(Q: MapRef, pred: (member: Term) => Cond, witness?: TermLike): Cond
  // Pigeonhole intersection witness condition: `w` belongs to both `Q1` and `Q2` (and is honest for BFT).
  intersects(Q1: MapRef, Q2: MapRef, witness: TermLike, honest?: MapRef): Cond
}

// Create a quorum intersection theory backed by a kernel-checked pigeonhole proof.
export function quorumTheory(spec: QuorumSpec): QuorumTheory {
  const pigeonholeProof = proveQuorumPigeonhole(spec)
  if (!(pigeonholeProof.proven && pigeonholeProof.checked)) {
    throw new Error(`quorumTheory(${spec.kind}): pigeonhole proof failed`)
  }
  return {
    spec,
    pigeonholeProof,
    isSet: (Q: MapRef) => everyKey(s => Q.at(s).atMost(1)),
    allMembers: (Q: MapRef, pred: (member: Term) => Cond, witness?: TermLike) => {
      const universal = everyKey(s => Q.at(s).eq(1).implies(pred(s)))
      if (witness === undefined) return universal
      const w = asTerm(witness)
      return universal.and(Q.at(w).eq(1).implies(pred(w)))
    },
    intersects: (Q1: MapRef, Q2: MapRef, witness: TermLike, honest?: MapRef) => {
      const w = asTerm(witness)
      const base = Q1.at(w).eq(1).and(Q2.at(w).eq(1))
      if (spec.kind === 'byzantine') {
        if (!honest) throw new Error('quorumTheory(byzantine).intersects requires an `honest` membership map')
        return base.and(honest.at(w).eq(1))
      }
      return base
    },
  }
}
