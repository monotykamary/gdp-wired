// Parameterized (per-key) liveness: prove `forall k: from(k) ~> to(k)` under per-key fairness by introducing a
// fresh symbolic observer parameter `k` and discharging the liveness obligation through the existing trusted
// `proveLeadsTo` kernel (`Live.lean`). Zero new trusted code.
import {type Cond, type Kind, type Liveness, type ProveOptions, type Rule, type TermLike, type Verdict, Rule as RuleClass, Term, nat, proveLeadsTo} from './dsl.ts'
import type {Law, Rand} from './machine.ts'
import {inheritSource} from './source-check.ts'
import {synthesizeLivenessWithGames} from './game-synth.ts'

// eslint-disable-next-line @typescript-eslint/no-explicit-any
type AnyRule = Rule<any, any, any, any, any, any, any, any>
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type RuleStateEnv<R> = R extends Rule<infer P, any, infer S, infer M, any, any, infer Su, any> ? P & S & M & Su : Record<string, unknown>
type Spec = ConstructorParameters<typeof RuleClass>[0]
const specOf = (r: AnyRule): Spec => (r as unknown as {spec: Spec}).spec

export type KeyedHelpfulSpec<Env> = {
  when?(k: Term, env: Env): Cond
  request(k: Term, env: Env): Record<string, TermLike>
}

export type KeyedLivenessSpec<Env = Record<string, unknown>> = {
  from(k: Term, env: Env): Cond
  to(k: Term, env: Env): Cond
  // Helpful request(s) for key `k`: either a single `(k, env) => {input: val}` or an array of region-guarded requests.
  helpful: ((k: Term, env: Env) => Record<string, TermLike>) | KeyedHelpfulSpec<Env>[]
  // Optional rank expression(s) for key `k`. When omitted, `proveLeadsTo` discovers the rank automatically.
  rank?(k: Term, env: Env): TermLike | TermLike[]
  fairness?: 'weak' | 'strong'
  // Optional custom name for the symbolic observer parameter (defaults to a fresh `k$obs`).
  keyParam?: string
}

export type ForAllLiveness<R extends AnyRule = AnyRule> = {
  readonly name: string
  readonly rule: R
  readonly parameterizedRule: AnyRule
  readonly keyParam: string
  readonly liveness: Liveness
}

function freshObserverName(r: AnyRule, preferred?: string): string {
  const m = r.machine
  const used = new Set([
    ...m.params,
    ...m.inputs,
    ...Object.keys(m.state),
    ...Object.keys(m.maps ?? {}),
    ...Object.keys(m.step.flags ?? {}),
  ])
  if (preferred) {
    if (used.has(preferred)) throw new Error(`leadsToForAll(${m.name}): keyParam "${preferred}" collides with an existing rule name`)
    return preferred
  }
  let name = 'k$obs'
  let i = 0
  while (used.has(name)) name = `k$obs${++i}`
  return name
}

// State a universally-quantified per-key liveness property `forall k: from(k) ~> to(k)` on `r`.
// Because the observer parameter `k` is unconstrained, proving the resulting liveness property proves it for every key.
export function leadsToForAll<R extends AnyRule>(
  r: R,
  name: string,
  spec: KeyedLivenessSpec<RuleStateEnv<R>>,
): ForAllLiveness<R> {
  const keyParam = freshObserverName(r, spec.keyParam)
  const s = specOf(r)
  const parameterized = new RuleClass({
    ...s,
    params: [...s.params, [keyParam, nat as Kind<unknown>]],
  }) as AnyRule
  inheritSource(r, parameterized)

  const keyOf = (env: Record<string, unknown>): Term => env[keyParam] as Term
  const helpful = typeof spec.helpful === 'function'
    ? (env: Record<string, unknown>) => (spec.helpful as (k: Term, e: RuleStateEnv<R>) => Record<string, TermLike>)(keyOf(env), env as RuleStateEnv<R>)
    : spec.helpful.map(h => ({
      ...(h.when ? {when: (env: Record<string, unknown>) => h.when!(keyOf(env), env as RuleStateEnv<R>)} : {}),
      request: (env: Record<string, unknown>) => h.request(keyOf(env), env as RuleStateEnv<R>),
    }))

  const liveness = parameterized.leadsTo(name, {
    from: (env: Record<string, unknown>) => spec.from(keyOf(env), env as RuleStateEnv<R>),
    to: (env: Record<string, unknown>) => spec.to(keyOf(env), env as RuleStateEnv<R>),
    helpful: helpful as never,
    ...(spec.rank ? {rank: (env: Record<string, unknown>) => spec.rank!(keyOf(env), env as RuleStateEnv<R>)} : {}),
    ...(spec.fairness ? {fairness: spec.fairness} : {}),
  })

  return {name, rule: r, parameterizedRule: parameterized, keyParam, liveness}
}

// Prove a universally-quantified per-key liveness property through the existing `proveLeadsTo` kernel.
export function proveLeadsToForAll<R extends AnyRule>(
  kl: ForAllLiveness<R>,
  laws: Law[] = [],
  opts: ProveOptions = {},
): Verdict & {keyParam: string} {
  const verdict = proveLeadsTo(kl.parameterizedRule, laws, kl.liveness, opts)
  if (
    !verdict.proven &&
    opts.search !== false &&
    Array.isArray(kl.liveness.rank) &&
    !kl.liveness.rank.length
  ) {
    const pr = kl.parameterizedRule
    const ms = typeof opts.search === 'object' && opts.search.ms ? opts.search.ms : 8_000
    const draws = {
      params: (rand: Rand, bound: number) => pr.randomParams(rand, bound),
      input: (rand: Rand, bound: number, ps: Record<string, number>) => pr.randomInput(rand, bound, ps),
      state: (rand: Rand, bound: number) =>
        Object.assign({}, ...pr.kindsOfState().map(([n, kd]: [string, {random: (n: string, r: Rand, b: number) => Record<string, number>}]) => kd.random(n, rand, bound))),
      rule: pr,
    }
    const gs = synthesizeLivenessWithGames(pr.machine, [...pr.kindLaws(), ...laws], kl.liveness, draws, {
      ms,
      keyParam: kl.keyParam,
    })
    if (gs.proven && gs.checked) {
      return {
        proven: true,
        checked: true,
        ...(gs.rank ? {rank: gs.rank} : {}),
        ...(gs.levels ? {levels: gs.levels} : {}),
        ...(gs.found
          ? {
            found: {
              rank: gs.found.rank,
              ...(gs.laws?.length ? {laws: gs.laws.map((law, i) => ({law, text: gs.found!.laws[i] ?? law.name}))} : {}),
            },
          }
          : {}),
        keyParam: kl.keyParam,
      }
    }
  }
  return {...verdict, keyParam: kl.keyParam}
}
