import {describe, expect, test} from 'bun:test'
import {bool, forall, nat, oneOf, rule, when} from './dsl.ts'
import {leadsToForAll, proveLeadsToForAll} from './keyed-live.ts'

describe('core/keyed-live: parameterized per-key liveness', () => {
  const statusKind = oneOf('idle', 'queued', 'done', 'dead')

  const makeJobQueue = (bug?: 'stalls') =>
    rule('job-queue')
      .params({maxRetries: nat})
      .inputs({op: oneOf('enqueue', 'poll'), jobId: nat, ok: bool})
      .maps({status: statusKind.from('idle'), retries: 0})
      .step(({op, jobId, ok, maxRetries, status, retries}) => {
        const cur = status.at(jobId)
        const running = op.is('poll').and(cur.is('queued'))
        const canRetry = retries.at(jobId).lt(maxRetries)
        const nextStatus = when(
          op.is('enqueue').and(cur.is('idle')),
          statusKind.from('queued').init as never,
          cur,
        )
        void nextStatus
        return {
          status: status.set(
            jobId,
            when(
              op.is('enqueue').and(cur.is('idle')),
              'queued',
              when(
                running.and(ok),
                'done',
                when(
                  running.and(ok.not(), canRetry.not(), bug ? ok : ok.not()),
                  'dead',
                  cur,
                ),
              ),
            ),
          ),
          retries: retries.set(
            jobId,
            when(running.and(ok.not(), canRetry), retries.at(jobId).plus(1), retries.at(jobId)),
          ),
        }
      })

  test('proves every queued job eventually settles (done or dead) for all keys k', () => {
    const queue = makeJobQueue()
    const retriesBound = queue.law('retries <= maxRetries', ({retries, maxRetries}) =>
      forall(k => retries.at(k).atMost(maxRetries)),
    )

    const allJobsSettle = leadsToForAll(queue, 'every queued job settles', {
      from: (k, env) => (env.status as {at: (x: unknown) => {is: (v: string) => ReturnType<typeof bool.from>}}).at(k).is('queued') as never,
      to: (k, env) => {
        const st = (env.status as {at: (x: unknown) => {is: (v: string) => {or: (c: unknown) => unknown}}}).at(k)
        return st.is('done').or(st.is('dead')) as never
      },
      rank: (k, env) => {
        const maxRetries = env.maxRetries as {plus: (n: number) => {minus: (x: unknown) => unknown}}
        const retries = env.retries as {at: (x: unknown) => unknown}
        return maxRetries.plus(1).minus(retries.at(k)) as never
      },
      helpful: k => ({op: 1, jobId: k}),
    })

    const verdict = proveLeadsToForAll(allJobsSettle, [retriesBound])
    expect(verdict.proven).toBe(true)
    expect(verdict.checked).toBe(true)
    expect(verdict.keyParam).toBe('k$obs')
  })

  test('refutes per-key liveness when a queued job stalls past maxRetries', () => {
    const broken = makeJobQueue('stalls')
    const retriesBound = broken.law('retries <= maxRetries', ({retries, maxRetries}) =>
      forall(k => retries.at(k).atMost(maxRetries)),
    )

    const allJobsSettle = leadsToForAll(broken, 'every queued job settles', {
      from: (k, env) => (env.status as {at: (x: unknown) => {is: (v: string) => unknown}}).at(k).is('queued') as never,
      to: (k, env) => {
        const st = (env.status as {at: (x: unknown) => {is: (v: string) => {or: (c: unknown) => unknown}}}).at(k)
        return st.is('done').or(st.is('dead')) as never
      },
      rank: (k, env) => {
        const maxRetries = env.maxRetries as {plus: (n: number) => {minus: (x: unknown) => unknown}}
        const retries = env.retries as {at: (x: unknown) => unknown}
        return maxRetries.plus(1).minus(retries.at(k)) as never
      },
      helpful: k => ({op: 1, jobId: k}),
    })

    const verdict = proveLeadsToForAll(allJobsSettle, [retriesBound], {search: false})
    expect(verdict.proven).toBe(false)
  })

  test('rejects colliding custom keyParam names', () => {
    const queue = makeJobQueue()
    expect(() =>
      leadsToForAll(queue, 'bad', {
        from: (k, env) => (env.retries as {at: (x: unknown) => {gt: (n: number) => unknown}}).at(k).gt(0) as never,
        to: (k, env) => (env.retries as {at: (x: unknown) => {eq: (n: number) => unknown}}).at(k).eq(0) as never,
        helpful: k => ({op: 1, jobId: k}),
        keyParam: 'maxRetries',
      }),
    ).toThrow(/collides/)
  })
})
