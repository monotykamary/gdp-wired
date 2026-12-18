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

    const allJobsSettle = queue.leadsToForAll('every queued job settles', {
      from: (k, {status}) => status.at(k).is('queued'),
      to: (k, {status}) => status.at(k).is('done').or(status.at(k).is('dead')),
      rank: (k, {maxRetries, retries}) => maxRetries.plus(1).minus(retries.at(k)),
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
      from: (k, {status}) => status.at(k).is('queued'),
      to: (k, {status}) => status.at(k).is('done').or(status.at(k).is('dead')),
      rank: (k, {maxRetries, retries}) => maxRetries.plus(1).minus(retries.at(k)),
      helpful: k => ({op: 1, jobId: k}),
    })

    const verdict = proveLeadsToForAll(allJobsSettle, [retriesBound], {search: false})
    expect(verdict.proven).toBe(false)
  })

  test('rejects colliding custom keyParam names', () => {
    const queue = makeJobQueue()
    expect(() =>
      leadsToForAll(queue, 'bad', {
        from: (k, {retries}) => retries.at(k).gt(0),
        to: (k, {retries}) => retries.at(k).eq(0),
        helpful: k => ({op: 1, jobId: k}),
        keyParam: 'maxRetries',
      }),
    ).toThrow(/collides/)
  })
})
