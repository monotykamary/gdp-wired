import {expect, test} from 'bun:test'
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {spawnSync} from 'node:child_process'
import {check} from './cli.ts'
import {extract} from './extract.ts'
import {explainVerdict, min, nat, rule} from './dsl.ts'
import {checkWithTlaTs} from './tla.ts'

test('annotated plain TypeScript with a cap gets a proof and separate source evidence', async () => {
  const result = await check([join(import.meta.dir, '../examples/billing.ts')], {propose: false})
  expect(result.exit).toBe(0)
  expect(result.rules[0]!.laws[0]).toMatchObject({scope: 'decision', translation: 'sampled', verdict: 'proven'})
  const opts = {entry: 'cap', mode: 'standalone' as const}
  expect(extract('export function cap(n:number):number {return Math.max(0,n)}', opts).ok).toBe(true)
  for (const body of ['const Math = {min: 1}; return Math.min(n,1)', 'return Math.min(n,1,2)', 'return Math.random()'])
    expect(extract('export function cap(n:number):number {' + body + '}', opts).ok).toBe(false)
}, 30000)

test('regressions fail against native bugs, pass after fixes and never overwrite files', async () => {
  const dir = mkdtempSync(join(tmpdir(), 'gdp-regression-'))
  try {
    for (const [file, source, fix] of [
      ['billing.ts', readFileSync(join(import.meta.dir, '../examples/billing.ts'), 'utf8'), ['Math.min(spent + cost, limit)', 'spent + cost']],
      ['counter.ts', '// gdp: law bounded: count <= 2\nexport class Counter { count = 0; tick(): void { if (this.count < 2) this.count++ } }', ['if (this.count < 2) ', '']],
    ] as const) {
      const path = join(dir, file)
      writeFileSync(path, source.replace(fix[0], fix[1]))
      const run = () => check([path], {emitTest: true, propose: false})
      const result = await run()
      expect(result.exit).toBe(1)
      const generated = result.rules[0]!.laws[0]!.regression!
      expect(generated).toBeDefined()
      const execute = () => spawnSync(process.execPath, ['test', generated], {encoding: 'utf8'})
      expect(execute().stderr).toContain('ERR_ASSERTION')
      const collision = await run().then(() => '', (e: Error) => e.message)
      expect(collision).toMatch(/EEXIST|exist/i)
      writeFileSync(path, source)
      expect(execute().status).toBe(0)
    }
  } finally { rmSync(dir, {recursive: true, force: true}) }
}, 60000)

test('TLA-ts receives hygienic helpers and a bounded success requires an empty queue', async () => {
  const r = rule('Capped').params({b: nat}).inputs({c: nat}).state({a: 0}).step(({a,b,c}) => ({a: min(a.plus(c), b)}))
  const opts = {params: {b: 3}, inputs: {c: 2}, laws: [r.law('bound', ({a,b}) => a.atMost(b))]}
  for (const [status, queuedStates] of [['success', 0], ['success', 1], ['invariant-violation', 0], ['error', 0]] as const) {
    const v = await checkWithTlaTs(r, async ({source, config}) => {
      expect(source).not.toContain('GdpMin(a, b) ==')
      expect(config).toContain('INVARIANT')
      return {status, queuedStates}
    }, opts)
    expect(v.exhaustive).toBe(status === 'success' && queuedStates === 0)
    expect(v.result.status).toBe(status)
  }
})

test('proof summaries separate failed induction and translation coverage from a proof', () => {
  const unknown = {proven: false, checked: false, witness: {n: 4}, translation: 'exhaustive' as const}
  expect(explainVerdict(unknown).status).toBe('unknown')
  expect(explainVerdict({...unknown, run: {params: {}, trace: [{n: 4}]}}).status).toBe('refuted')
  expect(explainVerdict({...unknown, kernelProven: true, translation: 'error'})).toMatchObject({status: 'unknown', kernelProven: true})
  expect(explainVerdict({proven: true, checked: true, translation: 'sampled'}).status).toBe('proven')
})

test('unsupported comparison generation skips safely and leaves the law broken', async () => {
  const dir = mkdtempSync(join(tmpdir(), 'gdp-skip-'))
  try {
    const file = join(dir, 'guard.ts')
    writeFileSync(file, '// gdp: law guard: not enabled implies not result\nexport function guard(enabled: boolean): boolean { return true }')
    const v = await check([file], {emitTest: true, propose: false, mode: 'standalone'})
    expect(v.exit).toBe(1)
    expect(v.rules[0]!.laws[0]!.testSkipped).toBeDefined()
    expect(v.rules[0]!.laws[0]!.regression).toBeUndefined()
  } finally { rmSync(dir, {recursive: true, force: true}) }
}, 30000)
