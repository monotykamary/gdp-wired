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
      const before = readFileSync(generated, 'utf8')
      const collision = await run()
      expect(collision.exit).toBe(1)
      expect(collision.rules[0]!.laws[0]!.regression).toBeUndefined()
      expect(collision.rules[0]!.laws[0]!.testSkipped).toMatch(/already exists/i)
      expect(readFileSync(generated, 'utf8')).toBe(before)
      writeFileSync(path, source)
      expect(execute().status).toBe(0)
    }
  } finally { rmSync(dir, {recursive: true, force: true}) }
}, 60000)

test('regressions resolve shadowed state fields, initial-state failures, throwing calls, and export lists', async () => {
  const dir = mkdtempSync(join(tmpdir(), 'gdp-regression-edge-'))
  try {
    // 1. State field shadowed by a method parameter of the same name (and a const limit field).
    const shadowPath = join(dir, 'shadow.ts')
    const shadowBug = '// gdp: law bounded: count <= limit\nexport class Shadow { count = 0; limit = 2; set(count: number): void { this.count = count } }'
    const shadowFix = '// gdp: law bounded: count <= limit\nexport class Shadow { count = 0; limit = 2; set(count: number): void { if (count <= this.limit) this.count = count } }'
    writeFileSync(shadowPath, shadowBug)
    const shadowRes = await check([shadowPath], {emitTest: true, propose: false})
    expect(shadowRes.exit).toBe(1)
    const shadowTest = shadowRes.rules[0]!.laws[0]!.regression!
    expect(shadowTest).toBeDefined()
    expect(readFileSync(shadowTest, 'utf8')).toContain('ok(subject["count"] <= 2)')
    expect(spawnSync(process.execPath, ['test', shadowTest], {encoding: 'utf8'}).stderr).toContain('ERR_ASSERTION')
    writeFileSync(shadowPath, shadowFix)
    expect(spawnSync(process.execPath, ['test', shadowTest], {encoding: 'utf8'}).status).toBe(0)

    // 2. Class invariant already violated in the initial state (0 calls).
    const initPath = join(dir, 'init.ts')
    writeFileSync(initPath, '// gdp: law bounded: count <= 2\nexport class BadInit { count = 5; noop(): void { this.count = this.count } }')
    const initRes = await check([initPath], {emitTest: true, propose: false})
    expect(initRes.exit).toBe(1)
    const initTest = initRes.rules[0]!.laws[0]!.regression!
    expect(initTest).toBeDefined()
    expect(readFileSync(initTest, 'utf8')).not.toContain('subject["noop"]')
    expect(spawnSync(process.execPath, ['test', initTest], {encoding: 'utf8'}).stderr).toContain('ERR_ASSERTION')
    writeFileSync(initPath, '// gdp: law bounded: count <= 2\nexport class BadInit { count = 0; noop(): void { this.count = this.count } }')
    expect(spawnSync(process.execPath, ['test', initTest], {encoding: 'utf8'}).status).toBe(0)

    // 3. Throwing calls do not mask a clean non-throwing failing trace, and export lists work.
    const throwPath = join(dir, 'throwing.ts')
    writeFileSync(throwPath, [
      '// gdp: law bounded: count <= 2',
      'class Mixed {',
      '  count = 0',
      '  add(n: number): void {',
      '    if (n < 0) throw new Error("neg")',
      '    this.count += n',
      '  }',
      '}',
      'export { Mixed }',
    ].join('\n'))
    const throwRes = await check([throwPath], {emitTest: true, propose: false})
    expect(throwRes.exit).toBe(1)
    const throwTest = throwRes.rules[0]!.laws[0]!.regression!
    expect(throwTest).toBeDefined()
    expect(spawnSync(process.execPath, ['test', throwTest], {encoding: 'utf8'}).stderr).toContain('ERR_ASSERTION')
  } finally { rmSync(dir, {recursive: true, force: true}) }
}, 60000)

test('TLA-ts receives hygienic helpers, forwards options, serializes calls, and requires an empty queue', async () => {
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

  // Forward onPrint and extra tlaOptions, and serialize overlapping calls (even on errors).
  const printed: string[] = []
  let active = 0, maxActive = 0
  type CustomOpts = {source: string, config: string, onPrint?: (line: string) => void, workers?: number}
  const fakeCheck = async (o: CustomOpts) => {
    active++
    maxActive = Math.max(maxActive, active)
    o.onPrint?.(`workers=${o.workers}`)
    await new Promise(resolve => setTimeout(resolve, 15))
    try {
      if (o.workers === 99) throw new Error('boom')
      return {status: 'success', queuedStates: 0}
    } finally {
      active--
    }
  }
  const [first, second, third] = await Promise.allSettled([
    checkWithTlaTs(r, fakeCheck, {...opts, onPrint: l => printed.push(l), tlaOptions: {workers: 2}}),
    checkWithTlaTs(r, fakeCheck, {...opts, onPrint: l => printed.push(l), tlaOptions: {workers: 99}}),
    checkWithTlaTs(r, fakeCheck, {...opts, onPrint: l => printed.push(l), tlaOptions: {workers: 4}}),
  ])
  expect(maxActive).toBe(1)
  expect(printed).toEqual(['workers=2', 'workers=99', 'workers=4'])
  expect(first.status).toBe('fulfilled')
  expect(second.status).toBe('rejected')
  expect(third.status).toBe('fulfilled')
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
