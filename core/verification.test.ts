import {expect, test} from 'bun:test'
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {spawnSync} from 'node:child_process'
import {check} from './cli.ts'
import {extract} from './extract.ts'
import {explainVerdict, forall, min, nat, oneOf, recur, rule, when} from './dsl.ts'
import {checkWithTlaTs, replayTlaTsTrace, toTla} from './tla.ts'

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

test('replayTlaTsTrace independently verifies TLA-ts traces (scalars, enums, maps, lassos) and rejects tampered states', async () => {
  const uncapped = rule('Uncapped').params({b: nat, m: nat}).inputs({c: nat, mode: oneOf('add', 'skip')}).maps({M: 0}).state({s: 0})
    .step(({b, c, mode, M, s}) => ({
      s: when(mode.is('add').and(s.lt(b)), s.plus(c), s),
      M: M.set(0, when(mode.is('add').and(s.lt(b)), M.at(0).plus(c), M.at(0))),
    }))
  const law = uncapped.law('bound', ({s, b, m}) => s.atMost(b.plus(m)))
  const emitted = toTla(uncapped, {params: {b: 5, m: 2}, inputs: {c: 10}, keys: 2, laws: [law], recordInputs: true})
  const recC = emitted.names.recordedInputs!.c!, recMode = emitted.names.recordedInputs!.mode!
  const goodResult = {
    status: 'invariant-violation',
    violation: {
      name: 'Inv_bound',
      trace: [
        {state: {s: 0, M: {kind: 'Function', domain: [0, 1], range: [0, 0]}, [recC]: 0, [recMode]: 'add'}},
        {action: 'Step', state: {s: 10, M: {kind: 'Function', domain: [0, 1], range: [10, 0]}, [recC]: 10, [recMode]: 'add'}},
      ],
    },
  }
  const verified = replayTlaTsTrace(uncapped, emitted, goodResult)
  expect(verified.verified).toBe(true)
  expect(verified.requests).toEqual([{c: 10, mode: 0}])
  expect(verified.states.at(-1)!.scalars.s).toBe(10)

  // Tampered state (claims s = 9 instead of 10) must be rejected.
  const tampered = replayTlaTsTrace(uncapped, emitted, {
    status: 'invariant-violation',
    violation: {
      name: 'Inv_bound',
      trace: [
        goodResult.violation.trace[0]!,
        {action: 'Step', state: {s: 9, M: {kind: 'Function', domain: [0, 1], range: [10, 0]}, [recC]: 10, [recMode]: 'add'}},
      ],
    },
  })
  expect(tampered.verified).toBe(false)
  expect(tampered.mismatch).toContain('scalar s')

  // Lasso loopStart is preserved cleanly.
  const lassoed = replayTlaTsTrace(uncapped, emitted, {
    status: 'liveness-violation',
    violation: {
      name: 'Live',
      loopStart: 1,
      trace: [
        goodResult.violation.trace[0]!,
        goodResult.violation.trace[1]!,
        {action: 'Step', state: {s: 10, M: {kind: 'Function', domain: [0, 1], range: [10, 0]}, [recC]: 0, [recMode]: 'skip'}},
      ],
    },
  })
  expect(lassoed.verified).toBe(true)
  expect(lassoed.lasso).toMatchObject({loopTo: 1, stuttering: false})

  // Emitted TLA+ for recur, maps, and symmetryView keeps binders hygienic against colliding module names.
  const stepFn = recur('capStep', {args: [], zero: 0, next: (_x, prev) => min(prev.plus(1), 3)}, {bounded: (_x, v) => v.atMost(3)})
  const tricky = rule('Tricky').params({k: nat, x: nat, p: nat}).inputs({a: nat}).maps({f: 0}).fns({stepFn})
    .step(({a, f, stepFn}) => ({f: f.set(a, stepFn(a))}))
  const trickyTla = toTla(tricky, {params: {k: 1, x: 1, p: 1}, inputs: {a: 1}, keys: 2, symmetryView: true, laws: [tricky.law('cap', ({f}) => forall(i => f.at(i).atMost(3)))]}).tla
  expect(trickyTla).not.toContain('(_x)')
  expect(trickyTla).not.toContain('(_k)')
  expect(trickyTla).not.toContain('GdpGet(f, k, d) ==')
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
