// Phase 2 end-to-end tests: standalone single-binary CLI (`scripts/build-cli.ts`), pure zero-dep Browser/Web Worker
// bundles (`dist/browser/gdp-wired.js`, `dist/browser/gdp-wired-worker.js`), and off-thread Web Worker composition
// with `everystate` WASM (`gdp-wired/worker`).
import {expect, test} from 'bun:test'
import {execFileSync} from 'node:child_process'
import {existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {pathToFileURL} from 'node:url'
import {check, conform} from 'everystate'
import {everyKey, loop, min, nat, oneOf, rule, when} from './dsl.ts'
import {order} from '../examples/charts.ts'
import {proveLaws} from '../kernel/prove.ts'
import {toInterchange} from '../interchange/check.ts'
import {
  checkDocumentAsync,
  checkWithEverystateAsync,
  conformWithEverystateAsync,
  createAsyncProver,
  createWorkerClient,
  proveMachineAsync,
} from './worker.ts'
import {verifyBrowserPurity} from '../scripts/build-browser.ts'

const root = new URL('../', import.meta.url).pathname

test('browser bundles are pure zero-dep ESM free of node: imports and unguarded process access', async () => {
  const bundlePath = join(root, 'dist', 'browser', 'gdp-wired.js')
  const workerBundlePath = join(root, 'dist', 'browser', 'gdp-wired-worker.js')
  if (!existsSync(bundlePath) || !existsSync(workerBundlePath)) {
    execFileSync('bun', ['scripts/build-browser.ts'], {cwd: root, stdio: 'pipe'})
  }

  for (const [name, full] of [['gdp-wired.js', bundlePath], ['gdp-wired-worker.js', workerBundlePath]] as const) {
    const code = readFileSync(full, 'utf8')
    expect(verifyBrowserPurity(name, code)).toEqual([])
    expect(code).not.toMatch(/['"]node:/)
  }

  // Verify the purity checker itself catches violations (not vacuous).
  expect(verifyBrowserPurity('bad.js', "import fs from 'node:fs'").length).toBeGreaterThan(0)
  expect(verifyBrowserPurity('bad.js', 'const x = process.env.FOO').length).toBeGreaterThan(0)
  expect(verifyBrowserPurity('bad.js', "import {check} from 'everystate'").length).toBeGreaterThan(0)

  // Dynamically import the built browser bundle and run DSL + chart + prover + interchange + TLA+ end-to-end.
  const browserMod = await import(pathToFileURL(bundlePath).href) as typeof import('./browser.ts')
  const budget = browserMod.rule('browser budget')
    .params({cap: browserMod.nat, maxStep: browserMod.nat})
    .inputs({c: browserMod.nat})
    .state({s: 0})
    .step(({cap, maxStep, c, s}) => ({s: browserMod.when(s.lt(cap), s.plus(browserMod.min(c, maxStep)), s)}))
  const bounded = budget.law('stays within cap + maxStep', ({s, cap, maxStep}) => s.atMost(cap.plus(maxStep)))

  const verdict = browserMod.proveRule(budget, [bounded])
  expect(verdict.proven).toBe(true)
  expect(verdict.checked).toBe(true)

  const emitted = browserMod.toTla(budget, {params: {cap: 4, maxStep: 2}, laws: [bounded]})
  expect(emitted.tla).toContain('MODULE browser_budget')
  expect(browserMod.checkWithEverystate(budget, check, {params: {cap: 4, maxStep: 2}, laws: [bounded]}).ok).toBe(true)

  const report = browserMod.proveLaws(budget.machine, [bounded])
  const doc = browserMod.toInterchange({kind: 'laws', machine: budget.machine, laws: [bounded], proof: report.proof!})
  expect(browserMod.checkDocument(doc).accepted).toBe(true)
})

test('off-thread default browser worker executes proofs, interchange checks, and TLA+ emission', async () => {
  const workerBundlePath = join(root, 'dist', 'browser', 'gdp-wired-worker.js')
  if (!existsSync(workerBundlePath)) execFileSync('bun', ['scripts/build-browser.ts'], {cwd: root, stdio: 'pipe'})

  const rawWorker = new Worker(pathToFileURL(workerBundlePath).href, {type: 'module'})
  const client = createWorkerClient(rawWorker)
  try {
    const pong = await client.ping()
    expect(pong).toEqual({ok: true, everystate: {check: false, conform: false}})

    const budget = rule('worker budget')
      .params({cap: nat, m: nat})
      .inputs({c: nat})
      .state({s: 0})
      .step(({cap, m, c, s}) => ({s: when(s.lt(cap), s.plus(min(c, m)), s)}))
    const bounded = budget.law('within cap + m', ({s, cap, m}) => s.atMost(cap.plus(m)))
    const mono = budget.stepLaw('monotone spend', (before, after) => before.s.atMost(after.s))

    const v = await client.proveMachine(budget, [bounded])
    expect(v.proven).toBe(true)
    expect(v.checked).toBe(true)

    const sv = await client.proveSteps(budget, [bounded], [mono])
    expect(sv.proven).toBe(true)
    expect(sv.checked).toBe(true)

    const tla = await client.toTla(budget, {params: {cap: 3, m: 1}, laws: [bounded]})
    expect(tla.tla).toContain('MODULE worker_budget')

    const rep = proveLaws(budget.machine, [bounded])
    const doc = toInterchange({kind: 'laws', machine: budget.machine, laws: [bounded], proof: rep.proof!})
    expect((await client.checkDocument(doc)).accepted).toBe(true)
  } finally {
    client.terminate()
  }
})

test('off-thread Web Worker composes browser core bundle with everystate WASM (proving, falsification, lassos, conformance)', async () => {
  const bundlePath = join(root, 'dist', 'browser', 'gdp-wired.js')
  if (!existsSync(bundlePath)) execFileSync('bun', ['scripts/build-browser.ts'], {cwd: root, stdio: 'pipe'})

  const workDir = mkdtempSync(join(tmpdir(), 'gdp-wired-worker-es-'))
  const workerScript = join(workDir, 'composed-worker.mjs')
  const everystateEntry = pathToFileURL(join(root, 'node_modules', 'everystate', 'wasm', 'everystate.mjs')).href
  writeFileSync(workerScript, [
    `import {attachWorker} from ${JSON.stringify(pathToFileURL(bundlePath).href)}`,
    `import {check, conform} from ${JSON.stringify(everystateEntry)}`,
    'attachWorker(self, {everystateCheck: check, everystateConform: conform})',
    '',
  ].join('\n'))

  const rawWorker = new Worker(pathToFileURL(workerScript).href, {type: 'module'})
  const client = createWorkerClient(rawWorker)
  try {
    const pong = await client.ping()
    expect(pong).toEqual({ok: true, everystate: {check: true, conform: true}})

    // 1. Broken map + quantified-flag rule refuted off-thread by worker-side everystate WASM + replay verification.
    const vault = rule('worker vault')
      .inputs({k: nat, step: nat})
      .assume(({k, step}) => k.lt(3).and(step.atMost(1)))
      .maps({Stage: 0})
      .state({armed: 0, leaked: 0})
      .flags(({Stage}) => ({allReady: everyKey(j => j.lt(3).implies(Stage.at(j).eq(1)))}))
      .step(({k, step, armed, leaked, allReady, Stage}) => ({
        Stage: Stage.set(k, when(step.eq(0), 1, Stage.at(k))),
        armed: when(step.eq(1).and(allReady), 1, armed),
        leaked: when(step.eq(1).and(armed.eq(1)), 1, leaked),
      }))
    const noLeak = vault.law('never leaks', ({leaked}) => leaked.eq(0))

    const pv = await client.proveMachine(vault, [noLeak], {everystate: {keys: 3, bound: 2}, search: {ms: 3000}})
    expect(pv.proven).toBe(false)
    expect(pv.stuck).toBe('sat')
    expect(pv.run?.trace.length).toBeGreaterThanOrEqual(5)

    const fals = await client.falsifyWithEverystate(vault, {keys: 3, bound: 2, laws: [noLeak]})
    expect(fals.refuted).toBe(true)
    expect(fals.verified).toBe(true)
    expect(fals.law).toBe(noLeak.name)

    // 2. Liveness refutation off-thread via worker-side everystate lasso seeding + kernel refutedBy.
    const queue = rule('worker queue')
      .inputs({op: oneOf('issue', 'serve')})
      .state({waiting: 0})
      .step(({op, waiting}) => ({
        waiting: when(op.is('issue').and(waiting.lt(2)), waiting.plus(1), when(op.is('serve').and(waiting.gt(0)), waiting.minus(1), waiting)),
      }))
    const drained = queue.leadsTo('queue drains', {
      from: ({waiting}) => waiting.gt(0),
      to: ({waiting}) => waiting.eq(0),
      helpful: () => ({op: 1}),
    })
    const live = await client.proveLeadsTo(queue, [], drained, {everystate: true, ms: 4000})
    expect(live.proven).toBe(false)
    expect(live.stuck).toBe('sat')
    expect(live.why).toMatch(/fair ring/)

    // 3. Nontermination loop off-thread via worker-side everystate lasso seeding + kernel checkRecur.
    const cycleLoop = loop('worker cycle')
      .inputs({pick: nat})
      .state({x: 1})
      .while(({x}) => x.gt(0))
      .assume(({pick}) => pick.atMost(4))
      .body(({x, pick}) => ({
        x: when(x.eq(1).and(pick.eq(3)), 2,
          when(x.eq(2).and(pick.eq(4)), 3,
            when(x.eq(3).and(pick.eq(2)), 2, 0))),
      }))
    const nt = await client.proveNeverEnds(cycleLoop, {everystate: true, ms: 4000})
    expect(nt.proven).toBe(true)
    expect(nt.checked).toBe(true)
    expect(nt.recur).toBeDefined()

    // 4. Raw partial JSONL log conformance off-thread against emitted statechart spec.
    const o = order()
    const rawLog = [
      JSON.stringify({state: {state: 'new'}}),
      JSON.stringify({state: {state: 'new'}}),
      JSON.stringify({action: 'ship', state: {state: 'active.shipped'}}),
      JSON.stringify({action: 'deliver', state: {state: 'delivered'}}),
    ].join('\n')
    const conf = await client.conformWithEverystate(o, {
      params: {tries: 2},
      trace: rawLog,
      hidden: 1,
      stutter: true,
      behavior: true,
    })
    expect(conf.ok).toBe(true)
    expect(conf.checked).toBe(4)

    // 5. Top-level *Async convenience APIs (both via worker client and via in-process createAsyncProver).
    const topCheck = await checkWithEverystateAsync(o, {worker: client, params: {tries: 1}, deadlock: false})
    expect(topCheck.ok).toBe(true)
    const inProc = createAsyncProver({everystateCheck: check, everystateConform: conform})
    const inProcConf = await conformWithEverystateAsync(o, {worker: inProc, params: {tries: 2}, trace: rawLog, hidden: 1, stutter: true})
    expect(inProcConf.ok).toBe(true)
    const quick = await proveMachineAsync(queue, [queue.law('waiting <= 2', ({waiting}) => waiting.atMost(2))])
    expect(quick.proven).toBe(true)
    expect((await checkDocumentAsync(toInterchange({kind: 'goals', goals: []}))).accepted).toBe(true)
  } finally {
    client.terminate()
    rmSync(workDir, {recursive: true, force: true})
  }
})

test('standalone single-binary CLI runs TS and Python checks from an isolated directory without node_modules', () => {
  const binPath = join(root, 'dist-cli', process.platform === 'win32' ? 'gdp-wired.exe' : 'gdp-wired')
  if (!existsSync(binPath)) {
    execFileSync('bun', ['scripts/build-cli.ts'], {cwd: root, stdio: 'pipe'})
  }
  const dir = mkdtempSync(join(tmpdir(), 'gdp-wired-standalone-test-'))
  try {
    // 1. --help works outside repo.
    const help = execFileSync(binPath, ['--help'], {cwd: dir, encoding: 'utf8'})
    expect(help).toContain('gdp-wired check')

    // 2. TypeScript file proved using bundled `typescript` (zero node_modules in `dir`).
    const tsFile = join(dir, 'budget.ts')
    writeFileSync(tsFile, [
      'export class Budget {',
      '  spent = 0;',
      '  // gdp: law spent stays within cap: spent <= cap',
      '  constructor(readonly cap: number) {',
      '    if (cap < 0) throw new Error("neg");',
      '  }',
      '  spend(amount: number) {',
      '    if (amount >= 0 && this.spent + amount <= this.cap) this.spent += amount;',
      '  }',
      '}',
      '',
    ].join('\n'))
    const tsOut = JSON.parse(execFileSync(binPath, ['check', tsFile, '--json'], {cwd: dir, encoding: 'utf8'})) as {
      exit: number,
      rules: {ok: boolean, laws: {verdict: string}[]}[],
    }
    expect(tsOut.exit).toBe(0)
    expect(tsOut.rules[0]!.ok).toBe(true)
    expect(tsOut.rules[0]!.laws[0]!.verdict).toBe('proven')

    // 3. Broken TypeScript rule exits 1 with verdict: 'broken'.
    const badTs = join(dir, 'broken.ts')
    writeFileSync(badTs, [
      'export class Broken {',
      '  spent = 0;',
      '  // gdp: law spent stays within cap: spent <= cap',
      '  constructor(readonly cap: number) { if (cap < 0) throw new Error("neg"); }',
      '  spend(amount: number) { if (amount >= 0) this.spent += amount; }',
      '}',
      '',
    ].join('\n'))
    let badExit = 0
    let badStdout = ''
    try {
      execFileSync(binPath, ['check', badTs, '--json'], {cwd: dir, encoding: 'utf8'})
    } catch (e) {
      const err = e as {status?: number, stdout?: string}
      badExit = err.status ?? -1
      badStdout = err.stdout ?? ''
    }
    expect(badExit).toBe(1)
    expect((JSON.parse(badStdout) as {rules: {laws: {verdict: string}[]}[]}).rules[0]!.laws[0]!.verdict).toBe('broken')

    // 4. Python file exercises embedded core/py/reader.py + core/py/harness.py materialization outside the repo.
    const pyFile = join(dir, 'budget.py')
    writeFileSync(pyFile, [
      'class Budget:',
      '    # gdp: law spent stays within cap: spent <= cap',
      '    def __init__(self, cap: int):',
      '        if cap < 0:',
      '            raise ValueError("neg")',
      '        self.cap = cap',
      '        self.spent = 0',
      '    def spend(self, amount: int) -> None:',
      '        if amount >= 0 and self.spent + amount <= self.cap:',
      '            self.spent += amount',
      '',
    ].join('\n'))
    let pyStdout = ''
    try {
      pyStdout = execFileSync(binPath, ['check', pyFile, '--json'], {cwd: dir, encoding: 'utf8'})
    } catch (e) {
      pyStdout = (e as {stdout?: string}).stdout ?? ''
    }
    const pyJson = JSON.parse(pyStdout) as {
      rules: {ok: boolean, checked: string, laws: {kernelProven?: boolean, verdict: string}[]}[],
    }
    expect(pyJson.rules[0]!.ok).toBe(true)
    expect(pyJson.rules[0]!.checked).toContain('checked against the code')
    expect(pyJson.rules[0]!.laws[0]!.kernelProven === true || pyJson.rules[0]!.laws[0]!.verdict === 'proven').toBe(true)
  } finally {
    rmSync(dir, {recursive: true, force: true})
  }
}, 60_000)
