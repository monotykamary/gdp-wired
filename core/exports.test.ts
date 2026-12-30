// Every front end as a user imports it: each one's subpath in package.json's exports, its types and its module built
// from a file the build compiles, the files it runs beside it copied by the build, and its function there. Imported
// through the package's own name where it is built (dist/), else from the source each export is built from.
import {expect, test} from 'bun:test'
import {execFileSync} from 'node:child_process'
import {existsSync, readFileSync, readdirSync, statSync} from 'node:fs'

const root = new URL('../', import.meta.url).pathname
const pkg = JSON.parse(readFileSync(`${root}package.json`, 'utf8')) as {name: string, bin?: Record<string, string>, exports: Record<string, {types: string, default: string}>, files: string[]}
const build = JSON.parse(readFileSync(`${root}tsconfig.build.json`, 'utf8')) as {files: string[]}
// The front ends: the subpath, the function a user calls, and the files it runs beside its module (copied by the build).
const FRONT: [string, string, string[]][] = [
  ['./extract', 'extract', []], ['./extract', 'extractXState', []], ['./effect', 'extractEffect', []],
  ['./extract-py', 'extractPython', ['py/reader.py', 'py/harness.py']], ['./extract-rb', 'extractRuby', ['rb/reader.rb', 'rb/harness.rb']],
  ['./extract-ex', 'extractElixir', ['ex/reader.exs', 'ex/harness.exs', 'ex/json.exs']], ['./extract-rs', 'extractRust', ['rs/Cargo.toml', 'rs/src/main.rs']],
  ['./extract-c', 'extractC', []], ['./extract-cpp', 'extractCpp', []], ['./extract-java', 'extractJava', ['jvm/JavaReader.java', 'jvm/Harness.java']],
  ['./extract-kotlin', 'extractKotlin', ['jvm/KtReader.java']], ['./extract-go', 'extractGo', ['go/go.mod', 'go/reader.go']],
  ['./extract-swift', 'extractSwift', ['swift/Package.swift', 'swift/Sources/gdp-swiftreader/main.swift', 'swift/Harness.swift', 'swift/Main.swift']],
  ['./extract-sol', 'extractSolidity', ['sol/harness.py', 'sol/Replay.sol']],
]
const built = existsSync(`${root}dist/core/dsl.js`)
// The files a front end runs beside its module, as the build copies them (scripts/build.ts): every file under a
// directory of core/ but TypeScript, examples and build output.
const runtimeAssets = (): string[] => readdirSync(`${root}core`, {withFileTypes: true}).filter(d => d.isDirectory())
  .flatMap(d => readdirSync(`${root}core/${d.name}`, {recursive: true, encoding: 'utf8'}).map(f => `${d.name}/${f}`))
  .filter(f => !/(^|\/)(examples|generated|target|\.build|__pycache__|node_modules)(\/|$)|\.ts$|\.class$|(^|\/)\.(gitignore|npmignore)$/.test(f) && statSync(`${root}core/${f}`).isFile())
// The assets the code names: asset('<dir>/<file>'), and each helper's (here('<file>') where here = f => asset(`<dir>/${f}`)).
const referenced = (): string[] => readdirSync(`${root}core`).filter(f => f.endsWith('.ts') && !f.endsWith('.test.ts')).flatMap(f => {
  const text = readFileSync(`${root}core/${f}`, 'utf8'), out = [...text.matchAll(/\basset\('([^']+)'\)/g)].map(m => m[1]!)
  for (const [, fn, dir] of text.matchAll(/const (\w+) = \(f: string\)(?:: string)? => [^\n]*asset\(`(\w+)\/\$\{f\}`\)/g)) out.push(...[...text.matchAll(new RegExp(`\\b${fn}\\('([^']+)'\\)`, 'g'))].map(m => `${dir}/${m[1]}`))
  return out
})

for (const [sub, fn, beside] of FRONT) {
  test(`${sub}: exported, typed, built and its ${fn} there, with proveRule`, async () => {
    const e = pkg.exports[sub]
    expect(e).toBeDefined()
    const src = e!.default.replace(/^\.\/dist\//, '').replace(/\.js$/, '.ts')
    expect(e!.types).toBe(e!.default.replace(/\.js$/, '.d.ts'))
    expect(build.files).toContain(src)
    for (const f of beside) {
      expect(existsSync(`${root}core/${f}`)).toBe(true)
      expect(runtimeAssets()).toContain(f)
      if (built) expect(existsSync(`${root}dist/core/${f}`)).toBe(true)
    }
    const mod = await import(built ? `${pkg.name}/${sub.slice(2)}` : `${root}${src}`) as Record<string, unknown>
    expect(typeof mod[fn]).toBe('function')
    // (one import: the rule read is proven and minimized from the same module)
    expect(typeof mod.proveRule).toBe('function')
    expect(typeof mod.minimizeRun).toBe('function')
    expect(typeof mod.minimizeRunDetailed).toBe('function')
  })
}

test('standalone mode ships through the existing extract public subpath', async () => {
  const mod: typeof import('./extract.ts') = await import(built ? `${pkg.name}/extract` : `${root}core/extract.ts`)
  const x = mod.extract('export function decide(x: boolean | undefined) { return x; }', {entry: 'decide', mode: 'standalone', check: {runs: 2, depth: 2, states: 2, probes: false}})
  expect(x.ok).toBe(true)
  expect(x.model?.standalone).toBe(true)
  expect(x.names?.find(n => n.role === 'result')?.none).toBeDefined()
  if (built) expect(existsSync(`${root}dist/core/extract-standalone.js`)).toBe(true)
})

test('CI package posture: no required library runtime dependencies or install hooks; provenance stays enabled', () => {
  const manifest = JSON.parse(readFileSync(`${root}package.json`, 'utf8')) as {dependencies?: object, optionalDependencies?: object, scripts: Record<string, string>}
  expect(Object.keys(manifest.dependencies ?? {})).toEqual([])
  expect(Object.keys(manifest.optionalDependencies ?? {})).toEqual(['webgpu'])
  for (const hook of ['preinstall', 'install', 'postinstall', 'prepare']) expect(manifest.scripts[hook]).toBeUndefined()
  const publish = readFileSync(`${root}.github/workflows/publish.yml`, 'utf8')
  expect(publish).toContain('id-token: write')
  expect(publish).toContain('npm publish "$tarball" --access public --provenance')
  expect(publish).toContain('git tag -a "${tag}"')
  expect(publish).toContain('git push origin "refs/tags/${tag}"')
})

test('mutation runner: separate public subpath with no runtime dependencies', async () => {
  const e = pkg.exports['./mutate']!
  expect(e.types).toBe('./dist/core/mutate.d.ts')
  expect(build.files).toContain('core/mutate.ts')
  const mod = await import(built ? `${pkg.name}/mutate` : `${root}core/mutate.ts`) as Record<string, unknown>
  expect(typeof mod.checkMutations).toBe('function')
  expect(typeof mod.deriveDecisionMutants).toBe('function')
})

test('run minimization: exported from root and ./minimize subpath', async () => {
  const e = pkg.exports['./minimize']!
  expect(e.types).toBe('./dist/core/minimize.d.ts')
  expect(build.files).toContain('core/minimize.ts')
  for (const [sub, src] of [['', 'core/dsl.ts'], ['/minimize', 'core/minimize.ts']] as const) {
    const mod = await import(built ? `${pkg.name}${sub}` : `${root}${src}`) as Record<string, unknown>
    expect(typeof mod.minimizeRun).toBe('function')
    expect(typeof mod.minimizeRunDetailed).toBe('function')
  }
})

test('source emit: exported from root and ./emit subpath with no runtime dependencies', async () => {
  const e = pkg.exports['./emit']!
  expect(e.types).toBe('./dist/core/emit.d.ts')
  expect(build.files).toContain('core/emit.ts')
  expect(build.files).toContain('core/emit-cli.ts')
  for (const [sub, src] of [['', 'core/dsl.ts'], ['/emit', 'core/emit.ts']] as const) {
    const mod = await import(built ? `${pkg.name}${sub}` : `${root}${src}`) as Record<string, unknown>
    expect(typeof mod.emitRule).toBe('function')
    expect(typeof mod.emitFun).toBe('function')
    expect(typeof mod.emitRatRule).toBe('function')
    expect(typeof mod.emitChart).toBe('function')
    expect(typeof mod.machineDigest).toBe('function')
    expect(typeof mod.GDP_WIRED_VERSION).toBe('string')
  }
})

test('Effect Schema: public typed frontend stays on the existing optional Effect subpath', async () => {
  const mod = await import(built ? `${pkg.name}/effect` : `${root}core/effect.ts`)
  expect(typeof mod.fromSchema).toBe('function')
  expect(typeof mod.SchemaKind).toBe('function')
  expect(typeof mod.SchemaError).toBe('function')
  if (built) {
    expect(existsSync(`${root}dist/core/effect-schema.js`)).toBe(true)
    const declarations = readFileSync(`${root}dist/core/effect-schema.d.ts`, 'utf8')
    expect(declarations).not.toMatch(/from ['"]effect(?:\/[^'"]*)?['"]/)
    expect(declarations).not.toContain('Kind<any>')
  }
})

test('Effect Workflow: public subpath and ./effect re-exports ship with zero Effect or @effect/workflow imports', async () => {
  const e = pkg.exports['./effect-workflow']!
  expect(e.types).toBe('./dist/core/effect-workflow.d.ts')
  expect(build.files).toContain('core/effect-workflow.ts')
  for (const [sub, src] of [['/effect-workflow', 'core/effect-workflow.ts'], ['/effect', 'core/effect.ts']] as const) {
    const mod = await import(built ? `${pkg.name}${sub}` : `${root}${src}`) as Record<string, unknown>
    for (const fn of [
      'workflowRule', 'extractWorkflow', 'proveWorkflow', 'proveCrashReplayEquivalence',
      'proveWorkflowLiveness', 'proveWorkflowMigration', 'checkWorkflowJournalCompatibility',
      'workflowConforms', 'auditWorkflowDeterminism', 'auditWorkflowSourceDeterminism',
      'inspectWorkflowSource', 'createWorkflowShield', 'shieldedActivity', 'gatedActivity',
      'memoryShieldStore', 'WorkflowShieldDenied', 'isWorkflowShieldDenied',
    ]) {
      expect(typeof mod[fn]).toBe('function')
    }
  }
  if (built) {
    for (const file of ['effect-workflow.d.ts', 'effect-workflow-audit.d.ts', 'effect-workflow-gate.d.ts']) {
      expect(existsSync(`${root}dist/core/${file}`)).toBe(true)
      const dts = readFileSync(`${root}dist/core/${file}`, 'utf8')
      expect(dts).not.toMatch(/from ['"](?:effect|@effect\/workflow)(?:\/[^'"]*)?['"]/)
    }
  }
})

test('xstate: public subpath exports MBT and v5 action helpers without xstate type imports', async () => {
  const e = pkg.exports['./xstate']!
  expect(e.types).toBe('./dist/core/xstate.d.ts')
  expect(build.files).toContain('core/xstate.ts')
  const mod = await import(built ? `${pkg.name}/xstate` : `${root}core/xstate.ts`) as Record<string, unknown>
  for (const fn of ['fromXState', 'conforms', 'eventsOf', 'toLogic', 'runToEvents', 'serializeState', 'assignAction', 'raiseAction', 'ifAction', 'enqueueAction']) expect(typeof mod[fn]).toBe('function')
  if (built) {
    const declarations = readFileSync(`${root}dist/core/xstate.d.ts`, 'utf8')
    expect(declarations).not.toMatch(/from ['"](?:xstate|@xstate\/graph)(?:\/[^'"]*)?['"]/)
  }
})

test('offline trace conformance: separate public subpath with no runtime dependencies', async () => {
  const e = pkg.exports['./trace']!
  expect(e.types).toBe('./dist/core/trace.d.ts')
  expect(build.files).toContain('core/trace.ts')
  const mod = await import(built ? `${pkg.name}/trace` : `${root}core/trace.ts`) as Record<string, unknown>
  expect(typeof mod.conformTrace).toBe('function')
  expect(typeof mod.parseTraceJsonl).toBe('function')
  expect(typeof mod.formatTraceResult).toBe('function')
})

test('security templates: public subpath, declarations and both builders', async () => {
  const e = pkg.exports['./security']!
  expect(e.types).toBe('./dist/core/security.d.ts')
  expect(build.files).toContain('core/security.ts')
  const mod = await import(built ? `${pkg.name}/security` : `${root}core/security.ts`)
  expect(typeof mod.securityLaws).toBe('function')
  expect(typeof mod.securityTemplates).toBe('function')
})

test('TLA+ / Everystate integration: public subpath, declarations and zero everystate imports', async () => {
  const e = pkg.exports['./tla']!
  expect(e.types).toBe('./dist/core/tla.d.ts')
  expect(build.files).toContain('core/tla.ts')
  const mod = await import(built ? `${pkg.name}/tla` : `${root}core/tla.ts`) as Record<string, unknown>
  for (const fn of [
    'toTla', 'traceToObservations', 'traceToJsonl', 'encodePartialObservation',
    'checkWithEverystate', 'checkWithTlaTs', 'conformWithEverystate', 'conformLogWithEverystate', 'createTraceRecorder',
    'replayEverystateTrace', 'replayTlaTsTrace', 'falsifyWithEverystate', 'falsifyMachineWithEverystate',
    'findLassoWithEverystate', 'findLoopLassoWithEverystate',
    'sampleStatesWithEverystate', 'vetCandidatesWithEverystate',
  ]) expect(typeof mod[fn]).toBe('function')
  if (built) {
    for (const dts of ['tla', 'dsl', 'chart', 'infer', 'counts', 'live', 'nonterm', 'browser', 'worker']) {
      const declarations = readFileSync(`${root}dist/core/${dts}.d.ts`, 'utf8')
      expect(declarations).not.toMatch(/from ['"]everystate(?:\/[^'"]*)?['"]/)
    }
  }
})

test('Browser & Web Worker core bundles: exported, pure zero-dep, no node: imports or unguarded process access', async () => {
  const b = pkg.exports['./browser']!
  const w = pkg.exports['./worker']!
  const bw = pkg.exports['./browser-worker']!
  expect(b.default).toBe('./dist/browser/gdp-wired.js')
  expect(b.types).toBe('./dist/core/browser.d.ts')
  expect(w.default).toBe('./dist/core/worker.js')
  expect(w.types).toBe('./dist/core/worker.d.ts')
  expect(bw.default).toBe('./dist/browser/gdp-wired-worker.js')
  expect(bw.types).toBe('./dist/core/worker-entry.d.ts')
  for (const f of ['core/browser.ts', 'core/worker.ts', 'core/worker-entry.ts']) expect(build.files).toContain(f)
  const bmod = await import(built ? `${pkg.name}/browser` : `${root}core/browser.ts`) as Record<string, unknown>
  for (const fn of ['rule', 'chart', 'proveRule', 'inferLaws', 'toTla', 'checkDocument', 'createWorkerClient', 'attachWorker', 'proveMachineAsync']) {
    expect(typeof bmod[fn]).toBe('function')
  }
  const wmod = await import(built ? `${pkg.name}/worker` : `${root}core/worker.ts`) as Record<string, unknown>
  for (const fn of ['attachWorker', 'createWorkerClient', 'createAsyncProver', 'handleWorkerRequest', 'proveMachineAsync', 'checkWithEverystateAsync']) {
    expect(typeof wmod[fn]).toBe('function')
  }
  if (built) {
    const {verifyBrowserPurity} = await import('../scripts/build-browser.ts')
    for (const name of ['gdp-wired.js', 'gdp-wired-worker.js']) {
      const text = readFileSync(`${root}dist/browser/${name}`, 'utf8')
      expect(verifyBrowserPurity(name, text)).toEqual([])
    }
  }
})

test('lift: product subpath ships its data-only generator and axiom audit', async () => {
  const e = pkg.exports['./lift']!
  expect(e.types).toBe('./dist/lean-kernel/lift.d.ts')
  expect(build.files).toContain('lean-kernel/lift.ts')
  const mod = await import(built ? `${pkg.name}/lift` : `${root}lean-kernel/lift.ts`) as Record<string, unknown>
  for (const name of ['lift', 'emitGenericLift', 'auditLiftLog']) expect(typeof mod[name]).toBe('function')
})

test('lean-handoff & assumption ledger: public subpaths ship pure emitters, verifier, and ledger builders', async () => {
  const e = pkg.exports['./lean-handoff']!
  expect(e.types).toBe('./dist/lean-kernel/handoff.d.ts')
  expect(build.files).toContain('lean-kernel/handoff.ts')
  const handoff = await import(built ? `${pkg.name}/lean-handoff` : `${root}lean-kernel/handoff.ts`) as Record<string, unknown>
  for (const name of ['verifyFactProof', 'emitFactObligation', 'auditHandoffAxioms', 'specSha256', 'stripHandoffImports']) {
    expect(typeof handoff[name]).toBe('function')
  }
  const lean = await import(built ? `${pkg.name}/lean` : `${root}lean-kernel/emit.ts`) as Record<string, unknown>
  for (const name of ['emitFactObligation', 'auditHandoffAxioms', 'stripHandoffImports', 'machineAssumptions', 'ruleOutAssumptions']) {
    expect(typeof lean[name]).toBe('function')
  }
  const rootMod = await import(built ? pkg.name : `${root}core/dsl.ts`) as Record<string, unknown>
  for (const name of ['machineAssumptions', 'ruleOutAssumptions']) expect(typeof rootMod[name]).toBe('function')
})

test('gdp-wired-cli: gdp-wired\'s CLI with TypeScript beside it, at gdp-wired\'s own version (they release together)', async () => {
  const cli = JSON.parse(readFileSync(`${root}packages/cli/package.json`, 'utf8')) as {name: string, version: string, bin: Record<string, string>, dependencies: Record<string, string>}
  expect(cli.name).toBe('gdp-wired-cli')
  expect(cli.version).toBe((pkg as unknown as {version: string}).version)
  expect(cli.dependencies['gdp-wired']).toBe(cli.version)
  expect(cli.dependencies.typescript).toBeDefined()
  expect(readFileSync(`${root}packages/cli/${cli.bin['gdp-wired-cli']}`, 'utf8')).toContain("from 'gdp-wired/cli'")
  const mod = await import(built ? `${pkg.name}/cli` : `${root}core/cli.ts`) as Record<string, unknown>
  expect(typeof mod.main).toBe('function')
})

test('the CLI is the package\'s bin, built from a file the build compiles', () => {
  expect(pkg.bin?.['gdp-wired']).toBe('dist/core/cli.js')
  expect(build.files).toContain('core/cli.ts')
  expect(readFileSync(`${root}core/cli.ts`, 'utf8').startsWith('#!/usr/bin/env node\n')).toBe(true)
  if (built) expect(readFileSync(`${root}dist/core/cli.js`, 'utf8').startsWith('#!/usr/bin/env node\n')).toBe(true)
})

test('the standalone checker is the package\'s second bin, and its reader and checker `gdp-wired/interchange`', async () => {
  expect(pkg.bin?.['gdp-wired-check']).toBe('dist/interchange/cli.js')
  expect(build.files).toContain('interchange/cli.ts')
  expect(readFileSync(`${root}interchange/cli.ts`, 'utf8').startsWith('#!/usr/bin/env node\n')).toBe(true)
  if (built) expect(readFileSync(`${root}dist/interchange/cli.js`, 'utf8').startsWith('#!/usr/bin/env node\n')).toBe(true)
  const e = pkg.exports['./interchange']!
  expect(e.default).toBe('./dist/interchange/check.js')
  const mod = await import(built ? `${pkg.name}/interchange` : `${root}interchange/check.ts`) as Record<string, unknown>
  for (const fn of ['checkDocument', 'goalsOf', 'toInterchange', 'fromInterchange']) expect(typeof mod[fn]).toBe('function')
})

test('TypeScript workflow subpaths (synth, shield, evolve, contracts, tables, keyed-live, quorum, inspect) are exported, built, and re-exported from root', async () => {
  const expected: [string, string[]][] = [
    ['./synth', ['synthesizeGuard', 'repairRule', 'synthesizeMachineGuard']],
    ['./shield', ['createShield', 'redTeam', 'serializeShieldState', 'deserializeShieldState']],
    ['./evolve', ['diffRules', 'proveMigration']],
    ['./contracts', ['contract', 'proveContract', 'proveWithContracts']],
    ['./tables', ['table', 'sumBy', 'countBy', 'relationalRule']],
    ['./keyed-live', ['leadsToForAll', 'proveLeadsToForAll']],
    ['./quorum', ['quorum', 'quorumTheory', 'proveQuorumPigeonhole']],
    ['./inspect', ['auditRule', 'auditMachine', 'boundsOf', 'boundsOfMachine']],
    ['./conflicts', ['checkConflicts', 'checkMachineConflicts']],
  ]
  const rootMod = await import(built ? pkg.name : `${root}core/dsl.ts`) as Record<string, unknown>
  for (const [sub, fns] of expected) {
    const e = pkg.exports[sub]!
    expect(e).toBeDefined()
    const src = e.default.replace(/^\.\/dist\//, '').replace(/\.js$/, '.ts')
    expect(e.types).toBe(e.default.replace(/\.js$/, '.d.ts'))
    expect(build.files).toContain(src)
    const mod = await import(built ? `${pkg.name}/${sub.slice(2)}` : `${root}${src}`) as Record<string, unknown>
    for (const fn of fns) {
      expect(mod[fn]).toBeDefined()
      expect(rootMod[fn]).toBeDefined()
    }
  }
})

test('ordinary-function verification, transitive TS effects, and incremental proof cache subpaths are exported and built', async () => {
  const expected: [string, string[]][] = [
    ['./ts-effects', ['analyzeTsEffects', 'analyzeTsSourceEffects', 'EFFECT_KINDS']],
    ['./ts-fn-verify', ['verifyTsFunctions', 'verifyTsSource', 'tryFastDischargeGoal', 'proveGoalFast', 'extractTsFnMetadata']],
    ['./proof-cache', ['ProofCache', 'computeInvalidation', 'verifyTsProject', 'loadProofCache', 'saveProofCache', 'hashGoal']],
  ]
  for (const [sub, fns] of expected) {
    const e = pkg.exports[sub]!
    expect(e).toBeDefined()
    const src = e.default.replace(/^\.\/dist\//, '').replace(/\.js$/, '.ts')
    expect(e.types).toBe(e.default.replace(/\.js$/, '.d.ts'))
    expect(build.files).toContain(src)
    const mod = await import(built ? `${pkg.name}/${sub.slice(2)}` : `${root}${src}`) as Record<string, unknown>
    for (const fn of fns) expect(mod[fn]).toBeDefined()
  }
  expect(build.files).toContain('core/fn-cli.ts')
})

// The tarball as npm packs it (built first where dist/ isn't): every export's module and types, the bin, and every
// file a front end runs beside its module, for every language (its reader, its harness, Solidity's replay contracts),
// each one the code names too. (0.43.0's lacked sol/harness.py and Replay.sol: a .sol check waited forever.)
test('the packed tarball holds every export, the bin and every runtime asset the code references', async () => {
  if (!existsSync(`${root}dist/core/dsl.js`)) execFileSync('bun', ['scripts/build.ts'], {cwd: root, stdio: 'ignore'})
  const pack = (dir: string) => new Set((JSON.parse(execFileSync('npm', ['pack', '--dry-run', '--json', '--ignore-scripts'], {cwd: dir, encoding: 'utf8', stdio: ['ignore', 'pipe', 'ignore']})) as {files: {path: string}[]}[])[0]!.files.map(f => f.path))
  const files = pack(root)
  const missing = (want: string[]) => want.filter(f => !files.has(f))
  expect(missing(Object.values(pkg.exports).filter(e => typeof e === 'object').flatMap(e => [e.default, e.types].map(p => p.replace(/^\.\//, ''))))).toEqual([])
  expect(missing(Object.values(pkg.bin ?? {}))).toEqual([])
  expect(missing(['dist/core/gpu-search.js', 'dist/vendor/handwired/LICENSE',
    'dist/vendor/handwired/src/json-search/gpu/host.js', 'dist/research/hw/compile.js'])).toEqual([])
  expect(missing(['dist/core/agent-consult.js','dist/core/agent-consult.d.ts',
    'dist/core/agent-consult/cli.js','dist/core/agent-consult/worker.js',
    'dist/core/agent-consult/session.js','dist/core/agent-consult/protocol.js',
    'dist/core/agent-consult/service.js','docs/agent-consult.md','examples/agent-consult.json'])).toEqual([])
  const {leanLibraries} = await import('../lean-kernel/lean-aggregate/assets.ts')
  const leanFiles = [...new Set(Object.values(leanLibraries).flat())].map(f =>
    f.startsWith('../') ? `dist/lean-kernel/${f.slice(3)}` : `dist/lean-kernel/lean-aggregate/${f.slice(2)}`)
  expect(missing(['docs/polyregular.md', 'dist/research/polyregular/source-cli.js',
    ...['Square', 'Pipeline', 'Lowering'].map(m => 'dist/research/polyregular/' + m + '.lean')])).toEqual([])
  expect(missing(['docs/lean-aggregate.md', 'docs/minimize.md', 'docs/xstate.md', 'dist/lean-kernel/lean-aggregate/worker.js', ...leanFiles])).toEqual([])
  const assets = runtimeAssets()
  for (const dir of ['py', 'rb', 'ex', 'jvm', 'rs', 'go', 'swift', 'sol']) expect(assets.some(f => f.startsWith(`${dir}/`))).toBe(true)
  expect(missing(assets.map(f => `dist/core/${f}`))).toEqual([])
  const named = referenced()
  expect(named).toContain('sol/harness.py')
  expect(named).toContain('sol/Replay.sol')
  expect(named).toContain('py/harness.py')
  expect(named.filter(f => !(f.endsWith('/') ? [...files].some(p => p.startsWith(`dist/core/${f}`)) : files.has(`dist/core/${f}`)))).toEqual([])
  const cli = pack(`${root}packages/cli`)
  expect([...cli].filter(f => f !== 'package.json').sort()).toEqual(['README.md', 'bin.js'])
}, 300_000)

// A check never waits on a harness that can't start: a missing asset is a clear error, and a harness that exits before
// it answers is reported, not waited for.
test('a missing asset is a clear error; a harness that exits before it answers is reported, not waited on', async () => {
  const {asset, checkStep} = await import('./extract-step.ts')
  expect(asset('sol/harness.py')).toMatch(/core\/sol\/harness\.py$/)
  expect(() => asset('sol/missing.py')).toThrow(/gdp-wired's sol\/missing\.py is missing from its install .*reinstall gdp-wired/)
  const read = {model: {state: [], inputs: [], params: [], outputs: [], maps: [], events: []}, leaves: [], ctor: [], answers: [], kept: false, arms: [], stores: {}, ints: {}, args: {}, results: {}} as never
  const t0 = Date.now()
  const ev = checkStep({cmd: 'sh', args: ['-c', 'exit 3'], hello: {}}, read, {} as never, {} as never, {})
  expect(ev.mismatch).toMatch(/the harness exited \(status 3\) before it answered/)
  expect(Date.now() - t0).toBeLessThan(20_000)
}, 60_000)
