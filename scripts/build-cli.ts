// Builds a single-binary standalone `gdp-wired` native executable (`bun build --compile`) bundling `core/cli.ts`,
// the prover, all language extractors (including `typescript`), and every runtime asset under `core/<lang>/*` so
// non-JS repos, CI jobs, and agents need no Node.js or `typescript` installation.
//
//   bun scripts/build-cli.ts [--outfile dist-cli/gdp-wired] [--target bun-linux-x64]
import {createHash} from 'node:crypto'
import {mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, statSync, writeFileSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {dirname, join, resolve} from 'node:path'
import {fileURLToPath} from 'node:url'

const root = resolve(import.meta.dir, '..')
const coreDir = join(root, 'core')

const argValue = (flag: string): string | undefined => {
  const i = process.argv.indexOf(flag)
  return i >= 0 ? process.argv[i + 1] : undefined
}
const outfile = resolve(root, argValue('--outfile') ?? join('dist-cli', process.platform === 'win32' ? 'gdp-wired.exe' : 'gdp-wired'))
const target = argValue('--target')

// Print trusted kernel git blob ids (same integrity convention as interchange/build.ts).
const trusted = ['kernel/kernel.ts', 'kernel/cyclic.ts', 'core/check.ts']
const blob = (f: string) => { const b = readFileSync(join(root, f)); return createHash('sha1').update(`blob ${b.length}\0`).update(b).digest('hex') }
for (const f of trusted) {
  const disk = blob(f)
  let committed: string | undefined
  try {
    const r = Bun.spawnSync(['git', 'rev-parse', `HEAD:${f}`], {cwd: root, stdout: 'pipe', stderr: 'pipe'})
    if (r.exitCode === 0) committed = r.stdout.toString().trim()
  } catch { /* no git */ }
  console.log(`${f}: ${disk}${committed === undefined ? ' (no git)' : disk === committed ? ' (as committed)' : ` CHANGED (committed ${committed})`}`)
  if (committed !== undefined && disk !== committed) process.exit(1)
}

// Collect all runtime assets under core/<lang>/* (excluding test fixture folders and compiled artifacts).
const assetList = readdirSync(coreDir, {withFileTypes: true})
  .filter(d => d.isDirectory() && d.name !== 'orm-fixtures' && d.name !== 'reader-fixtures')
  .flatMap(d => readdirSync(join(coreDir, d.name), {recursive: true, encoding: 'utf8'}).map(f => `${d.name}/${f}`))
  .filter(f => !/(^|\/)(examples|generated|target|\.build|__pycache__|node_modules)(\/|$)|\.ts$|\.class$|(^|\/)\.(gitignore|npmignore)$/.test(f) && statSync(join(coreDir, f)).isFile())
  .sort()

const assets: Record<string, string> = {}
const hasher = createHash('sha256')
for (const rel of assetList) {
  const content = readFileSync(join(coreDir, rel), 'utf8')
  assets[rel] = content
  hasher.update(rel).update('\0').update(content).update('\0')
}
const assetHash = hasher.digest('hex').slice(0, 12)

const pkg = JSON.parse(readFileSync(join(root, 'package.json'), 'utf8')) as {version: string}
const work = mkdtempSync(join(tmpdir(), 'gdp-wired-cli-build-'))
try {
  const initFile = join(work, 'init-standalone.ts')
  writeFileSync(initFile, '(globalThis as {__GDP_WIRED_STANDALONE__?: boolean}).__GDP_WIRED_STANDALONE__ = true\n')
  const entry = join(work, 'standalone-cli.ts')
  const extractStepPath = join(root, 'core', 'extract-step.ts')
  const cliPath = join(root, 'core', 'cli.ts')
  const tsPath = fileURLToPath(import.meta.resolve('typescript'))
  writeFileSync(entry, [
    '// Auto-generated standalone CLI entrypoint by scripts/build-cli.ts',
    `import ${JSON.stringify(initFile)}`,
    `import ts from ${JSON.stringify(tsPath)}`,
    `import {registerEmbeddedAssets} from ${JSON.stringify(extractStepPath)}`,
    `import {runCli} from ${JSON.stringify(cliPath)}`,
    '(globalThis as {__GDP_WIRED_TS__?: typeof ts}).__GDP_WIRED_TS__ = ts',
    `const ASSETS: Record<string, string> = ${JSON.stringify(assets)}`,
    `registerEmbeddedAssets(ASSETS, ${JSON.stringify(`${pkg.version}-${assetHash}`)})`,
    'runCli(process.argv.slice(2))',
    '',
  ].join('\n'))

  mkdirSync(dirname(outfile), {recursive: true})
  const cmd = ['bun', 'build', '--compile', entry, '--outfile', outfile, ...(target ? ['--target', target] : [])]
  const res = Bun.spawnSync(cmd, {cwd: root, stdout: 'pipe', stderr: 'pipe'})
  if (res.exitCode !== 0) {
    console.error(res.stderr.toString() || res.stdout.toString())
    process.exit(res.exitCode ?? 1)
  }
  const sizeMb = (statSync(outfile).size / (1024 * 1024)).toFixed(1)
  console.log(`standalone CLI: ${outfile} (${sizeMb} MB, ${assetList.length} embedded assets, hash ${assetHash})`)
} finally {
  rmSync(work, {recursive: true, force: true})
}
