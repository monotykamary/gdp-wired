// Builds a single-binary Bun 1.5 AOT-compiled `gdp-wired-agent-consult` native executable (data-only stdio MCP
// server + self-spawned isolated worker, ~40ms cold start, zero JIT, eval/new Function strictly disabled).
//
//   bun scripts/build-agent-consult.ts [--outfile dist-cli/gdp-wired-agent-consult] [--target bun-linux-x64] [--explain]
import {createHash} from 'node:crypto'
import {mkdirSync, readFileSync, statSync} from 'node:fs'
import {dirname, join, resolve} from 'node:path'

const root = resolve(import.meta.dir, '..')
const argValue = (flag: string): string | undefined => {
  const i = process.argv.indexOf(flag)
  return i >= 0 ? process.argv[i + 1] : undefined
}
const outfile = resolve(
  root,
  argValue('--outfile') ?? join('dist-cli', process.platform === 'win32' ? 'gdp-wired-agent-consult.exe' : 'gdp-wired-agent-consult'),
)
const target = argValue('--target')
const explain = process.argv.includes('--explain')

// Print trusted kernel git blob ids (same integrity convention as interchange/build.ts and scripts/build-cli.ts).
const trusted = ['kernel/kernel.ts', 'kernel/cyclic.ts', 'core/check.ts']
const blob = (f: string) => {
  const b = readFileSync(join(root, f))
  return createHash('sha1').update(`blob ${b.length}\0`).update(b).digest('hex')
}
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

mkdirSync(dirname(outfile), {recursive: true})
const entry = join(root, 'core', 'agent-consult', 'aot-cli.ts')
const cmd = [
  process.execPath,
  'compile',
  '--trim',
  '--disallow-code-generation-from-strings=strict',
  entry,
  '--outfile',
  outfile,
  ...(target ? ['--target', target] : []),
  ...(explain ? ['--explain'] : []),
]
const res = Bun.spawnSync(cmd, {cwd: root, stdout: 'inherit', stderr: 'inherit'})
if (res.exitCode !== 0) process.exit(res.exitCode ?? 1)
const sizeMb = (statSync(outfile).size / (1024 * 1024)).toFixed(1)
console.log(`agent-consult AOT binary: ${outfile} (${sizeMb} MB)`)
