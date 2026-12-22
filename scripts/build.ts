// The npm build: the library's six modules to dist/ as JS with declarations. tsc rewrites the `.ts` imports of the JS
// to `.js` but leaves them in the declarations, so they are rewritten here too.
import {copyFileSync, mkdirSync, readFileSync, readdirSync, rmSync, statSync, writeFileSync} from 'node:fs'
import {dirname, join} from 'node:path'
import {leanLibraries} from '../lean-kernel/lean-aggregate/assets.ts'

const root = join(import.meta.dir, '..'), dist = join(root, 'dist')
rmSync(dist, {recursive: true, force: true})
const tsc = Bun.spawnSync(['bunx', 'tsc', '-p', 'tsconfig.build.json'], {cwd: root, stdout: 'inherit', stderr: 'inherit'})
if (tsc.exitCode !== 0) process.exit(tsc.exitCode ?? 1)
copyFileSync(join(root, 'vendor/handwired/LICENSE'), join(dist, 'vendor/handwired/LICENSE'))
for (const f of readdirSync(dist, {recursive: true, encoding: 'utf8'}).filter(f => f.endsWith('.d.ts'))) {
  const path = join(dist, f), text = readFileSync(path, 'utf8')
  writeFileSync(path, text.replace(/(from '\.{1,2}\/[^']+)\.ts'/g, "$1.js'"))
}
// The files the front ends run beside their modules (core/<lang>/: readers, harnesses, the Solidity replay's contracts;
// python3, ruby, elixir, cargo, swift, go, javac or solc needed only where one is called), every one, as core/ holds
// them: TypeScript is compiled above, examples and build output stay behind (core/exports.test.ts checks the tarball).
const runtimeAssets = (core: string): string[] => readdirSync(core, {withFileTypes: true}).filter(d => d.isDirectory())
  .flatMap(d => readdirSync(join(core, d.name), {recursive: true, encoding: 'utf8'}).map(f => `${d.name}/${f}`))
  .filter(f => !/(^|\/)(examples|generated|target|\.build|__pycache__|node_modules)(\/|$)|\.ts$|\.class$|(^|\/)\.(gitignore|npmignore)$/.test(f) && statSync(join(core, f)).isFile())
for (const f of runtimeAssets(join(root, 'core'))) {
  mkdirSync(dirname(join(dist, 'core', f)), {recursive: true})
  copyFileSync(join(root, 'core', f), join(dist, 'core', f))
}
// The experimental source checker emits proofs importing this standalone Lean library.
for (const name of ['Square', 'Pipeline', 'Lowering']) {
  const src = join('research', 'polyregular', name + '.lean')
  copyFileSync(join(root, src), join(dist, src))
}
// The opt-in aggregate entry compiles these .lean sources itself when invoked.
for (const f of new Set(Object.values(leanLibraries).flat())) {
  const src = join('lean-kernel', 'lean-aggregate', f), dst = join(dist, src)
  mkdirSync(dirname(dst), {recursive: true})
  copyFileSync(join(root, src), dst)
}
const left = readdirSync(dist, {recursive: true, encoding: 'utf8'}).filter(f => /\.(js|d\.ts)$/.test(f) && /from ['"]\.{1,2}\/[^'"]+\.ts['"]/.test(readFileSync(join(dist, f), 'utf8')))
if (left.length) throw new Error(`.ts imports left in ${left.join(', ')}`)
const browser = Bun.spawnSync(['bun', 'scripts/build-browser.ts'], {cwd: root, stdout: 'inherit', stderr: 'inherit'})
if (browser.exitCode !== 0) process.exit(browser.exitCode ?? 1)
console.log(`dist: ${readdirSync(dist, {recursive: true}).length} entries`)
