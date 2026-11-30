// Builds and statically verifies the pure zero-dep Browser / Web Worker ESM bundles:
//   - dist/browser/gdp-wired.js        (from core/browser.ts)
//   - dist/browser/gdp-wired-worker.js (from core/worker-entry.ts)
//
// Fails the build if either bundle contains any `node:` import, any unguarded `process.` read, any `require(...)`
// call, or any external import from `everystate` or `typescript`.
//   bun scripts/build-browser.ts
import {mkdirSync, readFileSync} from 'node:fs'
import {join, resolve} from 'node:path'

const root = resolve(import.meta.dir, '..')
const outdir = join(root, 'dist', 'browser')
mkdirSync(outdir, {recursive: true})

export function verifyBrowserPurity(filePath: string, source: string): string[] {
  const issues: string[] = []
  // 1. No `node:` imports or references.
  const nodeRe = /['"]node:[a-z0-9_/-]+['"]/g
  for (const m of source.matchAll(nodeRe)) issues.push(`${filePath}: forbidden Node builtin reference ${m[0]}`)
  // 2. No external imports from optional dev packages.
  for (const pkg of ['everystate', 'typescript']) {
    const pkgRe = new RegExp(`(?:from|import\\s*\\()\\s*['"]${pkg}(?:\\/[^'"]*)?['"]`, 'g')
    for (const m of source.matchAll(pkgRe)) issues.push(`${filePath}: forbidden external import ${m[0]}`)
  }
  // 3. No bare CommonJS require(...) calls.
  for (const _m of source.matchAll(/\brequire\s*\(/g)) issues.push(`${filePath}: forbidden require() call`)
  // 4. No unguarded `process.` reads (only `globalThis.process?.`, `.process?.`, or `typeof process` allowed).
  const lines = source.split('\n')
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i]!
    // Strip single-line comments to avoid false positives on prose comments mentioning "process".
    const code = line.replace(/\/\/.*$/, '')
    for (const m of code.matchAll(/(?<![.\w$])process\s*\./g)) {
      const prefix = code.slice(Math.max(0, m.index! - 20), m.index!)
      if (!/typeof\s+$/.test(prefix)) issues.push(`${filePath}:${i + 1}: unguarded process access: ${code.trim().slice(0, 120)}`)
    }
    for (const _m of code.matchAll(/globalThis\.process\.(?!\?)/g)) {
      issues.push(`${filePath}:${i + 1}: unguarded globalThis.process. access: ${code.trim().slice(0, 120)}`)
    }
  }
  return issues
}

async function buildOne(entry: string, outName: string): Promise<void> {
  const r = await Bun.build({
    entrypoints: [join(root, entry)],
    outdir,
    naming: outName,
    target: 'browser',
    format: 'esm',
    minify: false,
  })
  if (!r.success) throw new Error(r.logs.map(l => l.message).join('\n'))
  const outPath = join(outdir, outName)
  const text = readFileSync(outPath, 'utf8')
  const issues = verifyBrowserPurity(outName, text)
  if (issues.length) {
    throw new Error(`browser bundle purity check failed:\n${issues.join('\n')}`)
  }
  console.log(`browser bundle: dist/browser/${outName} (${(text.length / 1024).toFixed(1)} KB, verified pure)`)
}

if (import.meta.main) {
  await buildOne('core/browser.ts', 'gdp-wired.js')
  await buildOne('core/worker-entry.ts', 'gdp-wired-worker.js')
}
