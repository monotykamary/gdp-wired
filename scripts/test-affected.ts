// Incremental affected-unit selector for `scripts/test-shards.ts --changed [--base <ref>]`.
// Maps git-changed files through the static TS/JS import graph (plus non-TS path rules for Rust, C, Lean, and
// package metadata) to the exact subset of quick test units that need to re-run, keeping the dev loop tight while
// full pushes/releases still run the entire roster.
import {spawnSync} from 'node:child_process'
import {existsSync, readFileSync} from 'node:fs'
import {dirname, posix, resolve} from 'node:path'

const IMPORT_RE = /(?:import|export)\s+(?:[^'"`]*?\s+from\s+)?['"]([^'"`]+)['"]|import\(\s*['"]([^'"`]+)['"]\s*\)/g
const EXTENSIONS = ['', '.ts', '.tsx', '.js', '.mjs', '.json']

const norm = (p: string) => p.replaceAll('\\', '/').replace(/^\.\//, '')

function gitLines(root: string, args: string[]): string[] {
  const r = spawnSync('git', args, {cwd: root, encoding: 'utf8'})
  if (r.status !== 0) return []
  return r.stdout.split('\n').map((s) => norm(s.trim())).filter(Boolean)
}

export function changedFiles(root: string, base?: string): string[] {
  const out = new Set<string>()
  if (base) {
    for (const f of gitLines(root, ['diff', '--name-only', `${base}...HEAD`])) out.add(f)
    for (const f of gitLines(root, ['diff', '--name-only', base])) out.add(f)
  } else {
    for (const f of gitLines(root, ['diff', '--name-only', 'HEAD'])) out.add(f)
    for (const f of gitLines(root, ['diff', '--cached', '--name-only'])) out.add(f)
    for (const f of gitLines(root, ['ls-files', '--others', '--exclude-standard'])) {
      if (!f.startsWith('research/')) out.add(f)
    }
    // If working tree is clean, compare against HEAD~1 so `bun run test:changed` checks the latest commit.
    if (out.size === 0) {
      for (const f of gitLines(root, ['diff', '--name-only', 'HEAD~1', 'HEAD'])) out.add(f)
    }
  }
  return [...out].sort()
}

function resolveImport(root: string, fromRel: string, spec: string): string | undefined {
  if (!spec.startsWith('.')) return undefined
  const baseDir = dirname(resolve(root, fromRel))
  const raw = resolve(baseDir, spec)
  const candidates: string[] = []
  for (const ext of EXTENSIONS) candidates.push(raw + ext)
  if (spec.endsWith('.js')) candidates.push(raw.replace(/\.js$/, '.ts'))
  candidates.push(resolve(raw, 'index.ts'), resolve(raw, 'index.js'))
  for (const c of candidates) {
    if (existsSync(c)) {
      const rel = norm(posix.relative(norm(root), norm(c)))
      if (!rel.startsWith('..')) return rel
    }
  }
  return undefined
}

const depsMemo = new Map<string, string[]>()

function directDeps(root: string, rel: string): string[] {
  const key = `${root}:${rel}`
  const hit = depsMemo.get(key)
  if (hit) return hit
  const abs = resolve(root, rel)
  if (!existsSync(abs) || !/\.(?:ts|tsx|js|mjs)$/.test(rel)) {
    depsMemo.set(key, [])
    return []
  }
  let text = ''
  try {
    text = readFileSync(abs, 'utf8')
  } catch {
    depsMemo.set(key, [])
    return []
  }
  const deps = new Set<string>()
  IMPORT_RE.lastIndex = 0
  for (let m = IMPORT_RE.exec(text); m; m = IMPORT_RE.exec(text)) {
    const spec = m[1] ?? m[2]
    if (!spec) continue
    const target = resolveImport(root, rel, spec)
    if (target) deps.add(target)
  }
  const list = [...deps]
  depsMemo.set(key, list)
  return list
}

function transitiveDeps(root: string, entryRel: string): Set<string> {
  const seen = new Set<string>([entryRel])
  const queue = [entryRel]
  while (queue.length > 0) {
    const cur = queue.pop()!
    for (const d of directDeps(root, cur)) {
      if (!seen.has(d)) {
        seen.add(d)
        queue.push(d)
      }
    }
  }
  return seen
}

export type MinimalUnit = {name: string; dir: string; args: string[]; test: boolean; file?: string}

function unitEntryFile(u: MinimalUnit): string | undefined {
  if (u.file) return norm(u.file)
  const first = u.args[0]
  if (!first) return undefined
  const rel = u.dir === '.' ? first : `${u.dir}/${first}`
  return norm(rel)
}

export function selectAffectedUnits<T extends MinimalUnit>(root: string, units: T[], changed: string[]): {affected: T[]; reason: string} {
  if (changed.length === 0) return {affected: [], reason: 'no changed files'}
  const changedSet = new Set(changed.map(norm))

  // Path-based triggers for non-TS layers (C23, Rust, Lean, package metadata, CI roster)
  const forcedNames = new Set<string>()
  const forcedPrefixes: string[] = []
  for (const f of changedSet) {
    if (f === 'package.json' || f === 'packages/cli/package.json' || f === 'scripts/build.ts' || f === 'scripts/build-browser.ts') {
      forcedNames.add('core/exports.test.ts')
    }
    if (f.startsWith('c/')) {
      forcedNames.add('core/emit-c.test.ts')
      forcedNames.add('core/ftlc-facts.test.ts')
      forcedNames.add('core/extract-c-safety.test.ts')
    }
    if (f.startsWith('rust/')) {
      forcedNames.add('core/rust-bridge.test.ts')
    }
    if (f.startsWith('lean-kernel/') && f.endsWith('.lean')) {
      forcedPrefixes.push('lean-kernel/')
      forcedNames.add('scripts/gen-lean-library.ts --check')
    }
    if (f === 'supercomputer/suite.json' || f.startsWith('scripts/release-ci/')) {
      forcedNames.add('scripts/release-ci/full-suite.test.ts')
      forcedNames.add('scripts/release-ci/known-failures.test.ts')
    }
    if (f === 'scripts/test-shards.ts' || f === 'scripts/test-roster.ts') {
      forcedNames.add('scripts/test-roster.test.ts')
    }
  }

  const affected = units.filter((u) => {
    const baseName = u.file ?? u.name
    if (forcedNames.has(u.name) || forcedNames.has(baseName)) return true
    if (forcedPrefixes.some((p) => baseName.startsWith(p))) return true
    const entry = unitEntryFile(u)
    if (!entry) return false
    if (changedSet.has(entry)) return true
    const deps = transitiveDeps(root, entry)
    for (const d of deps) {
      if (changedSet.has(d)) return true
    }
    return false
  })

  return {
    affected,
    reason: `${changed.length} changed file(s) -> ${affected.length}/${units.length} affected unit(s)`,
  }
}
