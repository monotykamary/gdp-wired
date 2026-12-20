// Build the Rust core native FFI shared library (`gdp-wired-ffi`) and standalone interchange checker
// binary (`gdp-wired-check`) in release mode (`rust/target/release/`), reporting artifact sizes and paths.
import {existsSync, statSync} from 'node:fs'
import {join} from 'node:path'

const root = join(import.meta.dir, '..')
const manifest = join(root, 'rust', 'Cargo.toml')
const targetDir = process.env.CARGO_TARGET_DIR || join(root, 'rust', 'target')
const releaseDir = join(targetDir, 'release')

function libFilename(): string {
  if (process.platform === 'darwin') return 'libgdp_wired_ffi.dylib'
  if (process.platform === 'win32') return 'gdp_wired_ffi.dll'
  return 'libgdp_wired_ffi.so'
}

function binFilename(): string {
  return process.platform === 'win32' ? 'gdp-wired-check.exe' : 'gdp-wired-check'
}

function formatSize(bytes: number): string {
  if (bytes >= 1024 * 1024) return `${(bytes / (1024 * 1024)).toFixed(2)} MiB (${bytes.toLocaleString()} B)`
  if (bytes >= 1024) return `${(bytes / 1024).toFixed(1)} KiB (${bytes.toLocaleString()} B)`
  return `${bytes} B`
}

function runCargo(args: string[], label: string): void {
  const start = performance.now()
  // Prefer --offline when local cargo cache is warm; fall back automatically on fresh CI runners.
  const offline = Bun.spawnSync(['cargo', ...args, '--offline'], {
    cwd: root,
    stdout: 'inherit',
    stderr: 'pipe',
    env: process.env,
  })
  if (offline.exitCode !== 0) {
    if (process.env.GDP_OFFLINE === '1') {
      process.stderr.write(offline.stderr)
      console.error(`[build-rust-core] ${label} failed offline with exit code ${offline.exitCode ?? 1}`)
      process.exit(offline.exitCode ?? 1)
    }
    const online = Bun.spawnSync(['cargo', ...args], {
      cwd: root,
      stdout: 'inherit',
      stderr: 'inherit',
      env: process.env,
    })
    if (online.exitCode !== 0) {
      console.error(`[build-rust-core] ${label} failed with exit code ${online.exitCode ?? 1}`)
      process.exit(online.exitCode ?? 1)
    }
  }
  const elapsed = ((performance.now() - start) / 1000).toFixed(2)
  console.log(`[build-rust-core] ${label} finished in ${elapsed}s`)
}

runCargo(
  ['build', '--release', '--manifest-path', manifest, '-p', 'gdp-wired-ffi'],
  'gdp-wired-ffi (cdylib)',
)

runCargo(
  ['build', '--release', '--manifest-path', manifest, '-p', 'gdp-wired-interchange', '--bin', 'gdp-wired-check'],
  'gdp-wired-check (bin)',
)

const artifacts = [
  {name: 'gdp-wired-ffi', path: join(releaseDir, libFilename())},
  {name: 'gdp-wired-check', path: join(releaseDir, binFilename())},
]

console.log('\nBuilt Rust core artifacts:')
for (const a of artifacts) {
  if (!existsSync(a.path)) {
    console.error(`  MISSING: ${a.name} expected at ${a.path}`)
    process.exit(1)
  }
  const sz = statSync(a.path).size
  console.log(`  - ${a.name}: ${formatSize(sz)} -> ${a.path}`)
}
