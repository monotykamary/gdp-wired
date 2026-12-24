// Build the Rust core native FFI shared library (`gdp-wired-ffi`) and standalone interchange checker
// binary (`gdp-wired-check`) in release mode.
//
// Modes:
//   1. Default (host release build -> `rust/target/release/`):
//      Uses Cargo for the host and WASM.
//   2. Portable cross-compilation (`--all-targets` or `--target <id[,id...]>`, optional `--audit`,
//      `--wasm`, `--outdir <dir>`):
//      Uses cargo-portable (`cargo portable build` +
//      `cargo portable audit`) across all 6 desktop/server targets, with content-addressed caching
//      under `.native-cache/gdp-wired-rust/`.
//
// Environment variables:
//   GDP_RUST_PORTABLE=1                 Same as --all-targets
//   GDP_RUST_AUDIT=1                    Run `cargo portable audit` on cross-compiled artifacts
//   GDP_OFFLINE=1                       Fail instead of retrying online when --offline fails
//   CARGO_TARGET_DIR                    Custom Cargo target directory (default: rust/target)
import {createHash} from 'node:crypto'
import {
  accessSync,
  chmodSync,
  constants,
  copyFileSync,
  existsSync,
  mkdirSync,
  readdirSync,
  readFileSync,
  statSync,
} from 'node:fs'
import {delimiter, join, resolve} from 'node:path'
import {parseArgs} from 'node:util'

const root = join(import.meta.dir, '..')
const rustDir = join(root, 'rust')
const manifest = join(rustDir, 'Cargo.toml')
const targetDir = process.env.CARGO_TARGET_DIR || join(rustDir, 'target')
const releaseDir = join(targetDir, 'release')

interface PortableTarget {
  id: string
  /** Target triple for standalone `gdp-wired-check` executable (static musl on Linux). */
  binTriple: string
  /** Target triple for `gdp-wired-ffi` `cdylib` (glibc 2.17 on Linux for `dlopen` compatibility). */
  libTriple: string
  binExt: string
  libPrefix: string
  libExt: string
  rustflags: string
}

const PORTABLE_TARGETS: PortableTarget[] = [
  {
    id: 'darwin-arm64',
    binTriple: 'aarch64-apple-darwin',
    libTriple: 'aarch64-apple-darwin',
    binExt: '',
    libPrefix: 'lib',
    libExt: '.dylib',
    rustflags: '',
  },
  {
    id: 'darwin-x64',
    binTriple: 'x86_64-apple-darwin',
    libTriple: 'x86_64-apple-darwin',
    binExt: '',
    libPrefix: 'lib',
    libExt: '.dylib',
    rustflags: '',
  },
  {
    id: 'linux-x64',
    binTriple: 'x86_64-unknown-linux-musl',
    libTriple: 'x86_64-unknown-linux-gnu.2.17',
    binExt: '',
    libPrefix: 'lib',
    libExt: '.so',
    rustflags: '',
  },
  {
    id: 'linux-arm64',
    binTriple: 'aarch64-unknown-linux-musl',
    libTriple: 'aarch64-unknown-linux-gnu.2.17',
    binExt: '',
    libPrefix: 'lib',
    libExt: '.so',
    rustflags: '',
  },
  {
    id: 'win32-x64',
    binTriple: 'x86_64-pc-windows-gnullvm',
    libTriple: 'x86_64-pc-windows-gnullvm',
    binExt: '.exe',
    libPrefix: '',
    libExt: '.dll',
    rustflags: '-C target-feature=+crt-static',
  },
  {
    id: 'win32-arm64',
    binTriple: 'aarch64-pc-windows-gnullvm',
    libTriple: 'aarch64-pc-windows-gnullvm',
    binExt: '.exe',
    libPrefix: '',
    libExt: '.dll',
    rustflags: '-C target-feature=+crt-static',
  },
]

const {values: cli} = parseArgs({
  args: process.argv.slice(2),
  options: {
    'all-targets': {type: 'boolean', default: false},
    portable: {type: 'boolean', default: false},
    target: {type: 'string'},
    audit: {type: 'boolean', default: false},
    wasm: {type: 'boolean', default: false},
    outdir: {type: 'string', default: join(targetDir, 'portable')},
    'no-cache': {type: 'boolean', default: false},
  },
})

function resolveExecutable(name: string): string | undefined {
  const dirs = (process.env.PATH || '').split(delimiter).filter(Boolean)
  const exts = process.platform === 'win32' ? ['.exe', '.cmd', '.bat', ''] : ['']
  for (const dir of dirs) {
    for (const ext of exts) {
      const candidate = join(dir, `${name}${ext}`)
      try {
        accessSync(candidate, process.platform === 'win32' ? constants.F_OK : constants.X_OK)
        if (statSync(candidate).isFile()) return candidate
      } catch {
        // Ignore missing or inaccessible PATH entries.
      }
    }
  }
  return undefined
}

function commandVersion(cmd: string | undefined, args: string[] = ['--version']): string | undefined {
  if (!cmd) return undefined
  const res = Bun.spawnSync([cmd, ...args])
  if (res.exitCode !== 0) return undefined
  const out = (res.stdout.toString() || res.stderr.toString()).trim()
  return out.split(/\r?\n/)[0] || 'ok'
}

function stripGlibcSuffix(triple: string): string {
  return triple.replace(/\.2\.\d+$/, '')
}

function hashRustSources(): string {
  const hash = createHash('sha256')
  const walk = (dir: string) => {
    const entries = readdirSync(dir, {withFileTypes: true}).sort((a, b) => a.name.localeCompare(b.name))
    for (const entry of entries) {
      if (entry.name === 'target' || entry.name.startsWith('.target') || entry.name === '.git') continue
      const full = join(dir, entry.name)
      if (entry.isDirectory()) {
        walk(full)
      } else if (
        entry.name === 'Cargo.toml' ||
        entry.name === 'Cargo.lock' ||
        entry.name === 'rust-toolchain.toml' ||
        entry.name.endsWith('.rs')
      ) {
        hash.update(full.slice(rustDir.length))
        hash.update('\0')
        hash.update(readFileSync(full))
        hash.update('\0')
      }
    }
  }
  walk(rustDir)
  return hash.digest('hex').slice(0, 16)
}

function formatSize(bytes: number): string {
  if (bytes >= 1024 * 1024) return `${(bytes / (1024 * 1024)).toFixed(2)} MiB (${bytes.toLocaleString()} B)`
  if (bytes >= 1024) return `${(bytes / 1024).toFixed(1)} KiB (${bytes.toLocaleString()} B)`
  return `${bytes} B`
}

function copyArtifact(src: string, dst: string, executable: boolean): void {
  copyFileSync(src, dst)
  if (executable && process.platform !== 'win32') {
    chmodSync(dst, 0o755)
  }
}

// =================================================================================================
// Portable multi-target build (cargo-portable)
// =================================================================================================

const wantPortable = Boolean(cli['all-targets'] || cli.portable || cli.target || process.env.GDP_RUST_PORTABLE === '1')

if (wantPortable) {
  const cargoBin = resolveExecutable('cargo')
  const cargoPortableBin = resolveExecutable('cargo-portable')
  const cargoPortableVer = cargoBin && cargoPortableBin ? commandVersion(cargoBin, ['portable', '--version']) : undefined
  if (!cargoBin || !cargoPortableBin || !cargoPortableVer) {
    throw new Error(
      '`cargo-portable` is required for --portable / --all-targets / --target builds. ' +
        'Install via https://github.com/messense/cargo-portable or `messense/setup-cargo-portable`.',
    )
  }

  const selectedTargets = cli.target
    ? cli.target
        .split(',')
        .map((s) => s.trim())
        .filter(Boolean)
        .map((id) => {
          const found = PORTABLE_TARGETS.find((t) => t.id === id || t.binTriple === id || t.libTriple === id)
          if (!found) {
            throw new Error(
              `Unknown portable target ${JSON.stringify(id)}. Known targets: ${PORTABLE_TARGETS.map((t) => t.id).join(', ')}`,
            )
          }
          return found
        })
    : PORTABLE_TARGETS

  const runAudit = Boolean(cli.audit || cli['all-targets'] || process.env.GDP_RUST_AUDIT === '1')
  const outDir = resolve(root, cli.outdir || join(targetDir, 'portable'))
  mkdirSync(outDir, {recursive: true})

  const sourceSha = hashRustSources()
  const rustcVer = commandVersion(resolveExecutable('rustc')) || 'rustc'
  const compilerTag = `cargo:${rustcVer}+portable:${cargoPortableVer}`
  const cacheKey = createHash('sha256').update(`${compilerTag}:${runAudit}:${sourceSha}`).digest('hex').slice(0, 16)
  const cacheDir = join(root, '.native-cache', 'gdp-wired-rust', cacheKey)
  mkdirSync(cacheDir, {recursive: true})

  console.log(
    `[build-rust-core] Portable mode (${cargoPortableVer}, hash ${sourceSha})`,
  )

  const buildOne = (
    label: string,
    cargoArgs: string[],
    triple: string,
    rustflags: string,
    expectedArtifact: string,
    outFile: string,
    executable: boolean,
  ): {backend: string; size: number} => {
    const cachedFile = join(cacheDir, outFile)
    const finalFile = join(outDir, outFile)
    if (!cli['no-cache'] && existsSync(cachedFile)) {
      copyArtifact(cachedFile, finalFile, executable)
      return {backend: 'cache', size: statSync(finalFile).size}
    }

    const start = performance.now()
    const backend = 'cargo-portable'
    const env: Record<string, string> = {}
    for (const [k, v] of Object.entries(process.env)) {
      if (v !== undefined) env[k] = v
    }
    env.CARGO_TARGET_DIR = targetDir
    if (rustflags) {
      env.RUSTFLAGS = env.RUSTFLAGS ? `${env.RUSTFLAGS} ${rustflags}` : rustflags
    }
    const res = Bun.spawnSync(
      [cargoBin, 'portable', 'build', '--release', '--manifest-path', manifest, '--target', triple, ...cargoArgs],
      {cwd: root, env, stdout: 'inherit', stderr: 'inherit'},
    )
    if (res.exitCode !== 0 || !existsSync(expectedArtifact)) {
      throw new Error(`cargo portable build failed for ${label} (${triple}) with exit code ${res.exitCode ?? 1}`)
    }

    if (runAudit) {
      const auditRes = Bun.spawnSync([cargoBin, 'portable', 'audit', expectedArtifact, '--target', triple], {
        cwd: rustDir,
        stdout: 'inherit',
        stderr: 'inherit',
      })
      if (auditRes.exitCode !== 0) {
        throw new Error(`cargo portable audit failed for ${label} (${triple})`)
      }
    }

    copyArtifact(expectedArtifact, cachedFile, executable)
    copyArtifact(cachedFile, finalFile, executable)
    const elapsed = ((performance.now() - start) / 1000).toFixed(2)
    const size = statSync(finalFile).size
    console.log(`[build-rust-core] ${label} [${backend}] -> ${outFile} (${formatSize(size)}, ${elapsed}s)`)
    return {backend, size}
  }

  const summary: string[] = []
  for (const t of selectedTargets) {
    const binRustTriple = stripGlibcSuffix(t.binTriple)
    const libRustTriple = stripGlibcSuffix(t.libTriple)

    const binArtifact = join(targetDir, binRustTriple, 'release', `gdp-wired-check${t.binExt}`)
    const binOut = `gdp-wired-check-${t.id}${t.binExt}`
    const binRes = buildOne(
      `gdp-wired-check (${t.id})`,
      ['-p', 'gdp-wired-interchange', '--bin', 'gdp-wired-check'],
      t.binTriple,
      t.rustflags,
      binArtifact,
      binOut,
      true,
    )

    const libArtifact = join(targetDir, libRustTriple, 'release', `${t.libPrefix}gdp_wired_ffi${t.libExt}`)
    const libOut = `${t.libPrefix}gdp_wired_ffi-${t.id}${t.libExt}`
    const libRes = buildOne(
      `gdp-wired-ffi (${t.id})`,
      ['-p', 'gdp-wired-ffi'],
      t.libTriple,
      t.rustflags,
      libArtifact,
      libOut,
      false,
    )

    summary.push(
      `  - ${t.id}: check=${formatSize(binRes.size)} [${binRes.backend}], ffi=${formatSize(libRes.size)} [${libRes.backend}]`,
    )
  }

  if (cli.wasm) {
    const wasmArtifact = join(targetDir, 'wasm32-unknown-unknown', 'release', 'gdp_wired_ffi.wasm')
    const wasmOut = join(outDir, 'gdp_wired_ffi.wasm')
    const wasmEnv: Record<string, string> = {}
    for (const [k, v] of Object.entries(process.env)) {
      if (v !== undefined) wasmEnv[k] = v
    }
    wasmEnv.CARGO_TARGET_DIR = targetDir
    const res = Bun.spawnSync(
      [cargoBin, 'build', '--release', '--manifest-path', manifest, '-p', 'gdp-wired-ffi', '--target', 'wasm32-unknown-unknown'],
      {cwd: root, env: wasmEnv, stdout: 'inherit', stderr: 'inherit'},
    )
    if (res.exitCode !== 0 || !existsSync(wasmArtifact)) {
      throw new Error(`WASM build failed with exit code ${res.exitCode ?? 1}`)
    }
    copyArtifact(wasmArtifact, wasmOut, false)
    summary.push(`  - wasm32: ffi=${formatSize(statSync(wasmOut).size)} [cargo]`)
  }

  console.log(`\nBuilt portable Rust core artifacts in ${outDir}:`)
  for (const line of summary) console.log(line)
  process.exit(0)
}

// =================================================================================================
// Default Host Release Build Mode (`rust/target/release/`)
// =================================================================================================

function libFilename(): string {
  if (process.platform === 'darwin') return 'libgdp_wired_ffi.dylib'
  if (process.platform === 'win32') return 'gdp_wired_ffi.dll'
  return 'libgdp_wired_ffi.so'
}

function binFilename(): string {
  return process.platform === 'win32' ? 'gdp-wired-check.exe' : 'gdp-wired-check'
}

function runCargo(args: string[], label: string): void {
  const start = performance.now()
  const offline = Bun.spawnSync(['cargo', ...args, '--offline'], {
    cwd: root,
    stdout: 'inherit',
    stderr: 'pipe',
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
