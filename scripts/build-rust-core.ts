// Build the Rust core native FFI shared library (`gdp-wired-ffi`) and standalone interchange checker
// binary (`gdp-wired-check`) in release mode.
//
// Modes:
//   1. Default (host release build -> `rust/target/release/`):
//      Requires Prism Forge (`rforge` / `forge`, zero-LLVM with `FORGE_NO_LLVM_FALLBACK=1`) by
//      default on Linux x86-64 and macOS outside CI. Set `GDP_RUST_BUILDER=cargo` to opt out
//      explicitly (CI defaults to `cargo` unless `GDP_RUST_BUILDER=forge`).
//   2. Portable cross-compilation (`--all-targets` or `--target <id[,id...]>`, optional `--audit`,
//      `--wasm`, `--outdir <dir>`):
//      Combines Prism Forge (`rforge`/`forge` + `cargo portable env --target <triple>`) on
//      host-matching targets & WASM with `cargo-portable` (`cargo portable build` +
//      `cargo portable audit`) across all 6 desktop/server targets, with content-addressed caching
//      under `.native-cache/gdp-wired-rust/`.
//
// Environment variables:
//   GDP_RUST_BUILDER=auto|cargo|forge   Select builder (default: auto)
//   GDP_RUST_PORTABLE=1                 Same as --all-targets
//   GDP_RUST_AUDIT=1                    Run `cargo portable audit` on cross-compiled artifacts
//   GDP_OFFLINE=1                       Fail instead of retrying online when --offline fails
//   FORGE_HOME                          Custom Prism Forge home (default: ~/.forge)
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
import {homedir} from 'node:os'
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
  forgeSupported: boolean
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
    forgeSupported: true,
    rustflags: '',
  },
  {
    id: 'darwin-x64',
    binTriple: 'x86_64-apple-darwin',
    libTriple: 'x86_64-apple-darwin',
    binExt: '',
    libPrefix: 'lib',
    libExt: '.dylib',
    forgeSupported: true,
    rustflags: '',
  },
  {
    id: 'linux-x64',
    binTriple: 'x86_64-unknown-linux-musl',
    libTriple: 'x86_64-unknown-linux-gnu.2.17',
    binExt: '',
    libPrefix: 'lib',
    libExt: '.so',
    forgeSupported: true,
    rustflags: '',
  },
  {
    id: 'linux-arm64',
    binTriple: 'aarch64-unknown-linux-musl',
    libTriple: 'aarch64-unknown-linux-gnu.2.17',
    binExt: '',
    libPrefix: 'lib',
    libExt: '.so',
    forgeSupported: true,
    rustflags: '',
  },
  {
    id: 'win32-x64',
    binTriple: 'x86_64-pc-windows-gnullvm',
    libTriple: 'x86_64-pc-windows-gnullvm',
    binExt: '.exe',
    libPrefix: '',
    libExt: '.dll',
    forgeSupported: false,
    rustflags: '-C target-feature=+crt-static',
  },
  {
    id: 'win32-arm64',
    binTriple: 'aarch64-pc-windows-gnullvm',
    libTriple: 'aarch64-pc-windows-gnullvm',
    binExt: '.exe',
    libPrefix: '',
    libExt: '.dll',
    forgeSupported: false,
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

function resolveExecutable(name: string, extraDirs: string[] = []): string | undefined {
  const dirs = [...extraDirs, ...(process.env.PATH || '').split(delimiter)].filter(Boolean)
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

interface ForgeInfo {
  bin: string
  version: string
}

/** Verify that a `rforge`/`forge` binary is Prism Forge (Rust backend), never Foundry's `forge`. */
function resolvePrismForge(): ForgeInfo | undefined {
  const forgeHome = process.env.FORGE_HOME || join(homedir(), '.forge')
  const extraDirs = [join(forgeHome, 'bin')]
  for (const name of ['rforge', 'forge']) {
    const bin = resolveExecutable(name, extraDirs)
    if (!bin) continue
    // Prism Forge responds to `--forge-version` (or `--version` starting with `forge v...`).
    const fv = Bun.spawnSync([bin, '--forge-version'])
    const fvText = (fv.stdout.toString() || fv.stderr.toString()).trim()
    if (fv.exitCode === 0 && /forge/i.test(fvText)) {
      return {bin, version: fvText.split(/\r?\n/)[0] || 'forge'}
    }
    const v = Bun.spawnSync([bin, '--version'])
    const vText = (v.stdout.toString() || v.stderr.toString()).trim()
    if (v.exitCode === 0 && /^forge v\d+\.\d+\.\d+/.test(vText)) {
      return {bin, version: vText.split(/\r?\n/)[0] || 'forge'}
    }
  }
  return undefined
}

function stripGlibcSuffix(triple: string): string {
  return triple.replace(/\.2\.\d+$/, '')
}

/** Parse `cargo portable env --target <triple>` KEY=VALUE lines into an env map for Prism Forge. */
function cargoPortableEnv(cargoBin: string, triple: string): Record<string, string> | undefined {
  const res = Bun.spawnSync([cargoBin, 'portable', 'env', '--target', triple], {cwd: rustDir})
  if (res.exitCode !== 0) return undefined
  const env: Record<string, string> = {}
  for (const [k, v] of Object.entries(process.env)) {
    if (v !== undefined) env[k] = v
  }
  for (const line of res.stdout.toString().split(/\r?\n/)) {
    const trimmed = line.trim()
    if (!trimmed || trimmed.startsWith('#')) continue
    const stripped = trimmed.startsWith('export ') ? trimmed.slice(7) : trimmed
    const eq = stripped.indexOf('=')
    if (eq <= 0) continue
    const key = stripped.slice(0, eq).trim()
    let val = stripped.slice(eq + 1).trim()
    if ((val.startsWith("'") && val.endsWith("'")) || (val.startsWith('"') && val.endsWith('"'))) {
      val = val.slice(1, -1)
    }
    env[key] = val
  }
  return env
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

function selectBuilderMode(): 'auto' | 'cargo' | 'forge' {
  const mode = process.env.GDP_RUST_BUILDER ?? 'auto'
  if (mode !== 'auto' && mode !== 'cargo' && mode !== 'forge') {
    throw new Error('GDP_RUST_BUILDER must be auto, cargo or forge')
  }
  return mode
}

function isForgeDevHost(): boolean {
  return (process.platform === 'linux' && process.arch === 'x64') || process.platform === 'darwin'
}

function forgeRequiredError(): Error {
  return new Error(
    'Prism Forge (`rforge`/`forge`) is required for local dev Rust builds on this platform.\n' +
      'Install Prism Forge (https://forge.prismsdk.dev/):\n' +
      '  curl -fsSL https://raw.githubusercontent.com/0xtlt/forge/v0.2.3/install.sh | sh\n' +
      'Or explicitly opt out to Cargo with GDP_RUST_BUILDER=cargo.',
  )
}

function targetMatchesHost(triple: string): boolean {
  const base = stripGlibcSuffix(triple)
  if (process.platform === 'linux' && process.arch === 'x64') return base === 'x86_64-unknown-linux-gnu'
  if (process.platform === 'darwin' && process.arch === 'arm64') return base === 'aarch64-apple-darwin'
  if (process.platform === 'darwin' && process.arch === 'x64') return base === 'x86_64-apple-darwin'
  return false
}

// =================================================================================================
// Portable Multi-Target Build Mode (Prism Forge + cargo-portable)
// =================================================================================================

const wantPortable = Boolean(cli['all-targets'] || cli.portable || cli.target || process.env.GDP_RUST_PORTABLE === '1')

if (wantPortable) {
  const mode = selectBuilderMode()
  const cargoBin = resolveExecutable('cargo')
  const cargoPortableBin = resolveExecutable('cargo-portable')
  const cargoPortableVer = cargoBin && cargoPortableBin ? commandVersion(cargoBin, ['portable', '--version']) : undefined
  if (!cargoBin || !cargoPortableBin || !cargoPortableVer) {
    throw new Error(
      '`cargo-portable` is required for --portable / --all-targets / --target builds. ' +
        'Install via https://github.com/messense/cargo-portable or `messense/setup-cargo-portable`.',
    )
  }

  const prismForge = mode === 'cargo' ? undefined : resolvePrismForge()
  const requireForge = mode === 'forge' || (mode === 'auto' && !process.env.CI && isForgeDevHost())
  if (requireForge && !prismForge) {
    throw forgeRequiredError()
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
  const compilerTag = prismForge
    ? `forge:${prismForge.version}+portable:${cargoPortableVer}`
    : `cargo:${rustcVer}+portable:${cargoPortableVer}`
  const cacheKey = createHash('sha256').update(`${compilerTag}:${sourceSha}`).digest('hex').slice(0, 16)
  const cacheDir = join(root, '.native-cache', 'gdp-wired-rust', cacheKey)
  mkdirSync(cacheDir, {recursive: true})

  console.log(
    `[build-rust-core] Portable mode (${prismForge ? `${prismForge.version} + ` : ''}${cargoPortableVer}, hash ${sourceSha})`,
  )

  const buildOne = (
    label: string,
    cargoArgs: string[],
    triple: string,
    forgeAllowed: boolean,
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
    let backend = 'cargo-portable'
    let built = false

    // 1. Use Prism Forge + `cargo portable env` on host-matching targets (zero-LLVM, ~2x faster).
    if (prismForge && forgeAllowed && targetMatchesHost(triple)) {
      const env = cargoPortableEnv(cargoBin, triple)
      if (env) {
        const rustTriple = stripGlibcSuffix(triple)
        const forgeEnv: Record<string, string> = {
          ...env,
          CARGO_TARGET_DIR: targetDir,
          FORGE_NO_LLVM_FALLBACK: '1',
        }
        if (rustflags) {
          forgeEnv.RUSTFLAGS = forgeEnv.RUSTFLAGS ? `${forgeEnv.RUSTFLAGS} ${rustflags}` : rustflags
        }
        const res = Bun.spawnSync(
          [prismForge.bin, 'build', '--release', '--manifest-path', manifest, '--target', rustTriple, ...cargoArgs],
          {cwd: root, env: forgeEnv, stdout: 'inherit', stderr: 'pipe'},
        )
        if (res.exitCode === 0 && existsSync(expectedArtifact)) {
          built = true
          backend = 'forge+portable-env'
        } else if (mode === 'forge') {
          process.stderr.write(res.stderr)
          throw new Error(`Prism Forge build failed for ${label} (${triple})`)
        }
      }
    }

    // 2. Fallback (or Windows/non-Forge target): `cargo portable build`.
    if (!built) {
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
      t.forgeSupported,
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
      t.forgeSupported,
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
    const wasmBuilder = prismForge?.bin ?? cargoBin
    const wasmEnv: Record<string, string> = {}
    for (const [k, v] of Object.entries(process.env)) {
      if (v !== undefined) wasmEnv[k] = v
    }
    wasmEnv.CARGO_TARGET_DIR = targetDir
    if (prismForge) wasmEnv.FORGE_NO_LLVM_FALLBACK = '1'
    const res = Bun.spawnSync(
      [wasmBuilder, 'build', '--release', '--manifest-path', manifest, '-p', 'gdp-wired-ffi', '--target', 'wasm32-unknown-unknown'],
      {cwd: root, env: wasmEnv, stdout: 'inherit', stderr: 'inherit'},
    )
    if (res.exitCode !== 0 || !existsSync(wasmArtifact)) {
      throw new Error(`WASM build failed with exit code ${res.exitCode ?? 1}`)
    }
    copyArtifact(wasmArtifact, wasmOut, false)
    summary.push(`  - wasm32: ffi=${formatSize(statSync(wasmOut).size)} [${prismForge ? 'forge' : 'cargo'}]`)
  }

  console.log(`\nBuilt portable Rust core artifacts in ${outDir}:`)
  for (const line of summary) console.log(line)
  process.exit(0)
}

// =================================================================================================
// Default Host Release Build Mode (`rust/target/release/`)
// =================================================================================================

function selectHostBuilder(): {bin: string; isForge: boolean; label: string} {
  const mode = selectBuilderMode()
  if (mode === 'cargo') return {bin: 'cargo', isForge: false, label: 'cargo'}
  if (mode === 'auto' && process.env.CI) return {bin: 'cargo', isForge: false, label: 'cargo'}
  const forge = resolvePrismForge()
  if (forge && (mode === 'forge' || isForgeDevHost())) {
    return {bin: forge.bin, isForge: true, label: `${forge.bin} (${forge.version})`}
  }
  if (mode === 'forge' || (mode === 'auto' && isForgeDevHost())) {
    throw forgeRequiredError()
  }
  return {bin: 'cargo', isForge: false, label: 'cargo'}
}

const builder = selectHostBuilder()
const buildEnv = builder.isForge ? {...process.env, FORGE_NO_LLVM_FALLBACK: '1'} : process.env
console.log(`[build-rust-core] Using ${builder.label}`)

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
  const offline = Bun.spawnSync([builder.bin, ...args, '--offline'], {
    cwd: root,
    stdout: 'inherit',
    stderr: 'pipe',
    env: buildEnv,
  })
  if (offline.exitCode !== 0) {
    if (process.env.GDP_OFFLINE === '1') {
      process.stderr.write(offline.stderr)
      console.error(`[build-rust-core] ${label} failed offline with exit code ${offline.exitCode ?? 1}`)
      process.exit(offline.exitCode ?? 1)
    }
    const online = Bun.spawnSync([builder.bin, ...args], {
      cwd: root,
      stdout: 'inherit',
      stderr: 'inherit',
      env: buildEnv,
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
