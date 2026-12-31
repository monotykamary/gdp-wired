// Node-side statement-pinned Lean handoff verifier (`gdp-wired/lean-handoff`).
// Regenerates Spec.lean, Challenge.lean, and comparator.json from the canonical
// Machine AST, compiles Proof.lean in isolation, checks exact type equality +
// pp.fullNames axioms via Verifier.lean, verifies through Lean 4.37.1's
// `lake comparator` (falling back or cross-checking with `leanchecker --fresh`),
// and optionally runs independent extra checkers (`lean4lean`, `con-leche`,
// `con-ron`, or pluggable verifier binaries).
import {execFile} from 'node:child_process'
import {createHash} from 'node:crypto'
import {existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {basename, delimiter, join} from 'node:path'
import type {Machine} from '../core/machine.ts'
import {leanLibrary} from './library.ts'
import {
  HANDOFF_ASSUMPTIONS_SCHEMA,
  HANDOFF_LEAN_VERSION,
  HANDOFF_SCHEMA,
  STANDARD_PERMITTED_AXIOMS,
  assertSafeAxiomName,
  auditHandoffAxioms,
  buildHandoffAssumptionLedger,
  emitFactObligation,
  finalizeHandoffAssumptionLedger,
  normalizeExternalLibs,
  normalizeMegatheorems,
  stripHandoffImports,
  type AuditHandoffAxiomsOptions,
  type ComparatorConfig,
  type ExternalLeanLibInput,
  type ExternalLeanLibName,
  type ExternalLeanLibSpec,
  type FactHandoffOptions,
  type FactObligationBundle,
  type FactObligationItem,
  type HandoffAssumptionEntry,
  type HandoffAssumptionLedger,
  type MegatheoremSpec,
} from './handoff-spec.ts'

export {
  HANDOFF_ASSUMPTIONS_SCHEMA,
  HANDOFF_LEAN_VERSION,
  HANDOFF_SCHEMA,
  STANDARD_PERMITTED_AXIOMS,
  assertSafeAxiomName,
  auditHandoffAxioms,
  buildHandoffAssumptionLedger,
  emitFactObligation,
  finalizeHandoffAssumptionLedger,
  normalizeExternalLibs,
  normalizeMegatheorems,
  stripHandoffImports,
  type AuditHandoffAxiomsOptions,
  type ComparatorConfig,
  type ExternalLeanLibInput,
  type ExternalLeanLibName,
  type ExternalLeanLibSpec,
  type FactHandoffOptions,
  type FactObligationBundle,
  type FactObligationItem,
  type HandoffAssumptionEntry,
  type HandoffAssumptionLedger,
  type MegatheoremSpec,
}

const sha256 = (data: string | Uint8Array): string => createHash('sha256').update(data).digest('hex')
const toolchain = `leanprover/lean4:v${HANDOFF_LEAN_VERSION}`
const pinned = /^Lean \(version 4\.37\.1, [\w.-]+, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release\)$/
const MAX_PROOF_BYTES = 512 * 1024

const LIB_ORDER: Record<'Kernel' | 'Sets', readonly string[]> = {
  Kernel: ['Cert.lean', 'Kernel.lean'],
  Sets: ['Cert.lean', 'Kernel.lean', 'Progress.lean', 'StepLaw.lean', 'Steps.lean', 'Sets.lean'],
}

export type BuiltinExtraChecker = 'lean4lean' | 'con-leche' | 'con-ron'

export type ExtraCheckerContext = Readonly<{
  dir: string
  module: string
  oleanPath: string
  comparatorJsonPath: string
  challengeModule: string
  solutionModule: string
  exportPath?: string
  leanPath: string
}>

export type PluggableExtraChecker = Readonly<{
  /** Audit name recorded in `FactHandoffReceipt.extraCheckers`. */
  name: string
  /** Executable binary name on PATH or absolute path. */
  binary: string
  /** Arguments list (supports `{dir}`, `{module}`, `{olean}`, `{export}`, `{comparatorJson}`, `{challenge}`, `{solution}` tokens) or builder function. */
  args?: readonly string[] | ((ctx: ExtraCheckerContext) => readonly string[])
  /** Whether this checker requires an exported NDJSON file (`lean4export`) instead of `.olean`. */
  needsExport?: boolean
  /** If true (default), missing binary or failure refuses fail-closed. If false, missing binary is recorded as `unavailable`, while a nonzero exit still refuses fail-closed. */
  required?: boolean
  /** Extra environment variables passed to the checker binary. */
  env?: Readonly<Record<string, string>>
}>

export type ExtraCheckerSpec = BuiltinExtraChecker | PluggableExtraChecker

export type ComparatorMode = 'auto' | 'required' | 'off'

export type VerifyFactProofOptions = FactHandoffOptions & Readonly<{
  /** Optional expected SHA-256 of Spec.lean (from `specSha256(bundle)`). Mismatch refuses immediately. */
  expectedSpecSha256?: string
  /** Optional expected SHA-256 of comparator.json (from `comparatorJsonSha256(bundle)`). Mismatch refuses immediately. */
  expectedComparatorSha256?: string
  /** Total wall-clock budget for Lean + comparator + leanchecker + extraCheckers in ms (default: 180_000, cap: 600_000). */
  leanMs?: number
  /** How to run Lean 4.37.1's `lake comparator`:
   *  - `'auto'` (default): runs `lake comparator` when available, cross-checked with `leanchecker --fresh`; falls back to `leanchecker --fresh` only if `lake comparator` itself is unavailable (never on proof rejection).
   *  - `'required'`: requires `lake comparator` to run and pass (refuses if unavailable or rejected).
   *  - `'off'`: skips `lake comparator` and uses `Verifier.lean` + `leanchecker --fresh`. */
  comparatorMode?: ComparatorMode
  /** Controls Lake comparator bubblewrap sandboxing (`true` = require sandbox, `false` = pass `--inadvisably-no-sandbox`, `undefined` = try sandbox first and retry with `--inadvisably-no-sandbox` only on bwrap/sandbox-environment errors). */
  comparatorSandbox?: boolean
  /** Pass `--paranoid` to Lean 4.37.1's `lake comparator` to run all bundled independent kernels (`leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`). Automatically enabled when built-in `extraCheckers` (`'lean4lean' | 'con-leche' | 'con-ron'`) are requested alongside `lake comparator`. */
  comparatorParanoid?: boolean
  /** Optional additional independent proof checkers (`'lean4lean'`, `'con-leche'`, `'con-ron'`, or custom pluggable binaries). */
  extraCheckers?: readonly ExtraCheckerSpec[]
}>

export type ExtraCheckerResult = Readonly<{
  name: string
  binary: string
  status: 'passed' | 'unavailable'
  durationMs: number
  output: string
}>

export type ComparatorReceipt = Readonly<{
  mode: 'lake-comparator' | 'leanchecker-fallback' | 'disabled'
  passed: boolean
  sandboxed?: boolean
  paranoid?: boolean
  challengeModule: string
  solutionModule: string
  permittedAxioms: readonly string[]
  kernelReports?: Readonly<Record<string, string>>
  jsonReport?: unknown
  detail?: string
}>

export type FactHandoffReceipt = Readonly<{
  schema: typeof HANDOFF_SCHEMA
  id: string
  specSha256: string
  challengeSha256: string
  comparatorJsonSha256: string
  proofSha256: string
  oleanSha256: string
  leanchecker: true
  comparator: ComparatorReceipt
  extraCheckers: readonly ExtraCheckerResult[]
  assumptionLedger: HandoffAssumptionLedger
  usedExternalAxioms: readonly string[]
  standardAxiomsOnly: boolean
  libraries: Readonly<Record<string, string>>
  version: string
  dischargedFns: readonly string[]
  theorems: readonly string[]
  axioms: Readonly<Record<string, readonly string[]>>
  log: string
}>

export type FactHandoffVerdict =
  | Readonly<{
      kind: 'lean-discharged'
      verdict: 'discharged in Lean, not by the kernel'
      receipt: FactHandoffReceipt
    }>
  | Readonly<{
      kind: 'refused'
      reason: 'unsupported' | 'spec-mismatch' | 'proof' | 'axioms' | 'comparator' | 'leanchecker' | 'extra-checker' | 'lean'
      detail: string
    }>

export function specSha256(bundle: FactObligationBundle): string {
  return sha256(bundle.specLean)
}

export function challengeSha256(bundle: FactObligationBundle): string {
  return sha256(bundle.challengeLean)
}

export function comparatorJsonSha256(bundle: FactObligationBundle): string {
  return sha256(bundle.comparatorJson)
}

type ExecResult = Readonly<{ok: boolean, code: number | null, errCode?: string, stdout: string, stderr: string, log: string}>

function execRaw(
  bin: string,
  args: readonly string[],
  opts: Readonly<{cwd: string, env: NodeJS.ProcessEnv, timeout: number}>,
): Promise<ExecResult> {
  return new Promise(resolve => {
    if (opts.timeout <= 0) {
      resolve({ok: false, code: null, errCode: 'ETIMEDOUT', stdout: '', stderr: 'Lean handoff deadline expired.', log: 'Lean handoff deadline expired.'})
      return
    }
    execFile(bin, [...args], {
      cwd: opts.cwd,
      env: opts.env,
      encoding: 'utf8',
      timeout: opts.timeout,
      killSignal: 'SIGKILL',
      maxBuffer: 8 * 1024 * 1024,
    }, (error, stdout, stderr) => {
      const out = stdout ?? ''
      const err = stderr ?? ''
      const log = `${out}\n${err}`.trim()
      if (error) {
        const e = error as NodeJS.ErrnoException & {code?: number | string}
        const errCode = typeof e.code === 'string' ? e.code : undefined
        const code = typeof e.code === 'number' ? e.code : null
        resolve({ok: false, code, errCode, stdout: out, stderr: err, log: log || error.message})
      } else {
        resolve({ok: true, code: 0, stdout: out, stderr: err, log})
      }
    })
  })
}

function renderHandoffLakefileToml(bundle: FactObligationBundle, libModules: readonly string[]): string {
  const pkgName = `gdp_handoff_${bundle.id.toLowerCase()}`
  const requireBlocks = bundle.externalLibs.map(lib => {
    const lines = ['[[require]]', `name = "${lib.lakePackage}"`]
    if (lib.git) lines.push(`git = "${lib.git}"`)
    if (lib.rev) lines.push(`rev = "${lib.rev}"`)
    if (lib.path) lines.push(`path = "${lib.path}"`)
    return lines.join('\n')
  }).join('\n\n')
  const allModules = [...libModules, 'Spec', 'Proof', 'Challenge', 'Verifier']
  return `name = "${pkgName}"
defaultTargets = ["GdpHandoff"]
${requireBlocks ? `\n${requireBlocks}\n` : ''}
[[lean_lib]]
name = "GdpHandoff"
roots = [${allModules.map(m => `"${m}"`).join(', ')}]
`
}

function renderHandoffLakeManifestJson(bundle: FactObligationBundle): string {
  const pkgName = `gdp_handoff_${bundle.id.toLowerCase()}`
  return `${JSON.stringify({
    version: '1.2.0',
    packagesDir: '.lake/packages',
    packages: [],
    name: pkgName,
    lakeDir: '.lake',
  }, null, 2)}\n`
}

const BUILTIN_EXTRA_CHECKERS = new Set<string>(['lean4lean', 'con-leche', 'con-ron'])

function resolveExtraChecker(spec: ExtraCheckerSpec): PluggableExtraChecker {
  if (typeof spec !== 'string') {
    if (!spec.name.trim() || !spec.binary.trim()) {
      throw new Error('extraCheckers entry must provide non-empty name and binary.')
    }
    return spec
  }
  switch (spec) {
    case 'lean4lean':
      return {
        name: 'lean4lean',
        binary: process.env.GDP_LEAN4LEAN_BIN || 'lean4lean',
        args: ['--fresh', '{solution}'],
        needsExport: false,
        required: true,
      }
    case 'con-leche':
      return {
        name: 'con-leche',
        binary: process.env.GDP_CON_LECHE_BIN || 'con-leche',
        args: ['{export}'],
        needsExport: true,
        required: true,
      }
    case 'con-ron':
      return {
        name: 'con-ron',
        binary: process.env.GDP_CON_RON_BIN || 'con-ron',
        args: ['{export}'],
        needsExport: true,
        required: true,
      }
    default:
      throw new Error(`Unknown built-in extra checker '${String(spec)}'.`)
  }
}

function expandCheckerArgs(spec: PluggableExtraChecker, ctx: ExtraCheckerContext): readonly string[] {
  if (typeof spec.args === 'function') return spec.args(ctx)
  const raw = spec.args ?? ['{solution}']
  const tokens: Record<string, string> = {
    '{dir}': ctx.dir,
    '{module}': ctx.module,
    '{olean}': ctx.oleanPath,
    '{export}': ctx.exportPath ?? '',
    '{comparatorJson}': ctx.comparatorJsonPath,
    '{challenge}': ctx.challengeModule,
    '{solution}': ctx.solutionModule,
  }
  return raw.map(arg => {
    let out = arg
    for (const [k, v] of Object.entries(tokens)) out = out.replaceAll(k, v)
    return out
  })
}

function isSandboxEnvFailure(log: string): boolean {
  return /bwrap|bubblewrap|user namespace|unprivileged_userns|setting up uid map|No permissions to create new namespace|operation not permitted.*(?:sandbox|namespace)|sandbox.*not (?:available|supported|found)/i.test(log)
}

function isComparatorUnavailable(res: ExecResult): boolean {
  if (res.errCode === 'ENOENT') return true
  return /unknown command ['`]?comparator['`]?|unrecognized subcommand|no such command/i.test(res.log)
}

function tryParseJsonReport(stdout: string): unknown {
  const trimmed = stdout.trim()
  if (!trimmed) return undefined
  try {
    return JSON.parse(trimmed)
  } catch {
    // Lake may print progress lines before a trailing JSON object; parse the last `{...}` block if clean.
    const idx = trimmed.lastIndexOf('\n{')
    if (idx >= 0) {
      try { return JSON.parse(trimmed.slice(idx + 1)) } catch { return undefined }
    }
    return undefined
  }
}

export async function verifyFactProof(
  id: string,
  machine: Machine,
  proofSource: string,
  opts: VerifyFactProofOptions = {},
): Promise<FactHandoffVerdict> {
  const leanMs = opts.leanMs ?? 180_000
  if (!Number.isSafeInteger(leanMs) || leanMs <= 0 || leanMs > 600_000) {
    return {kind: 'refused', reason: 'unsupported', detail: 'Use 1–600000 ms for leanMs.'}
  }
  const comparatorMode: ComparatorMode = opts.comparatorMode ?? 'auto'
  if (comparatorMode !== 'auto' && comparatorMode !== 'required' && comparatorMode !== 'off') {
    return {kind: 'refused', reason: 'unsupported', detail: `Invalid comparatorMode '${String(comparatorMode)}'.`}
  }
  if (typeof proofSource !== 'string' || !proofSource.trim()) {
    return {kind: 'refused', reason: 'proof', detail: 'Proof.lean source must be a non-empty string.'}
  }
  if (Buffer.byteLength(proofSource, 'utf8') > MAX_PROOF_BYTES) {
    return {kind: 'refused', reason: 'proof', detail: `Proof.lean exceeds ${MAX_PROOF_BYTES} bytes.`}
  }
  if (proofSource.includes('\0')) {
    return {kind: 'refused', reason: 'proof', detail: 'Proof.lean contains a NUL byte.'}
  }

  let resolvedCheckers: PluggableExtraChecker[]
  try {
    resolvedCheckers = (opts.extraCheckers ?? []).map(resolveExtraChecker)
  } catch (e) {
    return {kind: 'refused', reason: 'unsupported', detail: String(e instanceof Error ? e.message : e)}
  }

  let bundle: FactObligationBundle
  try {
    bundle = emitFactObligation(id, machine, opts)
  } catch (e) {
    return {kind: 'refused', reason: 'unsupported', detail: String(e instanceof Error ? e.message : e)}
  }

  const actualSpecSha = specSha256(bundle)
  if (opts.expectedSpecSha256 !== undefined && opts.expectedSpecSha256 !== actualSpecSha) {
    return {
      kind: 'refused',
      reason: 'spec-mismatch',
      detail: `Regenerated Spec.lean sha256 (${actualSpecSha}) does not match expected (${opts.expectedSpecSha256}).`,
    }
  }
  const actualChallengeSha = challengeSha256(bundle)
  const actualComparatorSha = comparatorJsonSha256(bundle)
  if (opts.expectedComparatorSha256 !== undefined && opts.expectedComparatorSha256 !== actualComparatorSha) {
    return {
      kind: 'refused',
      reason: 'spec-mismatch',
      detail: `Regenerated comparator.json sha256 (${actualComparatorSha}) does not match expected (${opts.expectedComparatorSha256}).`,
    }
  }

  const dir = mkdtempSync(join(tmpdir(), 'gdp-handoff-'))
  try {
    const until = performance.now() + leanMs
    const remaining = () => Math.floor(until - performance.now())
    const envFor = (leanPath = dir, extra?: Readonly<Record<string, string>>): NodeJS.ProcessEnv => ({
      ...process.env,
      ELAN_TOOLCHAIN: toolchain,
      LEAN_PATH: leanPath,
      LEAN_SRC_PATH: dir,
      ...extra,
    })

    const exec = (bin: string, args: readonly string[], leanPath = dir) => new Promise<string>((resolve, reject) => {
      const timeout = remaining()
      if (timeout <= 0) { reject(new Error('Lean handoff deadline expired.')); return }
      execFile(bin, [...args], {
        cwd: dir,
        env: envFor(leanPath),
        encoding: 'utf8',
        timeout,
        killSignal: 'SIGKILL',
        maxBuffer: 4 * 1024 * 1024,
      }, (error, stdout, stderr) => {
        const log = `${stdout}\n${stderr}`.trim()
        if (error || /\berror:|declaration uses ['`]?sorry['`]?/i.test(log)) {
          reject(new Error(`${basename(bin)} ${args.join(' ')} refused: ${log.slice(0, 2400) || error?.message}.`))
        } else {
          resolve(log)
        }
      })
    })
    const run = (args: readonly string[]) => exec('lean', args)

    let version: string
    let prefix: string
    let libdir: string
    try {
      version = await run(['--version'])
      if (!pinned.test(version)) {
        return {kind: 'refused', reason: 'lean', detail: `Expected exact Lean ${HANDOFF_LEAN_VERSION}; got ${version.slice(0, 240)}.`}
      }
      prefix = (await run(['--print-prefix'])).trim()
      libdir = (await run(['--print-libdir'])).trim()
    } catch (e) {
      return {kind: 'refused', reason: 'lean', detail: String(e instanceof Error ? e.message : e)}
    }

    // 1. Build the minimal embedded Lean twin modules in the fresh temp directory.
    const libraries: Record<string, string> = {}
    const libFiles = LIB_ORDER[bundle.importModule]
    const libModules = libFiles.map(f => f.replace(/\.lean$/, ''))
    try {
      for (const file of libFiles) {
        const body = leanLibrary[file]
        if (body === undefined) throw new Error(`Missing embedded Lean library file ${file}`)
        libraries[file] = sha256(body)
        writeFileSync(join(dir, file), body, {flag: 'wx'})
        await run(['-o', file.replace(/\.lean$/, '.olean'), file])
      }
      // 2. Compile regenerated Spec.lean (never taken from disk / agent).
      writeFileSync(join(dir, 'Spec.lean'), bundle.specLean, {flag: 'wx'})
      await run(['-o', 'Spec.olean', 'Spec.lean'])
      // Materialize canonical Challenge.lean, comparator.json, lean-toolchain, and lakefile.toml.
      writeFileSync(join(dir, 'Challenge.lean'), bundle.challengeLean, {flag: 'wx'})
      writeFileSync(join(dir, 'comparator.json'), bundle.comparatorJson, {flag: 'wx'})
      writeFileSync(join(dir, 'lean-toolchain'), `${toolchain}\n`, {flag: 'wx'})
      writeFileSync(join(dir, 'lakefile.toml'), renderHandoffLakefileToml(bundle, libModules), {flag: 'wx'})
    } catch (e) {
      return {kind: 'refused', reason: 'lean', detail: String(e instanceof Error ? e.message : e)}
    }

    // 3. Compile untrusted Proof.lean in its own invocation so its stdout cannot spoof Verifier.lean.
    try {
      writeFileSync(join(dir, 'Proof.lean'), proofSource, {flag: 'wx'})
      await run(['-o', 'Proof.olean', 'Proof.lean'])
    } catch (e) {
      return {kind: 'refused', reason: 'proof', detail: String(e instanceof Error ? e.message : e)}
    }

    // 4. Compile fixed Verifier.lean and audit pp.fullNames axioms against bundle.permittedAxioms.
    let verifierLog: string
    try {
      writeFileSync(join(dir, 'Verifier.lean'), bundle.verifierLean, {flag: 'wx'})
      verifierLog = await run(['-o', 'Verifier.olean', 'Verifier.lean'])
    } catch (e) {
      return {kind: 'refused', reason: 'proof', detail: String(e instanceof Error ? e.message : e)}
    }

    let axioms: Readonly<Record<string, readonly string[]>>
    try {
      axioms = auditHandoffAxioms(verifierLog, bundle.requiredTheorems, {
        permittedAxioms: bundle.permittedAxioms,
      })
    } catch (e) {
      return {kind: 'refused', reason: 'axioms', detail: String(e instanceof Error ? e.message : e)}
    }

    // 5. Lean 4.37.1 `lake comparator` verification path (in a clean source-only workspace with no pre-existing .lake).
    const fullLeanPath = `${dir}${delimiter}${libdir}`
    const lakeBin = existsSync(join(prefix, 'bin', 'lake')) ? join(prefix, 'bin', 'lake') : 'lake'
    const wantsBuiltinExtraViaParanoid = resolvedCheckers.some(c => BUILTIN_EXTRA_CHECKERS.has(c.name))
    const wantParanoid = opts.comparatorParanoid === true || (opts.comparatorParanoid !== false && wantsBuiltinExtraViaParanoid)
    let comparatorReceipt: ComparatorReceipt
    const comparatorKernelStatus = new Map<string, string>()
    let comparatorDurationMs = 0

    if (comparatorMode === 'off') {
      comparatorReceipt = {
        mode: 'disabled',
        passed: false,
        challengeModule: bundle.comparatorConfig.challenge_module,
        solutionModule: bundle.comparatorConfig.solution_module,
        permittedAxioms: bundle.comparatorConfig.permitted_axioms,
      }
    } else {
      const probe = await execRaw(lakeBin, ['comparator', '--help'], {
        cwd: dir,
        env: envFor(fullLeanPath),
        timeout: remaining(),
      })
      if (!probe.ok && isComparatorUnavailable(probe)) {
        if (comparatorMode === 'required') {
          return {
            kind: 'refused',
            reason: 'comparator',
            detail: `lake comparator required but unavailable: ${probe.log.slice(0, 1200)}`,
          }
        }
        comparatorReceipt = {
          mode: 'leanchecker-fallback',
          passed: true,
          challengeModule: bundle.comparatorConfig.challenge_module,
          solutionModule: bundle.comparatorConfig.solution_module,
          permittedAxioms: bundle.comparatorConfig.permitted_axioms,
          detail: 'lake comparator subcommand unavailable; verified via leanchecker --fresh',
        }
      } else {
        // Materialize a clean Lake project directory (Requirement #3: no pre-existing .lake/ or .olean artifacts).
        const compDir = join(dir, 'comp')
        mkdirSync(compDir)
        for (const file of libFiles) {
          writeFileSync(join(compDir, file), leanLibrary[file]!, {flag: 'wx'})
        }
        writeFileSync(join(compDir, 'Spec.lean'), bundle.specLean, {flag: 'wx'})
        writeFileSync(join(compDir, 'Proof.lean'), proofSource, {flag: 'wx'})
        writeFileSync(join(compDir, 'Challenge.lean'), bundle.challengeLean, {flag: 'wx'})
        writeFileSync(join(compDir, 'Verifier.lean'), bundle.verifierLean, {flag: 'wx'})
        writeFileSync(join(compDir, 'comparator.json'), bundle.comparatorJson, {flag: 'wx'})
        writeFileSync(join(compDir, 'lean-toolchain'), `${toolchain}\n`, {flag: 'wx'})
        writeFileSync(join(compDir, 'lakefile.toml'), renderHandoffLakefileToml(bundle, libModules), {flag: 'wx'})
        writeFileSync(join(compDir, 'lake-manifest.json'), renderHandoffLakeManifestJson(bundle), {flag: 'wx'})

        const supportsJson = /--json\b/.test(probe.log)
        const supportsConfig = /--config\b/.test(probe.log)
        const supportsNoSandbox = /--inadvisably-no-sandbox\b/.test(probe.log)
        const supportsParanoid = /--paranoid\b/.test(probe.log)
        const useParanoid = wantParanoid && supportsParanoid

        const baseArgs = [
          'comparator',
          ...(supportsConfig ? ['--config=comparator.json'] : ['comparator.json']),
          ...(useParanoid ? ['--paranoid'] : []),
          ...(supportsJson ? ['--json'] : []),
        ]
        const runComp = (noSandbox: boolean) => {
          rmSync(join(compDir, '.lake'), {recursive: true, force: true})
          return execRaw(
            lakeBin,
            noSandbox && supportsNoSandbox ? [...baseArgs, '--inadvisably-no-sandbox'] : baseArgs,
            {
              cwd: compDir,
              env: {
                ...process.env,
                ELAN_TOOLCHAIN: toolchain,
                ...(noSandbox ? {LAKE_INADVISABLY_NO_SANDBOX: '1'} : {}),
              },
              timeout: remaining(),
            },
          )
        }

        const tComp0 = performance.now()
        let compRes = await runComp(opts.comparatorSandbox === false)
        if (!compRes.ok && opts.comparatorSandbox === undefined && isSandboxEnvFailure(compRes.log)) {
          compRes = await runComp(true)
        }
        comparatorDurationMs = Math.max(0, Math.round(performance.now() - tComp0))

        if (!compRes.ok) {
          // Only fall back on genuine sandbox/environment unavailability in 'auto' mode;
          // NEVER fall back if lake comparator actually evaluated and rejected the proof (exit 1).
          if (comparatorMode === 'auto' && compRes.code !== 1 && isSandboxEnvFailure(compRes.log)) {
            comparatorReceipt = {
              mode: 'leanchecker-fallback',
              passed: true,
              challengeModule: bundle.comparatorConfig.challenge_module,
              solutionModule: bundle.comparatorConfig.solution_module,
              permittedAxioms: bundle.comparatorConfig.permitted_axioms,
              detail: `lake comparator sandbox unavailable (${compRes.log.slice(0, 400)}); cross-checked via leanchecker --fresh`,
            }
          } else {
            return {
              kind: 'refused',
              reason: 'comparator',
              detail: `lake comparator refused: ${compRes.log.slice(0, 2400)}`,
            }
          }
        } else {
          const jsonReport = supportsJson ? tryParseJsonReport(compRes.stdout) : undefined
          let sandboxed: boolean | undefined
          if (jsonReport && typeof jsonReport === 'object') {
            const obj = jsonReport as {
              judgement?: unknown
              sandboxed?: unknown
              report?: {kernel_reports?: Record<string, {judgement?: unknown}>}
            }
            if (typeof obj.sandboxed === 'boolean') sandboxed = obj.sandboxed
            if (obj.judgement !== undefined && obj.judgement !== 'accepted') {
              return {
                kind: 'refused',
                reason: 'comparator',
                detail: `lake comparator JSON judgement was '${typeof obj.judgement === 'string' ? obj.judgement : JSON.stringify(obj.judgement)}': ${compRes.log.slice(0, 2000)}`,
              }
            }
            for (const [kName, kRep] of Object.entries(obj.report?.kernel_reports ?? {})) {
              const j = typeof kRep?.judgement === 'string' ? kRep.judgement : 'unknown'
              comparatorKernelStatus.set(kName, j)
              if (j !== 'success') {
                return {
                  kind: 'refused',
                  reason: 'comparator',
                  detail: `lake comparator kernel '${kName}' reported judgement '${j}'`,
                }
              }
            }
          }
          const kernelReportsObj = comparatorKernelStatus.size
            ? Object.fromEntries(comparatorKernelStatus.entries())
            : undefined
          comparatorReceipt = {
            mode: 'lake-comparator',
            passed: true,
            ...(sandboxed !== undefined ? {sandboxed} : {}),
            ...(useParanoid ? {paranoid: true} : {}),
            challengeModule: bundle.comparatorConfig.challenge_module,
            solutionModule: bundle.comparatorConfig.solution_module,
            permittedAxioms: bundle.comparatorConfig.permitted_axioms,
            ...(kernelReportsObj ? {kernelReports: kernelReportsObj} : {}),
            ...(jsonReport !== undefined ? {jsonReport} : {}),
            ...(compRes.log ? {detail: compRes.log.slice(0, 1200)} : {}),
          }
        }
      }
    }

    // 6. Independent trust-nothing replay of Verifier.olean through pinned leanchecker --fresh.
    const oleanPath = join(dir, 'Verifier.olean')
    const oleanSha256 = sha256(readFileSync(oleanPath))
    try {
      await exec(join(prefix, 'bin', 'leanchecker'), ['--fresh', 'Verifier'], fullLeanPath)
    } catch (e) {
      return {kind: 'refused', reason: 'leanchecker', detail: String(e instanceof Error ? e.message : e)}
    }

    // 7. Optional multi-checker verification hook (`lean4lean`, `con-leche`, `con-ron`, or pluggable binaries).
    const extraCheckerResults: ExtraCheckerResult[] = []
    let exportPath: string | undefined
    if (resolvedCheckers.length) {
      const remainingCheckers: PluggableExtraChecker[] = []
      for (const checker of resolvedCheckers) {
        const compStatus = comparatorKernelStatus.get(checker.name)
        if (compStatus === 'success') {
          extraCheckerResults.push({
            name: checker.name,
            binary: `${lakeBin} comparator --paranoid`,
            status: 'passed',
            durationMs: comparatorDurationMs,
            output: `verified by Lean 4.37.1 lake comparator --paranoid (${checker.name}: success)`,
          })
        } else {
          remainingCheckers.push(checker)
        }
      }

      const needsExport = remainingCheckers.some(c => c.needsExport)
      if (needsExport) {
        const exportFile = join(dir, 'Verifier.ndjson')
        const bundledExport = join(prefix, 'bin', 'leanexport')
        const expBin = process.env.GDP_LEAN4EXPORT_BIN || (existsSync(bundledExport) ? bundledExport : 'lean4export')
        const expRes = await execRaw(expBin, ['Verifier'], {
          cwd: dir,
          env: envFor(fullLeanPath),
          timeout: remaining(),
        })
        if (expRes.ok && expRes.stdout.trim()) {
          writeFileSync(exportFile, expRes.stdout, 'utf8')
          exportPath = exportFile
        } else {
          const anyRequiredNeedsExport = remainingCheckers.some(c => c.needsExport && c.required !== false)
          if (anyRequiredNeedsExport) {
            return {
              kind: 'refused',
              reason: 'extra-checker',
              detail: `Export-based extra checker requires '${expBin}' to export Verifier.ndjson: ${expRes.log.slice(0, 1200)}`,
            }
          }
        }
      }

      const ctx: ExtraCheckerContext = {
        dir,
        module: 'Verifier',
        oleanPath,
        comparatorJsonPath: join(dir, 'comparator.json'),
        challengeModule: bundle.comparatorConfig.challenge_module,
        solutionModule: bundle.comparatorConfig.solution_module,
        ...(exportPath !== undefined ? {exportPath} : {}),
        leanPath: fullLeanPath,
      }

      for (const checker of remainingCheckers) {
        if (checker.needsExport && !exportPath) {
          extraCheckerResults.push({
            name: checker.name,
            binary: checker.binary,
            status: 'unavailable',
            durationMs: 0,
            output: 'leanexport unavailable; export-based checker skipped (required=false)',
          })
          continue
        }
        const bundledBin = join(prefix, 'bin', checker.binary)
        const binToRun = !checker.binary.includes('/') && existsSync(bundledBin) ? bundledBin : checker.binary
        const args = expandCheckerArgs(checker, ctx)
        const t0 = performance.now()
        const res = await execRaw(binToRun, args, {
          cwd: dir,
          env: envFor(fullLeanPath, checker.env),
          timeout: remaining(),
        })
        const durationMs = Math.max(0, Math.round(performance.now() - t0))
        if (!res.ok) {
          if (res.errCode === 'ENOENT' && checker.required === false) {
            extraCheckerResults.push({
              name: checker.name,
              binary: checker.binary,
              status: 'unavailable',
              durationMs,
              output: `binary '${checker.binary}' not found (required=false)`,
            })
            continue
          }
          return {
            kind: 'refused',
            reason: 'extra-checker',
            detail: `Extra checker '${checker.name}' (${binToRun}) refused: ${res.log.slice(0, 2400)}`,
          }
        }
        extraCheckerResults.push({
          name: checker.name,
          binary: binToRun,
          status: 'passed',
          durationMs,
          output: res.log.slice(0, 1200),
        })
      }
    }

    const finalized = finalizeHandoffAssumptionLedger(bundle.assumptionLedger, axioms)

    return {
      kind: 'lean-discharged',
      verdict: 'discharged in Lean, not by the kernel',
      receipt: {
        schema: HANDOFF_SCHEMA,
        id: bundle.id,
        specSha256: actualSpecSha,
        challengeSha256: actualChallengeSha,
        comparatorJsonSha256: actualComparatorSha,
        proofSha256: sha256(proofSource),
        oleanSha256,
        leanchecker: true,
        comparator: comparatorReceipt,
        extraCheckers: extraCheckerResults,
        assumptionLedger: finalized.ledger,
        usedExternalAxioms: finalized.usedExternalAxioms,
        standardAxiomsOnly: finalized.standardAxiomsOnly,
        libraries,
        version,
        dischargedFns: bundle.fns,
        theorems: bundle.requiredTheorems,
        axioms,
        log: verifierLog,
      },
    }
  } finally {
    rmSync(dir, {recursive: true, force: true})
  }
}
