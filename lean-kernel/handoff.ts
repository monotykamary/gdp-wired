// Node-side statement-pinned Lean handoff verifier (`gdp-wired/lean-handoff`).
// Regenerates Spec.lean from the canonical Machine AST, compiles Proof.lean in
// isolation, checks exact type equality + pp.fullNames standard axioms via
// Verifier.lean, and replays Verifier.olean through Lean 4.37.1's bundled
// `leanchecker --fresh`.
import {execFile} from 'node:child_process'
import {createHash} from 'node:crypto'
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {basename, delimiter, join} from 'node:path'
import type {Machine} from '../core/machine.ts'
import {leanLibrary} from './library.ts'
import {
  HANDOFF_LEAN_VERSION,
  HANDOFF_SCHEMA,
  auditHandoffAxioms,
  emitFactObligation,
  stripHandoffImports,
  type FactHandoffOptions,
  type FactObligationBundle,
  type FactObligationItem,
} from './handoff-spec.ts'

export {
  HANDOFF_LEAN_VERSION,
  HANDOFF_SCHEMA,
  auditHandoffAxioms,
  emitFactObligation,
  stripHandoffImports,
  type FactHandoffOptions,
  type FactObligationBundle,
  type FactObligationItem,
}

const sha256 = (data: string | Uint8Array): string => createHash('sha256').update(data).digest('hex')
const toolchain = `leanprover/lean4:v${HANDOFF_LEAN_VERSION}`
const pinned = /^Lean \(version 4\.37\.1, [\w.-]+, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release\)$/
const MAX_PROOF_BYTES = 512 * 1024

const LIB_ORDER: Record<'Kernel' | 'Sets', readonly string[]> = {
  Kernel: ['Cert.lean', 'Kernel.lean'],
  Sets: ['Cert.lean', 'Kernel.lean', 'Progress.lean', 'StepLaw.lean', 'Steps.lean', 'Sets.lean'],
}

export type VerifyFactProofOptions = FactHandoffOptions & Readonly<{
  /** Optional expected SHA-256 of Spec.lean (from `specSha256(bundle)`). Mismatch refuses immediately. */
  expectedSpecSha256?: string
  /** Total wall-clock budget for Lean + leanchecker execution in ms (default: 180_000, cap: 600_000). */
  leanMs?: number
}>

export type FactHandoffReceipt = Readonly<{
  schema: typeof HANDOFF_SCHEMA
  id: string
  specSha256: string
  proofSha256: string
  oleanSha256: string
  leanchecker: true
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
      reason: 'unsupported' | 'spec-mismatch' | 'proof' | 'axioms' | 'leanchecker' | 'lean'
      detail: string
    }>

export function specSha256(bundle: FactObligationBundle): string {
  return sha256(bundle.specLean)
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
  if (typeof proofSource !== 'string' || !proofSource.trim()) {
    return {kind: 'refused', reason: 'proof', detail: 'Proof.lean source must be a non-empty string.'}
  }
  if (Buffer.byteLength(proofSource, 'utf8') > MAX_PROOF_BYTES) {
    return {kind: 'refused', reason: 'proof', detail: `Proof.lean exceeds ${MAX_PROOF_BYTES} bytes.`}
  }
  if (proofSource.includes('\0')) {
    return {kind: 'refused', reason: 'proof', detail: 'Proof.lean contains a NUL byte.'}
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

  const dir = mkdtempSync(join(tmpdir(), 'gdp-handoff-'))
  try {
    const until = performance.now() + leanMs
    const exec = (bin: string, args: string[], leanPath = dir) => new Promise<string>((resolve, reject) => {
      const timeout = Math.floor(until - performance.now())
      if (timeout <= 0) { reject(new Error('Lean handoff deadline expired.')); return }
      execFile(bin, args, {
        cwd: dir,
        env: {...process.env, ELAN_TOOLCHAIN: toolchain, LEAN_PATH: leanPath, LEAN_SRC_PATH: dir},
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
    const run = (args: string[]) => exec('lean', args)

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
    try {
      for (const file of LIB_ORDER[bundle.importModule]) {
        const body = leanLibrary[file]
        if (body === undefined) throw new Error(`Missing embedded Lean library file ${file}`)
        libraries[file] = sha256(body)
        writeFileSync(join(dir, file), body, {flag: 'wx'})
        await run(['-o', file.replace(/\.lean$/, '.olean'), file])
      }
      // 2. Compile regenerated Spec.lean (never taken from disk / agent).
      writeFileSync(join(dir, 'Spec.lean'), bundle.specLean, {flag: 'wx'})
      await run(['-o', 'Spec.olean', 'Spec.lean'])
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

    // 4. Compile fixed Verifier.lean and audit pp.fullNames standard axioms.
    let verifierLog: string
    try {
      writeFileSync(join(dir, 'Verifier.lean'), bundle.verifierLean, {flag: 'wx'})
      verifierLog = await run(['-o', 'Verifier.olean', 'Verifier.lean'])
    } catch (e) {
      return {kind: 'refused', reason: 'proof', detail: String(e instanceof Error ? e.message : e)}
    }

    let axioms: Readonly<Record<string, readonly string[]>>
    try {
      axioms = auditHandoffAxioms(verifierLog, bundle.requiredTheorems)
    } catch (e) {
      return {kind: 'refused', reason: 'axioms', detail: String(e instanceof Error ? e.message : e)}
    }

    // 5. Independent trust-nothing replay of Verifier.olean through pinned leanchecker --fresh.
    const oleanSha256 = sha256(readFileSync(join(dir, 'Verifier.olean')))
    try {
      await exec(join(prefix, 'bin', 'leanchecker'), ['--fresh', 'Verifier'], `${dir}${delimiter}${libdir}`)
    } catch (e) {
      return {kind: 'refused', reason: 'leanchecker', detail: String(e instanceof Error ? e.message : e)}
    }

    return {
      kind: 'lean-discharged',
      verdict: 'discharged in Lean, not by the kernel',
      receipt: {
        schema: HANDOFF_SCHEMA,
        id: bundle.id,
        specSha256: actualSpecSha,
        proofSha256: sha256(proofSource),
        oleanSha256,
        leanchecker: true,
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
