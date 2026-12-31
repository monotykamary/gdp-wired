// Whole-program C/C++ Effect Auditor driven by FTLC `--facts=<file>` (`ftlc_facts: 1`).
//
// Mirrors Rust's `effect_mir` (`rust/crates/gdp-wired-workflows/src/effect_mir.rs`) and
// `effect_ftlc` (`rust/crates/gdp-wired-workflows/src/effect_ftlc.rs`):
//   - Parses `{"ftlc_facts": 1, "opt": N, "functions": [...]}` emitted by `ftlc --facts=<file>`.
//   - Computes exact fixed-point transitive effect sets over the 4-element C/C++ FTLC lattice:
//       Alloc | Syscall | MayThrow | UnknownCall
//   - Handles real FTLC 0.5.9 lowering semantics:
//       * Indirect calls lower through `__ftl_fnptr_call<Sig>` dispatch tables: propagates effects
//         from all target callees AND can conservatively flag indirect dispatch as `UnknownCall`.
//       * Uncaught C++ `throw` with no catch handler lowers to `__ftl_alloc_exc` + `__ftl_uncaught`
//         with `may_throw: null`: detects `MayThrow` from BOTH `may_throw != null` and calls to
//         FTLC/Itanium exception runtime functions!
//   - Enforces declarative policy budgets (`no-alloc`, `no-syscall`, `no-throw`, `no-unknown-call`, `pure`)
//     with shortest call-chain witnesses and canonical SHA-256 digests.

import {execFileSync} from 'node:child_process'
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {sha256Hex} from './sha256.ts'

export const FTLC_EFFECT_KINDS = ['Alloc', 'Syscall', 'MayThrow', 'UnknownCall'] as const
export type FtlcEffectKind = (typeof FTLC_EFFECT_KINDS)[number]

export type FtlcBudgetName = 'no-alloc' | 'no-syscall' | 'no-throw' | 'no-unknown-call' | 'pure'

export type FtlcFactSite = {
  readonly what?: string
  readonly callee?: string
  readonly at?: string
}

export type FtlcFactCall = {
  readonly callee: string
  readonly at?: string
  readonly why?: string
}

export type FtlcFactInlined = {
  readonly callee: string
  readonly at?: string
}

export type FtlcFactLoop = {
  readonly vectorized: boolean
  readonly how?: string
  readonly why?: string
}

export type FtlcFactFunction = {
  readonly name: string
  readonly shown?: string
  readonly at?: string
  readonly runtime?: boolean
  readonly ir_before?: number
  readonly ir_after?: number
  readonly code_bytes?: number
  readonly frame_bytes?: number
  readonly spill_slots?: number
  readonly inlined?: readonly FtlcFactInlined[]
  readonly calls?: readonly FtlcFactCall[]
  readonly loops?: readonly FtlcFactLoop[]
  readonly may_throw?: FtlcFactSite | null
  readonly allocates?: FtlcFactSite | null
  readonly syscall?: FtlcFactSite | null
}

export type FtlcFactsDocument = {
  readonly ftlc_facts: 1
  readonly opt: number
  readonly functions: readonly FtlcFactFunction[]
}

export type FtlcEffectWitness = {
  readonly effect: FtlcEffectKind
  readonly callee: string
  readonly callChain: readonly string[]
  readonly at?: string
  readonly reason: string
}

export type FtlcEffectPolicy = {
  /** Declarative budget presets: 'no-alloc', 'no-syscall', 'no-throw', 'no-unknown-call', 'pure'. */
  readonly budgets?: readonly FtlcBudgetName[]
  /** Explicit forbidden effects. */
  readonly forbid?: readonly FtlcEffectKind[]
  /** If set, only effects in this allowlist are permitted. */
  readonly allow?: readonly FtlcEffectKind[]
  /** Restrict policy enforcement to these user function names (default: all non-runtime user functions). */
  readonly functions?: readonly string[]
  /** Include FTLC runtime (`runtime: true` / `__ftl_*`) functions in policy checks (default: false). */
  readonly includeRuntime?: boolean
  /** Exclude `main` from policy checks when auditing library functions alongside a test harness (default: false). */
  readonly excludeMain?: boolean
  /** Conservatively treat indirect function-pointer calls (`__ftl_fnptr_call<...>`) as `UnknownCall` (default: true). */
  readonly flagIndirectAsUnknown?: boolean
}

export type FtlcFnEffectSummary = {
  readonly name: string
  readonly shown: string
  readonly at?: string
  readonly runtime: boolean
  readonly codeBytes: number
  readonly frameBytes: number
  readonly directEffects: readonly FtlcEffectKind[]
  readonly transitiveEffects: readonly FtlcEffectKind[]
  readonly callees: readonly string[]
  readonly inlined: readonly string[]
  readonly witnesses: readonly FtlcEffectWitness[]
  readonly isPure: boolean
  readonly isNoAlloc: boolean
  readonly isNoSyscall: boolean
  readonly isNoThrow: boolean
  readonly effectDigest: string
}

export type FtlcEffectViolation = {
  readonly function: string
  readonly effect: FtlcEffectKind
  readonly rule: string
  readonly message: string
  readonly witness?: FtlcEffectWitness
}

export type FtlcEffectReport = {
  readonly opt: number
  readonly functions: Readonly<Record<string, FtlcFnEffectSummary>>
  readonly violations: readonly FtlcEffectViolation[]
  readonly compileErrors: readonly string[]
  readonly assumptions: readonly string[]
  readonly allClean: boolean
  readonly reportDigest: string
}

export type FtlcInvokeOptions = {
  /** Path to `ftlc` binary (default: 'ftlc'). */
  readonly ftlc?: string
  /** Optimization level: 0 preserves uninlined per-function boundaries (default: 0); 3 runs full whole-program opt. */
  readonly opt?: 0 | 1 | 2 | 3
  /** Treat source string as C++ (default: false = C23). */
  readonly cpp?: boolean
  /** Extra compiler flags (`-I`, `-D`, `-std=...`). */
  readonly flags?: readonly string[]
  /** Policy budgets to enforce. */
  readonly policy?: FtlcEffectPolicy
  /** Timeout in ms (default: 30000). */
  readonly timeoutMs?: number
}

export const FTLC_EFFECT_ASSUMPTIONS: readonly string[] = [
  'Whole-program C/C++ facts are extracted by FTLC (`ftlc --facts=<file>`, schema `ftlc_facts: 1`). Any compile error fails closed in `compileErrors` with `allClean = false`.',
  'Default auditing runs at `-O0` so helper functions are not inlined away or dead-code-folded before per-function budget checks; `-O3` mode is supported for post-optimization whole-program audits.',
  'Direct effects are inferred from FTLC `allocates`, `syscall`, and `may_throw` fields PLUS known FTLC/libc allocation and exception-raising runtime symbols (`__ftl_alloc_exc`, `__ftl_throw`, `__ftl_rethrow`, `__ftl_uncaught`, `__cxa_throw`) because FTLC lowers uncaught C++ throws without catch handlers directly to `__ftl_uncaught` with `may_throw: null`.',
  'Indirect calls lower in FTLC via synthesized `__ftl_fnptr_call<Sig>` dispatch tables enumerating all address-taken targets: transitive effects propagate from all targets, and by default indirect dispatch also records `UnknownCall` fail-closed (`flagIndirectAsUnknown: true`).',
  'Any external callee absent from `facts.functions` outside the curated pure intrinsic/memory-helper allowlist (`__builtin_*`, `memcpy`, `memmove`, `memset`, `memcmp`, `strlen`) fails closed as `UnknownCall`.',
] as const

const PURE_EXTERNAL_CALLEES = new Set([
  '__builtin_expect',
  '__builtin_unreachable',
  '__builtin_ctz',
  '__builtin_clz',
  '__builtin_popcount',
  '__builtin_is_constant_evaluated',
  '__builtin_trap',
  'memcpy',
  'memmove',
  'memset',
  'memcmp',
  'strlen',
  'strcmp',
  'strncmp',
])

const ALLOC_CALLEES = new Set([
  'malloc',
  'calloc',
  'realloc',
  'aligned_alloc',
  'posix_memalign',
  '__ftl_malloc_slow',
  '__ftl_alloc',
  '__ftl_alloc_exc',
  '__ftl_str_set_slow',
  'operator new',
  'operator new[]',
])

const THROW_CALLEES = new Set([
  '__ftl_alloc_exc',
  '__ftl_throw',
  '__ftl_rethrow',
  '__ftl_uncaught',
  '__cxa_throw',
  '__cxa_rethrow',
  '__cxa_allocate_exception',
])

function isSyntheticDispatch(name: string): boolean {
  return name.startsWith('__ftl_fnptr_call<') || name.endsWith('.dispatch')
}

function isRuntimeHelper(fn: FtlcFactFunction): boolean {
  return Boolean(fn.runtime) || fn.name.startsWith('__ftl_') || fn.name.endsWith('.dispatch')
}

/** Strictly parse and validate an `ftlc_facts: 1` JSON document string or parsed object. */
export function parseFtlcFacts(input: unknown): FtlcFactsDocument {
  const raw: unknown = typeof input === 'string' ? JSON.parse(input) : input
  if (!raw || typeof raw !== 'object' || Array.isArray(raw)) {
    throw new Error('ftlc-facts: expected a JSON object')
  }
  const obj = raw as Record<string, unknown>
  if (obj.ftlc_facts !== 1) {
    throw new Error(`ftlc-facts: expected ftlc_facts == 1 (got ${String(obj.ftlc_facts)})`)
  }
  if (typeof obj.opt !== 'number' || !Number.isInteger(obj.opt)) {
    throw new Error('ftlc-facts: expected integer opt field')
  }
  if (!Array.isArray(obj.functions)) {
    throw new Error('ftlc-facts: expected functions array')
  }
  for (const [i, f] of obj.functions.entries()) {
    if (!f || typeof f !== 'object' || typeof (f as Record<string, unknown>).name !== 'string') {
      throw new Error(`ftlc-facts: functions[${i}] missing string name`)
    }
  }
  return obj as unknown as FtlcFactsDocument
}

function effectOrder(a: FtlcEffectKind, b: FtlcEffectKind): number {
  return FTLC_EFFECT_KINDS.indexOf(a) - FTLC_EFFECT_KINDS.indexOf(b)
}

function resolveForbiddenSet(policy: FtlcEffectPolicy): {forbidden: Set<FtlcEffectKind>, allowed: Set<FtlcEffectKind> | undefined} {
  const forbidden = new Set<FtlcEffectKind>(policy.forbid ?? [])
  let allowed: Set<FtlcEffectKind> | undefined = policy.allow ? new Set(policy.allow) : undefined

  for (const b of policy.budgets ?? []) {
    switch (b) {
      case 'no-alloc':
        forbidden.add('Alloc')
        break
      case 'no-syscall':
        forbidden.add('Syscall')
        break
      case 'no-throw':
        forbidden.add('MayThrow')
        break
      case 'no-unknown-call':
        forbidden.add('UnknownCall')
        break
      case 'pure':
        allowed = new Set()
        break
    }
  }
  return {forbidden, allowed}
}

/**
 * Compute exact fixed-point transitive effect sets, call-chain witnesses, SHA-256 digests,
 * and policy violations directly from an `ftlc_facts: 1` JSON string or document.
 */
export function analyzeFtlcFacts(
  input: string | FtlcFactsDocument,
  policy: FtlcEffectPolicy = {},
): FtlcEffectReport {
  let doc: FtlcFactsDocument
  try {
    doc = typeof input === 'string' ? parseFtlcFacts(input) : parseFtlcFacts(input)
  } catch (e) {
    const msg = e instanceof Error ? e.message : String(e)
    return {
      opt: 0,
      functions: {},
      violations: [],
      compileErrors: [msg],
      assumptions: FTLC_EFFECT_ASSUMPTIONS,
      allClean: false,
      reportDigest: `sha256:${sha256Hex(`error:${msg}`)}`,
    }
  }

  const flagIndirect = policy.flagIndirectAsUnknown ?? true
  const byName = new Map<string, FtlcFactFunction>()
  for (const fn of doc.functions) byName.set(fn.name, fn)

  // Direct effects + direct witnesses + call edges
  const directEffects = new Map<string, Set<FtlcEffectKind>>()
  const transEffects = new Map<string, Set<FtlcEffectKind>>()
  const witnesses = new Map<string, Map<FtlcEffectKind, FtlcEffectWitness>>()
  const edges = new Map<string, FtlcFactCall[]>()

  const addWitness = (fnName: string, w: FtlcEffectWitness, isDirect: boolean): boolean => {
    let tset = transEffects.get(fnName)
    if (!tset) { tset = new Set(); transEffects.set(fnName, tset) }
    if (isDirect) {
      let dset = directEffects.get(fnName)
      if (!dset) { dset = new Set(); directEffects.set(fnName, dset) }
      dset.add(w.effect)
    }
    let wmap = witnesses.get(fnName)
    if (!wmap) { wmap = new Map(); witnesses.set(fnName, wmap) }
    const existing = wmap.get(w.effect)
    const added = !tset.has(w.effect)
    tset.add(w.effect)
    if (!existing || w.callChain.length < existing.callChain.length) {
      wmap.set(w.effect, w)
      return true
    }
    return added
  }

  for (const fn of doc.functions) {
    directEffects.set(fn.name, new Set())
    transEffects.set(fn.name, new Set())
    witnesses.set(fn.name, new Map())
    const callList: FtlcFactCall[] = []
    for (const c of fn.calls ?? []) callList.push(c)
    for (const inl of fn.inlined ?? []) {
      callList.push({callee: inl.callee, ...(inl.at ? {at: inl.at} : {}), why: 'inlined'})
    }
    edges.set(fn.name, callList)

    if (fn.allocates) {
      const target = fn.allocates.callee ?? fn.allocates.what ?? fn.name
      addWitness(fn.name, {
        effect: 'Alloc',
        callee: target,
        callChain: fn.allocates.callee ? [fn.name, fn.allocates.callee] : [fn.name],
        ...(fn.allocates.at ? {at: fn.allocates.at} : fn.at ? {at: fn.at} : {}),
        reason: fn.allocates.what ? `FTLC facts allocates: ${fn.allocates.what}` : `FTLC facts allocates via ${target}`,
      }, true)
    }
    if (fn.syscall) {
      const target = fn.syscall.callee ?? fn.syscall.what ?? fn.name
      addWitness(fn.name, {
        effect: 'Syscall',
        callee: target,
        callChain: fn.syscall.callee ? [fn.name, fn.syscall.callee] : [fn.name],
        ...(fn.syscall.at ? {at: fn.syscall.at} : fn.at ? {at: fn.at} : {}),
        reason: fn.syscall.what ? `FTLC facts syscall: ${fn.syscall.what}` : `FTLC facts syscall via ${target}`,
      }, true)
    }
    if (fn.may_throw) {
      const target = fn.may_throw.callee ?? fn.may_throw.what ?? fn.name
      addWitness(fn.name, {
        effect: 'MayThrow',
        callee: target,
        callChain: fn.may_throw.callee ? [fn.name, fn.may_throw.callee] : [fn.name],
        ...(fn.may_throw.at ? {at: fn.may_throw.at} : fn.at ? {at: fn.at} : {}),
        reason: fn.may_throw.what ? `FTLC facts may_throw: ${fn.may_throw.what}` : `FTLC facts may_throw via ${target}`,
      }, true)
    }

    for (const c of callList) {
      if (ALLOC_CALLEES.has(c.callee)) {
        addWitness(fn.name, {
          effect: 'Alloc',
          callee: c.callee,
          callChain: [fn.name, c.callee],
          ...(c.at ? {at: c.at} : fn.at ? {at: fn.at} : {}),
          reason: `calls allocator '${c.callee}'`,
        }, true)
      }
      if (THROW_CALLEES.has(c.callee)) {
        addWitness(fn.name, {
          effect: 'MayThrow',
          callee: c.callee,
          callChain: [fn.name, c.callee],
          ...(c.at ? {at: c.at} : fn.at ? {at: fn.at} : {}),
          reason: `calls exception runtime '${c.callee}'`,
        }, true)
      }
      if (flagIndirect && isSyntheticDispatch(c.callee)) {
        addWitness(fn.name, {
          effect: 'UnknownCall',
          callee: c.callee,
          callChain: [fn.name, c.callee],
          ...(c.at ? {at: c.at} : fn.at ? {at: fn.at} : {}),
          reason: `indirect/dynamic dispatch via '${c.callee}'`,
        }, true)
      }
      if (!byName.has(c.callee) && !PURE_EXTERNAL_CALLEES.has(c.callee) && !ALLOC_CALLEES.has(c.callee) && !THROW_CALLEES.has(c.callee)) {
        addWitness(fn.name, {
          effect: 'UnknownCall',
          callee: c.callee,
          callChain: [fn.name, c.callee],
          ...(c.at ? {at: c.at} : fn.at ? {at: fn.at} : {}),
          reason: `unresolved external call '${c.callee}'`,
        }, true)
      }
    }
  }

  // Exact iterative fixed-point transitive closure (cycle-safe, shortest call-chain witness)
  let changed = true
  let iter = 0
  const maxIter = Math.max(16, doc.functions.length * 4 + 16)
  while (changed && iter < maxIter) {
    changed = false
    iter++
    for (const fn of doc.functions) {
      const calls = edges.get(fn.name) ?? []
      for (const c of calls) {
        const calleeW = witnesses.get(c.callee)
        if (!calleeW) continue
        for (const [eff, cw] of calleeW) {
          if (cw.callChain.includes(fn.name)) continue // avoid cycle expansion
          const nextChain = [fn.name, ...cw.callChain]
          if (addWitness(fn.name, {
            effect: eff,
            callee: cw.callee,
            callChain: nextChain,
            ...(c.at ? {at: c.at} : cw.at ? {at: cw.at} : {}),
            reason: `transitively reaches ${eff} via ${nextChain.join(' -> ')}`,
          }, false)) {
            changed = true
          }
        }
      }
    }
  }

  // Build summaries & enforce declarative policy budgets
  const {forbidden, allowed} = resolveForbiddenSet(policy)
  const targetSet = policy.functions ? new Set(policy.functions) : undefined
  const functions: Record<string, FtlcFnEffectSummary> = {}
  const violations: FtlcEffectViolation[] = []

  const sortedFns = [...doc.functions].sort((a, b) => a.name.localeCompare(b.name))
  for (const fn of sortedFns) {
    const rt = isRuntimeHelper(fn)
    const dEff = [...(directEffects.get(fn.name) ?? [])].sort(effectOrder)
    const tEff = [...(transEffects.get(fn.name) ?? [])].sort(effectOrder)
    const wList = [...(witnesses.get(fn.name)?.values() ?? [])].sort((a, b) => effectOrder(a.effect, b.effect))
    const calleeNames = [...new Set((fn.calls ?? []).map(c => c.callee))].sort()
    const inlinedNames = [...new Set((fn.inlined ?? []).map(c => c.callee))].sort()
    const digest = `sha256:${sha256Hex(JSON.stringify({name: fn.name, effects: tEff}))}`

    const summary: FtlcFnEffectSummary = {
      name: fn.name,
      shown: fn.shown ?? fn.name,
      ...(fn.at ? {at: fn.at} : {}),
      runtime: rt,
      codeBytes: fn.code_bytes ?? 0,
      frameBytes: fn.frame_bytes ?? 0,
      directEffects: dEff,
      transitiveEffects: tEff,
      callees: calleeNames,
      inlined: inlinedNames,
      witnesses: wList,
      isPure: tEff.length === 0,
      isNoAlloc: !tEff.includes('Alloc'),
      isNoSyscall: !tEff.includes('Syscall'),
      isNoThrow: !tEff.includes('MayThrow'),
      effectDigest: digest,
    }
    functions[fn.name] = summary

    // Determine whether this function is audited under policy
    if (targetSet) {
      if (!targetSet.has(fn.name)) continue
    } else {
      if (!policy.includeRuntime && rt) continue
      if (policy.excludeMain && fn.name === 'main') continue
    }

    for (const eff of tEff) {
      const w = witnesses.get(fn.name)?.get(eff)
      if (forbidden.has(eff)) {
        violations.push({
          function: fn.name,
          effect: eff,
          rule: `forbid:${eff}`,
          message: `function '${fn.name}' violates policy budget (forbidden ${eff}${w ? `: ${w.callChain.join(' -> ')}` : ''})`,
          ...(w ? {witness: w} : {}),
        })
      } else if (allowed && !allowed.has(eff)) {
        violations.push({
          function: fn.name,
          effect: eff,
          rule: allowed.size === 0 ? 'budget:pure' : 'policy:allow',
          message: `function '${fn.name}' performs disallowed effect ${eff}${w ? ` (${w.callChain.join(' -> ')})` : ''}`,
          ...(w ? {witness: w} : {}),
        })
      }
    }
  }

  const reportDigest = `sha256:${sha256Hex(JSON.stringify(
    Object.values(functions).map(f => [f.name, f.effectDigest]),
  ))}`

  return {
    opt: doc.opt,
    functions,
    violations,
    compileErrors: [],
    assumptions: FTLC_EFFECT_ASSUMPTIONS,
    allClean: violations.length === 0,
    reportDigest,
  }
}

/**
 * Compile C or C++ source files with `ftlc --facts=<file>` and audit transitive effects against `policy`.
 */
export function auditCWithFtlcFacts(
  sourceOrFiles: string | readonly string[],
  opts: FtlcInvokeOptions = {},
): FtlcEffectReport {
  const work = mkdtempSync(`${tmpdir()}/gdp-ftlc-facts-`)
  try {
    const factsPath = `${work}/facts.json`
    const outBin = `${work}/prog`
    const inputs: string[] = []
    if (typeof sourceOrFiles === 'string') {
      const srcPath = `${work}/input.${opts.cpp ? 'cpp' : 'c'}`
      writeFileSync(srcPath, sourceOrFiles)
      inputs.push(srcPath)
    } else {
      inputs.push(...sourceOrFiles)
    }
    const ftlc = opts.ftlc ?? 'ftlc'
    const optFlag = `-O${opts.opt ?? 0}`
    const args = [optFlag, `--facts=${factsPath}`, ...(opts.flags ?? []), ...inputs, '-o', outBin]
    try {
      execFileSync(ftlc, args, {
        encoding: 'utf8',
        stdio: ['ignore', 'pipe', 'pipe'],
        timeout: opts.timeoutMs ?? 30_000,
      })
    } catch (e) {
      const errObj = e as {stderr?: string, message?: string}
      const msg = (errObj.stderr?.trim() || errObj.message || 'ftlc compilation failed').slice(0, 2000)
      return {
        opt: opts.opt ?? 0,
        functions: {},
        violations: [],
        compileErrors: [msg],
        assumptions: FTLC_EFFECT_ASSUMPTIONS,
        allClean: false,
        reportDigest: `sha256:${sha256Hex(`compile_error:${msg}`)}`,
      }
    }
    const factsText = readFileSync(factsPath, 'utf8')
    return analyzeFtlcFacts(factsText, opts.policy ?? {})
  } finally {
    try { rmSync(work, {recursive: true, force: true}) } catch { /* ignore */ }
  }
}
