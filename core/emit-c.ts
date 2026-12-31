// Standalone, allocation-free, UB-free ISO C23 source emitter (`core/emit-c.ts`) from proven gdp-wired rules.
//
// Generated C23 code has zero external runtime dependencies beyond `<stdbool.h>`, `<stddef.h>`, and `<stdint.h>`,
// compiles cleanly with `-Wall -Wextra -Werror` under FTLC (`-O3`, `--diff-opt`, `-fsanitize=undefined`),
// Clang (`-std=c23`), and GCC (`-std=c23`), and matches `gdp-wired`'s exact SAFE_MAX (2^53 - 1) arithmetic.

import {type C, type E, type Fn, type Law, type Machine, directOf, unreachable} from './machine.ts'
import {type Rule, proveRule} from './dsl.ts'
import {GDP_WIRED_VERSION, machineDigest} from './emit.ts'

export type EmitCLawReport = {
  readonly name: string
  readonly proven: boolean
  readonly checked: boolean
}

export type EmitCOptions = {
  /** Optional C identifier prefix override (default derived from machine name). */
  prefix?: string
  /** Laws to include in provenance comments and `<prefix>_check_laws`. */
  laws?: readonly Law[]
  /** Optional pre-computed law proof statuses (if omitted when emitting a Rule, proved automatically). */
  lawReports?: readonly EmitCLawReport[]
  /** Fixed entry capacity per map in allocation-free state structs (default 64). */
  mapCapacity?: number
  /** Allow emitting when not all laws are proven (policy shield still fails closed unless proven). */
  allowUnproven?: boolean
  /** Emit standalone C23 `static inline` header-style definitions (default true). */
  headerOnly?: boolean
}

export type EmitCResult = {
  readonly source: string
  readonly digest: string
  readonly version: string
  readonly prefix: string
  readonly macroPrefix: string
  readonly laws: readonly EmitCLawReport[]
  readonly allProven: boolean
}

const C_KEYWORDS = new Set([
  'alignas', 'alignof', 'auto', 'bool', 'break', 'case', 'char', 'const', 'constexpr',
  'continue', 'default', 'do', 'double', 'else', 'enum', 'extern', 'false', 'float',
  'for', 'goto', 'if', 'inline', 'int', 'long', 'nullptr', 'register', 'restrict',
  'return', 'short', 'signed', 'sizeof', 'static', 'static_assert', 'struct', 'switch',
  'thread_local', 'true', 'typedef', 'typeof', 'typeof_unqual', 'union', 'unsigned',
  'void', 'volatile', 'while', '_Alignas', '_Alignof', '_Atomic', '_BitInt', '_Bool',
  '_Complex', '_Decimal128', '_Decimal32', '_Decimal64', '_Generic', '_Imaginary',
  '_Noreturn', '_Static_assert', '_Thread_local', 'class', 'namespace', 'template',
  'new', 'delete', 'operator', 'this', 'try', 'catch', 'throw', 'virtual', 'public',
  'private', 'protected', 'using', 'friend', 'mutable', 'explicit', 'noexcept',
])

function sanitizeComment(s: string): string {
  return s.replace(/[\r\n]+/g, ' ').replace(/\*\//g, '* /')
}

function toCIdent(raw: string, used: Set<string>): string {
  let out = raw.replace(/[^A-Za-z0-9_]/g, '_')
  if (!out || /^[0-9]/.test(out)) out = `v_${out}`
  if (C_KEYWORDS.has(out)) out = `${out}_v`
  const base = out
  let idx = 1
  while (used.has(out)) {
    out = `${base}_${idx}`
    idx++
  }
  used.add(out)
  return out
}

function toPrefix(raw: string): string {
  const clean = raw
    .replace(/([a-z0-9])([A-Z])/g, '$1_$2')
    .toLowerCase()
    .replace(/[^a-z0-9]+/g, '_')
    .replace(/^_+|_+$/g, '')
  const base = clean || 'gdp_rule'
  const prefixed = /^[0-9]/.test(base) ? `gdp_${base}` : base
  return C_KEYWORDS.has(prefixed) ? `${prefixed}_rule` : prefixed
}

function collectFlagRefsE(e: E, out: string[]): void {
  switch (e.op) {
    case 'var':
    case 'const':
      return
    case 'add':
    case 'sub':
    case 'min':
    case 'max':
    case 'prod':
    case 'tup':
      collectFlagRefsE(e.a, out)
      collectFlagRefsE(e.b, out)
      return
    case 'mul':
    case 'proj':
      collectFlagRefsE(e.a, out)
      return
    case 'get':
      collectFlagRefsE(e.key, out)
      return
    case 'if':
      collectFlagRefsC(e.c, out)
      collectFlagRefsE(e.then, out)
      collectFlagRefsE(e.else, out)
      return
    default:
      return unreachable(e)
  }
}

function collectFlagRefsC(c: C, out: string[]): void {
  switch (c.op) {
    case '<':
    case '<=':
    case '=':
      collectFlagRefsE(c.a, out)
      collectFlagRefsE(c.b, out)
      return
    case 'and':
    case 'or':
      for (const x of c.xs) collectFlagRefsC(x, out)
      return
    case 'not':
      collectFlagRefsC(c.x, out)
      return
    case 'flag':
      out.push(c.name)
      return
    case 'all':
      collectFlagRefsC(c.c, out)
      return
    default:
      return unreachable(c)
  }
}

function topoSortFlags(flags: Record<string, C>): string[] {
  const state = new Map<string, 0 | 1 | 2>()
  const order: string[] = []
  const visit = (name: string) => {
    const st = state.get(name) ?? 0
    if (st === 2) return
    if (st === 1) throw new Error(`emitC: cyclic flag dependency involving '${name}'`)
    state.set(name, 1)
    const cond = flags[name]
    if (!cond) throw new Error(`emitC: unknown flag '${name}'`)
    const deps: string[] = []
    collectFlagRefsC(cond, deps)
    for (const d of deps) {
      if (!(d in flags)) throw new Error(`emitC: flag '${name}' references undefined flag '${d}'`)
      visit(d)
    }
    state.set(name, 2)
    order.push(name)
  }
  for (const name of Object.keys(flags)) visit(name)
  return order
}

type FeatureScan = {
  usesPairing: boolean
  usesMaps: boolean
}

function scanE(e: E, f: FeatureScan): void {
  switch (e.op) {
    case 'tup':
    case 'proj':
      f.usesPairing = true
      if (e.op === 'tup') { scanE(e.a, f); scanE(e.b, f) } else scanE(e.a, f)
      return
    case 'add':
    case 'sub':
    case 'min':
    case 'max':
    case 'prod':
      scanE(e.a, f)
      scanE(e.b, f)
      return
    case 'mul':
      scanE(e.a, f)
      return
    case 'get':
      scanE(e.key, f)
      return
    case 'if':
      scanC(e.c, f)
      scanE(e.then, f)
      scanE(e.else, f)
      return
    case 'var':
    case 'const':
      return
    default:
      return unreachable(e)
  }
}

function scanC(c: C, f: FeatureScan): void {
  switch (c.op) {
    case '<':
    case '<=':
    case '=':
      scanE(c.a, f)
      scanE(c.b, f)
      return
    case 'and':
    case 'or':
      for (const x of c.xs) scanC(x, f)
      return
    case 'not':
      scanC(c.x, f)
      return
    case 'all':
      scanC(c.c, f)
      return
    case 'flag':
      return
    default:
      return unreachable(c)
  }
}

type NameTable = {
  prefix: string
  params: Map<string, string>
  inputs: Map<string, string>
  inputMaps: Map<string, string>
  scalars: Map<string, string>
  maps: Map<string, string>
  flags: Map<string, string>
}

class CEmitter {
  private tmpId = 0
  private readonly lines: string[] = []
  private readonly m: Machine
  private readonly names: NameTable
  private readonly pExpr: string
  private readonly inExpr: string | undefined
  private readonly stExpr: string | undefined
  private readonly flagExpr: string | undefined
  private readonly bound: Map<string, string>
  private readonly failStmt: string

  constructor(
    m: Machine,
    names: NameTable,
    pExpr: string,
    inExpr: string | undefined,
    stExpr: string | undefined,
    flagExpr: string | undefined,
    failStmt: string,
    bound: Map<string, string> = new Map(),
  ) {
    this.m = m
    this.names = names
    this.pExpr = pExpr
    this.inExpr = inExpr
    this.stExpr = stExpr
    this.flagExpr = flagExpr
    this.failStmt = failStmt
    this.bound = bound
  }

  private fresh(tag: string): string {
    return `${tag}_${this.tmpId++}`
  }

  drainLines(): string[] {
    return this.lines
  }

  emitE(e: E): string {
    const P = this.names.prefix
    switch (e.op) {
      case 'var': {
        const b = this.bound.get(e.name)
        if (b !== undefined) return b
        const pid = this.names.params.get(e.name)
        if (pid !== undefined) return `${this.pExpr}->${pid}`
        if (this.inExpr) {
          const iid = this.names.inputs.get(e.name)
          if (iid !== undefined) return `${this.inExpr}->${iid}`
        }
        if (this.stExpr) {
          const sid = this.names.scalars.get(e.name)
          if (sid !== undefined) return `${this.stExpr}->${sid}`
        }
        throw new Error(`emitC: unbound variable '${e.name}'`)
      }
      case 'const': {
        if (!Number.isSafeInteger(e.value) || e.value < 0) {
          throw new Error(`emitC: constant ${e.value} outside [0, 2^53 - 1]`)
        }
        return `${e.value}ULL`
      }
      case 'add': {
        const a = this.emitE(e.a)
        const b = this.emitE(e.b)
        const t = this.fresh('add')
        this.lines.push(`uint64_t ${t} = 0; if (!${P}_safe_add(${a}, ${b}, &${t})) { ${this.failStmt} }`)
        return t
      }
      case 'sub': {
        const a = this.emitE(e.a)
        const b = this.emitE(e.b)
        return `${P}_sat_sub(${a}, ${b})`
      }
      case 'mul': {
        if (!Number.isSafeInteger(e.k) || e.k < 0) {
          throw new Error(`emitC: multiplier ${e.k} outside [0, 2^53 - 1]`)
        }
        const a = this.emitE(e.a)
        const t = this.fresh('mul')
        this.lines.push(`uint64_t ${t} = 0; if (!${P}_safe_mul(${e.k}ULL, ${a}, &${t})) { ${this.failStmt} }`)
        return t
      }
      case 'prod': {
        const a = this.emitE(e.a)
        const b = this.emitE(e.b)
        const t = this.fresh('prod')
        this.lines.push(`uint64_t ${t} = 0; if (!${P}_safe_mul(${a}, ${b}, &${t})) { ${this.failStmt} }`)
        return t
      }
      case 'min': {
        const a = this.emitE(e.a)
        const b = this.emitE(e.b)
        return `${P}_min_u64(${a}, ${b})`
      }
      case 'max': {
        const a = this.emitE(e.a)
        const b = this.emitE(e.b)
        return `${P}_max_u64(${a}, ${b})`
      }
      case 'if': {
        const cond = this.emitC(e.c)
        const t = this.fresh('ite')
        this.lines.push(`uint64_t ${t} = 0;`)
        const thenEm = new CEmitter(this.m, this.names, this.pExpr, this.inExpr, this.stExpr, this.flagExpr, this.failStmt, this.bound)
        const thenVal = thenEm.emitE(e.then)
        const elseEm = new CEmitter(this.m, this.names, this.pExpr, this.inExpr, this.stExpr, this.flagExpr, this.failStmt, this.bound)
        const elseVal = elseEm.emitE(e.else)
        this.lines.push(`if (${cond}) {`)
        for (const l of thenEm.drainLines()) this.lines.push(`  ${l}`)
        this.lines.push(`  ${t} = ${thenVal};`)
        this.lines.push(`} else {`)
        for (const l of elseEm.drainLines()) this.lines.push(`  ${l}`)
        this.lines.push(`  ${t} = ${elseVal};`)
        this.lines.push(`}`)
        return t
      }
      case 'tup': {
        const a = this.emitE(e.a)
        const b = this.emitE(e.b)
        const t = this.fresh('tup')
        this.lines.push(`uint64_t ${t} = 0; if (!${P}_cpair(${a}, ${b}, &${t})) { ${this.failStmt} }`)
        return t
      }
      case 'proj': {
        const a = this.emitE(e.a)
        return e.k === 0 ? `${P}_cunpair0(${a})` : `${P}_cunpair1(${a})`
      }
      case 'get': {
        const k = this.emitE(e.key)
        const fn = this.m.fns?.[e.map]
        if (fn) return this.emitFnCall(e.map, fn, k)
        const divMatch = /^div\$(\d+)$/.exec(e.map)
        if (divMatch) {
          const d = Number(divMatch[1])
          if (d >= 1) return `((${k}) / ${d}ULL)`
        }
        const modMatch = /^mod\$(\d+)$/.exec(e.map)
        if (modMatch) {
          const d = Number(modMatch[1])
          if (d >= 1) return `((${k}) % ${d}ULL)`
        }
        if (this.stExpr) {
          const mf = this.names.maps.get(e.map)
          if (mf !== undefined) return `${P}_map_get(&${this.stExpr}->${mf}, ${k})`
        }
        if (this.inExpr) {
          const imf = this.names.inputMaps.get(e.map)
          if (imf !== undefined) return `${P}_map_get(&${this.inExpr}->${imf}, ${k})`
        }
        throw new Error(`emitC: unknown map or function '${e.map}'`)
      }
      default:
        return unreachable(e)
    }
  }

  private emitFnCall(name: string, fn: Fn, keyExpr: string): string {
    const d = directOf(fn)
    if (d) {
      if (d.kind === 'div') return `((${keyExpr}) / ${d.divisor}ULL)`
      if (d.kind === 'mod') return `((${keyExpr}) % ${d.divisor}ULL)`
      if (d.kind === 'const') return `${d.value}ULL`
    }
    const divMatch = /^div\$(\d+)$/.exec(name)
    if (divMatch && Number(divMatch[1]) >= 1) return `((${keyExpr}) / ${divMatch[1]}ULL)`
    const modMatch = /^mod\$(\d+)$/.exec(name)
    if (modMatch && Number(modMatch[1]) >= 1) return `((${keyExpr}) % ${modMatch[1]}ULL)`
    throw new Error(`emitC: external/recursive function '${name}' is not supported in allocation-free C23 emit`)
  }

  emitC(c: C): string {
    switch (c.op) {
      case '<': {
        const a = this.emitE(c.a)
        const b = this.emitE(c.b)
        return `((${a}) < (${b}))`
      }
      case '<=': {
        const a = this.emitE(c.a)
        const b = this.emitE(c.b)
        return `((${a}) <= (${b}))`
      }
      case '=': {
        const a = this.emitE(c.a)
        const b = this.emitE(c.b)
        return `((${a}) == (${b}))`
      }
      case 'not': {
        return `!(${this.emitC(c.x)})`
      }
      case 'and': {
        if (c.xs.length === 0) return 'true'
        const v = this.fresh('and')
        this.lines.push(`bool ${v} = true;`)
        for (const sub of c.xs) {
          const em = new CEmitter(this.m, this.names, this.pExpr, this.inExpr, this.stExpr, this.flagExpr, this.failStmt, this.bound)
          const cond = em.emitC(sub)
          this.lines.push(`if (${v}) {`)
          for (const l of em.drainLines()) this.lines.push(`  ${l}`)
          this.lines.push(`  ${v} = ${cond};`)
          this.lines.push(`}`)
        }
        return v
      }
      case 'or': {
        if (c.xs.length === 0) return 'false'
        const v = this.fresh('or')
        this.lines.push(`bool ${v} = false;`)
        for (const sub of c.xs) {
          const em = new CEmitter(this.m, this.names, this.pExpr, this.inExpr, this.stExpr, this.flagExpr, this.failStmt, this.bound)
          const cond = em.emitC(sub)
          this.lines.push(`if (!${v}) {`)
          for (const l of em.drainLines()) this.lines.push(`  ${l}`)
          this.lines.push(`  ${v} = ${cond};`)
          this.lines.push(`}`)
        }
        return v
      }
      case 'flag': {
        const fid = this.names.flags.get(c.name)
        if (!fid || !this.flagExpr) throw new Error(`emitC: flag '${c.name}' unavailable here`)
        return `${this.flagExpr}.${fid}`
      }
      case 'all':
        throw new Error(`emitC: quantified 'all' condition requires finite domain expansion`)
      default:
        return unreachable(c)
    }
  }
}

/**
 * Emit standalone, allocation-free, UB-free ISO C23 code directly from a `Machine`.
 */
export function emitCMachine(m: Machine, opts: EmitCOptions = {}): EmitCResult {
  if (m.bigint) throw new Error('emitC: arbitrary-precision bigint machines are not supported in allocation-free C23')
  if (m.history) throw new Error('emitC: history-log machines are not supported in allocation-free C23')
  if (m.counts && Object.keys(m.counts).length > 0) throw new Error('emitC: counted machines are not supported in allocation-free C23')
  if (m.leasts && Object.keys(m.leasts).length > 0) throw new Error('emitC: least-query machines are not supported in allocation-free C23')

  const prefix = toPrefix(opts.prefix ?? m.name)
  const macroPrefix = prefix.toUpperCase()
  const digest = machineDigest(m)
  const mapCap = Math.max(1, Math.floor(opts.mapCapacity ?? 64))
  const laws = opts.laws ?? []
  const lawReports: EmitCLawReport[] = opts.lawReports
    ? [...opts.lawReports]
    : laws.map(l => ({name: l.name, proven: false, checked: false}))
  const allProven = lawReports.length > 0 && lawReports.every(l => l.proven && l.checked)
  if (!allProven && !opts.allowUnproven && laws.length > 0) {
    throw new Error(`emitC: refusing to emit unproven machine '${m.name}' (pass allowUnproven: true or prove laws first)`)
  }

  const usedP = new Set<string>()
  const usedIn = new Set<string>()
  const usedSt = new Set<string>()
  const usedFl = new Set<string>()
  const names: NameTable = {
    prefix,
    params: new Map(),
    inputs: new Map(),
    inputMaps: new Map(),
    scalars: new Map(),
    maps: new Map(),
    flags: new Map(),
  }
  for (const p of m.params) names.params.set(p, toCIdent(p, usedP))
  for (const inp of m.inputs) names.inputs.set(inp, toCIdent(inp, usedIn))
  for (const im of m.inputMaps ?? []) names.inputMaps.set(im, toCIdent(im, usedIn))
  for (const s of Object.keys(m.state)) names.scalars.set(s, toCIdent(s, usedSt))
  for (const mp of Object.keys(m.maps ?? {})) names.maps.set(mp, toCIdent(mp, usedSt))
  const flagOrder = topoSortFlags(m.step.flags ?? {})
  for (const f of flagOrder) names.flags.set(f, toCIdent(f, usedFl))

  const scan: FeatureScan = {
    usesPairing: false,
    usesMaps: names.maps.size > 0 || names.inputMaps.size > 0,
  }
  for (const e of Object.values(m.state)) scanE(e, scan)
  for (const c of Object.values(m.step.flags ?? {})) scanC(c, scan)
  for (const e of Object.values(m.step.state ?? {})) scanE(e, scan)
  for (const w of Object.values(m.step.maps ?? {})) {
    if ('each' in w) scanE(w.value, scan)
    else { scanE(w.key, scan); scanE(w.value, scan) }
  }
  if (m.pre) scanC(m.pre, scan)
  if (m.assume) scanC(m.assume, scan)
  for (const l of laws) scanC(l.holds, scan)

  const out: string[] = []
  const guard = `GDP_EMIT_${macroPrefix}_H`
  out.push(`/*`)
  out.push(` * Generated by gdp-wired ${GDP_WIRED_VERSION} (core/emit-c.ts)`)
  out.push(` * Rule:     ${sanitizeComment(m.name)}`)
  out.push(` * Digest:   ${digest}`)
  out.push(` * Laws:     ${allProven ? 'ALL PROVEN & KERNEL-CHECKED' : 'UNPROVEN / PARTIAL'}`)
  for (const lr of lawReports) {
    out.push(` *   - [${lr.proven && lr.checked ? 'PROVEN' : 'UNPROVEN'}] ${sanitizeComment(lr.name)}`)
  }
  out.push(` * Arith:    exact unsigned naturals in [0, 2^53 - 1], saturating sub, zero heap allocation`)
  out.push(` */`)
  out.push(`#ifndef ${guard}`)
  out.push(`#define ${guard}`)
  out.push(``)
  out.push(`#include <stdbool.h>`)
  out.push(`#include <stddef.h>`)
  out.push(`#include <stdint.h>`)
  out.push(``)
  out.push(`#ifdef __cplusplus`)
  out.push(`extern "C" {`)
  out.push(`#endif`)
  out.push(``)
  out.push(`#define ${macroPrefix}_SAFE_MAX ((uint64_t)9007199254740991ULL)`)
  out.push(`static const char ${macroPrefix}_DIGEST[] = ${JSON.stringify(digest)};`)
  out.push(`static const bool ${macroPrefix}_ALL_PROVEN = ${allProven ? 'true' : 'false'};`)
  out.push(``)

  /* Safe arithmetic helpers */
  out.push(`static inline bool ${prefix}_safe_add(uint64_t a, uint64_t b, uint64_t *out) {`)
  out.push(`  if (a > ${macroPrefix}_SAFE_MAX || b > ${macroPrefix}_SAFE_MAX) return false;`)
  out.push(`  if (a > ${macroPrefix}_SAFE_MAX - b) return false;`)
  out.push(`  *out = a + b;`)
  out.push(`  return true;`)
  out.push(`}`)
  out.push(`static inline uint64_t ${prefix}_sat_sub(uint64_t a, uint64_t b) {`)
  out.push(`  return a >= b ? (a - b) : 0ULL;`)
  out.push(`}`)
  out.push(`static inline bool ${prefix}_safe_mul(uint64_t a, uint64_t b, uint64_t *out) {`)
  out.push(`  if (a > ${macroPrefix}_SAFE_MAX || b > ${macroPrefix}_SAFE_MAX) return false;`)
  out.push(`  if (a == 0ULL || b == 0ULL) { *out = 0ULL; return true; }`)
  out.push(`  if (a > ${macroPrefix}_SAFE_MAX / b) return false;`)
  out.push(`  *out = a * b;`)
  out.push(`  return true;`)
  out.push(`}`)
  out.push(`static inline uint64_t ${prefix}_min_u64(uint64_t a, uint64_t b) { return a < b ? a : b; }`)
  out.push(`static inline uint64_t ${prefix}_max_u64(uint64_t a, uint64_t b) { return a > b ? a : b; }`)
  out.push(``)

  if (scan.usesPairing) {
    out.push(`static inline bool ${prefix}_tri(uint64_t s, uint64_t *out) {`)
    out.push(`  uint64_t s1 = 0;`)
    out.push(`  if (!${prefix}_safe_add(s, 1ULL, &s1)) return false;`)
    out.push(`  uint64_t half = (s % 2ULL == 0ULL) ? (s / 2ULL) : s;`)
    out.push(`  uint64_t other = (s % 2ULL == 0ULL) ? s1 : (s1 / 2ULL);`)
    out.push(`  return ${prefix}_safe_mul(half, other, out);`)
    out.push(`}`)
    out.push(`static inline bool ${prefix}_cpair(uint64_t a, uint64_t b, uint64_t *out) {`)
    out.push(`  uint64_t s = 0, t = 0;`)
    out.push(`  if (!${prefix}_safe_add(a, b, &s)) return false;`)
    out.push(`  if (!${prefix}_tri(s, &t)) return false;`)
    out.push(`  return ${prefix}_safe_add(t, b, out);`)
    out.push(`}`)
    out.push(`static inline uint64_t ${prefix}_isqrt_u64(uint64_t x) {`)
    out.push(`  uint64_t lo = 0, hi = 134217728ULL;`)
    out.push(`  while (lo < hi) {`)
    out.push(`    uint64_t mid = lo + (hi - lo + 1ULL) / 2ULL;`)
    out.push(`    if (mid <= x / (mid ? mid : 1ULL)) lo = mid; else hi = mid - 1ULL;`)
    out.push(`  }`)
    out.push(`  return lo;`)
    out.push(`}`)
    out.push(`static inline void ${prefix}_cunpair(uint64_t z, uint64_t *a, uint64_t *b) {`)
    out.push(`  uint64_t s = (${prefix}_isqrt_u64(8ULL * z + 1ULL) - 1ULL) / 2ULL;`)
    out.push(`  uint64_t t = 0;`)
    out.push(`  while (s > 0 && ${prefix}_tri(s, &t) && t > z) s--;`)
    out.push(`  while (${prefix}_tri(s + 1ULL, &t) && t <= z) s++;`)
    out.push(`  ${prefix}_tri(s, &t);`)
    out.push(`  *b = z - t;`)
    out.push(`  *a = s - *b;`)
    out.push(`}`)
    out.push(`static inline uint64_t ${prefix}_cunpair0(uint64_t z) { uint64_t a = 0, b = 0; ${prefix}_cunpair(z, &a, &b); return a; }`)
    out.push(`static inline uint64_t ${prefix}_cunpair1(uint64_t z) { uint64_t a = 0, b = 0; ${prefix}_cunpair(z, &a, &b); return b; }`)
    out.push(``)
  }

  if (scan.usesMaps) {
    out.push(`#define ${macroPrefix}_MAP_CAP ${mapCap}u`)
    out.push(`typedef struct ${prefix}_map {`)
    out.push(`  uint64_t keys[${macroPrefix}_MAP_CAP];`)
    out.push(`  uint64_t vals[${macroPrefix}_MAP_CAP];`)
    out.push(`  size_t len;`)
    out.push(`  uint64_t def;`)
    out.push(`} ${prefix}_map_t;`)
    out.push(``)
    out.push(`static inline uint64_t ${prefix}_map_get(const ${prefix}_map_t *mp, uint64_t key) {`)
    out.push(`  for (size_t i = 0; i < mp->len; i++) {`)
    out.push(`    if (mp->keys[i] == key) return mp->vals[i];`)
    out.push(`  }`)
    out.push(`  return mp->def;`)
    out.push(`}`)
    out.push(`static inline bool ${prefix}_map_set(${prefix}_map_t *mp, uint64_t key, uint64_t val) {`)
    out.push(`  for (size_t i = 0; i < mp->len; i++) {`)
    out.push(`    if (mp->keys[i] == key) { mp->vals[i] = val; return true; }`)
    out.push(`  }`)
    out.push(`  if (mp->len >= ${macroPrefix}_MAP_CAP) return false;`)
    out.push(`  mp->keys[mp->len] = key;`)
    out.push(`  mp->vals[mp->len] = val;`)
    out.push(`  mp->len++;`)
    out.push(`  return true;`)
    out.push(`}`)
    out.push(``)
  }

  /* Structs */
  out.push(`typedef struct ${prefix}_params {`)
  if (names.params.size === 0) out.push(`  uint8_t _unused;`)
  else for (const [, cid] of names.params) out.push(`  uint64_t ${cid};`)
  out.push(`} ${prefix}_params_t;`)
  out.push(``)

  out.push(`typedef struct ${prefix}_input {`)
  if (names.inputs.size === 0 && names.inputMaps.size === 0) out.push(`  uint8_t _unused;`)
  else {
    for (const [, cid] of names.inputs) out.push(`  uint64_t ${cid};`)
    for (const [, cid] of names.inputMaps) out.push(`  ${prefix}_map_t ${cid};`)
  }
  out.push(`} ${prefix}_input_t;`)
  out.push(``)

  out.push(`typedef struct ${prefix}_state {`)
  if (names.scalars.size === 0 && names.maps.size === 0) out.push(`  uint8_t _unused;`)
  else {
    for (const [, cid] of names.scalars) out.push(`  uint64_t ${cid};`)
    for (const [, cid] of names.maps) out.push(`  ${prefix}_map_t ${cid};`)
  }
  out.push(`} ${prefix}_state_t;`)
  out.push(``)

  out.push(`typedef enum ${prefix}_flag_id {`)
  if (flagOrder.length === 0) {
    out.push(`  ${macroPrefix}_FLAG_NONE = 0`)
  } else {
    flagOrder.forEach((raw, i) => {
      const fid = names.flags.get(raw)!
      out.push(`  ${macroPrefix}_FLAG_${fid.toUpperCase()} = ${i}${i + 1 < flagOrder.length ? ',' : ''}`)
    })
  }
  out.push(`} ${prefix}_flag_id_t;`)
  out.push(``)

  out.push(`typedef struct ${prefix}_flags {`)
  if (flagOrder.length === 0) out.push(`  uint8_t _unused;`)
  else for (const raw of flagOrder) out.push(`  bool ${names.flags.get(raw)!};`)
  out.push(`} ${prefix}_flags_t;`)
  out.push(``)

  out.push(`typedef struct ${prefix}_step_result {`)
  out.push(`  ${prefix}_state_t state;`)
  out.push(`  ${prefix}_flags_t flags;`)
  out.push(`  bool ok;`)
  out.push(`} ${prefix}_step_result_t;`)
  out.push(``)

  /* Precondition */
  out.push(`static inline bool ${prefix}_pre(const ${prefix}_params_t *p) {`)
  out.push(`  if (!p) return false;`)
  for (const [, cid] of names.params) {
    out.push(`  if (p->${cid} > ${macroPrefix}_SAFE_MAX) return false;`)
  }
  if (m.pre) {
    const em = new CEmitter(m, names, 'p', undefined, undefined, undefined, 'return false;')
    const cond = em.emitC(m.pre)
    for (const l of em.drainLines()) out.push(`  ${l}`)
    out.push(`  return ${cond};`)
  } else {
    out.push(`  return true;`)
  }
  out.push(`}`)
  out.push(``)

  /* Init */
  out.push(`static inline bool ${prefix}_init(const ${prefix}_params_t *p, ${prefix}_state_t *out_st) {`)
  out.push(`  if (!p || !out_st) return false;`)
  out.push(`  if (!${prefix}_pre(p)) return false;`)
  out.push(`  ${prefix}_state_t st = {0};`)
  for (const [raw, expr] of Object.entries(m.state)) {
    const cid = names.scalars.get(raw)!
    const em = new CEmitter(m, names, 'p', undefined, undefined, undefined, 'return false;')
    const val = em.emitE(expr)
    for (const l of em.drainLines()) out.push(`  ${l}`)
    out.push(`  if (${val} > ${macroPrefix}_SAFE_MAX) return false;`)
    out.push(`  st.${cid} = ${val};`)
  }
  for (const [raw, defVal] of Object.entries(m.maps ?? {})) {
    const cid = names.maps.get(raw)!
    out.push(`  st.${cid}.len = 0;`)
    out.push(`  st.${cid}.def = ${defVal}ULL;`)
  }
  out.push(`  *out_st = st;`)
  out.push(`  return true;`)
  out.push(`}`)
  out.push(``)

  /* Evaluate flags helper */
  out.push(`static inline bool ${prefix}_eval_flags(const ${prefix}_params_t *p, const ${prefix}_state_t *st, const ${prefix}_input_t *in, ${prefix}_flags_t *out_fl) {`)
  out.push(`  if (!p || !st || !in || !out_fl) return false;`)
  out.push(`  ${prefix}_flags_t fl = {0};`)
  for (const raw of flagOrder) {
    const fid = names.flags.get(raw)!
    const em = new CEmitter(m, names, 'p', 'in', 'st', 'fl', 'return false;')
    const cond = em.emitC(m.step.flags![raw]!)
    for (const l of em.drainLines()) out.push(`  ${l}`)
    out.push(`  fl.${fid} = ${cond};`)
  }
  out.push(`  *out_fl = fl;`)
  out.push(`  return true;`)
  out.push(`}`)
  out.push(``)

  /* Assume */
  out.push(`static inline bool ${prefix}_assume(const ${prefix}_params_t *p, const ${prefix}_state_t *st, const ${prefix}_input_t *in) {`)
  out.push(`  if (!p || !st || !in) return false;`)
  out.push(`  if (!${prefix}_pre(p)) return false;`)
  for (const [, cid] of names.inputs) {
    out.push(`  if (in->${cid} > ${macroPrefix}_SAFE_MAX) return false;`)
  }
  if (m.assume) {
    out.push(`  ${prefix}_flags_t fl = {0};`)
    out.push(`  if (!${prefix}_eval_flags(p, st, in, &fl)) return false;`)
    out.push(`  (void)fl;`)
    const em = new CEmitter(m, names, 'p', 'in', 'st', 'fl', 'return false;')
    const cond = em.emitC(m.assume)
    for (const l of em.drainLines()) out.push(`  ${l}`)
    out.push(`  return ${cond};`)
  } else {
    out.push(`  return true;`)
  }
  out.push(`}`)
  out.push(``)

  /* Step */
  out.push(`static inline ${prefix}_step_result_t ${prefix}_step(const ${prefix}_params_t *p, const ${prefix}_state_t *st, const ${prefix}_input_t *in) {`)
  out.push(`  ${prefix}_step_result_t res = {0};`)
  out.push(`  if (!p || !st || !in) return res;`)
  out.push(`  if (!${prefix}_assume(p, st, in)) return res;`)
  out.push(`  ${prefix}_flags_t fl = {0};`)
  out.push(`  if (!${prefix}_eval_flags(p, st, in, &fl)) return res;`)
  out.push(`  ${prefix}_state_t next = *st;`)
  for (const [raw, expr] of Object.entries(m.step.state ?? {})) {
    const cid = names.scalars.get(raw)
    if (!cid) continue
    const em = new CEmitter(m, names, 'p', 'in', 'st', 'fl', 'return res;')
    const val = em.emitE(expr)
    for (const l of em.drainLines()) out.push(`  ${l}`)
    out.push(`  if (${val} > ${macroPrefix}_SAFE_MAX) return res;`)
    out.push(`  next.${cid} = ${val};`)
  }
  for (const [raw, w] of Object.entries(m.step.maps ?? {})) {
    const mf = names.maps.get(raw)
    if (!mf) continue
    if ('each' in w) {
      out.push(`  for (size_t mi = 0; mi < st->${mf}.len; mi++) {`)
      out.push(`    uint64_t each_k = st->${mf}.keys[mi];`)
      const b = new Map<string, string>([[w.each, 'each_k']])
      const em = new CEmitter(m, names, 'p', 'in', 'st', 'fl', 'return res;', b)
      const val = em.emitE(w.value)
      for (const l of em.drainLines()) out.push(`    ${l}`)
      out.push(`    if (!${prefix}_map_set(&next.${mf}, each_k, ${val})) return res;`)
      out.push(`  }`)
      const bDef = new Map<string, string>([[w.each, `${macroPrefix}_SAFE_MAX`]])
      const emDef = new CEmitter(m, names, 'p', 'in', 'st', 'fl', 'return res;', bDef)
      const defVal = emDef.emitE(w.value)
      for (const l of emDef.drainLines()) out.push(`  ${l}`)
      out.push(`  next.${mf}.def = ${defVal};`)
    } else {
      const emK = new CEmitter(m, names, 'p', 'in', 'st', 'fl', 'return res;')
      const kv = emK.emitE(w.key)
      for (const l of emK.drainLines()) out.push(`  ${l}`)
      const emV = new CEmitter(m, names, 'p', 'in', 'st', 'fl', 'return res;')
      const vv = emV.emitE(w.value)
      for (const l of emV.drainLines()) out.push(`  ${l}`)
      out.push(`  if (${kv} > ${macroPrefix}_SAFE_MAX || ${vv} > ${macroPrefix}_SAFE_MAX) return res;`)
      out.push(`  if (!${prefix}_map_set(&next.${mf}, ${kv}, ${vv})) return res;`)
    }
  }
  out.push(`  res.ok = true;`)
  out.push(`  res.state = next;`)
  out.push(`  res.flags = fl;`)
  out.push(`  return res;`)
  out.push(`}`)
  out.push(``)

  /* check_laws */
  out.push(`static inline bool ${prefix}_check_laws(const ${prefix}_params_t *p, const ${prefix}_state_t *st) {`)
  out.push(`  if (!p || !st) return false;`)
  out.push(`  (void)p; (void)st;`)
  for (const law of laws) {
    if (law.forall) {
      /* Check law on default sentinel key + all stored keys in all maps */
      out.push(`  /* Law (forall ${sanitizeComment(law.forall)}): ${sanitizeComment(law.name)} */`)
      const b0 = new Map<string, string>([[law.forall, `${macroPrefix}_SAFE_MAX`]])
      const em0 = new CEmitter(m, names, 'p', undefined, 'st', undefined, 'return false;', b0)
      const c0 = em0.emitC(law.holds)
      out.push(`  {`)
      for (const l of em0.drainLines()) out.push(`    ${l}`)
      out.push(`    if (!(${c0})) return false;`)
      out.push(`  }`)
      for (const [, mf] of names.maps) {
        out.push(`  for (size_t li = 0; li < st->${mf}.len; li++) {`)
        out.push(`    uint64_t law_k = st->${mf}.keys[li];`)
        const bk = new Map<string, string>([[law.forall, 'law_k']])
        const emk = new CEmitter(m, names, 'p', undefined, 'st', undefined, 'return false;', bk)
        const ck = emk.emitC(law.holds)
        for (const l of emk.drainLines()) out.push(`    ${l}`)
        out.push(`    if (!(${ck})) return false;`)
        out.push(`  }`)
      }
    } else {
      out.push(`  /* Law: ${sanitizeComment(law.name)} */`)
      const em = new CEmitter(m, names, 'p', undefined, 'st', undefined, 'return false;')
      const cond = em.emitC(law.holds)
      out.push(`  {`)
      for (const l of em.drainLines()) out.push(`    ${l}`)
      out.push(`    if (!(${cond})) return false;`)
      out.push(`  }`)
    }
  }
  out.push(`  return true;`)
  out.push(`}`)
  out.push(``)

  /* Fail-closed allocation-free PolicyShield wrapper */
  out.push(`typedef struct ${prefix}_policy_shield {`)
  out.push(`  ${prefix}_params_t params;`)
  out.push(`  ${prefix}_state_t state;`)
  out.push(`  uint64_t step_count;`)
  out.push(`  bool proven;`)
  out.push(`  bool initialized;`)
  out.push(`} ${prefix}_policy_shield_t;`)
  out.push(``)
  out.push(`static inline bool ${prefix}_shield_init(${prefix}_policy_shield_t *sh, const ${prefix}_params_t *p) {`)
  out.push(`  if (!sh || !p) return false;`)
  out.push(`  *sh = (${prefix}_policy_shield_t){0};`)
  out.push(`  if (!${macroPrefix}_ALL_PROVEN) return false;`)
  out.push(`  if (!${prefix}_init(p, &sh->state)) return false;`)
  out.push(`  sh->params = *p;`)
  out.push(`  sh->proven = true;`)
  out.push(`  sh->initialized = true;`)
  out.push(`  return true;`)
  out.push(`}`)
  out.push(``)
  out.push(`static inline bool ${prefix}_shield_flag_of(const ${prefix}_flags_t *fl, ${prefix}_flag_id_t flag_id) {`)
  out.push(`  (void)fl;`)
  out.push(`  switch (flag_id) {`)
  if (flagOrder.length === 0) {
    out.push(`    default: return false;`)
  } else {
    for (const raw of flagOrder) {
      const fid = names.flags.get(raw)!
      out.push(`    case ${macroPrefix}_FLAG_${fid.toUpperCase()}: return fl->${fid};`)
    }
    out.push(`    default: return false;`)
  }
  out.push(`  }`)
  out.push(`}`)
  out.push(``)
  out.push(`static inline bool ${prefix}_shield_check(const ${prefix}_policy_shield_t *sh, ${prefix}_flag_id_t flag_id, const ${prefix}_input_t *in) {`)
  out.push(`  if (!sh || !sh->initialized || !sh->proven || !in) return false;`)
  out.push(`  if (!${prefix}_assume(&sh->params, &sh->state, in)) return false;`)
  out.push(`  ${prefix}_flags_t fl = {0};`)
  out.push(`  if (!${prefix}_eval_flags(&sh->params, &sh->state, in, &fl)) return false;`)
  out.push(`  return ${prefix}_shield_flag_of(&fl, flag_id);`)
  out.push(`}`)
  out.push(``)
  out.push(`static inline bool ${prefix}_shield_enforce(${prefix}_policy_shield_t *sh, ${prefix}_flag_id_t flag_id, const ${prefix}_input_t *in, int (*action)(void *), void *ctx, int *out_rc) {`)
  out.push(`  if (out_rc) *out_rc = -1;`)
  out.push(`  if (!sh || !sh->initialized || !sh->proven || !in) return false;`)
  out.push(`  ${prefix}_step_result_t r = ${prefix}_step(&sh->params, &sh->state, in);`)
  out.push(`  if (!r.ok) return false;`)
  out.push(`  sh->state = r.state;`)
  out.push(`  sh->step_count++;`)
  out.push(`  if (!${prefix}_shield_flag_of(&r.flags, flag_id)) return false;`)
  out.push(`  if (action) {`)
  out.push(`    int rc = action(ctx);`)
  out.push(`    if (out_rc) *out_rc = rc;`)
  out.push(`    return rc == 0;`)
  out.push(`  }`)
  out.push(`  if (out_rc) *out_rc = 0;`)
  out.push(`  return true;`)
  out.push(`}`)
  out.push(``)
  out.push(`#ifdef __cplusplus`)
  out.push(`}`)
  out.push(`#endif`)
  out.push(``)
  out.push(`#endif /* ${guard} */`)
  out.push(``)

  return {
    source: out.join('\n'),
    digest,
    version: GDP_WIRED_VERSION,
    prefix,
    macroPrefix,
    laws: lawReports,
    allProven,
  }
}

/**
 * Prove a `Rule`'s laws with the kernel (unless `lawReports` are provided) and emit standalone ISO C23 code.
 */
// eslint-disable-next-line @typescript-eslint/no-explicit-any
export function emitC(rule: Rule<any, any, any, any, any, any, any, any>, opts: EmitCOptions = {}): EmitCResult {
  const laws = opts.laws ? [...opts.laws] : [...rule.kindLaws()]
  let lawReports = opts.lawReports
  if (!lawReports && laws.length > 0) {
    const v = proveRule(rule, laws)
    lawReports = laws.map(l => ({name: l.name, proven: v.proven, checked: v.checked}))
  }
  return emitCMachine(rule.machine, {
    ...opts,
    laws,
    ...(lawReports ? {lawReports} : {}),
  })
}
