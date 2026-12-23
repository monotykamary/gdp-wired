// Transitive Effect Inference & Purity/Budget Auditing for TypeScript (`core/ts-effects.ts`).
//
// Cross-pollinates Bloodlang-style static effect inference into ordinary TypeScript code using
// TypeScript's own compiler API (`ts.Program` + `ts.TypeChecker`), supporting both in-memory
// virtual files (`Record<string, string>`) and real disk files.
//
// Features:
//   - 11-element Effect Lattice matching the Rust side 1:1 (`Fs`, `Net`, `Alloc`, `Nondet`, `Ffi`,
//     `UnsafeOp`, `GlobalState`, `Panic`, `IoStd`, `Async`, `UnknownCall`).
//   - Fail-closed `UnknownCall` for unresolved external calls, `any`-typed callees, dynamic
//     computed calls `obj[k]()`, and opaque callback parameters.
//   - Effect-TS interop: extracts declared `Effect<A, E, R>` failure (`E`) and service (`R`)
//     channels via `TypeChecker` alongside untracked JS effects.
//   - JSDoc annotations: `@effects pure`, `@effects e1, e2`, `@forbidEffects ...`, `@noAlloc`.
//   - Cycle-safe fixed-point transitive closure over the local call graph with call-chain
//     `TsEffectWitness` witnesses and canonical SHA-256 `effectDigest`.

import {createHash} from 'node:crypto'
import * as fs from 'node:fs'
import * as path from 'node:path'
import ts from 'typescript'

export const EFFECT_KINDS = [
  'Fs',
  'Net',
  'Alloc',
  'Nondet',
  'Ffi',
  'UnsafeOp',
  'GlobalState',
  'Panic',
  'IoStd',
  'Async',
  'UnknownCall',
] as const

export type EffectKind = (typeof EFFECT_KINDS)[number]

export type TsFilesInput = Record<string, string> | readonly string[]

export type TsEffectLocation = {
  file: string
  line: number
  column: number
}

export type TsEffectWitness = {
  effect: EffectKind
  callee: string
  callChain: string[]
  location: TsEffectLocation
  reason: string
}

export type EffectWitness = TsEffectWitness

export type TsEffectAnnotations = {
  declaredPure: boolean
  allowedEffects?: EffectKind[]
  forbiddenEffects: EffectKind[]
  noAlloc: boolean
}

export type TsEffectPolicy = {
  /** Effects globally forbidden across all analyzed functions. */
  forbid?: readonly EffectKind[]
  /** If set, only effects in this list are globally permitted. */
  allow?: readonly EffectKind[]
  /** Require functions without an explicit `@effects` allowlist to be pure. */
  requirePure?: boolean
  /** Allow `Panic` (`throw`) inside `@effects pure` (and `requirePure`) functions. */
  allowPanic?: boolean
  /** Fail closed on `UnknownCall` globally (in addition to per-function `@effects` checks). */
  forbidUnknownCalls?: boolean
  /** Flag `@ts-ignore` / `@ts-expect-error` comments as `UnsafeOp` (default: true). */
  flagTsIgnore?: boolean
}

export type TsFnEffectSummary = {
  defId: string
  fnName: string
  qualifiedName: string
  file: string
  line: number
  column: number
  directEffects: EffectKind[]
  effects: EffectKind[]
  directWitnesses: TsEffectWitness[]
  witnesses: TsEffectWitness[]
  callees: string[]
  effectServices: string[]
  effectErrors: string[]
  annotations: TsEffectAnnotations
  effectDigest: string
  isPure: boolean
}

export type TsEffectViolation = {
  defId: string
  fnName: string
  file: string
  effect: EffectKind
  rule: 'declared-pure' | 'allowed-effects' | 'forbid-effects' | 'no-alloc' | 'policy-forbid' | 'policy-allow' | 'policy-require-pure' | 'policy-unknown-call'
  message: string
  witness: TsEffectWitness
}

export type TsEffectReport = {
  functions: TsFnEffectSummary[]
  byDefId: Record<string, TsFnEffectSummary>
  violations: TsEffectViolation[]
  clean: boolean
  reportDigest: string
}

// --- Shared virtual/disk TypeScript program helper ------------------------------------------------------------------

export type LoadedTsProgram = {
  program: ts.Program
  checker: ts.TypeChecker
  sourceFiles: ts.SourceFile[]
  logicalNameOf: (fileName: string) => string
}

export function normalizePosixPath(p: string): string {
  const unix = p.replace(/\\/g, '/')
  const abs = unix.startsWith('/')
  const out: string[] = []
  for (const seg of unix.split('/')) {
    if (seg === '..') out.pop()
    else if (seg !== '.' && seg !== '') out.push(seg)
  }
  return `${abs ? '/' : ''}${out.join('/')}`
}

function scriptKindFor(fileName: string): ts.ScriptKind {
  if (/\.tsx$/i.test(fileName)) return ts.ScriptKind.TSX
  if (/\.jsx$/i.test(fileName)) return ts.ScriptKind.JSX
  if (/\.[cm]?js$/i.test(fileName)) return ts.ScriptKind.JS
  return ts.ScriptKind.TS
}

export function createTsProgram(files: TsFilesInput): LoadedTsProgram {
  const cwd = normalizePosixPath(process.cwd())
  const virtualRoot = `${cwd}/__gdp_virtual__`
  const virtualMap = new Map<string, string>()
  const logicalByReal = new Map<string, string>()
  const rootNames: string[] = []

  if (Array.isArray(files)) {
    for (const raw of files) {
      const resolved = normalizePosixPath(path.resolve(raw))
      const text = fs.readFileSync(resolved, 'utf8')
      virtualMap.set(resolved, text)
      logicalByReal.set(resolved, raw)
      rootNames.push(resolved)
    }
  } else {
    for (const [logical, code] of Object.entries(files)) {
      const norm = normalizePosixPath(logical)
      const real = norm.startsWith('/') ? norm : `${virtualRoot}/${norm}`
      virtualMap.set(real, code)
      logicalByReal.set(real, logical)
      rootNames.push(real)
    }
  }

  const virtualDirs = new Set<string>()
  for (const real of virtualMap.keys()) {
    const parts = real.split('/')
    for (let i = 1; i < parts.length; i++) {
      virtualDirs.add(parts.slice(0, i).join('/') || '/')
    }
  }

  const options: ts.CompilerOptions = {
    target: ts.ScriptTarget.ES2022,
    module: ts.ModuleKind.ESNext,
    moduleResolution: ts.ModuleResolutionKind.Bundler,
    strict: true,
    noEmit: true,
    allowJs: true,
    checkJs: false,
    skipLibCheck: true,
    allowImportingTsExtensions: true,
    lib: ['lib.es2022.d.ts'],
    types: [],
    jsx: ts.JsxEmit.Preserve,
  }

  const host = ts.createCompilerHost(options)
  const origGetSourceFile = host.getSourceFile.bind(host)
  const origReadFile = host.readFile.bind(host)
  const origFileExists = host.fileExists.bind(host)
  const origDirExists = host.directoryExists?.bind(host)

  host.getSourceFile = (fileName, languageVersion, onError, shouldCreate) => {
    const norm = normalizePosixPath(fileName)
    const hit = virtualMap.get(norm)
    if (hit !== undefined) {
      return ts.createSourceFile(norm, hit, languageVersion, true, scriptKindFor(norm))
    }
    return origGetSourceFile(fileName, languageVersion, onError, shouldCreate)
  }
  host.readFile = (fileName) => {
    const norm = normalizePosixPath(fileName)
    const hit = virtualMap.get(norm)
    return hit !== undefined ? hit : origReadFile(fileName)
  }
  host.fileExists = (fileName) => {
    const norm = normalizePosixPath(fileName)
    return virtualMap.has(norm) || origFileExists(fileName)
  }
  host.directoryExists = (dirName) => {
    const norm = normalizePosixPath(dirName).replace(/\/$/, '')
    return virtualDirs.has(norm) || (origDirExists ? origDirExists(dirName) : false)
  }

  const program = ts.createProgram(rootNames, options, host)
  const checker = program.getTypeChecker()
  const sourceFiles = rootNames
    .map(name => program.getSourceFile(name))
    .filter((sf): sf is ts.SourceFile => sf !== undefined)

  return {
    program,
    checker,
    sourceFiles,
    logicalNameOf: (fileName: string) => logicalByReal.get(normalizePosixPath(fileName)) ?? fileName,
  }
}

// --- Shared function declaration collector (reused by ts-fn-verify.ts for identical defIds) -------------------------

export type CollectedTsFunction = {
  defId: string
  fnName: string
  qualifiedName: string
  file: string
  line: number
  column: number
  node: ts.FunctionLikeDeclaration
  commentAnchor: ts.Node
  sf: ts.SourceFile
  ownerSymbol?: ts.Symbol
}

export function unwrapExpr(expr: ts.Expression): ts.Expression {
  let cur = expr
  while (
    ts.isParenthesizedExpression(cur)
    || ts.isAsExpression(cur)
    || ts.isSatisfiesExpression(cur)
    || ts.isNonNullExpression(cur)
  ) {
    cur = cur.expression
  }
  return cur
}

export function propNameText(name: ts.PropertyName | undefined): string | undefined {
  if (!name) return undefined
  if (ts.isIdentifier(name) || ts.isStringLiteral(name) || ts.isNumericLiteral(name) || ts.isPrivateIdentifier(name)) {
    return name.text
  }
  return undefined
}

export function locationOf(sf: ts.SourceFile, node: ts.Node, logicalFile: string): TsEffectLocation {
  const pos = node.getStart(sf)
  const {line, character} = sf.getLineAndCharacterOfPosition(pos)
  return {file: logicalFile, line: line + 1, column: character + 1}
}

export function collectTsFunctions(loaded: LoadedTsProgram): CollectedTsFunction[] {
  const results: CollectedTsFunction[] = []
  const seenNames = new Map<string, number>()

  const uniqueDefId = (logicalFile: string, qualified: string): string => {
    const base = `${logicalFile}::${qualified}`
    const prev = seenNames.get(base) ?? 0
    seenNames.set(base, prev + 1)
    return prev === 0 ? base : `${base}#${prev + 1}`
  }

  for (const sf of loaded.sourceFiles) {
    const logicalFile = loaded.logicalNameOf(sf.fileName)

    const register = (
      fnName: string,
      qualifiedName: string,
      node: ts.FunctionLikeDeclaration,
      commentAnchor: ts.Node,
      symbolNode?: ts.Node,
    ): void => {
      if (!node.body) return
      const loc = locationOf(sf, commentAnchor, logicalFile)
      const ownerSymbol = symbolNode ? loaded.checker.getSymbolAtLocation(symbolNode) : undefined
      results.push({
        defId: uniqueDefId(logicalFile, qualifiedName),
        fnName,
        qualifiedName,
        file: logicalFile,
        line: loc.line,
        column: loc.column,
        node,
        commentAnchor,
        sf,
        ownerSymbol,
      })
    }

    const visitClass = (cls: ts.ClassLikeDeclaration, prefix: string): void => {
      const clsName = cls.name?.text ?? '<anonymousClass>'
      const base = prefix ? `${prefix}.${clsName}` : clsName
      for (const member of cls.members) {
        if (ts.isConstructorDeclaration(member) && member.body) {
          register('constructor', `${base}.constructor`, member, member)
        } else if (ts.isMethodDeclaration(member) && member.body) {
          const mName = propNameText(member.name)
          if (mName) register(mName, `${base}.${mName}`, member, member, member.name)
        } else if (ts.isGetAccessorDeclaration(member) && member.body) {
          const mName = propNameText(member.name)
          if (mName) register(`get ${mName}`, `${base}.get_${mName}`, member, member, member.name)
        } else if (ts.isSetAccessorDeclaration(member) && member.body) {
          const mName = propNameText(member.name)
          if (mName) register(`set ${mName}`, `${base}.set_${mName}`, member, member, member.name)
        } else if (ts.isPropertyDeclaration(member) && member.initializer) {
          const mName = propNameText(member.name)
          const init = unwrapExpr(member.initializer)
          if (mName && (ts.isArrowFunction(init) || ts.isFunctionExpression(init))) {
            register(mName, `${base}.${mName}`, init, member, member.name)
          }
        }
      }
    }

    const visitStatement = (stmt: ts.Statement, prefix: string): void => {
      if (ts.isFunctionDeclaration(stmt) && stmt.body) {
        const name = stmt.name?.text ?? 'default'
        const q = prefix ? `${prefix}.${name}` : name
        register(name, q, stmt, stmt, stmt.name)
      } else if (ts.isClassDeclaration(stmt)) {
        visitClass(stmt, prefix)
      } else if (ts.isVariableStatement(stmt)) {
        for (const decl of stmt.declarationList.declarations) {
          if (!ts.isIdentifier(decl.name) || !decl.initializer) continue
          const varName = decl.name.text
          const q = prefix ? `${prefix}.${varName}` : varName
          const init = unwrapExpr(decl.initializer)
          const anchor: ts.Node = stmt.declarationList.declarations.length === 1 ? stmt : decl
          if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) {
            register(varName, q, init, anchor, decl.name)
          } else if (ts.isClassExpression(init)) {
            visitClass(init, prefix ? `${prefix}.${varName}` : varName)
          } else if (ts.isObjectLiteralExpression(init)) {
            for (const prop of init.properties) {
              if (ts.isMethodDeclaration(prop) && prop.body) {
                const mName = propNameText(prop.name)
                if (mName) register(mName, `${q}.${mName}`, prop, prop, prop.name)
              } else if (ts.isPropertyAssignment(prop)) {
                const mName = propNameText(prop.name)
                const val = unwrapExpr(prop.initializer)
                if (mName && (ts.isArrowFunction(val) || ts.isFunctionExpression(val))) {
                  register(mName, `${q}.${mName}`, val, prop, prop.name)
                }
              }
            }
          }
        }
      } else if (ts.isExportAssignment(stmt)) {
        const expr = unwrapExpr(stmt.expression)
        if (ts.isArrowFunction(expr) || ts.isFunctionExpression(expr)) {
          register('default', prefix ? `${prefix}.default` : 'default', expr, stmt)
        }
      } else if (ts.isModuleDeclaration(stmt) && stmt.body && ts.isModuleBlock(stmt.body)) {
        const modName = stmt.name.text
        const nextPrefix = prefix ? `${prefix}.${modName}` : modName
        for (const inner of stmt.body.statements) {
          visitStatement(inner, nextPrefix)
        }
      }
    }

    for (const stmt of sf.statements) {
      visitStatement(stmt, '')
    }
  }

  return results
}

// --- JSDoc annotation parser ----------------------------------------------------------------------------------------

const EFFECT_ALIASES: Record<string, EffectKind> = {
  fs: 'Fs',
  net: 'Net',
  alloc: 'Alloc',
  nondet: 'Nondet',
  ffi: 'Ffi',
  unsafeop: 'UnsafeOp',
  unsafe_op: 'UnsafeOp',
  unsafe: 'UnsafeOp',
  globalstate: 'GlobalState',
  global_state: 'GlobalState',
  global: 'GlobalState',
  panic: 'Panic',
  iostd: 'IoStd',
  io_std: 'IoStd',
  io: 'IoStd',
  async: 'Async',
  unknowncall: 'UnknownCall',
  unknown_call: 'UnknownCall',
  unknown: 'UnknownCall',
}

export function parseEffectKindName(raw: string): EffectKind | undefined {
  const key = raw.trim().toLowerCase().replace(/-/g, '_')
  return EFFECT_ALIASES[key]
}

export function getLeadingCommentText(sf: ts.SourceFile, node: ts.Node): string {
  const fullText = sf.getFullText()
  const ranges = ts.getLeadingCommentRanges(fullText, node.pos)
  if (!ranges || ranges.length === 0) return ''
  return ranges.map(r => fullText.slice(r.pos, r.end)).join('\n')
}

function parseEffectList(text: string): {pure: boolean, kinds: EffectKind[]} {
  let pure = false
  const kinds = new Set<EffectKind>()
  for (const raw of text.split(/[,\s]+/)) {
    const tok = raw.trim().toLowerCase()
    if (!tok) continue
    if (tok === 'pure' || tok === 'none') {
      pure = true
      continue
    }
    const parsed = parseEffectKindName(tok)
    if (parsed) kinds.add(parsed)
  }
  return {pure, kinds: sortEffects(kinds)}
}

export function parseEffectAnnotations(sf: ts.SourceFile, anchor: ts.Node, fnNode: ts.Node): TsEffectAnnotations {
  const rawComments = anchor === fnNode
    ? getLeadingCommentText(sf, anchor)
    : `${getLeadingCommentText(sf, anchor)}\n${getLeadingCommentText(sf, fnNode)}`

  let declaredPure = false
  let allowedSet: Set<EffectKind> | undefined
  const forbiddenSet = new Set<EffectKind>()
  let noAlloc = false

  const lines = rawComments
    .replace(/\/\*\*|\*\/|\/\*/g, '')
    .split('\n')
    .map(l => l.replace(/^\s*(?:\*|\/\/)\s?/, '').trim())

  for (const line of lines) {
    const effMatch = /^@effects\b(.*)$/i.exec(line)
    if (effMatch) {
      const parsed = parseEffectList(effMatch[1] ?? '')
      if (parsed.pure && parsed.kinds.length === 0) {
        declaredPure = true
        allowedSet = new Set<EffectKind>()
      } else {
        if (!allowedSet) allowedSet = new Set<EffectKind>()
        for (const k of parsed.kinds) allowedSet.add(k)
      }
      continue
    }
    const forbidMatch = /^@forbidEffects\b(.*)$/i.exec(line)
    if (forbidMatch) {
      const parsed = parseEffectList(forbidMatch[1] ?? '')
      for (const k of parsed.kinds) forbiddenSet.add(k)
      continue
    }
    if (/^@noAlloc\b/i.test(line)) {
      noAlloc = true
      forbiddenSet.add('Alloc')
    }
  }

  return {
    declaredPure,
    ...(allowedSet !== undefined ? {allowedEffects: sortEffects(allowedSet)} : {}),
    forbiddenEffects: sortEffects(forbiddenSet),
    noAlloc,
  }
}

function sortEffects(effects: Iterable<EffectKind>): EffectKind[] {
  const rank = new Map<EffectKind, number>(EFFECT_KINDS.map((k, i) => [k, i]))
  return [...new Set(effects)].sort((a, b) => (rank.get(a) ?? 99) - (rank.get(b) ?? 99))
}

// --- Canonical SHA-256 effect digest --------------------------------------------------------------------------------

export function computeEffectDigest(params: {
  effects: readonly EffectKind[]
  effectServices: readonly string[]
  effectErrors: readonly string[]
  annotations: TsEffectAnnotations
}): string {
  const payload = JSON.stringify({
    effects: sortEffects(params.effects),
    effectServices: [...new Set(params.effectServices)].sort(),
    effectErrors: [...new Set(params.effectErrors)].sort(),
    annotations: {
      declaredPure: params.annotations.declaredPure,
      allowedEffects: params.annotations.allowedEffects ? sortEffects(params.annotations.allowedEffects) : null,
      forbiddenEffects: sortEffects(params.annotations.forbiddenEffects),
      noAlloc: params.annotations.noAlloc,
    },
  })
  return createHash('sha256').update(payload).digest('hex')
}

// --- Builtin / module effect classification tables ------------------------------------------------------------------

const FS_MODULES = new Set(['node:fs', 'fs', 'fs/promises', 'node:fs/promises'])
const NET_MODULES = new Set([
  'node:http', 'http', 'node:https', 'https', 'node:http2', 'http2',
  'node:net', 'net', 'node:dgram', 'dgram', 'node:tls', 'tls', 'node:dns', 'dns', 'node:dns/promises', 'dns/promises',
])
const FFI_MODULES = new Set([
  'bun:ffi', 'node:child_process', 'child_process', 'node:worker_threads', 'worker_threads', 'node:vm', 'vm',
])
const CRYPTO_MODULES = new Set(['node:crypto', 'crypto'])
const CRYPTO_NONDET_FNS = new Set([
  'randomUUID', 'getRandomValues', 'randomBytes', 'randomInt', 'randomFill', 'randomFillSync',
  'generateKey', 'generateKeySync', 'generateKeyPair', 'generateKeyPairSync', 'generatePrime', 'generatePrimeSync',
])
const CRYPTO_PURE_FNS = new Set([
  'createHash', 'createHmac', 'timingSafeEqual', 'hash', 'pbkdf2Sync', 'scryptSync',
])

const ALLOC_CONSTRUCTORS = new Set([
  'Array', 'Uint8Array', 'Int8Array', 'Uint16Array', 'Int16Array',
  'Uint32Array', 'Int32Array', 'Float32Array', 'Float64Array',
  'BigInt64Array', 'BigUint64Array', 'Uint8ClampedArray',
  'ArrayBuffer', 'SharedArrayBuffer', 'DataView',
  'Map', 'Set', 'WeakMap', 'WeakSet',
])

const PURE_ERROR_CONSTRUCTORS = new Set([
  'Error', 'TypeError', 'RangeError', 'SyntaxError', 'ReferenceError', 'URIError', 'EvalError', 'AggregateError',
])

const PURE_GLOBAL_FNS = new Set([
  'Number', 'Boolean', 'String', 'BigInt', 'Symbol', 'parseInt', 'parseFloat', 'isNaN', 'isFinite',
  'encodeURI', 'decodeURI', 'encodeURIComponent', 'decodeURIComponent',
])

const PURE_MATH_METHODS = new Set([
  'abs', 'acos', 'acosh', 'asin', 'asinh', 'atan', 'atan2', 'atanh', 'cbrt', 'ceil', 'clz32',
  'cos', 'cosh', 'exp', 'expm1', 'floor', 'fround', 'hypot', 'imul', 'log', 'log10', 'log1p',
  'log2', 'max', 'min', 'pow', 'round', 'sign', 'sin', 'sinh', 'sqrt', 'tan', 'tanh', 'trunc',
])

const PURE_NUMBER_METHODS = new Set([
  'isFinite', 'isInteger', 'isNaN', 'isSafeInteger', 'parseFloat', 'parseInt',
])

const PURE_OBJECT_METHODS = new Set([
  'keys', 'values', 'entries', 'hasOwn', 'is', 'freeze', 'fromEntries', 'getOwnPropertyNames', 'getPrototypeOf',
])

const PURE_ARRAY_STATIC = new Set(['isArray'])
const ALLOC_ARRAY_STATIC = new Set(['from', 'of'])

const PURE_VALUE_METHODS = new Set([
  // String methods
  'slice', 'substring', 'substr', 'trim', 'trimStart', 'trimEnd', 'toLowerCase', 'toUpperCase',
  'startsWith', 'endsWith', 'includes', 'indexOf', 'lastIndexOf', 'split', 'replace', 'replaceAll',
  'padStart', 'padEnd', 'repeat', 'charAt', 'charCodeAt', 'codePointAt', 'at', 'concat', 'match',
  'localeCompare', 'normalize', 'search', 'toString', 'valueOf',
  // Number / BigInt methods
  'toFixed', 'toExponential', 'toPrecision',
  // Array / TypedArray / ReadonlyArray read & higher-order methods
  'join', 'map', 'filter', 'reduce', 'reduceRight', 'every', 'some', 'find', 'findIndex',
  'findLast', 'findLastIndex', 'flat', 'flatMap', 'forEach', 'entries', 'keys', 'values',
  'toSorted', 'toReversed', 'toSpliced', 'with',
  // Map / Set read methods
  'get', 'has',
  // RegExp
  'test', 'exec',
  // Date deterministic getters
  'getTime', 'valueOf', 'toISOString', 'getUTCFullYear', 'getUTCMonth', 'getUTCDate',
])

const CONTAINER_MUTATING_METHODS = new Set([
  'set', 'add', 'delete', 'clear',
  'push', 'pop', 'shift', 'unshift', 'splice', 'sort', 'reverse', 'fill', 'copyWithin',
])

const PROMISE_STATIC_METHODS = new Set([
  'all', 'race', 'any', 'allSettled', 'resolve', 'reject', 'withResolvers', 'try',
])

const EFFECT_TS_MODULES = new Set(['effect', 'effect/Effect'])
const PURE_EFFECT_TS_CONSTRUCTORS = new Set([
  'succeed', 'fail', 'die', 'sync', 'suspend', 'gen', 'fn', 'fnUntraced', 'map', 'flatMap',
  'andThen', 'tap', 'catchAll', 'catchTag', 'catchTags', 'orElse', 'zip', 'all', 'pipe',
  'void', 'unit', 'provide', 'provideService', 'serviceFunctionEffect', 'fromNullable',
])

// --- Import resolution helper ---------------------------------------------------------------------------------------

type ImportBinding = {
  moduleSpecifier: string
  importedName: string // '*' for namespace, 'default' for default import, or named export
}

function collectFileImports(sf: ts.SourceFile): Map<string, ImportBinding> {
  const imports = new Map<string, ImportBinding>()
  for (const stmt of sf.statements) {
    if (!ts.isImportDeclaration(stmt) || !ts.isStringLiteral(stmt.moduleSpecifier)) continue
    const mod = stmt.moduleSpecifier.text
    const clause = stmt.importClause
    if (!clause) continue
    if (clause.name) {
      imports.set(clause.name.text, {moduleSpecifier: mod, importedName: 'default'})
    }
    const bindings = clause.namedBindings
    if (bindings) {
      if (ts.isNamespaceImport(bindings)) {
        imports.set(bindings.name.text, {moduleSpecifier: mod, importedName: '*'})
      } else if (ts.isNamedImports(bindings)) {
        for (const el of bindings.elements) {
          const importedName = el.propertyName ? el.propertyName.text : el.name.text
          imports.set(el.name.text, {moduleSpecifier: mod, importedName})
        }
      }
    }
  }
  return imports
}

function effectForModule(mod: string, memberName?: string): EffectKind | 'pure' | undefined {
  if (FS_MODULES.has(mod)) return 'Fs'
  if (NET_MODULES.has(mod)) return 'Net'
  if (FFI_MODULES.has(mod)) return 'Ffi'
  if (CRYPTO_MODULES.has(mod)) {
    if (memberName && CRYPTO_NONDET_FNS.has(memberName)) return 'Nondet'
    if (memberName && CRYPTO_PURE_FNS.has(memberName)) return 'pure'
    return 'Nondet'
  }
  if (EFFECT_TS_MODULES.has(mod) || mod.startsWith('effect/')) {
    if (!memberName || PURE_EFFECT_TS_CONSTRUCTORS.has(memberName)) return 'pure'
    return undefined
  }
  return undefined
}

// --- Effect-TS channel extraction -----------------------------------------------------------------------------------

function extractUnionTypeNames(type: ts.Type, checker: ts.TypeChecker): string[] {
  if ((type.flags & ts.TypeFlags.Never) !== 0) return []
  if (type.isUnion()) {
    const names = new Set<string>()
    for (const part of type.types) {
      if ((part.flags & ts.TypeFlags.Never) !== 0) continue
      names.add(checker.typeToString(part))
    }
    return [...names].sort()
  }
  const str = checker.typeToString(type)
  return str === 'never' ? [] : [str]
}

function extractTypeNodeNames(node: ts.TypeNode | undefined): string[] {
  if (!node) return []
  if (node.kind === ts.SyntaxKind.NeverKeyword) return []
  if (ts.isUnionTypeNode(node)) {
    const out = new Set<string>()
    for (const part of node.types) {
      for (const n of extractTypeNodeNames(part)) out.add(n)
    }
    return [...out].sort()
  }
  const txt = node.getText().trim()
  return txt === 'never' ? [] : [txt]
}

function extractEffectTsChannels(
  fnNode: ts.FunctionLikeDeclaration,
  checker: ts.TypeChecker,
): {effectServices: string[], effectErrors: string[]} {
  // 1. Inspect resolved return type via TypeChecker
  const sig = checker.getSignatureFromDeclaration(fnNode)
  if (sig) {
    const retType = checker.getReturnTypeOfSignature(sig)
    const sym = retType.aliasSymbol ?? retType.getSymbol()
    const symName = sym?.getName()
    const isEffectType = symName === 'Effect' || /\bEffectTypeId\b/.test(checker.typeToString(retType))
    if (isEffectType) {
      const typeArgs = retType.aliasTypeArguments
        ?? ((retType.flags & ts.TypeFlags.Object) !== 0 ? checker.getTypeArguments(retType as ts.TypeReference) : undefined)
      if (typeArgs && typeArgs.length >= 1) {
        const errType = typeArgs[1]
        const reqType = typeArgs[2]
        const effectErrors = errType ? extractUnionTypeNames(errType, checker) : []
        const effectServices = reqType ? extractUnionTypeNames(reqType, checker) : []
        if (effectErrors.length > 0 || effectServices.length > 0 || typeArgs.length >= 2) {
          return {effectServices, effectErrors}
        }
      }
    }
  }

  // 2. Fallback: explicit return type annotation `Effect<A, E, R>` or `Effect.Effect<A, E, R>`
  const retAnn = fnNode.type
  if (retAnn && ts.isTypeReferenceNode(retAnn)) {
    const typeName = retAnn.typeName.getText()
    if (typeName === 'Effect' || typeName.endsWith('.Effect')) {
      const args = retAnn.typeArguments
      if (args && args.length >= 2) {
        return {
          effectErrors: extractTypeNodeNames(args[1]),
          effectServices: extractTypeNodeNames(args[2]),
        }
      }
    }
  }

  return {effectServices: [], effectErrors: []}
}

// --- Scope & mutation analysis helpers ------------------------------------------------------------------------------

function isNodeInside(node: ts.Node, ancestor: ts.Node): boolean {
  let cur: ts.Node | undefined = node
  while (cur) {
    if (cur === ancestor) return true
    cur = cur.parent
  }
  return false
}

function rootIdentifierOf(expr: ts.Expression): ts.Identifier | undefined {
  let cur = unwrapExpr(expr)
  while (ts.isPropertyAccessExpression(cur) || ts.isElementAccessExpression(cur)) {
    cur = unwrapExpr(cur.expression)
  }
  return ts.isIdentifier(cur) ? cur : undefined
}

function isGlobalRootName(name: string): boolean {
  return name === 'globalThis' || name === 'window' || name === 'global'
}

function isOuterScopedSymbol(
  ident: ts.Identifier,
  fnNode: ts.FunctionLikeDeclaration,
  checker: ts.TypeChecker,
): {outer: boolean, declKind: 'global' | 'module-var' | 'outer-container' | 'local' | 'param'} {
  if (isGlobalRootName(ident.text)) {
    return {outer: true, declKind: 'global'}
  }
  const sym = checker.getSymbolAtLocation(ident)
  const decls = sym?.declarations
  if (!decls || decls.length === 0) {
    return {outer: false, declKind: 'local'}
  }
  const decl = decls[0]!
  if (ts.isParameter(decl) && isNodeInside(decl, fnNode)) {
    return {outer: false, declKind: 'param'}
  }
  if (isNodeInside(decl, fnNode)) {
    return {outer: false, declKind: 'local'}
  }
  if (ts.isVariableDeclaration(decl)) {
    const list = decl.parent
    const isConst = ts.isVariableDeclarationList(list) && (list.flags & ts.NodeFlags.Const) !== 0
    return {outer: true, declKind: isConst ? 'outer-container' : 'module-var'}
  }
  return {outer: true, declKind: 'outer-container'}
}

function isAssignmentOperator(kind: ts.SyntaxKind): boolean {
  return kind === ts.SyntaxKind.EqualsToken
    || kind === ts.SyntaxKind.PlusEqualsToken
    || kind === ts.SyntaxKind.MinusEqualsToken
    || kind === ts.SyntaxKind.AsteriskEqualsToken
    || kind === ts.SyntaxKind.SlashEqualsToken
    || kind === ts.SyntaxKind.PercentEqualsToken
    || kind === ts.SyntaxKind.AsteriskAsteriskEqualsToken
    || kind === ts.SyntaxKind.LessThanLessThanEqualsToken
    || kind === ts.SyntaxKind.GreaterThanGreaterThanEqualsToken
    || kind === ts.SyntaxKind.GreaterThanGreaterThanGreaterThanEqualsToken
    || kind === ts.SyntaxKind.AmpersandEqualsToken
    || kind === ts.SyntaxKind.BarEqualsToken
    || kind === ts.SyntaxKind.CaretEqualsToken
    || kind === ts.SyntaxKind.BarBarEqualsToken
    || kind === ts.SyntaxKind.AmpersandAmpersandEqualsToken
    || kind === ts.SyntaxKind.QuestionQuestionEqualsToken
}

function propertyChainOf(expr: ts.Expression): string[] | undefined {
  const cur = unwrapExpr(expr)
  if (ts.isIdentifier(cur)) return [cur.text]
  if (ts.isPropertyAccessExpression(cur)) {
    const left = propertyChainOf(cur.expression)
    return left ? [...left, cur.name.text] : undefined
  }
  return undefined
}

// --- Direct effect analyzer for one function ------------------------------------------------------------------------

type LocalFnIndex = {
  byNode: Map<ts.Node, CollectedTsFunction>
  bySymbol: Map<ts.Symbol, CollectedTsFunction>
  byFileAndName: Map<string, CollectedTsFunction>
}

function buildLocalFnIndex(fns: readonly CollectedTsFunction[]): LocalFnIndex {
  const byNode = new Map<ts.Node, CollectedTsFunction>()
  const bySymbol = new Map<ts.Symbol, CollectedTsFunction>()
  const byFileAndName = new Map<string, CollectedTsFunction>()
  for (const fn of fns) {
    byNode.set(fn.node, fn)
    if (fn.ownerSymbol) bySymbol.set(fn.ownerSymbol, fn)
    byFileAndName.set(`${fn.sf.fileName}::${fn.qualifiedName}`, fn)
  }
  return {byNode, bySymbol, byFileAndName}
}

function resolveLocalFunction(
  expr: ts.Expression,
  enclosingFn: CollectedTsFunction,
  checker: ts.TypeChecker,
  index: LocalFnIndex,
): CollectedTsFunction | undefined {
  const target = unwrapExpr(expr)
  let sym = checker.getSymbolAtLocation(target)
  if (sym && (sym.flags & ts.SymbolFlags.Alias) !== 0) {
    sym = checker.getAliasedSymbol(sym)
  }
  if (sym) {
    const bySym = index.bySymbol.get(sym)
    if (bySym) return bySym
    for (const decl of sym.declarations ?? []) {
      const direct = index.byNode.get(decl)
      if (direct) return direct
      if (ts.isVariableDeclaration(decl) && decl.initializer) {
        const init = unwrapExpr(decl.initializer)
        const hit = index.byNode.get(init)
        if (hit) return hit
      }
      if (ts.isPropertyAssignment(decl)) {
        const init = unwrapExpr(decl.initializer)
        const hit = index.byNode.get(init)
        if (hit) return hit
      }
      if (ts.isPropertyDeclaration(decl) && decl.initializer) {
        const init = unwrapExpr(decl.initializer)
        const hit = index.byNode.get(init)
        if (hit) return hit
      }
    }
  }
  // Fallback for `this.method()` inside the same class
  if (ts.isPropertyAccessExpression(target) && target.expression.kind === ts.SyntaxKind.ThisKeyword) {
    const dot = enclosingFn.qualifiedName.lastIndexOf('.')
    if (dot > 0) {
      const clsPrefix = enclosingFn.qualifiedName.slice(0, dot)
      const hit = index.byFileAndName.get(`${enclosingFn.sf.fileName}::${clsPrefix}.${target.name.text}`)
      if (hit) return hit
    }
  }
  // Fallback for same-file plain identifier or object method `obj.m`
  const chain = propertyChainOf(target)
  if (chain) {
    const hit = index.byFileAndName.get(`${enclosingFn.sf.fileName}::${chain.join('.')}`)
    if (hit) return hit
  }
  return undefined
}

function analyzeDirectFunction(
  fn: CollectedTsFunction,
  checker: ts.TypeChecker,
  fileImports: Map<string, ImportBinding>,
  index: LocalFnIndex,
  flagTsIgnore: boolean,
): {
  directWitnesses: TsEffectWitness[]
  callees: Map<string, TsEffectLocation>
  effectServices: string[]
  effectErrors: string[]
} {
  const directWitnesses: TsEffectWitness[] = []
  const callees = new Map<string, TsEffectLocation>()
  const sf = fn.sf

  const addEffect = (effect: EffectKind, callee: string, node: ts.Node, reason: string): void => {
    directWitnesses.push({
      effect,
      callee,
      callChain: [fn.qualifiedName],
      location: locationOf(sf, node, fn.file),
      reason,
    })
  }

  // 1. Check async modifier on the function itself
  const hasAsyncMod = ts.canHaveModifiers(fn.node)
    && (ts.getModifiers(fn.node)?.some(m => m.kind === ts.SyntaxKind.AsyncKeyword) ?? false)
  if (hasAsyncMod) {
    addEffect('Async', 'async', fn.node, 'function is declared async')
  }

  // 2. Check @ts-ignore / @ts-expect-error comments inside the function span
  if (flagTsIgnore && fn.node.body) {
    const fullText = sf.getFullText()
    const bodyStart = fn.node.getStart(sf)
    const bodyEnd = fn.node.end
    const slice = fullText.slice(bodyStart, bodyEnd)
    const directiveRe = /\/\/[^\n]*@(ts-ignore|ts-expect-error)|\/\*[\s\S]*?@(ts-ignore|ts-expect-error)[\s\S]*?\*\//g
    let m: RegExpExecArray | null = directiveRe.exec(slice)
    while (m !== null) {
      const directive = m[1] ?? m[2] ?? 'ts-ignore'
      const pos = bodyStart + m.index
      const {line, character} = sf.getLineAndCharacterOfPosition(pos)
      directWitnesses.push({
        effect: 'UnsafeOp',
        callee: `@${directive}`,
        callChain: [fn.qualifiedName],
        location: {file: fn.file, line: line + 1, column: character + 1},
        reason: `type-checker suppression comment @${directive}`,
      })
      m = directiveRe.exec(slice)
    }
  }

  const recordCallee = (target: CollectedTsFunction, node: ts.Node): void => {
    if (!callees.has(target.defId)) {
      callees.set(target.defId, locationOf(sf, node, fn.file))
    }
  }

  const checkCallbackArgs = (args: readonly ts.Expression[]): void => {
    for (const arg of args) {
      const unwrapped = unwrapExpr(arg)
      if (ts.isArrowFunction(unwrapped) || ts.isFunctionExpression(unwrapped)) {
        // Inline callback will be visited by AST traversal; nothing extra needed
        continue
      }
      // If a named function reference is passed as callback (e.g. `xs.map(myFn)`), link it!
      const localTarget = resolveLocalFunction(unwrapped, fn, checker, index)
      if (localTarget) {
        recordCallee(localTarget, arg)
        continue
      }
      // If callback argument has a callable type (opaque callback parameter), fail closed!
      const argType = checker.getTypeAtLocation(unwrapped)
      if (
        (argType.flags & ts.TypeFlags.Any) !== 0
        || checker.getSignaturesOfType(argType, ts.SignatureKind.Call).length > 0
      ) {
        addEffect('UnknownCall', unwrapped.getText(sf), arg, `opaque callback argument \`${unwrapped.getText(sf)}\` passed to higher-order method`)
      }
    }
  }

  const classifyCall = (node: ts.CallExpression): void => {
    const calleeExpr = unwrapExpr(node.expression)

    // Dynamic computed call: obj[k]()
    if (ts.isElementAccessExpression(calleeExpr)) {
      addEffect('UnknownCall', calleeExpr.getText(sf), node, `dynamic computed call \`${calleeExpr.getText(sf)}()\``)
      return
    }

    // Resolve local project function first
    const localTarget = resolveLocalFunction(calleeExpr, fn, checker, index)
    if (localTarget) {
      recordCallee(localTarget, node)
      return
    }

    // Property-chain matching (`Date.now`, `console.log`, `Bun.file`, `fs.readFileSync`, etc.)
    const rawChain = propertyChainOf(calleeExpr)
    const chain = rawChain && rawChain.length >= 2 && isGlobalRootName(rawChain[0]!) && !CONTAINER_MUTATING_METHODS.has(rawChain.at(-1)!)
      ? rawChain.slice(1)
      : rawChain
    if (chain && chain.length >= 1) {
      const root = chain[0]!
      const joined = chain.join('.')

      // Check imports for root identifier
      const imp = fileImports.get(root)
      if (imp) {
        const memberName = imp.importedName === '*' ? chain[1] : imp.importedName
        const modEff = effectForModule(imp.moduleSpecifier, memberName)
        if (modEff === 'pure') return
        if (modEff !== undefined) {
          addEffect(modEff, `${imp.moduleSpecifier}.${memberName ?? 'default'}`, node, `call to \`${joined}\` imported from '${imp.moduleSpecifier}'`)
          return
        }
        // Unresolved external package import -> fail-closed UnknownCall
        addEffect('UnknownCall', `${imp.moduleSpecifier}.${memberName ?? 'default'}`, node, `unresolved external call \`${joined}\` from '${imp.moduleSpecifier}'`)
        return
      }

      // 1-segment global calls
      if (chain.length === 1) {
        if (root === 'fetch') {
          addEffect('Net', 'fetch', node, 'network request via fetch()')
          return
        }
        if (root === 'dlopen') {
          addEffect('Ffi', 'dlopen', node, 'FFI call via dlopen()')
          return
        }
        if (root === 'eval' || root === 'Function') {
          addEffect('Ffi', root, node, `dynamic code execution via ${root}()`)
          return
        }
        if (root === 'setTimeout' || root === 'setInterval' || root === 'queueMicrotask' || root === 'setImmediate') {
          addEffect('Async', root, node, `async scheduling via ${root}()`)
          return
        }
        if (PURE_GLOBAL_FNS.has(root) || PURE_ERROR_CONSTRUCTORS.has(root)) {
          return
        }
        if (root === 'Array') {
          addEffect('Alloc', 'Array', node, 'allocation via Array()')
          return
        }
        // Check if it's a locally declared helper arrow/function inside this function body
        const sym = checker.getSymbolAtLocation(calleeExpr)
        const decl = sym?.declarations?.[0]
        if (decl && isNodeInside(decl, fn.node)) {
          if (ts.isParameter(decl)) {
            addEffect('UnknownCall', root, node, `call to opaque callback parameter \`${root}()\``)
            return
          }
          if (ts.isFunctionDeclaration(decl)) return
          if (ts.isVariableDeclaration(decl) && decl.initializer) {
            const init = unwrapExpr(decl.initializer)
            if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) return
          }
          addEffect('UnknownCall', root, node, `call to dynamic local callable \`${root}()\``)
          return
        }
        addEffect('UnknownCall', root, node, `unresolved call to \`${root}()\``)
        return
      }

      // Multi-segment chains: check known globals
      const second = chain[1]!
      if (root === 'console') {
        addEffect('IoStd', joined, node, `standard I/O via ${joined}()`)
        return
      }
      if (root === 'process' && (second === 'stdout' || second === 'stderr' || second === 'stdin')) {
        addEffect('IoStd', joined, node, `standard I/O via ${joined}()`)
        return
      }
      if (root === 'process' && (second === 'hrtime' || second === 'uptime' || second === 'cpuUsage' || second === 'memoryUsage')) {
        addEffect('Nondet', joined, node, `nondeterministic runtime query ${joined}()`)
        return
      }
      if (root === 'process' && second === 'exit') {
        addEffect('Panic', joined, node, 'process termination via process.exit()')
        return
      }
      if (root === 'Bun') {
        if (second === 'file' || second === 'write') {
          addEffect('Fs', joined, node, `filesystem access via ${joined}()`)
          return
        }
        if (second === 'serve' || second === 'connect' || second === 'listen') {
          addEffect('Net', joined, node, `network operation via ${joined}()`)
          return
        }
        if (second === 'spawn' || second === 'spawnSync') {
          addEffect('Ffi', joined, node, `subprocess/FFI via ${joined}()`)
          return
        }
        if (second === 'nanoseconds') {
          addEffect('Nondet', joined, node, `nondeterministic clock ${joined}()`)
          return
        }
      }
      if (root === 'Date' && second === 'now') {
        addEffect('Nondet', 'Date.now', node, 'nondeterministic wall clock Date.now()')
        return
      }
      if (root === 'Math') {
        if (second === 'random') {
          addEffect('Nondet', 'Math.random', node, 'nondeterministic RNG Math.random()')
          return
        }
        if (PURE_MATH_METHODS.has(second)) return
      }
      if (root === 'performance' && second === 'now') {
        addEffect('Nondet', 'performance.now', node, 'nondeterministic clock performance.now()')
        return
      }
      if (root === 'crypto' && CRYPTO_NONDET_FNS.has(second)) {
        addEffect('Nondet', joined, node, `nondeterministic crypto call ${joined}()`)
        return
      }
      if (root === 'Buffer' && (second === 'alloc' || second === 'allocUnsafe' || second === 'allocUnsafeSlow' || second === 'from' || second === 'concat')) {
        addEffect('Alloc', joined, node, `buffer allocation via ${joined}()`)
        return
      }
      if (root === 'Promise' && PROMISE_STATIC_METHODS.has(second)) {
        addEffect('Async', joined, node, `promise combinator ${joined}()`)
        return
      }
      if (root === 'WebAssembly' && second.startsWith('instantiate')) {
        addEffect('Ffi', joined, node, `WebAssembly instantiation ${joined}()`)
        return
      }
      if (root === 'Number' && PURE_NUMBER_METHODS.has(second)) return
      if (root === 'Array') {
        if (PURE_ARRAY_STATIC.has(second)) return
        if (ALLOC_ARRAY_STATIC.has(second)) {
          addEffect('Alloc', joined, node, `array allocation via ${joined}()`)
          return
        }
      }
      if (root === 'Object') {
        if (PURE_OBJECT_METHODS.has(second)) return
        if (second === 'assign' && node.arguments.length >= 1) {
          const targetRoot = rootIdentifierOf(node.arguments[0]!)
          if (targetRoot && isOuterScopedSymbol(targetRoot, fn.node, checker).outer) {
            addEffect('GlobalState', 'Object.assign', node, `mutation of outer-scoped object \`${targetRoot.text}\` via Object.assign()`)
          }
          return
        }
      }
      if (root === 'JSON') {
        if (second === 'stringify') return
        if (second === 'parse') {
          addEffect('Panic', 'JSON.parse', node, 'JSON.parse() may throw on invalid input')
          return
        }
      }
    }

    // Method calls on expressions (`receiver.method(...)`)
    if (ts.isPropertyAccessExpression(calleeExpr)) {
      const methodName = calleeExpr.name.text
      const receiver = unwrapExpr(calleeExpr.expression)
      const receiverType = checker.getTypeAtLocation(receiver)
      const calleeType = checker.getTypeAtLocation(calleeExpr)

      // Check container mutation on outer-scoped container or globalThis
      if (CONTAINER_MUTATING_METHODS.has(methodName)) {
        const rootId = rootIdentifierOf(receiver)
        if (rootId && isOuterScopedSymbol(rootId, fn.node, checker).outer) {
          addEffect('GlobalState', `${rootId.text}.${methodName}`, node, `mutation of outer-scoped container \`${rootId.text}\` via .${methodName}()`)
          return
        }
        // Mutating a local container (e.g. local array/Map/Set created inside this function) is local, not GlobalState
        if (rootId && !isOuterScopedSymbol(rootId, fn.node, checker).outer) {
          return
        }
      }

      // Promise .then / .catch / .finally on a Promise receiver
      if (methodName === 'then' || methodName === 'catch' || methodName === 'finally') {
        const symName = receiverType.getSymbol()?.getName()
        if (symName === 'Promise') {
          addEffect('Async', `Promise.${methodName}`, node, `async continuation via .${methodName}()`)
          checkCallbackArgs(node.arguments)
          return
        }
      }

      // Fail-closed on `any`-typed callee or receiver
      if ((calleeType.flags & ts.TypeFlags.Any) !== 0 || (receiverType.flags & ts.TypeFlags.Any) !== 0) {
        addEffect('UnknownCall', calleeExpr.getText(sf), node, `call on \`any\`-typed expression \`${calleeExpr.getText(sf)}()\``)
        return
      }

      // Known pure value methods on standard built-ins (String, Number, Array, ReadonlyArray, Map, Set, RegExp, Date)
      if (PURE_VALUE_METHODS.has(methodName)) {
        const isHigherOrder = methodName === 'map' || methodName === 'filter' || methodName === 'reduce'
          || methodName === 'reduceRight' || methodName === 'every' || methodName === 'some'
          || methodName === 'find' || methodName === 'findIndex' || methodName === 'findLast'
          || methodName === 'findLastIndex' || methodName === 'flatMap' || methodName === 'forEach'
        if (isHigherOrder && node.arguments.length >= 1) {
          checkCallbackArgs([node.arguments[0]!])
        }
        return
      }

      addEffect('UnknownCall', calleeExpr.getText(sf), node, `unresolved method call \`${calleeExpr.getText(sf)}()\``)
      return
    }

    // Any other callee (e.g. IIFE, returned function `getFn()()`, `any`-typed callee)
    if (ts.isArrowFunction(calleeExpr) || ts.isFunctionExpression(calleeExpr)) {
      // IIFE: body is walked directly
      return
    }
    const calleeType = checker.getTypeAtLocation(calleeExpr)
    if ((calleeType.flags & ts.TypeFlags.Any) !== 0) {
      addEffect('UnknownCall', calleeExpr.getText(sf), node, `call to \`any\`-typed callee \`${calleeExpr.getText(sf)}()\``)
      return
    }
    addEffect('UnknownCall', calleeExpr.getText(sf), node, `call to opaque expression \`${calleeExpr.getText(sf)}()\``)
  }

  const classifyNew = (node: ts.NewExpression): void => {
    const expr = unwrapExpr(node.expression)
    const chain = propertyChainOf(expr)
    const name = chain?.join('.') ?? expr.getText(sf)

    if (name === 'Date') {
      if (!node.arguments || node.arguments.length === 0) {
        addEffect('Nondet', 'new Date()', node, '0-arg new Date() reads current wall clock')
      }
      return
    }
    if (name === 'WebSocket' || name === 'XMLHttpRequest' || name === 'EventSource') {
      addEffect('Net', `new ${name}`, node, `network client allocation via new ${name}()`)
      return
    }
    if (name === 'Promise') {
      addEffect('Async', 'new Promise', node, 'async Promise construction')
      return
    }
    if (name === 'Function') {
      addEffect('Ffi', 'new Function', node, 'dynamic code compilation via new Function()')
      return
    }
    if (ALLOC_CONSTRUCTORS.has(name)) {
      addEffect('Alloc', `new ${name}`, node, `heap container allocation via new ${name}()`)
      return
    }
    if (PURE_ERROR_CONSTRUCTORS.has(name)) {
      return
    }
    // Check if constructing a local class constructor
    const sym = checker.getSymbolAtLocation(expr)
    if (sym) {
      for (const decl of sym.declarations ?? []) {
        if (ts.isClassDeclaration(decl)) {
          const ctor = decl.members.find(ts.isConstructorDeclaration)
          if (ctor) {
            const localCtor = index.byNode.get(ctor)
            if (localCtor) {
              recordCallee(localCtor, node)
              return
            }
          }
          // Default constructor on local class with no explicit body is pure
          return
        }
      }
    }
    // Check module import
    if (chain && chain.length >= 1) {
      const imp = fileImports.get(chain[0]!)
      if (imp) {
        const memberName = imp.importedName === '*' ? chain[1] : imp.importedName
        const modEff = effectForModule(imp.moduleSpecifier, memberName)
        if (modEff && modEff !== 'pure') {
          addEffect(modEff, `new ${name}`, node, `construction of \`${name}\` from '${imp.moduleSpecifier}'`)
          return
        }
        if (modEff === 'pure') return
      }
    }
    addEffect('UnknownCall', `new ${name}`, node, `unresolved constructor \`new ${name}()\``)
  }

  const checkWriteTarget = (target: ts.Expression, opNode: ts.Node): void => {
    const unwrapped = unwrapExpr(target)
    if (ts.isIdentifier(unwrapped)) {
      const scope = isOuterScopedSymbol(unwrapped, fn.node, checker)
      if (scope.outer) {
        addEffect('GlobalState', unwrapped.text, opNode, `assignment to outer-scoped variable \`${unwrapped.text}\``)
      }
      return
    }
    if (ts.isPropertyAccessExpression(unwrapped) || ts.isElementAccessExpression(unwrapped)) {
      const rootId = rootIdentifierOf(unwrapped)
      if (rootId) {
        const scope = isOuterScopedSymbol(rootId, fn.node, checker)
        if (scope.outer) {
          addEffect('GlobalState', unwrapped.getText(sf), opNode, `mutation of outer-scoped state \`${unwrapped.getText(sf)}\``)
        }
      }
      return
    }
    if (ts.isArrayLiteralExpression(unwrapped)) {
      for (const el of unwrapped.elements) {
        if (ts.isSpreadElement(el)) checkWriteTarget(el.expression, opNode)
        else if (!ts.isOmittedExpression(el)) checkWriteTarget(el, opNode)
      }
    } else if (ts.isObjectLiteralExpression(unwrapped)) {
      for (const prop of unwrapped.properties) {
        if (ts.isShorthandPropertyAssignment(prop)) checkWriteTarget(prop.name, opNode)
        else if (ts.isPropertyAssignment(prop)) checkWriteTarget(prop.initializer, opNode)
        else if (ts.isSpreadAssignment(prop)) checkWriteTarget(prop.expression, opNode)
      }
    }
  }

  const visit = (node: ts.Node): void => {
    // Do not descend into nested class declarations that are tracked separately
    if (node !== fn.node && index.byNode.has(node)) {
      return
    }

    if (ts.isThrowStatement(node)) {
      addEffect('Panic', 'throw', node, 'throws an exception')
    } else if (ts.isAwaitExpression(node)) {
      addEffect('Async', 'await', node, 'awaits an async expression')
    } else if (ts.isAsExpression(node)) {
      if (node.type.kind === ts.SyntaxKind.AnyKeyword) {
        addEffect('UnsafeOp', 'as any', node, 'unsafe cast `as any`')
      } else {
        const inner = ts.isParenthesizedExpression(node.expression) ? node.expression.expression : node.expression
        if (
          ts.isAsExpression(inner)
          && (inner.type.kind === ts.SyntaxKind.UnknownKeyword || inner.type.kind === ts.SyntaxKind.AnyKeyword)
        ) {
          addEffect('UnsafeOp', 'as unknown as', node, `unsafe double cast \`${node.getText(sf)}\``)
        }
      }
    } else if (ts.isTypeAssertionExpression(node)) {
      if (node.type.kind === ts.SyntaxKind.AnyKeyword) {
        addEffect('UnsafeOp', '<any>', node, 'unsafe type assertion `<any>`')
      }
    } else if (ts.isBinaryExpression(node) && isAssignmentOperator(node.operatorToken.kind)) {
      checkWriteTarget(node.left, node)
    } else if (
      (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node))
      && (node.operator === ts.SyntaxKind.PlusPlusToken || node.operator === ts.SyntaxKind.MinusMinusToken)
    ) {
      checkWriteTarget(node.operand, node)
    } else if (ts.isDeleteExpression(node)) {
      checkWriteTarget(node.expression, node)
    } else if (ts.isPropertyAccessExpression(node)) {
      // Detect non-call property reads of process.env / Bun.env / process.stdout / process.stderr / process.stdin
      const chain = propertyChainOf(node)
      if (chain && chain.length === 2) {
        const [r, m] = chain
        if ((r === 'process' && m === 'env') || (r === 'Bun' && m === 'env')) {
          addEffect('Nondet', `${r}.env`, node, `environment variable read via ${r}.env`)
        } else if (
          (r === 'process' || r === 'Bun')
          && (m === 'stdout' || m === 'stderr' || m === 'stdin')
          && !(ts.isPropertyAccessExpression(node.parent) && ts.isCallExpression(node.parent.parent))
        ) {
          addEffect('IoStd', `${r}.${m}`, node, `standard stream access via ${r}.${m}`)
        }
      }
    } else if (ts.isCallExpression(node)) {
      classifyCall(node)
    } else if (ts.isNewExpression(node)) {
      classifyNew(node)
    } else if (
      (ts.isArrowFunction(node) || ts.isFunctionExpression(node))
      && node !== fn.node
    ) {
      const nestedAsync = ts.canHaveModifiers(node)
        && (ts.getModifiers(node)?.some(m => m.kind === ts.SyntaxKind.AsyncKeyword) ?? false)
      if (nestedAsync) {
        addEffect('Async', 'async', node, 'nested async function expression')
      }
    }

    ts.forEachChild(node, visit)
  }

  if (fn.node.body) {
    visit(fn.node.body)
  }

  const {effectServices, effectErrors} = extractEffectTsChannels(fn.node, checker)
  return {directWitnesses, callees, effectServices, effectErrors}
}

// --- Policy checking ------------------------------------------------------------------------------------------------

function checkPolicyForFunction(
  summary: TsFnEffectSummary,
  policy: TsEffectPolicy,
): TsEffectViolation[] {
  const violations: TsEffectViolation[] = []
  const witnessByEffect = new Map<EffectKind, TsEffectWitness>()
  for (const w of summary.witnesses) {
    if (!witnessByEffect.has(w.effect)) witnessByEffect.set(w.effect, w)
  }

  const allowPanicInPure = policy.allowPanic === true

  for (const eff of summary.effects) {
    const witness = witnessByEffect.get(eff)!

    if (summary.annotations.declaredPure) {
      if (!(allowPanicInPure && eff === 'Panic')) {
        violations.push({
          defId: summary.defId,
          fnName: summary.qualifiedName,
          file: summary.file,
          effect: eff,
          rule: 'declared-pure',
          message: `\`${summary.qualifiedName}\` is declared \`@effects pure\` but performs \`${eff}\` via ${witness.callChain.join(' -> ')} (${witness.reason})`,
          witness,
        })
      }
    } else if (summary.annotations.allowedEffects !== undefined) {
      if (!summary.annotations.allowedEffects.includes(eff)) {
        violations.push({
          defId: summary.defId,
          fnName: summary.qualifiedName,
          file: summary.file,
          effect: eff,
          rule: 'allowed-effects',
          message: `\`${summary.qualifiedName}\` allows [${summary.annotations.allowedEffects.join(', ')}] but performs \`${eff}\` via ${witness.callChain.join(' -> ')}`,
          witness,
        })
      }
    } else if (policy.requirePure) {
      if (!(allowPanicInPure && eff === 'Panic')) {
        violations.push({
          defId: summary.defId,
          fnName: summary.qualifiedName,
          file: summary.file,
          effect: eff,
          rule: 'policy-require-pure',
          message: `policy requires purity, but \`${summary.qualifiedName}\` performs \`${eff}\` via ${witness.callChain.join(' -> ')}`,
          witness,
        })
      }
    }

    if (summary.annotations.noAlloc && eff === 'Alloc') {
      violations.push({
        defId: summary.defId,
        fnName: summary.qualifiedName,
        file: summary.file,
        effect: eff,
        rule: 'no-alloc',
        message: `\`${summary.qualifiedName}\` is marked \`@noAlloc\` but allocates via ${witness.callChain.join(' -> ')} (${witness.reason})`,
        witness,
      })
    } else if (summary.annotations.forbiddenEffects.includes(eff)) {
      violations.push({
        defId: summary.defId,
        fnName: summary.qualifiedName,
        file: summary.file,
        effect: eff,
        rule: 'forbid-effects',
        message: `\`${summary.qualifiedName}\` forbids \`${eff}\` via \`@forbidEffects\` but performs it via ${witness.callChain.join(' -> ')}`,
        witness,
      })
    }

    if (policy.forbid?.includes(eff)) {
      violations.push({
        defId: summary.defId,
        fnName: summary.qualifiedName,
        file: summary.file,
        effect: eff,
        rule: 'policy-forbid',
        message: `policy forbids \`${eff}\`, performed by \`${summary.qualifiedName}\` via ${witness.callChain.join(' -> ')}`,
        witness,
      })
    }

    if (policy.allow !== undefined && !policy.allow.includes(eff)) {
      violations.push({
        defId: summary.defId,
        fnName: summary.qualifiedName,
        file: summary.file,
        effect: eff,
        rule: 'policy-allow',
        message: `policy allows only [${policy.allow.join(', ')}], but \`${summary.qualifiedName}\` performs \`${eff}\` via ${witness.callChain.join(' -> ')}`,
        witness,
      })
    }

    if (policy.forbidUnknownCalls && eff === 'UnknownCall') {
      violations.push({
        defId: summary.defId,
        fnName: summary.qualifiedName,
        file: summary.file,
        effect: eff,
        rule: 'policy-unknown-call',
        message: `policy forbids \`UnknownCall\`, performed by \`${summary.qualifiedName}\` via ${witness.callChain.join(' -> ')} (${witness.reason})`,
        witness,
      })
    }
  }

  return violations
}

// --- Public API -----------------------------------------------------------------------------------------------------

export function analyzeTsEffects(files: TsFilesInput, policy: TsEffectPolicy = {}): TsEffectReport {
  const loaded = createTsProgram(files)
  const collected = collectTsFunctions(loaded)
  const index = buildLocalFnIndex(collected)
  const flagTsIgnore = policy.flagTsIgnore !== false

  const importsByFile = new Map<string, Map<string, ImportBinding>>()
  for (const sf of loaded.sourceFiles) {
    importsByFile.set(sf.fileName, collectFileImports(sf))
  }

  // Pass 1: Direct effects & local call graph
  type WorkNode = {
    fn: CollectedTsFunction
    annotations: TsEffectAnnotations
    directWitnesses: TsEffectWitness[]
    callees: Map<string, TsEffectLocation>
    effectServices: string[]
    effectErrors: string[]
    effective: Map<EffectKind, TsEffectWitness>
  }

  const workNodes = new Map<string, WorkNode>()
  for (const fn of collected) {
    const fileImports = importsByFile.get(fn.sf.fileName) ?? new Map<string, ImportBinding>()
    const direct = analyzeDirectFunction(fn, loaded.checker, fileImports, index, flagTsIgnore)
    const annotations = parseEffectAnnotations(fn.sf, fn.commentAnchor, fn.node)
    const effective = new Map<EffectKind, TsEffectWitness>()
    for (const w of direct.directWitnesses) {
      if (!effective.has(w.effect)) effective.set(w.effect, w)
    }
    workNodes.set(fn.defId, {
      fn,
      annotations,
      directWitnesses: direct.directWitnesses,
      callees: direct.callees,
      effectServices: direct.effectServices,
      effectErrors: direct.effectErrors,
      effective,
    })
  }

  // Pass 2: Cycle-safe fixed-point transitive closure over local call graph
  let changed = true
  while (changed) {
    changed = false
    for (const caller of workNodes.values()) {
      for (const [calleeId, callLoc] of caller.callees) {
        const callee = workNodes.get(calleeId)
        if (!callee) continue
        for (const [eff, calleeWitness] of callee.effective) {
          if (caller.effective.has(eff)) continue
          caller.effective.set(eff, {
            effect: eff,
            callee: calleeWitness.callee,
            callChain: [caller.fn.qualifiedName, ...calleeWitness.callChain],
            location: callLoc,
            reason: calleeWitness.reason,
          })
          changed = true
        }
      }
    }
  }

  // Pass 3: Assemble summaries, canonical SHA-256 digests, and policy violations
  const functions: TsFnEffectSummary[] = []
  const byDefId: Record<string, TsFnEffectSummary> = {}
  const violations: TsEffectViolation[] = []

  for (const node of workNodes.values()) {
    const directEffects = sortEffects(node.directWitnesses.map(w => w.effect))
    const effects = sortEffects(node.effective.keys())
    const witnesses = effects.map(eff => node.effective.get(eff)!)
    const callees = [...node.callees.keys()].sort()
    const effectDigest = computeEffectDigest({
      effects,
      effectServices: node.effectServices,
      effectErrors: node.effectErrors,
      annotations: node.annotations,
    })
    const summary: TsFnEffectSummary = {
      defId: node.fn.defId,
      fnName: node.fn.fnName,
      qualifiedName: node.fn.qualifiedName,
      file: node.fn.file,
      line: node.fn.line,
      column: node.fn.column,
      directEffects,
      effects,
      directWitnesses: node.directWitnesses,
      witnesses,
      callees,
      effectServices: node.effectServices,
      effectErrors: node.effectErrors,
      annotations: node.annotations,
      effectDigest,
      isPure: effects.length === 0,
    }
    functions.push(summary)
    byDefId[summary.defId] = summary
    violations.push(...checkPolicyForFunction(summary, policy))
  }

  const reportPayload = JSON.stringify(
    functions
      .map(f => [f.defId, f.effectDigest])
      .sort((a, b) => (a[0]! < b[0]! ? -1 : a[0]! > b[0]! ? 1 : 0)),
  )
  const reportDigest = createHash('sha256').update(reportPayload).digest('hex')

  return {
    functions,
    byDefId,
    violations,
    clean: violations.length === 0,
    reportDigest,
  }
}

export function analyzeTsSourceEffects(
  code: string,
  policy: TsEffectPolicy = {},
  fileName = 'input.ts',
): TsEffectReport {
  return analyzeTsEffects({[fileName]: code}, policy)
}
