// Static Workflow Determinism & Replay-Safety Auditor for Effect Workflow (`core/effect-workflow-audit.ts`).
//
// Audits Effect v4 (`effect/workflow`) and Effect v3 (`@effect/workflow` and subpaths) workflow
// handlers for replay-breaking nondeterminism, untracked I/O, wall-clock reads, outer mutable
// state, non-workflow service requirements, dynamic/duplicate durable names, nested compensations,
// and nondeterministic retry schedules — with zero runtime or type imports from `effect` or
// `@effect/workflow`.
//
// Also extracts ordered workflow AST summaries (`steps`, `activities`, `clocks`, `deferreds`,
// `compensations`) via `inspectWorkflowSource` so downstream verifiers can lift real workflow
// source directly into formal models.

import {createHash} from 'node:crypto'
import ts from 'typescript'
import {
  collectTsFunctions,
  createTsProgram,
  locationOf,
  propNameText,
  unwrapExpr,
  type CollectedTsFunction,
  type LoadedTsProgram,
  type TsEffectLocation,
  type TsFilesInput,
} from './ts-effects.ts'

// --- Public Types ---------------------------------------------------------------------------------------------------

export type WorkflowViolationKind =
  | 'nondeterminism-outside-activity'
  | 'io-outside-activity'
  | 'clock-outside-activity'
  | 'global-state-outside-activity'
  | 'service-outside-activity'
  | 'dynamic-durable-name'
  | 'duplicate-durable-name'
  | 'nested-compensation'
  | 'nondeterministic-schedule'
  | 'unknown-call-outside-activity'

export type WorkflowDeterminismViolation = {
  kind: WorkflowViolationKind
  workflow: string
  callee: string
  callChain: string[]
  location: TsEffectLocation
  message: string
  suggestion: string
}

export type WorkflowStepAst =
  | {
      kind: 'activity'
      name: string
      dynamicName?: boolean
      canFail?: boolean
      hasCompensation?: boolean
      compensationName?: string
      retryTimes?: number
      location: TsEffectLocation
    }
  | {
      kind: 'sleep'
      name: string
      durationMs?: number
      dynamicName?: boolean
      location: TsEffectLocation
    }
  | {
      kind: 'await'
      name: string
      dynamicName?: boolean
      location: TsEffectLocation
    }

export type WorkflowAuditSummary = {
  workflow: string
  version: 'v4' | 'v3' | 'unknown'
  file: string
  line: number
  column: number
  steps: WorkflowStepAst[]
  activities: string[]
  clocks: string[]
  deferreds: string[]
  compensations: string[]
  effectServices: string[]
  violations: WorkflowDeterminismViolation[]
}

export type WorkflowDeterminismOptions = {
  /** Allow `Effect.log*`, span annotations, `Console.*`, and `console.*` outside activities (default: true). */
  allowLogging?: boolean
  /** Additional Effect service names permitted outside `Activity.make({ execute })`. */
  allowedServices?: readonly string[]
  /** Allow unresolved external calls outside activities (default: true; set false to fail closed). */
  allowUnknownCalls?: boolean
  /** Alias for `allowUnknownCalls: false`: fail closed on unknown calls outside activities. */
  forbidUnknownCalls?: boolean
  /** Allow deterministic template literal names like `` `publish/${round}` `` (default: true). */
  allowTemplateNames?: boolean
  /** Restrict auditing to specific workflow names if provided. */
  workflows?: readonly string[]
}

export type WorkflowDeterminismReport = {
  clean: boolean
  workflows: WorkflowAuditSummary[]
  violations: WorkflowDeterminismViolation[]
  reportDigest: string
}

// --- Internal Types & Classification Tables -------------------------------------------------------------------------

type WorkflowVersion = 'v4' | 'v3' | 'unknown'
type WorkflowPrimitiveModule = 'Workflow' | 'Activity' | 'DurableClock' | 'DurableDeferred' | 'WorkflowEngine'

type ImportBinding = {
  moduleSpecifier: string
  importedName: string
}

type WorkflowDefInfo = {
  name: string
  varName?: string
  version: WorkflowVersion
  file: string
  line: number
  column: number
  node: ts.Node
  sf: ts.SourceFile
  symbol?: ts.Symbol
}

type WorkflowHandlerBinding = {
  workflow: WorkflowDefInfo
  handlerFn: ts.FunctionLikeDeclaration
  handlerRootNode: ts.Node
  extraPipes: ts.Expression[]
  registrationNode: ts.Node
  sf: ts.SourceFile
  file: string
}

type LocalFnIndex = {
  byNode: Map<ts.Node, CollectedTsFunction>
  bySymbol: Map<ts.Symbol, CollectedTsFunction>
  byFileAndName: Map<string, CollectedTsFunction>
}

type DurableNameInfo = {
  name: string
  dynamicName: boolean
  isTemplate: boolean
  nondetCall?: {kind: WorkflowViolationKind, callee: string, callChain: string[], location: TsEffectLocation}
}

type DurableBindingInfo = {
  kind: 'deferred' | 'clock'
  name: string
  dynamicName: boolean
  durationMs?: number
  location: TsEffectLocation
}

const WORKFLOW_MODULES = new Set<WorkflowPrimitiveModule>([
  'Workflow',
  'Activity',
  'DurableClock',
  'DurableDeferred',
  'WorkflowEngine',
])

const ALLOWED_WORKFLOW_SERVICES = new Set([
  'WorkflowEngine',
  'WorkflowInstance',
  'Scope',
  'CurrentAttempt',
  'SuspendOnFailure',
  'CaptureDefects',
  'InMemoryThreshold',
  'never',
  'unknown',
  'any',
  'void',
])

const FS_MODULES = new Set(['node:fs', 'fs', 'node:fs/promises', 'fs/promises'])
const NET_MODULES = new Set([
  'node:http', 'http', 'node:https', 'https', 'node:http2', 'http2',
  'node:net', 'net', 'node:dgram', 'dgram', 'node:tls', 'tls',
  'node:dns', 'dns', 'node:dns/promises', 'dns/promises',
])
const SUBPROCESS_MODULES = new Set([
  'node:child_process', 'child_process', 'node:worker_threads', 'worker_threads', 'bun:ffi', 'node:vm', 'vm',
])
const CRYPTO_MODULES = new Set(['node:crypto', 'crypto'])
const CRYPTO_NONDET_FNS = new Set([
  'randomUUID', 'getRandomValues', 'randomBytes', 'randomInt', 'randomFill', 'randomFillSync',
  'generateKey', 'generateKeySync', 'generateKeyPair', 'generateKeyPairSync', 'generatePrime', 'generatePrimeSync',
])
const CRYPTO_PURE_FNS = new Set([
  'createHash', 'createHmac', 'timingSafeEqual', 'hash', 'pbkdf2Sync', 'scryptSync',
])

const CLOCK_EFFECT_MEMBERS = new Set([
  'currentTimeMillis', 'currentTimeNanos', 'sleep', 'clockWith',
  'currentTimeMillisUnsafe', 'currentTimeNanosUnsafe', 'Clock',
])
const DATETIME_CLOCK_MEMBERS = new Set([
  'now', 'nowAsDate', 'unsafeNow', 'nowUnsafe', 'nowAsDateUnsafe',
])
const EFFECT_CLOCK_MEMBERS = new Set([
  'sleep', 'clock', 'clockWith',
])
const EFFECT_NONDET_MEMBERS = new Set([
  'random', 'randomWith',
])
const EFFECT_LOGGING_MEMBERS = new Set([
  'log', 'logInfo', 'logDebug', 'logWarning', 'logError', 'logFatal', 'logTrace',
  'withLogSpan', 'withSpan', 'annotateLogs', 'annotateLogsScoped', 'annotateCurrentSpan',
])
const EFFECT_SERVICE_ACCESSORS = new Set([
  'service', 'serviceOption', 'serviceOptional', 'serviceWith', 'serviceWithEffect',
  'serviceFunction', 'serviceFunctionEffect', 'serviceFunctions', 'serviceConstants', 'serviceMembers',
])

const EFFECT_IO_MODULES = new Set([
  'FileSystem', 'HttpClient', 'Command', 'Config', 'Terminal', 'KeyValueStore',
])
const EFFECT_IO_MODULE_SPECIFIERS = new Set([
  '@effect/platform/FileSystem', '@effect/platform/HttpClient', '@effect/platform/Command',
  '@effect/platform/Terminal', '@effect/platform/KeyValueStore',
  'effect/FileSystem', 'effect/HttpClient', 'effect/Command', 'effect/Config',
  'effect/unstable/http/HttpClient',
])

const SCHEDULE_CALLBACK_METHODS = new Set([
  'while', 'until', 'whileInput', 'whileOutput', 'untilInput', 'untilOutput',
  'modifyDelay', 'modifyDelayEffect', 'addDelay', 'addDelayEffect',
  'tapInput', 'tapOutput', 'check', 'checkEffect', 'delayed', 'delayedEffect',
  'mapEffect', 'mapBothEffect',
])

const DETERMINISTIC_EFFECT_NAMESPACES = new Set([
  'Effect', 'Exit', 'Option', 'Either', 'Result', 'Schema', 'Duration', 'Cause',
  'Workflow', 'Activity', 'DurableClock', 'DurableDeferred', 'WorkflowEngine', 'WorkflowInstance',
  'DurableQueue', 'DurableRateLimiter', 'Schedule', 'Match', 'Data', 'Brand', 'Redacted',
  'Layer', 'Context', 'ServiceMap', 'Scope', 'Function', 'Pipeable', 'Equal', 'Equivalence',
  'Order', 'Predicate', 'Chunk', 'HashMap', 'HashSet', 'List', 'Record', 'Struct', 'Tuple',
  'Array', 'ReadonlyArray', 'NonEmptyArray', 'String', 'Number', 'Boolean', 'BigInt',
  'DateTime', 'LogLevel', 'Metric', 'Tracer', 'Ref', 'Deferred', 'Queue', 'Latch', 'Stream',
])

const DETERMINISTIC_GLOBAL_FNS = new Set([
  'Number', 'String', 'Boolean', 'BigInt', 'Symbol', 'parseInt', 'parseFloat', 'isNaN', 'isFinite',
  'encodeURI', 'decodeURI', 'encodeURIComponent', 'decodeURIComponent', 'pipe', 'flow', 'structuredClone',
  'Array', 'Object', 'Error', 'TypeError', 'RangeError', 'SyntaxError', 'ReferenceError', 'URIError',
])

const DETERMINISTIC_MATH_METHODS = new Set([
  'abs', 'acos', 'acosh', 'asin', 'asinh', 'atan', 'atan2', 'atanh', 'cbrt', 'ceil', 'clz32',
  'cos', 'cosh', 'exp', 'expm1', 'floor', 'fround', 'hypot', 'imul', 'log', 'log10', 'log1p',
  'log2', 'max', 'min', 'pow', 'round', 'sign', 'sin', 'sinh', 'sqrt', 'tan', 'tanh', 'trunc',
])

const DETERMINISTIC_CONSTRUCTORS = new Set([
  'Error', 'TypeError', 'RangeError', 'SyntaxError', 'ReferenceError', 'URIError', 'EvalError', 'AggregateError',
  'Array', 'Map', 'Set', 'WeakMap', 'WeakSet', 'RegExp', 'URL', 'URLSearchParams',
  'Uint8Array', 'Int8Array', 'Uint16Array', 'Int16Array', 'Uint32Array', 'Int32Array',
  'Float32Array', 'Float64Array', 'BigInt64Array', 'BigUint64Array', 'Uint8ClampedArray',
  'ArrayBuffer', 'DataView', 'Promise',
])

const DETERMINISTIC_VALUE_METHODS = new Set([
  'pipe', 'toString', 'valueOf', 'toFixed', 'toExponential', 'toPrecision',
  'slice', 'substring', 'substr', 'trim', 'trimStart', 'trimEnd', 'toLowerCase', 'toUpperCase',
  'startsWith', 'endsWith', 'includes', 'indexOf', 'lastIndexOf', 'split', 'replace', 'replaceAll',
  'padStart', 'padEnd', 'repeat', 'charAt', 'charCodeAt', 'codePointAt', 'at', 'concat', 'match',
  'matchAll', 'localeCompare', 'normalize', 'search',
  'join', 'map', 'filter', 'reduce', 'reduceRight', 'every', 'some', 'find', 'findIndex',
  'findLast', 'findLastIndex', 'flat', 'flatMap', 'forEach', 'entries', 'keys', 'values',
  'toSorted', 'toReversed', 'toSpliced', 'with',
  'get', 'has', 'test', 'exec',
  'getTime', 'toISOString', 'getUTCFullYear', 'getUTCMonth', 'getUTCDate',
  'getUTCHours', 'getUTCMinutes', 'getUTCSeconds', 'getUTCMilliseconds',
])

const CONTAINER_MUTATING_METHODS = new Set([
  'set', 'add', 'delete', 'clear',
  'push', 'pop', 'shift', 'unshift', 'splice', 'sort', 'reverse', 'fill', 'copyWithin',
])

// --- AST & Import Helpers -------------------------------------------------------------------------------------------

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

function propertyChainOf(expr: ts.Expression): string[] | undefined {
  const cur = unwrapExpr(expr)
  if (ts.isIdentifier(cur)) return [cur.text]
  if (ts.isPropertyAccessExpression(cur)) {
    const left = propertyChainOf(cur.expression)
    return left ? [...left, cur.name.text] : undefined
  }
  return undefined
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

function isNodeInside(node: ts.Node, ancestor: ts.Node): boolean {
  let cur: ts.Node | undefined = node
  while (cur) {
    if (cur === ancestor) return true
    cur = cur.parent
  }
  return false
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

function getObjectProp(obj: ts.ObjectLiteralExpression, name: string): ts.Expression | undefined {
  for (const prop of obj.properties) {
    if (ts.isPropertyAssignment(prop) && propNameText(prop.name) === name) {
      return unwrapExpr(prop.initializer)
    }
    if (ts.isShorthandPropertyAssignment(prop) && prop.name.text === name) {
      return prop.name
    }
    if (ts.isMethodDeclaration(prop) && propNameText(prop.name) === name) {
      return prop as unknown as ts.Expression
    }
  }
  return undefined
}

function isWorkflowModuleName(name: string): name is WorkflowPrimitiveModule {
  return WORKFLOW_MODULES.has(name as WorkflowPrimitiveModule)
}

function workflowModuleFromSpecifier(specifier: string): {
  version: WorkflowVersion
  subModule?: WorkflowPrimitiveModule
} | undefined {
  if (specifier === 'effect/workflow') {
    return {version: 'v4'}
  }
  if (specifier.startsWith('effect/workflow/')) {
    const sub = specifier.slice('effect/workflow/'.length).replace(/\.[cm]?[jt]s$/, '')
    if (isWorkflowModuleName(sub)) return {version: 'v4', subModule: sub}
    return {version: 'v4'}
  }
  if (specifier === '@effect/workflow') {
    return {version: 'v3'}
  }
  if (specifier.startsWith('@effect/workflow/')) {
    const sub = specifier.slice('@effect/workflow/'.length).replace(/\.[cm]?[jt]s$/, '')
    if (isWorkflowModuleName(sub)) return {version: 'v3', subModule: sub}
    return {version: 'v3'}
  }
  return undefined
}

type ResolvedWorkflowCall = {
  module: WorkflowPrimitiveModule
  member: string
  version: WorkflowVersion
}

function resolveWorkflowPrimitive(
  expr: ts.Expression,
  fileImports: Map<string, ImportBinding>,
): ResolvedWorkflowCall | undefined {
  const chain = propertyChainOf(expr)
  if (!chain || chain.length === 0) return undefined

  const root = chain[0]!
  const imp = fileImports.get(root)
  if (imp) {
    const wfMod = workflowModuleFromSpecifier(imp.moduleSpecifier)
    if (wfMod) {
      if (wfMod.subModule) {
        // e.g. `import * as Activity from '@effect/workflow/Activity'` -> `Activity.make`
        if ((imp.importedName === '*' || imp.importedName === 'default') && chain.length >= 2) {
          return {module: wfMod.subModule, member: chain[1]!, version: wfMod.version}
        }
        // e.g. `import { make as makeAct } from '@effect/workflow/Activity'` -> `makeAct(...)`
        if (imp.importedName !== '*' && imp.importedName !== 'default' && chain.length === 1) {
          return {module: wfMod.subModule, member: imp.importedName, version: wfMod.version}
        }
      } else {
        // e.g. `import { Activity, Workflow } from 'effect/workflow'` -> `Activity.make`
        if (isWorkflowModuleName(imp.importedName) && chain.length >= 2) {
          return {module: imp.importedName, member: chain[1]!, version: wfMod.version}
        }
        // e.g. `import * as Wf from 'effect/workflow'` -> `Wf.Activity.make`
        if (imp.importedName === '*' && chain.length >= 3 && isWorkflowModuleName(chain[1]!)) {
          return {module: chain[1]!, member: chain[2]!, version: wfMod.version}
        }
      }
    }
  }

  // Fallback for unimported/ambient workflow identifiers (e.g. virtual test snippets)
  if (chain.length >= 2 && isWorkflowModuleName(root)) {
    return {module: root, member: chain[1]!, version: 'unknown'}
  }
  return undefined
}

function resolveEffectNamespace(
  chain: readonly string[],
  fileImports: Map<string, ImportBinding>,
): {namespace: string, member?: string, moduleSpecifier?: string} | undefined {
  if (chain.length === 0) return undefined
  const root = chain[0]!
  const imp = fileImports.get(root)
  if (imp) {
    const mod = imp.moduleSpecifier
    if (mod === 'effect' || mod === '@effect/platform' || mod === 'effect/workflow' || mod === '@effect/workflow') {
      if (imp.importedName === '*' && chain.length >= 2) {
        return {namespace: chain[1]!, member: chain[2], moduleSpecifier: mod}
      }
      if (imp.importedName !== '*' && imp.importedName !== 'default') {
        return {namespace: imp.importedName, member: chain[1], moduleSpecifier: mod}
      }
    }
    if (mod.startsWith('effect/') || mod.startsWith('@effect/platform/')) {
      const sub = mod.slice(mod.lastIndexOf('/') + 1).replace(/\.[cm]?[jt]s$/, '')
      if (imp.importedName === '*' || imp.importedName === 'default') {
        return {namespace: sub, member: chain[1], moduleSpecifier: mod}
      }
      if (chain.length === 1) {
        return {namespace: sub, member: imp.importedName, moduleSpecifier: mod}
      }
      return {namespace: imp.importedName, member: chain[1], moduleSpecifier: mod}
    }
  }
  if (
    DETERMINISTIC_EFFECT_NAMESPACES.has(root)
    || root === 'Clock'
    || root === 'Random'
    || root === 'Console'
    || EFFECT_IO_MODULES.has(root)
  ) {
    return {namespace: root, member: chain[1]}
  }
  return undefined
}

// --- Static Value & Duration Helpers --------------------------------------------------------------------------------

function collectConstStrings(sf: ts.SourceFile): Map<string, string> {
  const map = new Map<string, string>()
  const visit = (node: ts.Node): void => {
    if (ts.isVariableStatement(node)) {
      const isConst = (node.declarationList.flags & ts.NodeFlags.Const) !== 0
      if (isConst) {
        for (const decl of node.declarationList.declarations) {
          if (ts.isIdentifier(decl.name) && decl.initializer) {
            const init = unwrapExpr(decl.initializer)
            if (ts.isStringLiteral(init) || ts.isNoSubstitutionTemplateLiteral(init)) {
              map.set(decl.name.text, init.text)
            }
          }
        }
      }
    }
    ts.forEachChild(node, visit)
  }
  visit(sf)
  return map
}

function resolveStaticString(
  expr: ts.Expression,
  constStrings: Map<string, string>,
  checker: ts.TypeChecker,
): string | undefined {
  const cur = unwrapExpr(expr)
  if (ts.isStringLiteral(cur) || ts.isNoSubstitutionTemplateLiteral(cur)) {
    return cur.text
  }
  if (ts.isIdentifier(cur)) {
    const localHit = constStrings.get(cur.text)
    if (localHit !== undefined) return localHit
    const sym = checker.getSymbolAtLocation(cur)
    const decl = sym?.declarations?.[0]
    if (decl && ts.isVariableDeclaration(decl) && decl.initializer) {
      const isConst = ts.isVariableDeclarationList(decl.parent) && (decl.parent.flags & ts.NodeFlags.Const) !== 0
      if (isConst) {
        const init = unwrapExpr(decl.initializer)
        if (ts.isStringLiteral(init) || ts.isNoSubstitutionTemplateLiteral(init)) {
          return init.text
        }
      }
    }
  }
  return undefined
}

function resolveStaticNumber(expr: ts.Expression): number | undefined {
  const cur = unwrapExpr(expr)
  if (ts.isNumericLiteral(cur)) return Number(cur.text)
  if (ts.isPrefixUnaryExpression(cur) && cur.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(cur.operand)) {
    return -Number(cur.operand.text)
  }
  return undefined
}

function parseDurationString(raw: string): number | undefined {
  const m = /^\s*(\d+(?:\.\d+)?)\s*(nanos?|micros?|millis?|ms|seconds?|secs?|s|minutes?|mins?|m|hours?|hrs?|h|days?|d|weeks?|w)\s*$/i.exec(raw)
  if (!m) return undefined
  const value = Number(m[1])
  if (!Number.isFinite(value)) return undefined
  const unit = m[2]!.toLowerCase()
  if (unit.startsWith('nano')) return value / 1_000_000
  if (unit.startsWith('micro')) return value / 1_000
  if (unit === 'ms' || unit.startsWith('milli')) return value
  if (unit === 's' || unit.startsWith('sec')) return value * 1_000
  if (unit === 'm' || unit.startsWith('min')) return value * 60_000
  if (unit === 'h' || unit.startsWith('hr') || unit.startsWith('hour')) return value * 3_600_000
  if (unit === 'd' || unit.startsWith('day')) return value * 86_400_000
  if (unit === 'w' || unit.startsWith('week')) return value * 604_800_000
  return undefined
}

function parseDurationExpr(
  expr: ts.Expression,
  constStrings: Map<string, string>,
  checker: ts.TypeChecker,
): number | undefined {
  const cur = unwrapExpr(expr)
  const num = resolveStaticNumber(cur)
  if (num !== undefined) return num

  const str = resolveStaticString(cur, constStrings, checker)
  if (str !== undefined) return parseDurationString(str)

  const chain = propertyChainOf(cur)
  if (chain && chain.length === 2 && chain[0] === 'Duration' && chain[1] === 'zero') {
    return 0
  }

  if (ts.isCallExpression(cur)) {
    const calleeChain = propertyChainOf(cur.expression)
    if (calleeChain && calleeChain.length === 2 && calleeChain[0] === 'Duration' && cur.arguments.length >= 1) {
      const fn = calleeChain[1]!
      const arg0 = cur.arguments[0]!
      if (fn === 'decode' || fn === 'decodeUnknown') {
        return parseDurationExpr(arg0, constStrings, checker)
      }
      const n = resolveStaticNumber(arg0)
      if (n !== undefined) {
        if (fn === 'nanos') return n / 1_000_000
        if (fn === 'micros') return n / 1_000
        if (fn === 'millis') return n
        if (fn === 'seconds') return n * 1_000
        if (fn === 'minutes') return n * 60_000
        if (fn === 'hours') return n * 3_600_000
        if (fn === 'days') return n * 86_400_000
        if (fn === 'weeks') return n * 604_800_000
      }
    }
  }
  return undefined
}

// --- Local Function Index & Handler Extraction ----------------------------------------------------------------------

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
  sf: ts.SourceFile,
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
        const hit = index.byNode.get(unwrapExpr(decl.initializer))
        if (hit) return hit
      }
      if (ts.isPropertyDeclaration(decl) && decl.initializer) {
        const hit = index.byNode.get(unwrapExpr(decl.initializer))
        if (hit) return hit
      }
    }
  }
  const chain = propertyChainOf(target)
  if (chain) {
    const hit = index.byFileAndName.get(`${sf.fileName}::${chain.join('.')}`)
    if (hit) return hit
  }
  return undefined
}

function unwrapEffectFnHandler(
  expr: ts.Expression,
  sf: ts.SourceFile,
  fileImports: Map<string, ImportBinding>,
  checker: ts.TypeChecker,
  index: LocalFnIndex,
  seenVars = new Set<string>(),
): {fn: ts.FunctionLikeDeclaration, rootNode: ts.Node, extraPipes: ts.Expression[], sf: ts.SourceFile} | undefined {
  const cur = unwrapExpr(expr)
  if (ts.isArrowFunction(cur) || ts.isFunctionExpression(cur)) {
    return {fn: cur, rootNode: cur, extraPipes: [], sf}
  }

  // `Effect.fn("span")(function* (...) { ... }, ...pipes)` or `Effect.fn(function* (...) { ... })`
  // or `Effect.fnUntraced(function* (...) { ... }, ...pipes)`
  if (ts.isCallExpression(cur)) {
    const callee = unwrapExpr(cur.expression)
    const directChain = propertyChainOf(callee)
    if (directChain) {
      const ns = resolveEffectNamespace(directChain, fileImports)
      if (ns?.namespace === 'Effect' && (ns.member === 'fn' || ns.member === 'fnUntraced')) {
        const firstArg = cur.arguments[0]
        if (firstArg) {
          const inner = unwrapExpr(firstArg)
          if (ts.isArrowFunction(inner) || ts.isFunctionExpression(inner)) {
            return {
              fn: inner,
              rootNode: cur,
              extraPipes: cur.arguments.slice(1),
              sf,
            }
          }
        }
      }
    }
    if (ts.isCallExpression(callee)) {
      const innerChain = propertyChainOf(callee.expression)
      if (innerChain) {
        const ns = resolveEffectNamespace(innerChain, fileImports)
        if (ns?.namespace === 'Effect' && (ns.member === 'fn' || ns.member === 'fnUntraced')) {
          const firstArg = cur.arguments[0]
          if (firstArg) {
            const inner = unwrapExpr(firstArg)
            if (ts.isArrowFunction(inner) || ts.isFunctionExpression(inner)) {
              return {
                fn: inner,
                rootNode: cur,
                extraPipes: cur.arguments.slice(1),
                sf,
              }
            }
          }
        }
      }
    }
  }

  // Identifier referencing a local function or `const handler = Effect.fn(...)(...)`
  if (ts.isIdentifier(cur) && !seenVars.has(cur.text)) {
    seenVars.add(cur.text)
    const localFn = resolveLocalFunction(cur, sf, checker, index)
    if (localFn) {
      return {fn: localFn.node, rootNode: localFn.node, extraPipes: [], sf: localFn.sf}
    }
    let sym = checker.getSymbolAtLocation(cur)
    if (sym && (sym.flags & ts.SymbolFlags.Alias) !== 0) {
      sym = checker.getAliasedSymbol(sym)
    }
    const decl = sym?.declarations?.[0]
    if (decl && ts.isVariableDeclaration(decl) && decl.initializer) {
      const declSf = decl.getSourceFile()
      const declImports = collectFileImports(declSf)
      return unwrapEffectFnHandler(decl.initializer, declSf, declImports, checker, index, seenVars)
    }
  }

  return undefined
}

// --- Workflow Discovery ---------------------------------------------------------------------------------------------

function extractWorkflowDefFromCall(
  call: ts.CallExpression,
  sf: ts.SourceFile,
  logicalFile: string,
  fileImports: Map<string, ImportBinding>,
  constStrings: Map<string, string>,
  checker: ts.TypeChecker,
  varName?: string,
  symbol?: ts.Symbol,
): WorkflowDefInfo | undefined {
  const prim = resolveWorkflowPrimitive(call.expression, fileImports)
  if (!prim || prim.module !== 'Workflow') return undefined

  if (prim.member === 'make') {
    const arg0 = call.arguments[0]
    if (!arg0) return undefined
    const unwrapped0 = unwrapExpr(arg0)

    // v4: Workflow.make("Tag", { payload, idempotencyKey, ... })
    const staticTag = resolveStaticString(unwrapped0, constStrings, checker)
    if (staticTag !== undefined) {
      const loc = locationOf(sf, call, logicalFile)
      return {
        name: staticTag,
        varName,
        version: prim.version === 'unknown' ? 'v4' : prim.version,
        file: logicalFile,
        line: loc.line,
        column: loc.column,
        node: call,
        sf,
        symbol,
      }
    }

    // v3: Workflow.make({ name: "Tag", payload, idempotencyKey, ... })
    if (ts.isObjectLiteralExpression(unwrapped0)) {
      const nameExpr = getObjectProp(unwrapped0, 'name')
      const name = nameExpr ? (resolveStaticString(nameExpr, constStrings, checker) ?? nameExpr.getText(sf)) : (varName ?? '<anonymous>')
      const loc = locationOf(sf, call, logicalFile)
      return {
        name,
        varName,
        version: prim.version === 'unknown' ? 'v3' : prim.version,
        file: logicalFile,
        line: loc.line,
        column: loc.column,
        node: call,
        sf,
        symbol,
      }
    }
  }

  if (prim.member === 'fromTaggedRequest' && call.arguments.length >= 1) {
    const arg0 = unwrapExpr(call.arguments[0]!)
    const name = ts.isIdentifier(arg0) ? arg0.text : (varName ?? arg0.getText(sf))
    const loc = locationOf(sf, call, logicalFile)
    return {
      name,
      varName,
      version: prim.version === 'unknown' ? 'v3' : prim.version,
      file: logicalFile,
      line: loc.line,
      column: loc.column,
      node: call,
      sf,
      symbol,
    }
  }

  return undefined
}

function discoverWorkflows(
  loaded: LoadedTsProgram,
  importsByFile: Map<string, Map<string, ImportBinding>>,
  constStringsByFile: Map<string, Map<string, string>>,
  index: LocalFnIndex,
): {
  defs: WorkflowDefInfo[]
  defsByVar: Map<string, WorkflowDefInfo>
  defsBySymbol: Map<ts.Symbol, WorkflowDefInfo>
  handlers: WorkflowHandlerBinding[]
} {
  const defs: WorkflowDefInfo[] = []
  const defsByVar = new Map<string, WorkflowDefInfo>()
  const defsBySymbol = new Map<ts.Symbol, WorkflowDefInfo>()
  const handlers: WorkflowHandlerBinding[] = []

  // Pass 1: Collect all Workflow.make / Workflow.fromTaggedRequest definitions
  for (const sf of loaded.sourceFiles) {
    const logicalFile = loaded.logicalNameOf(sf.fileName)
    const fileImports = importsByFile.get(sf.fileName) ?? new Map<string, ImportBinding>()
    const constStrings = constStringsByFile.get(sf.fileName) ?? new Map<string, string>()

    const visitDefs = (node: ts.Node): void => {
      if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer) {
        const init = unwrapExpr(node.initializer)
        if (ts.isCallExpression(init)) {
          const sym = loaded.checker.getSymbolAtLocation(node.name)
          const def = extractWorkflowDefFromCall(init, sf, logicalFile, fileImports, constStrings, loaded.checker, node.name.text, sym)
          if (def) {
            defs.push(def)
            defsByVar.set(`${sf.fileName}::${node.name.text}`, def)
            if (sym) defsBySymbol.set(sym, def)
            return
          }
        }
      }
      ts.forEachChild(node, visitDefs)
    }
    visitDefs(sf)
  }

  const resolveWorkflowRef = (
    expr: ts.Expression,
    sf: ts.SourceFile,
    logicalFile: string,
    fileImports: Map<string, ImportBinding>,
    constStrings: Map<string, string>,
  ): WorkflowDefInfo | undefined => {
    const cur = unwrapExpr(expr)
    if (ts.isCallExpression(cur)) {
      const inline = extractWorkflowDefFromCall(cur, sf, logicalFile, fileImports, constStrings, loaded.checker)
      if (inline) {
        defs.push(inline)
        return inline
      }
      // Chained `.annotate(...)` on a workflow definition
      if (ts.isPropertyAccessExpression(cur.expression) && (cur.expression.name.text === 'annotate' || cur.expression.name.text === 'annotateMerge' || cur.expression.name.text === 'annotateContext')) {
        return resolveWorkflowRef(cur.expression.expression, sf, logicalFile, fileImports, constStrings)
      }
    }
    let sym = loaded.checker.getSymbolAtLocation(cur)
    if (sym && (sym.flags & ts.SymbolFlags.Alias) !== 0) {
      sym = loaded.checker.getAliasedSymbol(sym)
    }
    if (sym) {
      const hit = defsBySymbol.get(sym)
      if (hit) return hit
    }
    if (ts.isIdentifier(cur)) {
      const byVar = defsByVar.get(`${sf.fileName}::${cur.text}`)
      if (byVar) return byVar
    }
    return undefined
  }

  // Pass 2: Collect `.toLayer(handler)` and `WorkflowEngine.register(wf, handler)` bindings
  for (const sf of loaded.sourceFiles) {
    const logicalFile = loaded.logicalNameOf(sf.fileName)
    const fileImports = importsByFile.get(sf.fileName) ?? new Map<string, ImportBinding>()
    const constStrings = constStringsByFile.get(sf.fileName) ?? new Map<string, string>()

    const visitHandlers = (node: ts.Node): void => {
      if (ts.isCallExpression(node)) {
        const callee = unwrapExpr(node.expression)
        // `<wf>.toLayer(handler)`
        if (ts.isPropertyAccessExpression(callee) && callee.name.text === 'toLayer' && node.arguments.length >= 1) {
          const wfDef = resolveWorkflowRef(callee.expression, sf, logicalFile, fileImports, constStrings)
          if (wfDef) {
            const unwrapped = unwrapEffectFnHandler(node.arguments[0]!, sf, fileImports, loaded.checker, index)
            if (unwrapped) {
              handlers.push({
                workflow: wfDef,
                handlerFn: unwrapped.fn,
                handlerRootNode: unwrapped.rootNode,
                extraPipes: unwrapped.extraPipes,
                registrationNode: node,
                sf: unwrapped.sf,
                file: loaded.logicalNameOf(unwrapped.sf.fileName),
              })
            }
          }
        }

        // `WorkflowEngine.register(wf, handler)` or `engine.register(wf, handler)`
        if (ts.isPropertyAccessExpression(callee) && callee.name.text === 'register' && node.arguments.length >= 2) {
          const wfDef = resolveWorkflowRef(node.arguments[0]!, sf, logicalFile, fileImports, constStrings)
          if (wfDef) {
            const unwrapped = unwrapEffectFnHandler(node.arguments[1]!, sf, fileImports, loaded.checker, index)
            if (unwrapped) {
              handlers.push({
                workflow: wfDef,
                handlerFn: unwrapped.fn,
                handlerRootNode: unwrapped.rootNode,
                extraPipes: unwrapped.extraPipes,
                registrationNode: node,
                sf: unwrapped.sf,
                file: loaded.logicalNameOf(unwrapped.sf.fileName),
              })
            }
          }
        }
      }
      ts.forEachChild(node, visitHandlers)
    }
    visitHandlers(sf)
  }

  return {defs, defsByVar, defsBySymbol, handlers}
}

// --- Effect Service Channel Extraction ------------------------------------------------------------------------------

function normalizeServiceName(raw: string): string {
  const trimmed = raw.trim()
  // Strip namespace prefix like `Scope.Scope` or `Workflow.Execution<"Order">` or `WorkflowEngine.WorkflowEngine`
  const genericIdx = trimmed.indexOf('<')
  const base = genericIdx >= 0 ? trimmed.slice(0, genericIdx) : trimmed
  const suffix = genericIdx >= 0 ? trimmed.slice(genericIdx) : ''
  const dotIdx = base.lastIndexOf('.')
  const shortBase = dotIdx >= 0 ? base.slice(dotIdx + 1) : base
  return `${shortBase}${suffix}`
}

function isAllowedWorkflowService(name: string, allowedServices: ReadonlySet<string>): boolean {
  const norm = normalizeServiceName(name)
  if (ALLOWED_WORKFLOW_SERVICES.has(norm)) return true
  if (norm.startsWith('Execution<')) return true
  if (allowedServices.has(name) || allowedServices.has(norm)) return true
  return false
}

function extractUnionTypeNames(type: ts.Type, checker: ts.TypeChecker): string[] {
  if ((type.flags & ts.TypeFlags.Never) !== 0) return []
  if ((type.flags & ts.TypeFlags.Any) !== 0 || (type.flags & ts.TypeFlags.Unknown) !== 0) return []
  if (type.isUnion()) {
    const names = new Set<string>()
    for (const part of type.types) {
      if ((part.flags & (ts.TypeFlags.Never | ts.TypeFlags.Any | ts.TypeFlags.Unknown)) !== 0) continue
      const s = checker.typeToString(part)
      if (s && s !== 'never' && s !== 'any' && s !== 'unknown') names.add(s)
    }
    return [...names].sort()
  }
  const str = checker.typeToString(type)
  return str === 'never' || str === 'any' || str === 'unknown' ? [] : [str]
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
  return txt === 'never' || txt === 'any' || txt === 'unknown' ? [] : [txt]
}

function extractEffectServicesFromType(type: ts.Type, checker: ts.TypeChecker): string[] {
  const sym = type.aliasSymbol ?? type.getSymbol()
  const symName = sym?.getName()
  const isEffectLike = symName === 'Effect' || symName === 'Activity' || /\bEffectTypeId\b/.test(checker.typeToString(type))
  if (!isEffectLike) return []
  const typeArgs = type.aliasTypeArguments
    ?? ((type.flags & ts.TypeFlags.Object) !== 0 ? checker.getTypeArguments(type as ts.TypeReference) : undefined)
  if (!typeArgs) return []
  if (symName === 'Activity') {
    return typeArgs[2] ? extractUnionTypeNames(typeArgs[2], checker) : []
  }
  return typeArgs[2] ? extractUnionTypeNames(typeArgs[2], checker) : []
}

function extractHandlerEffectServices(
  fnNode: ts.FunctionLikeDeclaration,
  checker: ts.TypeChecker,
): {explicit: string[], inferred: string[]} {
  const explicit: string[] = []
  const retAnn = fnNode.type
  if (retAnn && ts.isTypeReferenceNode(retAnn)) {
    const typeName = retAnn.typeName.getText()
    if (typeName === 'Effect' || typeName.endsWith('.Effect')) {
      const args = retAnn.typeArguments
      if (args && args.length >= 3) {
        explicit.push(...extractTypeNodeNames(args[2]))
      }
    }
  }

  const inferred: string[] = []
  const sig = checker.getSignatureFromDeclaration(fnNode)
  if (sig) {
    const retType = checker.getReturnTypeOfSignature(sig)
    inferred.push(...extractEffectServicesFromType(retType, checker))
  }

  return {explicit, inferred}
}

function isContextServiceDeclaration(node: ts.Node | undefined): boolean {
  if (!node) return false
  if (ts.isClassDeclaration(node) && node.heritageClauses) {
    for (const clause of node.heritageClauses) {
      for (const t of clause.types) {
        const txt = t.expression.getText()
        if (
          /\b(?:Context\.Tag|Context\.Service|Context\.ServiceClass|Context\.Reference|Effect\.Service|ServiceMap\.Service|ServiceMap\.Reference)\b/.test(txt)
        ) {
          return true
        }
      }
    }
  }
  if (ts.isVariableDeclaration(node)) {
    if (node.initializer) {
      const txt = node.initializer.getText()
      if (/\b(?:Context\.GenericTag|Context\.Tag|Context\.Service|Context\.Reference|ServiceMap\.Service|ServiceMap\.Reference)\b/.test(txt)) {
        return true
      }
    }
    if (node.type) {
      const txt = node.type.getText()
      if (/\b(?:Context\.Tag|Context\.Service|Context\.Reference|ServiceMap\.Service)\b/.test(txt)) {
        return true
      }
    }
  }
  return false
}

// --- Workflow Handler Auditor ---------------------------------------------------------------------------------------

type AuditContext = {
  workflowName: string
  wfDefsByVar: Map<string, WorkflowDefInfo>
  wfDefsBySymbol: Map<ts.Symbol, WorkflowDefInfo>
  loaded: LoadedTsProgram
  importsByFile: Map<string, Map<string, ImportBinding>>
  constStringsByFile: Map<string, Map<string, string>>
  index: LocalFnIndex
  allowLogging: boolean
  allowedServices: ReadonlySet<string>
  failClosedUnknown: boolean
  allowTemplateNames: boolean
  steps: WorkflowStepAst[]
  activities: string[]
  clocks: string[]
  deferreds: string[]
  compensations: string[]
  violations: WorkflowDeterminismViolation[]
  seenViolationKeys: Set<string>
  seenActivityNames: Map<string, TsEffectLocation>
  seenClockNames: Map<string, TsEffectLocation>
  seenDeferredNames: Map<string, TsEffectLocation>
  activityServicesUsed: Set<string>
  activityStepByVar: Map<string, Extract<WorkflowStepAst, {kind: 'activity'}>>
  durableBindingsByFile: Map<string, Map<string, DurableBindingInfo>>
}

type WalkMode = {
  sf: ts.SourceFile
  file: string
  scopeRoot: ts.Node
  callChain: string[]
  visitingFns: Set<string>
  inActivityExecute: boolean
  inCompensation: boolean
  inSchedule: boolean
  handledNodes: Set<ts.Node>
  localDurableBindings: Map<string, DurableBindingInfo>
}

function addViolation(
  ctx: AuditContext,
  v: Omit<WorkflowDeterminismViolation, 'workflow'>,
): void {
  const key = `${v.kind}|${v.location.file}:${v.location.line}:${v.location.column}|${v.callee}|${v.callChain.join('>')}`
  if (ctx.seenViolationKeys.has(key)) return
  ctx.seenViolationKeys.add(key)
  ctx.violations.push({
    workflow: ctx.workflowName,
    ...v,
  })
}

function isOuterScopedSymbol(
  ident: ts.Identifier,
  scopeRoot: ts.Node,
  checker: ts.TypeChecker,
): boolean {
  if (isGlobalRootName(ident.text)) return true
  const sym = checker.getSymbolAtLocation(ident)
  const decls = sym?.declarations
  if (!decls || decls.length === 0) return false
  const decl = decls[0]!
  if (isNodeInside(decl, scopeRoot)) return false
  return true
}

function isWorkflowVarRef(
  expr: ts.Expression,
  sf: ts.SourceFile,
  ctx: AuditContext,
): boolean {
  const cur = unwrapExpr(expr)
  let sym = ctx.loaded.checker.getSymbolAtLocation(cur)
  if (sym && (sym.flags & ts.SymbolFlags.Alias) !== 0) {
    sym = ctx.loaded.checker.getAliasedSymbol(sym)
  }
  if (sym && ctx.wfDefsBySymbol.has(sym)) return true
  if (ts.isIdentifier(cur) && ctx.wfDefsByVar.has(`${sf.fileName}::${cur.text}`)) return true
  return false
}

function isWithCompensationCall(
  expr: ts.Expression,
  sf: ts.SourceFile,
  fileImports: Map<string, ImportBinding>,
  ctx: AuditContext,
): boolean {
  const cur = unwrapExpr(expr)
  if (!ts.isCallExpression(cur)) return false
  const callee = unwrapExpr(cur.expression)
  const prim = resolveWorkflowPrimitive(callee, fileImports)
  if (prim?.module === 'Workflow' && prim.member === 'withCompensation') return true
  if (ts.isPropertyAccessExpression(callee) && callee.name.text === 'withCompensation') {
    if (isWorkflowVarRef(callee.expression, sf, ctx)) return true
    // Also match `<anything>.withCompensation` if receiver is named `*Workflow*` or `*Wf*`
    const root = rootIdentifierOf(callee.expression)
    if (root && /(?:Workflow|Wf)$/.test(root.text)) return true
  }
  return false
}

function isActivityRetryCall(
  expr: ts.Expression,
  fileImports: Map<string, ImportBinding>,
): boolean {
  const cur = unwrapExpr(expr)
  if (!ts.isCallExpression(cur)) return false
  const prim = resolveWorkflowPrimitive(cur.expression, fileImports)
  return prim?.module === 'Activity' && prim.member === 'retry'
}

function isPipeFunctionCall(
  call: ts.CallExpression,
  fileImports: Map<string, ImportBinding>,
): boolean {
  const callee = unwrapExpr(call.expression)
  const chain = propertyChainOf(callee)
  if (!chain) return false
  if (chain.length === 1 && chain[0] === 'pipe') return true
  const ns = resolveEffectNamespace(chain, fileImports)
  return ns?.namespace === 'Function' && ns.member === 'pipe'
}

function extractModuleDurableBindings(
  sf: ts.SourceFile,
  logicalFile: string,
  fileImports: Map<string, ImportBinding>,
  constStrings: Map<string, string>,
  checker: ts.TypeChecker,
): Map<string, DurableBindingInfo> {
  const bindings = new Map<string, DurableBindingInfo>()
  for (const stmt of sf.statements) {
    if (!ts.isVariableStatement(stmt)) continue
    for (const decl of stmt.declarationList.declarations) {
      if (!ts.isIdentifier(decl.name) || !decl.initializer) continue
      const init = unwrapExpr(decl.initializer)
      if (!ts.isCallExpression(init)) continue
      const prim = resolveWorkflowPrimitive(init.expression, fileImports)
      if (!prim) continue
      if (prim.module === 'DurableDeferred' && prim.member === 'make' && init.arguments.length >= 1) {
        const arg0 = unwrapExpr(init.arguments[0]!)
        const staticName = resolveStaticString(arg0, constStrings, checker)
        bindings.set(decl.name.text, {
          kind: 'deferred',
          name: staticName ?? arg0.getText(sf),
          dynamicName: staticName === undefined,
          location: locationOf(sf, init, logicalFile),
        })
      } else if (prim.module === 'DurableClock' && prim.member === 'make' && init.arguments.length >= 1) {
        const arg0 = unwrapExpr(init.arguments[0]!)
        if (ts.isObjectLiteralExpression(arg0)) {
          const nameExpr = getObjectProp(arg0, 'name')
          const durExpr = getObjectProp(arg0, 'duration')
          const staticName = nameExpr ? resolveStaticString(nameExpr, constStrings, checker) : undefined
          bindings.set(decl.name.text, {
            kind: 'clock',
            name: staticName ?? (nameExpr ? nameExpr.getText(sf) : '<unnamed>'),
            dynamicName: staticName === undefined,
            durationMs: durExpr ? parseDurationExpr(durExpr, constStrings, checker) : undefined,
            location: locationOf(sf, init, logicalFile),
          })
        }
      }
    }
  }
  return bindings
}

function findFirstViolationInExpr(
  expr: ts.Expression,
  ctx: AuditContext,
  mode: WalkMode,
): {kind: WorkflowViolationKind, callee: string, callChain: string[], location: TsEffectLocation} | undefined {
  // Run a lightweight isolated check on `expr` to see if it invokes any nondeterminism, clock, IO, or global state
  const savedViolations = ctx.violations
  const savedKeys = ctx.seenViolationKeys
  const probeViolations: WorkflowDeterminismViolation[] = []
  ctx.violations = probeViolations
  ctx.seenViolationKeys = new Set<string>()
  try {
    walkNode(expr, ctx, {
      ...mode,
      inActivityExecute: false,
      inSchedule: false,
      handledNodes: new Set<ts.Node>(),
    })
  } finally {
    ctx.violations = savedViolations
    ctx.seenViolationKeys = savedKeys
  }
  const hit = probeViolations.find(
    v => v.kind === 'nondeterminism-outside-activity'
      || v.kind === 'clock-outside-activity'
      || v.kind === 'io-outside-activity'
      || v.kind === 'global-state-outside-activity'
      || v.kind === 'service-outside-activity',
  )
  if (!hit) return undefined
  return {
    kind: hit.kind,
    callee: hit.callee,
    callChain: hit.callChain,
    location: hit.location,
  }
}

function analyzeDurableName(
  nameExpr: ts.Expression,
  ctx: AuditContext,
  mode: WalkMode,
): DurableNameInfo {
  const cur = unwrapExpr(nameExpr)
  const constStrings = ctx.constStringsByFile.get(mode.sf.fileName) ?? new Map<string, string>()
  const staticStr = resolveStaticString(cur, constStrings, ctx.loaded.checker)
  if (staticStr !== undefined) {
    return {name: staticStr, dynamicName: false, isTemplate: false}
  }

  if (ts.isTemplateExpression(cur)) {
    const nondet = findFirstViolationInExpr(cur, ctx, mode)
    return {
      name: cur.getText(mode.sf),
      dynamicName: true,
      isTemplate: true,
      nondetCall: nondet,
    }
  }

  const nondet = findFirstViolationInExpr(cur, ctx, mode)
  return {
    name: cur.getText(mode.sf),
    dynamicName: true,
    isTemplate: false,
    nondetCall: nondet,
  }
}

function checkDurableNameHygiene(
  primitiveLabel: string,
  nameExpr: ts.Expression,
  nameInfo: DurableNameInfo,
  seenNames: Map<string, TsEffectLocation>,
  ctx: AuditContext,
  mode: WalkMode,
  stepLoc: TsEffectLocation,
): void {
  if (nameInfo.dynamicName) {
    if (nameInfo.nondetCall) {
      addViolation(ctx, {
        kind: 'dynamic-durable-name',
        callee: nameInfo.nondetCall.callee,
        callChain: nameInfo.nondetCall.callChain,
        location: locationOf(mode.sf, nameExpr, mode.file),
        message: `${primitiveLabel} name \`${nameInfo.name}\` depends on nondeterministic/impure expression \`${nameInfo.nondetCall.callee}\` and will change across workflow replays`,
        suggestion: `Use a stable string literal or deterministic template derived only from workflow inputs/loop counters for ${primitiveLabel} names.`,
      })
    } else if (!nameInfo.isTemplate || !ctx.allowTemplateNames) {
      addViolation(ctx, {
        kind: 'dynamic-durable-name',
        callee: nameInfo.name,
        callChain: [...mode.callChain],
        location: locationOf(mode.sf, nameExpr, mode.file),
        message: `${primitiveLabel} name \`${nameInfo.name}\` is dynamically computed rather than a static string literal`,
        suggestion: `Use a stable static string literal (or deterministic template literal when allowed) so replay keys remain identical across runs.`,
      })
    }
    return
  }

  const prevLoc = seenNames.get(nameInfo.name)
  if (prevLoc) {
    addViolation(ctx, {
      kind: 'duplicate-durable-name',
      callee: nameInfo.name,
      callChain: [...mode.callChain],
      location: stepLoc,
      message: `Duplicate ${primitiveLabel} name "${nameInfo.name}" in workflow "${ctx.workflowName}" (previously used at ${prevLoc.file}:${prevLoc.line}:${prevLoc.column})`,
      suggestion: `Give each ${primitiveLabel} in workflow "${ctx.workflowName}" a unique durable name so replays do not collide on cached results.`,
    })
  } else {
    seenNames.set(nameInfo.name, stepLoc)
  }
}

function collectServicesInsideNode(
  node: ts.Node,
  ctx: AuditContext,
): void {
  const visit = (n: ts.Node): void => {
    if (ts.isYieldExpression(n) && n.expression) {
      const expr = unwrapExpr(n.expression)
      if (ts.isIdentifier(expr)) {
        ctx.activityServicesUsed.add(expr.text)
      }
      const t = ctx.loaded.checker.getTypeAtLocation(expr)
      for (const s of extractEffectServicesFromType(t, ctx.loaded.checker)) {
        ctx.activityServicesUsed.add(s)
        ctx.activityServicesUsed.add(normalizeServiceName(s))
      }
    } else if (ts.isCallExpression(n)) {
      const t = ctx.loaded.checker.getTypeAtLocation(n)
      for (const s of extractEffectServicesFromType(t, ctx.loaded.checker)) {
        ctx.activityServicesUsed.add(s)
        ctx.activityServicesUsed.add(normalizeServiceName(s))
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
}

function extractCompensationName(
  compExpr: ts.Expression,
  sf: ts.SourceFile,
  fileImports: Map<string, ImportBinding>,
  constStrings: Map<string, string>,
  checker: ts.TypeChecker,
): string | undefined {
  const cur = unwrapExpr(compExpr)
  if (ts.isIdentifier(cur)) return cur.text

  let foundActivityName: string | undefined
  const scan = (n: ts.Node): void => {
    if (foundActivityName !== undefined) return
    if (ts.isCallExpression(n)) {
      const prim = resolveWorkflowPrimitive(n.expression, fileImports)
      if (prim?.module === 'Activity' && prim.member === 'make' && n.arguments.length >= 1) {
        const arg0 = unwrapExpr(n.arguments[0]!)
        if (ts.isObjectLiteralExpression(arg0)) {
          const nameExpr = getObjectProp(arg0, 'name')
          if (nameExpr) {
            foundActivityName = resolveStaticString(nameExpr, constStrings, checker) ?? nameExpr.getText(sf)
            return
          }
        }
      }
    }
    ts.forEachChild(n, scan)
  }
  scan(cur)
  return foundActivityName
}

function checkScheduleExpr(
  scheduleExpr: ts.Expression,
  ctx: AuditContext,
  mode: WalkMode,
  seenVars = new Set<string>(),
): void {
  const cur = unwrapExpr(scheduleExpr)
  if (ts.isIdentifier(cur) && !seenVars.has(cur.text)) {
    seenVars.add(cur.text)
    let sym = ctx.loaded.checker.getSymbolAtLocation(cur)
    if (sym && (sym.flags & ts.SymbolFlags.Alias) !== 0) {
      sym = ctx.loaded.checker.getAliasedSymbol(sym)
    }
    const decl = sym?.declarations?.[0]
    if (decl && ts.isVariableDeclaration(decl) && decl.initializer) {
      const declSf = decl.getSourceFile()
      checkScheduleExpr(decl.initializer, ctx, {
        ...mode,
        sf: declSf,
        file: ctx.loaded.logicalNameOf(declSf.fileName),
        scopeRoot: decl,
        inActivityExecute: false,
        inSchedule: true,
        handledNodes: new Set<ts.Node>(),
      }, seenVars)
      return
    }
  }
  walkNode(cur, ctx, {
    ...mode,
    inActivityExecute: false,
    inSchedule: true,
    handledNodes: new Set<ts.Node>(),
  })
}

function processRetryOptions(
  retryCall: ts.CallExpression,
  ctx: AuditContext,
  mode: WalkMode,
): {retryTimes?: number} {
  // Data-last: `Activity.retry({ times: 3, schedule: ... })`
  // Data-first: `Activity.retry(effect, { times: 3, schedule: ... })`
  const optsArg = retryCall.arguments.length >= 2 ? retryCall.arguments[1] : retryCall.arguments[0]
  if (!optsArg) return {}
  const unwrapped = unwrapExpr(optsArg)
  if (!ts.isObjectLiteralExpression(unwrapped)) return {}

  let retryTimes: number | undefined
  const timesExpr = getObjectProp(unwrapped, 'times')
  if (timesExpr) {
    retryTimes = resolveStaticNumber(timesExpr)
  }

  const scheduleExpr = getObjectProp(unwrapped, 'schedule')
  if (scheduleExpr) {
    checkScheduleExpr(scheduleExpr, ctx, mode)
  }
  const whileExpr = getObjectProp(unwrapped, 'while')
  if (whileExpr) {
    checkScheduleExpr(whileExpr, ctx, mode)
  }
  const untilExpr = getObjectProp(unwrapped, 'until')
  if (untilExpr) {
    checkScheduleExpr(untilExpr, ctx, mode)
  }

  return {retryTimes}
}

function activityBodyCanFail(
  obj: ts.ObjectLiteralExpression,
  sf: ts.SourceFile,
): boolean {
  const errProp = getObjectProp(obj, 'error')
  if (errProp) {
    const txt = errProp.getText(sf).trim()
    if (txt !== 'Schema.Never' && txt !== 'Never') return true
  }
  const execProp = getObjectProp(obj, 'execute')
  if (!execProp) return false
  let foundFail = false
  const scan = (n: ts.Node): void => {
    if (foundFail) return
    if (ts.isCallExpression(n)) {
      const chain = propertyChainOf(n.expression)
      if (chain && chain.length >= 2 && chain[0] === 'Effect' && (chain[1] === 'fail' || chain[1] === 'failCause')) {
        foundFail = true
        return
      }
    }
    ts.forEachChild(n, scan)
  }
  scan(execProp)
  return foundFail
}

function processActivityMake(
  call: ts.CallExpression,
  ctx: AuditContext,
  mode: WalkMode,
): Extract<WorkflowStepAst, {kind: 'activity'}> | undefined {
  const arg0 = call.arguments[0]
  if (!arg0) return undefined
  const unwrapped = unwrapExpr(arg0)
  if (!ts.isObjectLiteralExpression(unwrapped)) return undefined

  const loc = locationOf(mode.sf, call, mode.file)
  const nameExpr = getObjectProp(unwrapped, 'name')
  let name = '<unnamed>'
  let dynamicName = false

  if (nameExpr) {
    const nameInfo = analyzeDurableName(nameExpr, ctx, mode)
    name = nameInfo.name
    dynamicName = nameInfo.dynamicName
    checkDurableNameHygiene('Activity.make', nameExpr, nameInfo, ctx.seenActivityNames, ctx, mode, loc)
  }

  const canFail = activityBodyCanFail(unwrapped, mode.sf)
  const step: Extract<WorkflowStepAst, {kind: 'activity'}> = {
    kind: 'activity',
    name,
    ...(dynamicName ? {dynamicName: true} : {}),
    ...(canFail ? {canFail: true} : {}),
    location: loc,
  }

  if (!mode.inCompensation) {
    ctx.steps.push(step)
    ctx.activities.push(name)
  }

  // Inspect `interruptRetryPolicy` if present
  const retryPolicy = getObjectProp(unwrapped, 'interruptRetryPolicy')
  if (retryPolicy) {
    checkScheduleExpr(retryPolicy, ctx, mode)
  }

  // Inspect `execute` inside the Activity sandbox (allows IO/clock/nondet/services, still flags nested-compensation!)
  const execExpr = getObjectProp(unwrapped, 'execute')
  if (execExpr) {
    collectServicesInsideNode(execExpr, ctx)
    const execType = ctx.loaded.checker.getTypeAtLocation(execExpr)
    for (const s of extractEffectServicesFromType(execType, ctx.loaded.checker)) {
      ctx.activityServicesUsed.add(s)
      ctx.activityServicesUsed.add(normalizeServiceName(s))
    }
    walkNode(execExpr, ctx, {
      ...mode,
      inActivityExecute: true,
      inSchedule: false,
    })
  }

  // Also walk any other properties (besides `name`, `execute`, `interruptRetryPolicy`) outside sandbox
  for (const prop of unwrapped.properties) {
    if (ts.isPropertyAssignment(prop)) {
      const pName = propNameText(prop.name)
      if (pName === 'name' || pName === 'execute' || pName === 'interruptRetryPolicy') continue
      walkNode(prop.initializer, ctx, mode)
    }
  }

  return step
}

function emitImpureViolation(
  ctx: AuditContext,
  mode: WalkMode,
  kind: Exclude<WorkflowViolationKind, 'dynamic-durable-name' | 'duplicate-durable-name' | 'nested-compensation' | 'nondeterministic-schedule'>,
  callee: string,
  node: ts.Node,
  message: string,
  suggestion: string,
): void {
  const loc = locationOf(mode.sf, node, mode.file)
  if (mode.inSchedule) {
    addViolation(ctx, {
      kind: 'nondeterministic-schedule',
      callee,
      callChain: [...mode.callChain],
      location: loc,
      message: `Retry schedule calls nondeterministic/impure operation \`${callee}\` which reruns on workflow replay`,
      suggestion: 'Keep schedule callbacks deterministic (read elapsed time and attempts from schedule metadata rather than Clock, Date.now, or Random).',
    })
    return
  }
  addViolation(ctx, {
    kind,
    callee,
    callChain: [...mode.callChain],
    location: loc,
    message,
    suggestion,
  })
}

function classifyCallNode(
  node: ts.CallExpression,
  ctx: AuditContext,
  mode: WalkMode,
): void {
  const fileImports = ctx.importsByFile.get(mode.sf.fileName) ?? new Map<string, ImportBinding>()
  const constStrings = ctx.constStringsByFile.get(mode.sf.fileName) ?? new Map<string, string>()
  const calleeExpr = unwrapExpr(node.expression)

  // 1. Inside `Activity.make({ execute })`: ONLY check nested-compensation and trace local helpers!
  if (mode.inActivityExecute) {
    if (isWithCompensationCall(node, mode.sf, fileImports, ctx)) {
      addViolation(ctx, {
        kind: 'nested-compensation',
        callee: calleeExpr.getText(mode.sf),
        callChain: [...mode.callChain],
        location: locationOf(mode.sf, node, mode.file),
        message: `\`${calleeExpr.getText(mode.sf)}\` is called inside \`Activity.make({ execute })\`; compensation finalizers are only registered for top-level workflow effects`,
        suggestion: 'Move `withCompensation` outside `Activity.make(...)` at the top level of the workflow handler.',
      })
      return
    }

    // Trace local helpers called from inside `execute` to catch nested-compensation hidden in helpers
    const localTarget = resolveLocalFunction(calleeExpr, mode.sf, ctx.loaded.checker, ctx.index)
    if (localTarget && !mode.visitingFns.has(localTarget.defId) && localTarget.node.body) {
      const nextVisiting = new Set(mode.visitingFns)
      nextVisiting.add(localTarget.defId)
      walkNode(localTarget.node.body, ctx, {
        sf: localTarget.sf,
        file: localTarget.file,
        scopeRoot: localTarget.node,
        callChain: [...mode.callChain, localTarget.qualifiedName],
        visitingFns: nextVisiting,
        inActivityExecute: true,
        inCompensation: mode.inCompensation,
        inSchedule: false,
        handledNodes: new Set<ts.Node>(),
        localDurableBindings: new Map<string, DurableBindingInfo>(),
      })
    }
    return
  }

  // 2. Pipe chain wrapping an `Activity.make`, `Activity.retry`, or `withCompensation`
  if (ts.isPropertyAccessExpression(calleeExpr) && calleeExpr.name.text === 'pipe') {
    const base = unwrapExpr(calleeExpr.expression)
    const pipeArgs = node.arguments
    handlePipedExpression(base, pipeArgs, node, ctx, mode)
    return
  }
  if (isPipeFunctionCall(node, fileImports) && node.arguments.length >= 2) {
    const base = unwrapExpr(node.arguments[0]!)
    const pipeArgs = node.arguments.slice(1)
    handlePipedExpression(base, pipeArgs, node, ctx, mode)
    return
  }

  // 3. Data-first `Workflow.withCompensation(effect, compFn)` or `<wf>.withCompensation(effect, compFn)`
  if (isWithCompensationCall(node, mode.sf, fileImports, ctx)) {
    mode.handledNodes.add(node)
    if (node.arguments.length >= 2) {
      const targetExpr = unwrapExpr(node.arguments[0]!)
      const compFn = unwrapExpr(node.arguments[1]!)
      const step = walkEffectReturningActivity(targetExpr, ctx, mode)
      applyCompensation(step, compFn, ctx, mode)
    } else if (node.arguments.length === 1) {
      const compFn = unwrapExpr(node.arguments[0]!)
      applyCompensation(undefined, compFn, ctx, mode)
    }
    return
  }

  // 4. Data-first `Activity.retry(effect, opts)`
  if (isActivityRetryCall(node, fileImports)) {
    mode.handledNodes.add(node)
    const {retryTimes} = processRetryOptions(node, ctx, mode)
    if (node.arguments.length >= 2) {
      const targetExpr = unwrapExpr(node.arguments[0]!)
      const step = walkEffectReturningActivity(targetExpr, ctx, mode)
      if (step && retryTimes !== undefined) {
        step.retryTimes = retryTimes
      }
    }
    return
  }

  // 5. Workflow durable primitives
  const wfPrim = resolveWorkflowPrimitive(calleeExpr, fileImports)
  if (wfPrim) {
    if (wfPrim.module === 'Activity' && wfPrim.member === 'make') {
      mode.handledNodes.add(node)
      processActivityMake(node, ctx, mode)
      return
    }
    if (wfPrim.module === 'DurableClock' && (wfPrim.member === 'sleep' || wfPrim.member === 'make')) {
      mode.handledNodes.add(node)
      if (node.arguments.length >= 1) {
        const arg0 = unwrapExpr(node.arguments[0]!)
        if (ts.isObjectLiteralExpression(arg0)) {
          const loc = locationOf(mode.sf, node, mode.file)
          const nameExpr = getObjectProp(arg0, 'name')
          const durExpr = getObjectProp(arg0, 'duration')
          let name = '<unnamed>'
          let dynamicName = false
          if (nameExpr) {
            const nameInfo = analyzeDurableName(nameExpr, ctx, mode)
            name = nameInfo.name
            dynamicName = nameInfo.dynamicName
            checkDurableNameHygiene(`DurableClock.${wfPrim.member}`, nameExpr, nameInfo, ctx.seenClockNames, ctx, mode, loc)
          }
          const durationMs = durExpr ? parseDurationExpr(durExpr, constStrings, ctx.loaded.checker) : undefined
          if (wfPrim.member === 'sleep' && !mode.inCompensation) {
            ctx.steps.push({
              kind: 'sleep',
              name,
              ...(durationMs !== undefined ? {durationMs} : {}),
              ...(dynamicName ? {dynamicName: true} : {}),
              location: loc,
            })
            ctx.clocks.push(name)
          }
          if (durExpr) walkNode(durExpr, ctx, mode)
          const thresholdExpr = getObjectProp(arg0, 'inMemoryThreshold')
          if (thresholdExpr) walkNode(thresholdExpr, ctx, mode)
        }
      }
      return
    }
    if (wfPrim.module === 'DurableDeferred' && wfPrim.member === 'make') {
      mode.handledNodes.add(node)
      if (node.arguments.length >= 1) {
        const nameExpr = unwrapExpr(node.arguments[0]!)
        const loc = locationOf(mode.sf, node, mode.file)
        const nameInfo = analyzeDurableName(nameExpr, ctx, mode)
        checkDurableNameHygiene('DurableDeferred.make', nameExpr, nameInfo, ctx.seenDeferredNames, ctx, mode, loc)
      }
      return
    }
    if (wfPrim.module === 'DurableDeferred' && wfPrim.member === 'await') {
      mode.handledNodes.add(node)
      const loc = locationOf(mode.sf, node, mode.file)
      let name = '<unnamed>'
      let dynamicName = false
      if (node.arguments.length >= 1) {
        const arg0 = unwrapExpr(node.arguments[0]!)
        if (ts.isCallExpression(arg0)) {
          const innerPrim = resolveWorkflowPrimitive(arg0.expression, fileImports)
          if (innerPrim?.module === 'DurableDeferred' && innerPrim.member === 'make' && arg0.arguments.length >= 1) {
            const nameExpr = unwrapExpr(arg0.arguments[0]!)
            const nameInfo = analyzeDurableName(nameExpr, ctx, mode)
            name = nameInfo.name
            dynamicName = nameInfo.dynamicName
            checkDurableNameHygiene('DurableDeferred.make', nameExpr, nameInfo, ctx.seenDeferredNames, ctx, mode, loc)
          } else {
            walkNode(arg0, ctx, mode)
          }
        } else if (ts.isIdentifier(arg0)) {
          const binding = mode.localDurableBindings.get(arg0.text)
            ?? ctx.durableBindingsByFile.get(mode.sf.fileName)?.get(arg0.text)
          if (binding) {
            name = binding.name
            dynamicName = binding.dynamicName
          } else {
            name = arg0.text
          }
        } else if (ts.isPropertyAccessExpression(arg0) && arg0.name.text === 'deferred' && ts.isIdentifier(arg0.expression)) {
          const binding = mode.localDurableBindings.get(arg0.expression.text)
            ?? ctx.durableBindingsByFile.get(mode.sf.fileName)?.get(arg0.expression.text)
          if (binding) {
            name = binding.name
            dynamicName = binding.dynamicName
          } else {
            name = arg0.getText(mode.sf)
          }
        } else {
          walkNode(arg0, ctx, mode)
        }
      }
      if (!mode.inCompensation) {
        ctx.steps.push({
          kind: 'await',
          name,
          ...(dynamicName ? {dynamicName: true} : {}),
          location: loc,
        })
        ctx.deferreds.push(name)
      }
      return
    }
    if (wfPrim.module === 'DurableDeferred' && wfPrim.member === 'raceAll') {
      if (node.arguments.length >= 1) {
        const arg0 = unwrapExpr(node.arguments[0]!)
        if (ts.isObjectLiteralExpression(arg0)) {
          const nameExpr = getObjectProp(arg0, 'name')
          if (nameExpr) {
            const nameInfo = analyzeDurableName(nameExpr, ctx, mode)
            checkDurableNameHygiene('DurableDeferred.raceAll', nameExpr, nameInfo, ctx.seenDeferredNames, ctx, mode, locationOf(mode.sf, node, mode.file))
            mode.handledNodes.add(nameExpr)
          }
        }
      }
      return
    }
    if (wfPrim.module === 'Activity' && wfPrim.member === 'raceAll') {
      if (node.arguments.length >= 1) {
        const nameExpr = unwrapExpr(node.arguments[0]!)
        const nameInfo = analyzeDurableName(nameExpr, ctx, mode)
        checkDurableNameHygiene('Activity.raceAll', nameExpr, nameInfo, ctx.seenActivityNames, ctx, mode, locationOf(mode.sf, node, mode.file))
        mode.handledNodes.add(nameExpr)
      }
      return
    }
    // Other Workflow/Activity/DurableClock/DurableDeferred/WorkflowEngine combinators are deterministic
    return
  }

  // 6. Schedule callback combinators (`Schedule.while`, `Schedule.modifyDelay`, etc.)
  const rawChain = propertyChainOf(calleeExpr)
  if (rawChain && rawChain.length >= 2) {
    const ns = resolveEffectNamespace(rawChain, fileImports)
    if (ns?.namespace === 'Schedule' && ns.member && SCHEDULE_CALLBACK_METHODS.has(ns.member)) {
      mode.handledNodes.add(node)
      for (const arg of node.arguments) {
        checkScheduleExpr(arg, ctx, mode)
      }
      return
    }
  }

  // 7. Local project function calls -> trace transitively (cycle-safe)!
  const localTarget = resolveLocalFunction(calleeExpr, mode.sf, ctx.loaded.checker, ctx.index)
  if (localTarget) {
    if (!mode.visitingFns.has(localTarget.defId) && localTarget.node.body) {
      const nextVisiting = new Set(mode.visitingFns)
      nextVisiting.add(localTarget.defId)
      walkNode(localTarget.node.body, ctx, {
        sf: localTarget.sf,
        file: localTarget.file,
        scopeRoot: localTarget.node,
        callChain: [...mode.callChain, localTarget.qualifiedName],
        visitingFns: nextVisiting,
        inActivityExecute: false,
        inCompensation: mode.inCompensation,
        inSchedule: mode.inSchedule,
        handledNodes: new Set<ts.Node>(),
        localDurableBindings: new Map<string, DurableBindingInfo>(),
      })
    }
    return
  }

  // Local nested function declared inside the current handler/function (e.g. `const helper = () => Date.now(); helper()`)
  if (ts.isIdentifier(calleeExpr)) {
    const sym = ctx.loaded.checker.getSymbolAtLocation(calleeExpr)
    const decl = sym?.declarations?.[0]
    if (decl && isNodeInside(decl, mode.scopeRoot)) {
      if (ts.isParameter(decl)) {
        if (ctx.failClosedUnknown) {
          emitImpureViolation(
            ctx,
            mode,
            'unknown-call-outside-activity',
            calleeExpr.text,
            node,
            `Opaque callback parameter \`${calleeExpr.text}()\` called outside \`Activity.make\``,
            'Wrap opaque or potentially impure callbacks inside `Activity.make({ name, execute })`.',
          )
        }
        return
      }
      if (ts.isFunctionDeclaration(decl) || ts.isVariableDeclaration(decl)) {
        // Already walked or will be walked inside this scope; no duplicate unknown call
        return
      }
    }
  }

  // 8. Dynamic computed call: `obj[k]()`
  if (ts.isElementAccessExpression(calleeExpr)) {
    if (ctx.failClosedUnknown) {
      emitImpureViolation(
        ctx,
        mode,
        'unknown-call-outside-activity',
        calleeExpr.getText(mode.sf),
        node,
        `Dynamic computed call \`${calleeExpr.getText(mode.sf)}()\` outside \`Activity.make\``,
        'Wrap dynamic calls inside `Activity.make({ name, execute })` or use a known deterministic helper.',
      )
    }
    return
  }

  // 9. Property-chain & global/module classification
  const chain = rawChain && rawChain.length >= 2 && isGlobalRootName(rawChain[0]!) && !CONTAINER_MUTATING_METHODS.has(rawChain.at(-1)!)
    ? rawChain.slice(1)
    : rawChain

  if (chain && chain.length >= 1) {
    const root = chain[0]!
    const second = chain[1]
    const joined = chain.join('.')

    // Check Effect namespaces (imported or ambient)
    const effNs = resolveEffectNamespace(chain, fileImports)
    if (effNs) {
      const {namespace, member, moduleSpecifier} = effNs
      if (namespace === 'Clock' && (!member || CLOCK_EFFECT_MEMBERS.has(member))) {
        emitImpureViolation(
          ctx,
          mode,
          'clock-outside-activity',
          `${namespace}.${member ?? ''}`.replace(/\.$/, ''),
          node,
          `Clock API \`${joined}\` called outside \`Activity.make\`; wall-clock reads break workflow replay determinism`,
          'Use `DurableClock.sleep(...)` for waits, or capture timestamps inside `Activity.make({ name, execute })`.',
        )
        return
      }
      if (namespace === 'DateTime' && member && DATETIME_CLOCK_MEMBERS.has(member)) {
        emitImpureViolation(
          ctx,
          mode,
          'clock-outside-activity',
          `DateTime.${member}`,
          node,
          `Clock API \`DateTime.${member}\` called outside \`Activity.make\`; wall-clock reads break workflow replay determinism`,
          'Capture the current time inside `Activity.make({ name, execute })` so replays receive the memoized timestamp.',
        )
        return
      }
      if (namespace === 'Effect' && member && EFFECT_CLOCK_MEMBERS.has(member)) {
        emitImpureViolation(
          ctx,
          mode,
          'clock-outside-activity',
          `Effect.${member}`,
          node,
          `\`Effect.${member}\` called outside \`Activity.make\`; non-durable timers/clocks break workflow replay`,
          member === 'sleep'
            ? 'Replace `Effect.sleep(...)` with `DurableClock.sleep({ name, duration })`.'
            : 'Capture clock values inside `Activity.make({ name, execute })`.',
        )
        return
      }
      if (namespace === 'Random' || (namespace === 'Effect' && member && EFFECT_NONDET_MEMBERS.has(member))) {
        emitImpureViolation(
          ctx,
          mode,
          'nondeterminism-outside-activity',
          member ? `${namespace}.${member}` : namespace,
          node,
          `Randomness API \`${joined}\` called outside \`Activity.make\`; unseeded random draws diverge on replay`,
          'Move random generation inside `Activity.make({ name, execute })` so the generated value is persisted and replayed.',
        )
        return
      }
      if (namespace === 'Console') {
        if (!ctx.allowLogging) {
          emitImpureViolation(
            ctx,
            mode,
            'io-outside-activity',
            member ? `Console.${member}` : 'Console',
            node,
            `Console I/O \`${joined}\` called outside \`Activity.make\` with \`allowLogging: false\``,
            'Move console I/O inside `Activity.make({ name, execute })` or enable `allowLogging`.',
          )
        }
        return
      }
      if (namespace === 'Effect' && member && EFFECT_LOGGING_MEMBERS.has(member)) {
        if (!ctx.allowLogging) {
          emitImpureViolation(
            ctx,
            mode,
            'io-outside-activity',
            `Effect.${member}`,
            node,
            `Logging API \`Effect.${member}\` called outside \`Activity.make\` with \`allowLogging: false\``,
            'Move logging inside `Activity.make({ name, execute })` or enable `allowLogging`.',
          )
        }
        return
      }
      if (namespace === 'Effect' && member && EFFECT_SERVICE_ACCESSORS.has(member) && node.arguments.length >= 1) {
        const svcArg = unwrapExpr(node.arguments[0]!)
        const svcName = svcArg.getText(mode.sf)
        if (!isAllowedWorkflowService(svcName, ctx.allowedServices)) {
          emitImpureViolation(
            ctx,
            mode,
            'service-outside-activity',
            svcName,
            node,
            `Effect service \`${svcName}\` accessed via \`Effect.${member}\` outside \`Activity.make\``,
            `Access external service \`${svcName}\` inside \`Activity.make({ name, execute })\` or add it to \`allowedServices\`.`,
          )
        }
        return
      }
      if (EFFECT_IO_MODULES.has(namespace) || (moduleSpecifier && EFFECT_IO_MODULE_SPECIFIERS.has(moduleSpecifier))) {
        emitImpureViolation(
          ctx,
          mode,
          'io-outside-activity',
          member ? `${namespace}.${member}` : namespace,
          node,
          `I/O API \`${joined}\` called outside \`Activity.make\`; side effects will re-execute on every workflow replay`,
          'Wrap all I/O and configuration reads inside `Activity.make({ name, execute })`.',
        )
        return
      }
      if (DETERMINISTIC_EFFECT_NAMESPACES.has(namespace)) {
        return
      }
    }

    // Check Node / external module imports
    const imp = fileImports.get(root)
    if (imp) {
      const memberName = imp.importedName === '*' ? second : imp.importedName
      const mod = imp.moduleSpecifier
      if (FS_MODULES.has(mod) || NET_MODULES.has(mod) || SUBPROCESS_MODULES.has(mod)) {
        emitImpureViolation(
          ctx,
          mode,
          'io-outside-activity',
          `${mod}.${memberName ?? 'default'}`,
          node,
          `I/O call \`${joined}\` imported from '${mod}' outside \`Activity.make\``,
          'Wrap filesystem, network, and subprocess operations inside `Activity.make({ name, execute })`.',
        )
        return
      }
      if (CRYPTO_MODULES.has(mod)) {
        if (memberName && CRYPTO_PURE_FNS.has(memberName)) return
        if (!memberName || CRYPTO_NONDET_FNS.has(memberName)) {
          emitImpureViolation(
            ctx,
            mode,
            'nondeterminism-outside-activity',
            `${mod}.${memberName ?? 'default'}`,
            node,
            `Nondeterministic crypto call \`${joined}\` outside \`Activity.make\``,
            'Generate random bytes/UUIDs/keys inside `Activity.make({ name, execute })` so replay reuses the stored value.',
          )
          return
        }
      }
      if (ctx.failClosedUnknown && !mod.startsWith('.')) {
        emitImpureViolation(
          ctx,
          mode,
          'unknown-call-outside-activity',
          `${mod}.${memberName ?? 'default'}`,
          node,
          `Unresolved external call \`${joined}\` from '${mod}' outside \`Activity.make\``,
          'Wrap external side-effecting calls inside `Activity.make({ name, execute })`.',
        )
      }
      return
    }

    // Single-segment globals
    if (chain.length === 1) {
      if (root === 'fetch') {
        emitImpureViolation(
          ctx,
          mode,
          'io-outside-activity',
          'fetch',
          node,
          '`fetch()` called outside `Activity.make`; network calls will re-run on workflow replay',
          'Wrap `fetch()` inside `Activity.make({ name, execute })`.',
        )
        return
      }
      if (root === 'setTimeout' || root === 'setInterval' || root === 'setImmediate') {
        emitImpureViolation(
          ctx,
          mode,
          'clock-outside-activity',
          root,
          node,
          `Timer \`${root}()\` called outside \`Activity.make\``,
          'Use `DurableClock.sleep({ name, duration })` for durable workflow delays.',
        )
        return
      }
      if (root === 'eval' || root === 'Function' || root === 'dlopen') {
        emitImpureViolation(
          ctx,
          mode,
          'io-outside-activity',
          root,
          node,
          `Impure/FFI call \`${root}()\` outside \`Activity.make\``,
          'Move impure calls inside `Activity.make({ name, execute })`.',
        )
        return
      }
      if (DETERMINISTIC_GLOBAL_FNS.has(root)) return
      if (ctx.failClosedUnknown) {
        emitImpureViolation(
          ctx,
          mode,
          'unknown-call-outside-activity',
          root,
          node,
          `Unresolved call \`${root}()\` outside \`Activity.make\``,
          'Wrap non-trivial external calls inside `Activity.make({ name, execute })`.',
        )
      }
      return
    }

    // Multi-segment globals
    if (root === 'Date' && second === 'now') {
      emitImpureViolation(
        ctx,
        mode,
        'clock-outside-activity',
        'Date.now',
        node,
        '`Date.now()` called outside `Activity.make`; wall-clock timestamps differ across workflow replays',
        'Capture `Date.now()` inside `Activity.make({ name, execute })` so replays use the persisted timestamp.',
      )
      return
    }
    if (root === 'Date' && (second === 'UTC' || second === 'parse')) return
    if (root === 'performance' && second === 'now') {
      emitImpureViolation(
        ctx,
        mode,
        'clock-outside-activity',
        'performance.now',
        node,
        '`performance.now()` called outside `Activity.make`; high-resolution clock reads diverge on replay',
        'Capture timestamps inside `Activity.make({ name, execute })`.',
      )
      return
    }
    if (root === 'Math') {
      if (second === 'random') {
        emitImpureViolation(
          ctx,
          mode,
          'nondeterminism-outside-activity',
          'Math.random',
          node,
          '`Math.random()` called outside `Activity.make`; unseeded randomness breaks deterministic replay',
          'Generate random values inside `Activity.make({ name, execute })` so the result is memoized across replays.',
        )
        return
      }
      if (second && DETERMINISTIC_MATH_METHODS.has(second)) return
    }
    if (root === 'crypto' || root === 'Crypto') {
      if (second && CRYPTO_PURE_FNS.has(second)) return
      emitImpureViolation(
        ctx,
        mode,
        'nondeterminism-outside-activity',
        joined,
        node,
        `Nondeterministic crypto call \`${joined}()\` outside \`Activity.make\``,
        'Generate UUIDs or random values inside `Activity.make({ name, execute })`.',
      )
      return
    }
    if (root === 'process') {
      if (second === 'hrtime' || second === 'uptime') {
        emitImpureViolation(
          ctx,
          mode,
          'clock-outside-activity',
          joined,
          node,
          `Runtime clock \`${joined}()\` called outside \`Activity.make\``,
          'Capture runtime clocks inside `Activity.make({ name, execute })`.',
        )
        return
      }
      if (second === 'cpuUsage' || second === 'memoryUsage') {
        emitImpureViolation(
          ctx,
          mode,
          'nondeterminism-outside-activity',
          joined,
          node,
          `Nondeterministic runtime query \`${joined}()\` outside \`Activity.make\``,
          'Read runtime metrics inside `Activity.make({ name, execute })`.',
        )
        return
      }
      if (second === 'stdout' || second === 'stderr' || second === 'stdin' || second === 'exit') {
        emitImpureViolation(
          ctx,
          mode,
          'io-outside-activity',
          joined,
          node,
          `Process I/O \`${joined}()\` called outside \`Activity.make\``,
          'Perform process I/O inside `Activity.make({ name, execute })`.',
        )
        return
      }
    }
    if (root === 'Bun') {
      if (second === 'nanoseconds') {
        emitImpureViolation(
          ctx,
          mode,
          'clock-outside-activity',
          'Bun.nanoseconds',
          node,
          '`Bun.nanoseconds()` called outside `Activity.make`',
          'Capture timestamps inside `Activity.make({ name, execute })`.',
        )
        return
      }
      if (second === 'file' || second === 'write' || second === 'serve' || second === 'connect' || second === 'listen' || second === 'spawn' || second === 'spawnSync') {
        emitImpureViolation(
          ctx,
          mode,
          'io-outside-activity',
          joined,
          node,
          `Runtime I/O \`${joined}()\` called outside \`Activity.make\``,
          'Wrap filesystem, network, and subprocess calls inside `Activity.make({ name, execute })`.',
        )
        return
      }
    }
    if (root === 'fs' || root === 'child_process') {
      emitImpureViolation(
        ctx,
        mode,
        'io-outside-activity',
        joined,
        node,
        `I/O call \`${joined}()\` outside \`Activity.make\``,
        'Wrap filesystem and subprocess calls inside `Activity.make({ name, execute })`.',
      )
      return
    }
    if (root === 'console') {
      if (!ctx.allowLogging) {
        emitImpureViolation(
          ctx,
          mode,
          'io-outside-activity',
          joined,
          node,
          `Console I/O \`${joined}()\` called outside \`Activity.make\` with \`allowLogging: false\``,
          'Move console I/O inside `Activity.make({ name, execute })` or enable `allowLogging`.',
        )
      }
      return
    }
    if (root === 'JSON' && (second === 'stringify' || second === 'parse')) return
    if (root === 'Number' || root === 'Array' || root === 'String' || root === 'Promise') return
    if (root === 'Object') {
      if (second === 'assign' && node.arguments.length >= 1) {
        const targetRoot = rootIdentifierOf(node.arguments[0]!)
        if (targetRoot && isOuterScopedSymbol(targetRoot, mode.scopeRoot, ctx.loaded.checker)) {
          emitImpureViolation(
            ctx,
            mode,
            'global-state-outside-activity',
            `Object.assign(${targetRoot.text})`,
            node,
            `Mutation of outer-scoped object \`${targetRoot.text}\` via \`Object.assign\` outside \`Activity.make\``,
            'Avoid mutating shared/module state in workflow orchestration; persist side effects inside `Activity.make`.',
          )
        }
      }
      return
    }
  }

  // 10. Method calls on expressions (`receiver.method(...)`)
  if (ts.isPropertyAccessExpression(calleeExpr)) {
    const methodName = calleeExpr.name.text
    const receiver = unwrapExpr(calleeExpr.expression)

    if (CONTAINER_MUTATING_METHODS.has(methodName)) {
      const rootId = rootIdentifierOf(receiver)
      if (rootId && isOuterScopedSymbol(rootId, mode.scopeRoot, ctx.loaded.checker)) {
        emitImpureViolation(
          ctx,
          mode,
          'global-state-outside-activity',
          `${rootId.text}.${methodName}`,
          node,
          `Mutation of outer-scoped container \`${rootId.text}\` via \`.${methodName}()\` outside \`Activity.make\``,
          'Keep workflow orchestration state local to the handler; move external state mutations into `Activity.make`.',
        )
        return
      }
      return
    }

    if (DETERMINISTIC_VALUE_METHODS.has(methodName)) return

    if (isWorkflowVarRef(receiver, mode.sf, ctx)) {
      // e.g. `ChildWorkflow.execute(...)`, `MyWf.poll(...)`, `MyWf.executionId(...)`
      return
    }

    if (ctx.failClosedUnknown) {
      emitImpureViolation(
        ctx,
        mode,
        'unknown-call-outside-activity',
        calleeExpr.getText(mode.sf),
        node,
        `Unresolved method call \`${calleeExpr.getText(mode.sf)}()\` outside \`Activity.make\``,
        'Wrap external method calls inside `Activity.make({ name, execute })`.',
      )
    }
    return
  }
}

function walkEffectReturningActivity(
  expr: ts.Expression,
  ctx: AuditContext,
  mode: WalkMode,
): Extract<WorkflowStepAst, {kind: 'activity'}> | undefined {
  const cur = unwrapExpr(expr)
  const fileImports = ctx.importsByFile.get(mode.sf.fileName) ?? new Map<string, ImportBinding>()

  if (ts.isCallExpression(cur)) {
    const callee = unwrapExpr(cur.expression)
    const prim = resolveWorkflowPrimitive(callee, fileImports)
    if (prim?.module === 'Activity' && prim.member === 'make') {
      mode.handledNodes.add(cur)
      return processActivityMake(cur, ctx, mode)
    }
    if (ts.isPropertyAccessExpression(callee) && callee.name.text === 'pipe') {
      return handlePipedExpression(unwrapExpr(callee.expression), cur.arguments, cur, ctx, mode)
    }
    if (isPipeFunctionCall(cur, fileImports) && cur.arguments.length >= 2) {
      return handlePipedExpression(unwrapExpr(cur.arguments[0]!), cur.arguments.slice(1), cur, ctx, mode)
    }
    if (isActivityRetryCall(cur, fileImports) && cur.arguments.length >= 2) {
      mode.handledNodes.add(cur)
      const {retryTimes} = processRetryOptions(cur, ctx, mode)
      const step = walkEffectReturningActivity(cur.arguments[0]!, ctx, mode)
      if (step && retryTimes !== undefined) step.retryTimes = retryTimes
      return step
    }
    if (isWithCompensationCall(cur, mode.sf, fileImports, ctx) && cur.arguments.length >= 2) {
      mode.handledNodes.add(cur)
      const step = walkEffectReturningActivity(cur.arguments[0]!, ctx, mode)
      applyCompensation(step, cur.arguments[1]!, ctx, mode)
      return step
    }
  }

  if (ts.isIdentifier(cur)) {
    const bound = ctx.activityStepByVar.get(`${mode.sf.fileName}::${cur.text}`)
    if (bound) return bound
  }

  const prevLen = ctx.steps.length
  walkNode(cur, ctx, mode)
  if (ctx.steps.length === prevLen + 1) {
    const added = ctx.steps[ctx.steps.length - 1]
    if (added?.kind === 'activity') return added
  }
  return undefined
}

function applyCompensation(
  step: Extract<WorkflowStepAst, {kind: 'activity'}> | undefined,
  compExpr: ts.Expression,
  ctx: AuditContext,
  mode: WalkMode,
): void {
  const fileImports = ctx.importsByFile.get(mode.sf.fileName) ?? new Map<string, ImportBinding>()
  const constStrings = ctx.constStringsByFile.get(mode.sf.fileName) ?? new Map<string, string>()
  const compName = extractCompensationName(compExpr, mode.sf, fileImports, constStrings, ctx.loaded.checker)
  const label = compName ?? (step ? step.name : 'compensation')

  if (step) {
    step.hasCompensation = true
    if (compName) step.compensationName = compName
  }
  ctx.compensations.push(label)

  // Walk compensation body with `inCompensation: true` (so inner `Activity.make` is sandboxed and checked,
  // without polluting forward `steps`)
  walkNode(compExpr, ctx, {
    ...mode,
    inCompensation: true,
  })
}

function handlePipedExpression(
  base: ts.Expression,
  pipeArgs: readonly ts.Expression[],
  pipeNode: ts.CallExpression,
  ctx: AuditContext,
  mode: WalkMode,
): Extract<WorkflowStepAst, {kind: 'activity'}> | undefined {
  const fileImports = ctx.importsByFile.get(mode.sf.fileName) ?? new Map<string, ImportBinding>()
  mode.handledNodes.add(pipeNode)

  const step = walkEffectReturningActivity(base, ctx, mode)

  for (const arg of pipeArgs) {
    const unwrapped = unwrapExpr(arg)
    if (isActivityRetryCall(unwrapped, fileImports) && ts.isCallExpression(unwrapped)) {
      mode.handledNodes.add(unwrapped)
      const {retryTimes} = processRetryOptions(unwrapped, ctx, mode)
      if (step && retryTimes !== undefined) {
        step.retryTimes = retryTimes
      }
      continue
    }
    if (isWithCompensationCall(unwrapped, mode.sf, fileImports, ctx) && ts.isCallExpression(unwrapped)) {
      mode.handledNodes.add(unwrapped)
      const compFn = unwrapped.arguments[0]
      if (compFn) {
        applyCompensation(step, compFn, ctx, mode)
      }
      continue
    }
    walkNode(unwrapped, ctx, mode)
  }
  return step
}

function classifyNewNode(
  node: ts.NewExpression,
  ctx: AuditContext,
  mode: WalkMode,
): void {
  if (mode.inActivityExecute) return
  const expr = unwrapExpr(node.expression)
  const chain = propertyChainOf(expr)
  const name = chain?.join('.') ?? expr.getText(mode.sf)

  if (name === 'Date') {
    if (!node.arguments || node.arguments.length === 0) {
      emitImpureViolation(
        ctx,
        mode,
        'clock-outside-activity',
        'new Date()',
        node,
        '0-argument `new Date()` reads the current wall clock outside `Activity.make`',
        'Capture the current time inside `Activity.make({ name, execute })` or pass a deterministic timestamp argument.',
      )
    }
    return
  }
  if (name === 'WebSocket' || name === 'XMLHttpRequest' || name === 'EventSource') {
    emitImpureViolation(
      ctx,
      mode,
      'io-outside-activity',
      `new ${name}`,
      node,
      `Network client \`new ${name}()\` constructed outside \`Activity.make\``,
      'Perform network operations inside `Activity.make({ name, execute })`.',
    )
    return
  }
  if (name === 'Function') {
    emitImpureViolation(
      ctx,
      mode,
      'io-outside-activity',
      'new Function',
      node,
      'Dynamic code execution `new Function()` outside `Activity.make`',
      'Avoid `new Function()` in workflow orchestration.',
    )
    return
  }
  if (DETERMINISTIC_CONSTRUCTORS.has(name)) return
}

function checkPropertyAccessNode(
  node: ts.PropertyAccessExpression,
  ctx: AuditContext,
  mode: WalkMode,
): void {
  if (mode.inActivityExecute) return

  // Skip if this PropertyAccessExpression is the direct callee of a CallExpression (handled by classifyCallNode)
  if (ts.isCallExpression(node.parent) && unwrapExpr(node.parent.expression) === node) return
  // Skip if this PropertyAccessExpression is part of a longer PropertyAccessExpression chain (handled at the outermost node)
  if (ts.isPropertyAccessExpression(node.parent) && node.parent.expression === node) return

  const chain = propertyChainOf(node)
  if (!chain || chain.length < 2) return

  const fileImports = ctx.importsByFile.get(mode.sf.fileName) ?? new Map<string, ImportBinding>()
  const root = chain[0]!
  const second = chain[1]!
  const joined = chain.join('.')

  // `process.env` / `process.env.FOO` / `Bun.env` / `Bun.env.FOO`
  if ((root === 'process' && second === 'env') || (root === 'Bun' && second === 'env')) {
    emitImpureViolation(
      ctx,
      mode,
      'io-outside-activity',
      joined,
      node,
      `Environment variable read \`${joined}\` outside \`Activity.make\`; environment values may differ across replay workers`,
      'Read environment variables inside `Activity.make({ name, execute })` or pass them in the workflow payload.',
    )
    return
  }

  // Value-form Effect APIs (yielded without calling): `Clock.currentTimeMillis`, `DateTime.now`, `Random.next`, etc.
  const effNs = resolveEffectNamespace(chain, fileImports)
  if (effNs) {
    const {namespace, member, moduleSpecifier} = effNs
    if (namespace === 'Clock' && member && CLOCK_EFFECT_MEMBERS.has(member)) {
      emitImpureViolation(
        ctx,
        mode,
        'clock-outside-activity',
        `Clock.${member}`,
        node,
        `Clock value \`Clock.${member}\` used outside \`Activity.make\`; wall-clock reads break workflow replay determinism`,
        'Capture time inside `Activity.make({ name, execute })` or use `DurableClock.sleep(...)`.',
      )
      return
    }
    if (namespace === 'DateTime' && member && DATETIME_CLOCK_MEMBERS.has(member)) {
      emitImpureViolation(
        ctx,
        mode,
        'clock-outside-activity',
        `DateTime.${member}`,
        node,
        `Clock value \`DateTime.${member}\` used outside \`Activity.make\`; wall-clock reads break workflow replay determinism`,
        'Capture time inside `Activity.make({ name, execute })` so replays receive the persisted timestamp.',
      )
      return
    }
    if (namespace === 'Random' && member) {
      emitImpureViolation(
        ctx,
        mode,
        'nondeterminism-outside-activity',
        `Random.${member}`,
        node,
        `Random value \`Random.${member}\` used outside \`Activity.make\`; unseeded random draws diverge on replay`,
        'Move random generation inside `Activity.make({ name, execute })`.',
      )
      return
    }
    if (namespace === 'Effect' && member && EFFECT_CLOCK_MEMBERS.has(member)) {
      emitImpureViolation(
        ctx,
        mode,
        'clock-outside-activity',
        `Effect.${member}`,
        node,
        `\`Effect.${member}\` used outside \`Activity.make\``,
        'Capture clock values inside `Activity.make({ name, execute })`.',
      )
      return
    }
    if (namespace === 'Effect' && member && EFFECT_NONDET_MEMBERS.has(member)) {
      emitImpureViolation(
        ctx,
        mode,
        'nondeterminism-outside-activity',
        `Effect.${member}`,
        node,
        `\`Effect.${member}\` used outside \`Activity.make\``,
        'Move randomness inside `Activity.make({ name, execute })`.',
      )
      return
    }
    if (EFFECT_IO_MODULES.has(namespace) || (moduleSpecifier && EFFECT_IO_MODULE_SPECIFIERS.has(moduleSpecifier))) {
      emitImpureViolation(
        ctx,
        mode,
        'io-outside-activity',
        member ? `${namespace}.${member}` : namespace,
        node,
        `I/O service \`${joined}\` accessed outside \`Activity.make\``,
        'Access I/O services (`FileSystem`, `HttpClient`, `Command`, `Config`) inside `Activity.make({ name, execute })`.',
      )
      return
    }
  }
}

function checkYieldedService(
  node: ts.YieldExpression,
  ctx: AuditContext,
  mode: WalkMode,
): void {
  if (mode.inActivityExecute || !node.expression) return
  const expr = unwrapExpr(node.expression)
  if (!ts.isIdentifier(expr)) return

  const name = expr.text
  if (isAllowedWorkflowService(name, ctx.allowedServices)) return

  let sym = ctx.loaded.checker.getSymbolAtLocation(expr)
  if (sym && (sym.flags & ts.SymbolFlags.Alias) !== 0) {
    sym = ctx.loaded.checker.getAliasedSymbol(sym)
  }
  const decl = sym?.declarations?.[0]
  if (isContextServiceDeclaration(decl)) {
    emitImpureViolation(
      ctx,
      mode,
      'service-outside-activity',
      name,
      node,
      `Effect service \`${name}\` yielded outside \`Activity.make\``,
      `Acquire and use service \`${name}\` inside \`Activity.make({ name, execute })\` or add it to \`allowedServices\`.`,
    )
  }
}

function checkWriteTarget(
  target: ts.Expression,
  opNode: ts.Node,
  ctx: AuditContext,
  mode: WalkMode,
): void {
  if (mode.inActivityExecute) return
  const unwrapped = unwrapExpr(target)
  if (ts.isIdentifier(unwrapped)) {
    if (isOuterScopedSymbol(unwrapped, mode.scopeRoot, ctx.loaded.checker)) {
      emitImpureViolation(
        ctx,
        mode,
        'global-state-outside-activity',
        unwrapped.text,
        opNode,
        `Mutation of outer-scoped variable \`${unwrapped.text}\` outside \`Activity.make\`; shared mutable state corrupts workflow replay`,
        'Avoid mutating module or global state in workflow handlers; keep mutations local or inside `Activity.make`.',
      )
    }
    return
  }
  if (ts.isPropertyAccessExpression(unwrapped) || ts.isElementAccessExpression(unwrapped)) {
    const rootId = rootIdentifierOf(unwrapped)
    if (rootId && isOuterScopedSymbol(rootId, mode.scopeRoot, ctx.loaded.checker)) {
      emitImpureViolation(
        ctx,
        mode,
        'global-state-outside-activity',
        unwrapped.getText(mode.sf),
        opNode,
        `Mutation of outer-scoped state \`${unwrapped.getText(mode.sf)}\` outside \`Activity.make\``,
        'Avoid mutating module or global objects in workflow handlers; move side effects into `Activity.make`.',
      )
    }
    return
  }
  if (ts.isArrayLiteralExpression(unwrapped)) {
    for (const el of unwrapped.elements) {
      if (ts.isSpreadElement(el)) checkWriteTarget(el.expression, opNode, ctx, mode)
      else if (!ts.isOmittedExpression(el)) checkWriteTarget(el, opNode, ctx, mode)
    }
  } else if (ts.isObjectLiteralExpression(unwrapped)) {
    for (const prop of unwrapped.properties) {
      if (ts.isShorthandPropertyAssignment(prop)) checkWriteTarget(prop.name, opNode, ctx, mode)
      else if (ts.isPropertyAssignment(prop)) checkWriteTarget(prop.initializer, opNode, ctx, mode)
      else if (ts.isSpreadAssignment(prop)) checkWriteTarget(prop.expression, opNode, ctx, mode)
    }
  }
}

function walkNode(node: ts.Node, ctx: AuditContext, mode: WalkMode): void {
  if (mode.handledNodes.has(node)) return

  const fileImports = ctx.importsByFile.get(mode.sf.fileName) ?? new Map<string, ImportBinding>()
  const constStrings = ctx.constStringsByFile.get(mode.sf.fileName) ?? new Map<string, string>()

  // Track local `const d = DurableDeferred.make(...)`, `const c = DurableClock.make(...)`, `const a = Activity.make(...)`
  if (!mode.inActivityExecute && ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer) {
    const init = unwrapExpr(node.initializer)
    if (ts.isCallExpression(init)) {
      const prim = resolveWorkflowPrimitive(init.expression, fileImports)
      if (prim?.module === 'DurableDeferred' && prim.member === 'make' && init.arguments.length >= 1) {
        const nameExpr = unwrapExpr(init.arguments[0]!)
        const loc = locationOf(mode.sf, init, mode.file)
        const nameInfo = analyzeDurableName(nameExpr, ctx, mode)
        checkDurableNameHygiene('DurableDeferred.make', nameExpr, nameInfo, ctx.seenDeferredNames, ctx, mode, loc)
        mode.localDurableBindings.set(node.name.text, {
          kind: 'deferred',
          name: nameInfo.name,
          dynamicName: nameInfo.dynamicName,
          location: loc,
        })
        mode.handledNodes.add(init)
        return
      }
      if (prim?.module === 'DurableClock' && prim.member === 'make' && init.arguments.length >= 1) {
        const arg0 = unwrapExpr(init.arguments[0]!)
        if (ts.isObjectLiteralExpression(arg0)) {
          const loc = locationOf(mode.sf, init, mode.file)
          const nameExpr = getObjectProp(arg0, 'name')
          const durExpr = getObjectProp(arg0, 'duration')
          let name = '<unnamed>'
          let dynamicName = false
          if (nameExpr) {
            const nameInfo = analyzeDurableName(nameExpr, ctx, mode)
            name = nameInfo.name
            dynamicName = nameInfo.dynamicName
            checkDurableNameHygiene('DurableClock.make', nameExpr, nameInfo, ctx.seenClockNames, ctx, mode, loc)
          }
          mode.localDurableBindings.set(node.name.text, {
            kind: 'clock',
            name,
            dynamicName,
            durationMs: durExpr ? parseDurationExpr(durExpr, constStrings, ctx.loaded.checker) : undefined,
            location: loc,
          })
          mode.handledNodes.add(init)
          return
        }
      }
      if (prim?.module === 'Activity' && prim.member === 'make') {
        const step = processActivityMake(init, ctx, mode)
        if (step) {
          ctx.activityStepByVar.set(`${mode.sf.fileName}::${node.name.text}`, step)
        }
        mode.handledNodes.add(init)
        return
      }
    }
  }

  if (ts.isCallExpression(node)) {
    classifyCallNode(node, ctx, mode)
    if (mode.handledNodes.has(node)) return
  } else if (ts.isNewExpression(node)) {
    classifyNewNode(node, ctx, mode)
  } else if (ts.isPropertyAccessExpression(node)) {
    checkPropertyAccessNode(node, ctx, mode)
  } else if (ts.isYieldExpression(node)) {
    checkYieldedService(node, ctx, mode)
  } else if (ts.isBinaryExpression(node) && isAssignmentOperator(node.operatorToken.kind)) {
    checkWriteTarget(node.left, node, ctx, mode)
  } else if (
    (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node))
    && (node.operator === ts.SyntaxKind.PlusPlusToken || node.operator === ts.SyntaxKind.MinusMinusToken)
  ) {
    checkWriteTarget(node.operand, node, ctx, mode)
  } else if (ts.isDeleteExpression(node)) {
    checkWriteTarget(node.expression, node, ctx, mode)
  }

  ts.forEachChild(node, child => walkNode(child, ctx, mode))
}

function auditWorkflowHandler(
  binding: WorkflowHandlerBinding,
  loaded: LoadedTsProgram,
  importsByFile: Map<string, Map<string, ImportBinding>>,
  constStringsByFile: Map<string, Map<string, string>>,
  wfDefsByVar: Map<string, WorkflowDefInfo>,
  wfDefsBySymbol: Map<ts.Symbol, WorkflowDefInfo>,
  durableBindingsByFile: Map<string, Map<string, DurableBindingInfo>>,
  index: LocalFnIndex,
  opts: Required<Pick<WorkflowDeterminismOptions, 'allowLogging' | 'allowTemplateNames'>> & {
    allowedServices: ReadonlySet<string>
    failClosedUnknown: boolean
  },
): WorkflowAuditSummary {
  const ctx: AuditContext = {
    workflowName: binding.workflow.name,
    wfDefsByVar,
    wfDefsBySymbol,
    loaded,
    importsByFile,
    constStringsByFile,
    index,
    allowLogging: opts.allowLogging,
    allowedServices: opts.allowedServices,
    failClosedUnknown: opts.failClosedUnknown,
    allowTemplateNames: opts.allowTemplateNames,
    steps: [],
    activities: [],
    clocks: [],
    deferreds: [],
    compensations: [],
    violations: [],
    seenViolationKeys: new Set<string>(),
    seenActivityNames: new Map<string, TsEffectLocation>(),
    seenClockNames: new Map<string, TsEffectLocation>(),
    seenDeferredNames: new Map<string, TsEffectLocation>(),
    activityServicesUsed: new Set<string>(),
    activityStepByVar: new Map<string, Extract<WorkflowStepAst, {kind: 'activity'}>>(),
    durableBindingsByFile,
  }

  const mode: WalkMode = {
    sf: binding.sf,
    file: binding.file,
    scopeRoot: binding.handlerRootNode,
    callChain: [binding.workflow.name],
    visitingFns: new Set<string>(),
    inActivityExecute: false,
    inCompensation: false,
    inSchedule: false,
    handledNodes: new Set<ts.Node>(),
    localDurableBindings: new Map<string, DurableBindingInfo>(),
  }

  // Check suspendedRetrySchedule on the workflow definition itself if present
  if (ts.isCallExpression(binding.workflow.node)) {
    const defSf = binding.workflow.sf
    const defFile = binding.workflow.file
    const optsArg = binding.workflow.node.arguments[1] ?? binding.workflow.node.arguments[0]
    if (optsArg) {
      const unwrapped = unwrapExpr(optsArg)
      if (ts.isObjectLiteralExpression(unwrapped)) {
        const sched = getObjectProp(unwrapped, 'suspendedRetrySchedule')
        if (sched) {
          checkScheduleExpr(sched, ctx, {
            ...mode,
            sf: defSf,
            file: defFile,
            scopeRoot: binding.workflow.node,
          })
        }
      }
    }
  }

  // Walk handler body and any extra pipe operators attached to `Effect.fn(...)`
  if (binding.handlerFn.body) {
    walkNode(binding.handlerFn.body, ctx, mode)
  }
  for (const pipeOp of binding.extraPipes) {
    walkNode(pipeOp, ctx, mode)
  }

  // Check Effect service channel (`R` in `Effect<A, E, R>`) on the handler
  const {explicit, inferred} = extractHandlerEffectServices(binding.handlerFn, loaded.checker)
  const allServices = [...new Set([...explicit, ...inferred])].sort()
  const handlerLoc = locationOf(binding.sf, binding.handlerFn, binding.file)

  const checkServiceList = (services: readonly string[]): void => {
    for (const svc of services) {
      const norm = normalizeServiceName(svc)
      if (isAllowedWorkflowService(svc, ctx.allowedServices)) continue
      // In Effect, `Activity.make({ execute })` bubbles activity `R` up into the handler's `R`.
      // Do not falsely flag services that are only acquired inside `Activity.make({ execute })`!
      if (ctx.activityServicesUsed.has(svc) || ctx.activityServicesUsed.has(norm)) {
        continue
      }
      addViolation(ctx, {
        kind: 'service-outside-activity',
        callee: svc,
        callChain: [binding.workflow.name],
        location: handlerLoc,
        message: `Workflow handler "${binding.workflow.name}" requires Effect service \`${svc}\` outside \`Activity.make\``,
        suggestion: `Move calls requiring \`${svc}\` inside \`Activity.make({ name, execute })\` or add \`"${norm}"\` to \`allowedServices\`.`,
      })
    }
  }

  checkServiceList(explicit)
  if (explicit.length === 0) {
    checkServiceList(inferred)
  }

  const regLoc = locationOf(binding.workflow.sf, binding.workflow.node, binding.workflow.file)
  return {
    workflow: binding.workflow.name,
    version: binding.workflow.version,
    file: binding.file,
    line: regLoc.line,
    column: regLoc.column,
    steps: ctx.steps,
    activities: ctx.activities,
    clocks: ctx.clocks,
    deferreds: ctx.deferreds,
    compensations: ctx.compensations,
    effectServices: allServices,
    violations: ctx.violations,
  }
}

// --- Canonical Report Digest ----------------------------------------------------------------------------------------

function computeReportDigest(workflows: readonly WorkflowAuditSummary[]): string {
  const payload = JSON.stringify(
    workflows
      .map(w => ({
        workflow: w.workflow,
        version: w.version,
        file: w.file,
        steps: w.steps.map(s => ({
          kind: s.kind,
          name: s.name,
          dynamicName: s.dynamicName ?? false,
          ...(s.kind === 'activity'
            ? {
                canFail: s.canFail ?? false,
                hasCompensation: s.hasCompensation ?? false,
                compensationName: s.compensationName ?? null,
                retryTimes: s.retryTimes ?? null,
              }
            : s.kind === 'sleep'
              ? {durationMs: s.durationMs ?? null}
              : {}),
        })),
        activities: w.activities,
        clocks: w.clocks,
        deferreds: w.deferreds,
        compensations: w.compensations,
        effectServices: w.effectServices,
        violations: w.violations.map(v => ({
          kind: v.kind,
          callee: v.callee,
          callChain: v.callChain,
          line: v.location.line,
          column: v.location.column,
        })),
      }))
      .sort((a, b) => (a.workflow < b.workflow ? -1 : a.workflow > b.workflow ? 1 : 0)),
  )
  return createHash('sha256').update(payload).digest('hex')
}

// --- Public API -----------------------------------------------------------------------------------------------------

export function auditWorkflowDeterminism(
  files: TsFilesInput,
  opts: WorkflowDeterminismOptions = {},
): WorkflowDeterminismReport {
  const loaded = createTsProgram(files)
  const collected = collectTsFunctions(loaded)
  const index = buildLocalFnIndex(collected)

  const importsByFile = new Map<string, Map<string, ImportBinding>>()
  const constStringsByFile = new Map<string, Map<string, string>>()
  const durableBindingsByFile = new Map<string, Map<string, DurableBindingInfo>>()

  for (const sf of loaded.sourceFiles) {
    const fileImports = collectFileImports(sf)
    const constStrings = collectConstStrings(sf)
    importsByFile.set(sf.fileName, fileImports)
    constStringsByFile.set(sf.fileName, constStrings)
    durableBindingsByFile.set(
      sf.fileName,
      extractModuleDurableBindings(sf, loaded.logicalNameOf(sf.fileName), fileImports, constStrings, loaded.checker),
    )
  }

  const {defs, defsByVar, defsBySymbol, handlers} = discoverWorkflows(
    loaded,
    importsByFile,
    constStringsByFile,
    index,
  )

  const filterSet = opts.workflows && opts.workflows.length > 0 ? new Set(opts.workflows) : undefined
  const resolvedOpts = {
    allowLogging: opts.allowLogging !== false,
    allowTemplateNames: opts.allowTemplateNames !== false,
    allowedServices: new Set(opts.allowedServices ?? []),
    failClosedUnknown: opts.forbidUnknownCalls === true || opts.allowUnknownCalls === false,
  }

  const workflows: WorkflowAuditSummary[] = []
  const handledWorkflowDefs = new Set<WorkflowDefInfo>()

  for (const binding of handlers) {
    if (filterSet && !filterSet.has(binding.workflow.name)) continue
    handledWorkflowDefs.add(binding.workflow)
    workflows.push(
      auditWorkflowHandler(
        binding,
        loaded,
        importsByFile,
        constStringsByFile,
        defsByVar,
        defsBySymbol,
        durableBindingsByFile,
        index,
        resolvedOpts,
      ),
    )
  }

  // Include workflow definitions that do not yet have a registered handler in the provided files
  for (const def of defs) {
    if (handledWorkflowDefs.has(def)) continue
    if (filterSet && !filterSet.has(def.name)) continue
    workflows.push({
      workflow: def.name,
      version: def.version,
      file: def.file,
      line: def.line,
      column: def.column,
      steps: [],
      activities: [],
      clocks: [],
      deferreds: [],
      compensations: [],
      effectServices: [],
      violations: [],
    })
  }

  const violations = workflows.flatMap(w => w.violations)
  const reportDigest = computeReportDigest(workflows)

  return {
    clean: violations.length === 0,
    workflows,
    violations,
    reportDigest,
  }
}

export function auditWorkflowSourceDeterminism(
  code: string,
  opts: WorkflowDeterminismOptions & {file?: string} = {},
): WorkflowDeterminismReport {
  const {file = 'workflow.ts', ...rest} = opts
  return auditWorkflowDeterminism({[file]: code}, rest)
}

export function inspectWorkflowSource(files: TsFilesInput): WorkflowAuditSummary[] {
  return auditWorkflowDeterminism(files).workflows
}
