// Zero-dependency TypeScript bridge to the Rust `gdp-wired` core engine.
//
// Supports two transports sharing the exact same 3-symbol C/WASM ABI (`gdp_wired_alloc`,
// `gdp_wired_free`, `gdp_wired_call`):
//   1. Native shared library (`loadNativeBridge`) via `bun:ffi` `dlopen` (zero IPC overhead).
//   2. Standard WebAssembly (`loadWasmBridge`) via `WebAssembly.instantiate` (works in Bun,
//      Node, Deno, and browsers with zero `wasm-bindgen` glue).
//
// Soundness note: proof certificates returned by the Rust engine can be decoded directly via
// `fromInterchange` and re-verified independently in TypeScript's `kernel/kernel.ts`
// (`checkLaws`, `checkStepLaws`, `check`).

import type * as BunFfi from 'bun:ffi'
import type {C, DirectFn, E, Fn, Law, Machine} from './machine.ts'
import type {Lin, Step} from './solver.ts'
import {type Fold, type Instances, type Liveness, type Loop, type StepLaw, type Tree, termColumn} from '../kernel/kernel.ts'
import {type Document, type Json, type LawsProof, type StepProof, fromInterchange} from '../interchange/format.ts'
import type {Report as InterchangeReport} from '../interchange/check.ts'

const encoder = new TextEncoder()
const decoder = new TextDecoder()

// =================================================================================================
// Public Types
// =================================================================================================

export interface RustVersionInfo {
  version: string
  engine: string
  features: string[]
}

export interface RustVerdict {
  proven: boolean
  checked: boolean
  goal?: string
  stuck?: string
  witness?: Record<string, number>
  why?: string
  assumes?: string[]
  proof?: LawsProof
  stepProof?: StepProof
  certificate?: Document
  inferredLaws?: Law[]
  k?: number
  rank?: E[]
}

export interface RustInferredLaw {
  law: Law
  text: string
}

export interface RustInferredResult {
  laws: Law[]
  detailed: RustInferredLaw[]
  proven: boolean
  checked: boolean
  verdict: RustVerdict
}

export interface RustState {
  scalars: Record<string, number>
  maps: Record<string, Record<string, number>>
  defaults?: Record<string, number>
  history?: Record<string, number>[]
  last?: number | null
}

export interface RustRequest {
  scalars: Record<string, number>
  maps?: Record<string, Record<string, number>>
}

export interface RustCounterexample {
  params: Record<string, number>
  trace: RustRequest[]
  final_state: RustState
}

export interface RustSynthesizeGuardOptions {
  reads?: string[]
  checkWeakest?: boolean
  budget?: number
}

export interface RustSynthesizeGuardResult {
  proven: boolean
  checked: boolean
  guard?: C
  guardSource?: string
  repaired?: Machine
  weakest: boolean
  tightWitness?: Record<string, number>
  why?: string
}

export interface RustShadowedArm {
  state_field: string
  depth: number
  proven_unreachable: boolean
}

export interface RustAuditReport {
  clean: boolean
  pre_unsatisfiable: boolean
  assume_unsatisfiable: boolean
  dead_flags: string[]
  always_true_flags: string[]
  vacuous_step_laws: string[]
  shadowed_arms: RustShadowedArm[]
}

export type RustBoundDirection = 'upper' | 'lower' | 'both'

export interface RustExtremalBound {
  text: string
  coefs: Record<string, number>
  constant: number
  proven: boolean
  checked: boolean
  tight: boolean
  tight_witness: Record<string, number> | null
}

export interface RustBoundsReport {
  upper: RustExtremalBound | null
  lower: RustExtremalBound | null
}

export type RustDiffKind = 'Equivalent' | 'StrictlyTighter' | 'StrictlyLooser' | 'Incomparable' | 'Unknown'

export interface RustDeltaCheck {
  possible: boolean
  proven: boolean
  checked: boolean
  witness: Record<string, number> | null
}

export interface RustDiffOptions {
  compareFlagOld: string
  compareFlagNew: string
  oldLaws?: Law[]
  stateMap?: Record<string, E>
  budget?: number
}

export interface RustDiffResult {
  classification: RustDiffKind
  newly_allowed: RustDeltaCheck
  newly_denied: RustDeltaCheck
}

export interface RustMigrationOptions {
  v1Laws: Law[]
  v2Laws: Law[]
  migrate: Record<string, E>
  preserves?: C
  budget?: number
}

export interface RustMigrationResult {
  proven: boolean
  checked: boolean
  v1_ok: boolean
  transfer_ok: boolean
  v2_from_any_ok: boolean
  why: string | null
  witness: Record<string, number> | null
}

export interface RustMachineEntry {
  name: string
  machine: Machine
  laws?: Law[]
  stepLaws?: StepLaw[]
  bindings?: Record<string, string>
}

export interface RustSchemaConflict {
  kind: 'InitMismatch' | 'ScalarMapCollision'
  symbol: string
  rules: [string, string]
  detail: string
}

export interface RustSatisfiabilityConflict {
  kind: 'UnsatisfiablePre' | 'ContradictoryLaws'
  rules: string[]
  proven: boolean
  checked: boolean
  detail: string
}

export interface RustInterferenceConflict {
  writer: string
  target: string
  law: string
  shared_symbols: string[]
  witness: Record<string, number> | null
  detail: string
}

export interface RustDecisionConflict {
  flag: string
  rules: [string, string]
  diff: RustDiffResult
}

export interface RustCrossDeadFlagConflict {
  flag: string
  disabled_rule: string
  disabled_by: string
  proven_unreachable: boolean
}

export interface RustConflictReport {
  conflict_free: boolean
  proven_conflict_free: boolean
  checked: boolean
  schema_conflicts: RustSchemaConflict[]
  satisfiability_conflicts: RustSatisfiabilityConflict[]
  interference_conflicts: RustInterferenceConflict[]
  decision_conflicts: RustDecisionConflict[]
  dead_transition_conflicts: RustCrossDeadFlagConflict[]
}

// Bit-vector AST matching `gdp_wired_solver::bv::{BvExpr, BvCond, BvVerdict}` 1:1.
export type BvExpr =
  | {Var: {name: string, width: number}}
  | {Const: {value: number, width: number}}
  | {Add: [BvExpr, BvExpr]}
  | {Sub: [BvExpr, BvExpr]}
  | {Mul: [BvExpr, BvExpr]}
  | {UDiv: [BvExpr, BvExpr]}
  | {URem: [BvExpr, BvExpr]}
  | {CheckedAdd: [BvExpr, BvExpr]}
  | {CheckedSub: [BvExpr, BvExpr]}
  | {CheckedMul: [BvExpr, BvExpr]}
  | {BitAnd: [BvExpr, BvExpr]}
  | {BitOr: [BvExpr, BvExpr]}
  | {BitXor: [BvExpr, BvExpr]}
  | {BitNot: BvExpr}
  | {Shl: [BvExpr, BvExpr]}
  | {LShr: [BvExpr, BvExpr]}
  | {AShr: [BvExpr, BvExpr]}
  | {ZeroExt: {expr: BvExpr, width: number}}
  | {SignExt: {expr: BvExpr, width: number}}
  | {Extract: {expr: BvExpr, hi: number, lo: number}}
  | {Ite: {cond: BvCond, then: BvExpr, els: BvExpr}}

export type BvCond =
  | 'True'
  | 'False'
  | {Eq: [BvExpr, BvExpr]}
  | {Ne: [BvExpr, BvExpr]}
  | {ULt: [BvExpr, BvExpr]}
  | {ULe: [BvExpr, BvExpr]}
  | {UGt: [BvExpr, BvExpr]}
  | {UGe: [BvExpr, BvExpr]}
  | {SLt: [BvExpr, BvExpr]}
  | {SLe: [BvExpr, BvExpr]}
  | {SGt: [BvExpr, BvExpr]}
  | {SGe: [BvExpr, BvExpr]}
  | {And: [BvCond, BvCond]}
  | {Or: [BvCond, BvCond]}
  | {Not: BvCond}
  | {Implies: [BvCond, BvCond]}
  | {NoOverflow: BvExpr}

export type RustBvVerdict =
  | {kind: 'proven', checked: boolean, clauses: number, rupSteps: number, proof: unknown}
  | {kind: 'counterexample', inputs: Record<string, number>, trapped: boolean, reason: string}
  | {kind: 'unknown', why: string}

/** Concise builders for fixed-width bit-vector expressions & claims (`prove_bv`). */
export const bv = {
  var: (name: string, width: number): BvExpr => ({Var: {name, width}}),
  const: (value: number, width: number): BvExpr => ({Const: {value, width}}),
  u8: (name: string): BvExpr => ({Var: {name, width: 8}}),
  u16: (name: string): BvExpr => ({Var: {name, width: 16}}),
  u32: (name: string): BvExpr => ({Var: {name, width: 32}}),
  u64: (name: string): BvExpr => ({Var: {name, width: 64}}),
  add: (a: BvExpr, b: BvExpr): BvExpr => ({Add: [a, b]}),
  sub: (a: BvExpr, b: BvExpr): BvExpr => ({Sub: [a, b]}),
  mul: (a: BvExpr, b: BvExpr): BvExpr => ({Mul: [a, b]}),
  udiv: (a: BvExpr, b: BvExpr): BvExpr => ({UDiv: [a, b]}),
  urem: (a: BvExpr, b: BvExpr): BvExpr => ({URem: [a, b]}),
  checkedAdd: (a: BvExpr, b: BvExpr): BvExpr => ({CheckedAdd: [a, b]}),
  checkedSub: (a: BvExpr, b: BvExpr): BvExpr => ({CheckedSub: [a, b]}),
  checkedMul: (a: BvExpr, b: BvExpr): BvExpr => ({CheckedMul: [a, b]}),
  bitAnd: (a: BvExpr, b: BvExpr): BvExpr => ({BitAnd: [a, b]}),
  bitOr: (a: BvExpr, b: BvExpr): BvExpr => ({BitOr: [a, b]}),
  bitXor: (a: BvExpr, b: BvExpr): BvExpr => ({BitXor: [a, b]}),
  bitNot: (a: BvExpr): BvExpr => ({BitNot: a}),
  shl: (a: BvExpr, b: BvExpr): BvExpr => ({Shl: [a, b]}),
  lshr: (a: BvExpr, b: BvExpr): BvExpr => ({LShr: [a, b]}),
  ashr: (a: BvExpr, b: BvExpr): BvExpr => ({AShr: [a, b]}),
  zeroExt: (expr: BvExpr, width: number): BvExpr => ({ZeroExt: {expr, width}}),
  signExt: (expr: BvExpr, width: number): BvExpr => ({SignExt: {expr, width}}),
  extract: (expr: BvExpr, hi: number, lo: number): BvExpr => ({Extract: {expr, hi, lo}}),
  ite: (cond: BvCond, thenExpr: BvExpr, elsExpr: BvExpr): BvExpr => ({Ite: {cond, then: thenExpr, els: elsExpr}}),
  true: 'True' as BvCond,
  false: 'False' as BvCond,
  eq: (a: BvExpr, b: BvExpr): BvCond => ({Eq: [a, b]}),
  ne: (a: BvExpr, b: BvExpr): BvCond => ({Ne: [a, b]}),
  ult: (a: BvExpr, b: BvExpr): BvCond => ({ULt: [a, b]}),
  ule: (a: BvExpr, b: BvExpr): BvCond => ({ULe: [a, b]}),
  ugt: (a: BvExpr, b: BvExpr): BvCond => ({UGt: [a, b]}),
  uge: (a: BvExpr, b: BvExpr): BvCond => ({UGe: [a, b]}),
  slt: (a: BvExpr, b: BvExpr): BvCond => ({SLt: [a, b]}),
  sle: (a: BvExpr, b: BvExpr): BvCond => ({SLe: [a, b]}),
  sgt: (a: BvExpr, b: BvExpr): BvCond => ({SGt: [a, b]}),
  sge: (a: BvExpr, b: BvExpr): BvCond => ({SGe: [a, b]}),
  and: (a: BvCond, b: BvCond): BvCond => ({And: [a, b]}),
  or: (a: BvCond, b: BvCond): BvCond => ({Or: [a, b]}),
  not: (a: BvCond): BvCond => ({Not: a}),
  implies: (a: BvCond, b: BvCond): BvCond => ({Implies: [a, b]}),
  noOverflow: (expr: BvExpr): BvCond => ({NoOverflow: expr}),
} as const

export type RustSiteStatus = 'Proven' | 'Broken' | 'Unproven' | 'Refused'

export interface RustSafetySite {
  id: string
  kind: unknown
  function: string
  span_line: number
  obligation_goal: unknown
  description: string
}

export interface RustMiriReplayPlan {
  site_id: string
  function: string
  command: string[]
  counterexample: Record<string, number>
  harness_source: string
}

export interface RustSiteCheckResult {
  site: RustSafetySite
  status: RustSiteStatus
  verdict: unknown
  miri_plan: RustMiriReplayPlan | null
}

export interface RustSafetyReport {
  functions_analyzed: string[]
  results: RustSiteCheckResult[]
  refusals: string[]
  assumptions: string[]
  all_proven: boolean
}

export type RustProphecyStatus = 'Proven' | 'Refuted' | 'Unknown' | 'Refused'

export type RustProphecyObligationKind =
  | 'Postcondition'
  | 'CallPrecondition'
  | 'Assertion'
  | 'NoUnderflow'

export interface RustProphecyBorrow {
  name: string
  now_var: string
  fin_var: string
  owner?: string
  field?: string
}

export interface RustProphecyObligationResult {
  id: string
  function: string
  kind: RustProphecyObligationKind
  description: string
  status: RustProphecyStatus
  kernel_checked: boolean
  goal: unknown
  witness?: Record<string, number>
  proof_digest?: string
  detail?: string
}

export interface RustProphecyFnReport {
  name: string
  borrows: RustProphecyBorrow[]
  returns_mut: boolean
  status: RustProphecyStatus
  kernel_checked: boolean
  obligations: RustProphecyObligationResult[]
  assumed_callees?: string[]
  refusals?: string[]
  counterexample?: Record<string, number>
}

export interface RustProphecyReport {
  functions: RustProphecyFnReport[]
  refusals: string[]
  assumptions: string[]
  all_proven: boolean
}

export interface RustEmitOptions {
  moduleName?: string
  noStd?: boolean
  provenanceLaws?: [string, boolean, boolean][]
}

export interface RustEmitResult {
  source: string
  digest: string
  struct_name: string
  all_proven: boolean
}

export type RustEffectKind =
  | 'Fs'
  | 'Net'
  | 'Alloc'
  | 'Nondet'
  | 'Ffi'
  | 'UnsafeOp'
  | 'GlobalState'
  | 'Panic'
  | 'IoStd'
  | 'UnknownCall'

export interface RustEffectPolicy {
  allowed?: RustEffectKind[] | null
  forbidden?: RustEffectKind[]
  allow_panic?: boolean
  require_no_alloc?: boolean
  require_deterministic?: boolean
  require_no_ffi?: boolean
}

export interface RustEffectWitness {
  effect: RustEffectKind
  callee: string
  call_chain: string[]
  block: string
  reason: string
}

export interface RustFnEffectSummary {
  name: string
  direct_effects: RustEffectKind[]
  transitive_effects: RustEffectKind[]
  callees: string[]
  witnesses: RustEffectWitness[]
  declared_allowed: RustEffectKind[] | null
  declared_forbidden: RustEffectKind[]
  is_pure: boolean
  is_no_alloc: boolean
  is_deterministic: boolean
  effect_digest: string
}

export interface RustEffectViolation {
  function: string
  effect: RustEffectKind
  source: string
  witness: RustEffectWitness | null
  message: string
}

export interface RustMirEffectReport {
  functions: Record<string, RustFnEffectSummary>
  violations: RustEffectViolation[]
  compile_errors: string[]
  assumptions: string[]
  all_clean: boolean
}

export interface RustFnVerifyOptions {
  enable_pure_contracts?: boolean
  enable_implicit_asserts?: boolean
  enable_stage1_safety?: boolean
  enable_bv_safety?: boolean
  enable_loops?: boolean
  enable_structs?: boolean
  enable_prophecy?: boolean
  enable_mir?: boolean
  auto_mir_on_unsafe?: boolean
  mir_check_overflow_asserts?: boolean
}

export interface RustUnifiedObligation {
  id: string
  function: string
  tier: string
  status: 'Proven' | 'Broken' | 'Unproven' | 'Refused'
  description: string
  checked: boolean
  witness?: Record<string, number> | null
}

export interface RustFnVerificationSummary {
  name: string
  body_hash: string
  contract_hash: string
  callees: string[]
  obligations: RustUnifiedObligation[]
  all_proven: boolean
}

export interface RustUnifiedReport {
  functions: Record<string, RustFnVerificationSummary>
  obligations: RustUnifiedObligation[]
  refusals: string[]
  assumptions: string[]
  total_proven: number
  total_broken: number
  total_unproven: number
  total_refused: number
  all_proven: boolean
}

export interface RustDefRecord {
  def_id: string
  body_hash: string
  contract_hash: string
  effect_hash: string
  callees: string[]
}

export interface RustDepGraph {
  defs: Record<string, RustDefRecord>
}

export interface RustInvalidationPlan {
  dirty_defs: string[]
  cutoff_defs: string[]
  clean_defs: string[]
  removed_defs: string[]
  reasons: Record<string, string>
}

export interface RustBridge {
  readonly transport: 'native' | 'wasm'
  /** Execute a raw JSON RPC request string and return the raw JSON response string. */
  callRaw(reqJson: string): string
  /** Execute a typed JSON RPC object, throwing if `ok === false`. */
  call<T = unknown>(req: Record<string, unknown>): T
  /** Release native FFI handle resources (no-op for WASM). */
  close(): void

  version(): RustVersionInfo
  checkDocument(doc: unknown): InterchangeReport
  goalsOf(doc: unknown): Document
  proveLaws(machine: Machine, laws: Law[], opts?: {budget?: number, infer?: boolean}): RustVerdict
  proveStepLaws(machine: Machine, laws: Law[], stepLaws: StepLaw[], opts?: {budget?: number}): RustVerdict
  proveLiveness(machine: Machine, laws: Law[], liveness: Liveness, opts?: {budget?: number}): RustVerdict
  proveKInduction(machine: Machine, laws: Law[], target: Law, opts?: {maxK?: number, budget?: number}): RustVerdict
  proveLoop(loopDef: Loop, laws: Law[], opts?: {rank?: E | E[], budget?: number}): RustVerdict
  proveFold(fold: Fold, laws: Law[], opts?: {budget?: number}): RustVerdict
  inferLaws(machine: Machine, laws: Law[], opts?: {budget?: number}): RustInferredResult
  search(machine: Machine, law: Law, opts?: {maxSteps?: number, maxRuns?: number, minimize?: boolean}): RustCounterexample | null
  synthesizeGuard(machine: Machine, flag: string, laws: Law[], opts?: RustSynthesizeGuardOptions): RustSynthesizeGuardResult
  auditMachine(machine: Machine, laws: Law[], opts?: {stepLaws?: StepLaw[], budget?: number}): RustAuditReport
  boundsOf(machine: Machine, laws: Law[], target: E, basisParams: string[], opts?: {direction?: RustBoundDirection, budget?: number}): RustBoundsReport
  diffMachines(oldMachine: Machine, newMachine: Machine, opts: RustDiffOptions): RustDiffResult
  proveMigration(v1: Machine, v2: Machine, opts: RustMigrationOptions): RustMigrationResult
  checkConflicts(entries: RustMachineEntry[], opts?: {compareFlags?: string[]}): RustConflictReport
  proveBv(name: string, claim: BvCond, opts?: {checkTraps?: boolean, budget?: number}): RustBvVerdict
  checkRustSafety(source: string): RustSafetyReport
  verifyProphecy(source: string): RustProphecyReport
  analyzeRustEffects(source: string, policy?: RustEffectPolicy): RustMirEffectReport
  verifyRustFunctions(source: string, options?: RustFnVerifyOptions): RustUnifiedReport
  computeInvalidation(prev: RustDepGraph, next: RustDepGraph): RustInvalidationPlan
  emitRust(machine: Machine, opts?: RustEmitOptions): RustEmitResult
}

// =================================================================================================
// Machine / Law Sanitization for Rust Deserialization
// =================================================================================================

function stripNonSerializable(value: unknown): unknown {
  if (value === null || typeof value === 'boolean' || typeof value === 'number' || typeof value === 'string') {
    return value
  }
  if (typeof value === 'bigint') {
    if (value < BigInt(Number.MIN_SAFE_INTEGER) || value > BigInt(Number.MAX_SAFE_INTEGER)) {
      throw new RangeError(`bigint value ${value} outside JSON safe integer range`)
    }
    return Number(value)
  }
  if (typeof value === 'function' || typeof value === 'symbol' || value === undefined) {
    return undefined
  }
  if (Array.isArray(value)) {
    return value.map(stripNonSerializable)
  }
  if (typeof value === 'object') {
    const out: Record<string, unknown> = {}
    for (const [k, v] of Object.entries(value as Record<string, unknown>)) {
      const cleaned = stripNonSerializable(v)
      if (cleaned !== undefined) out[k] = cleaned
    }
    return out
  }
  return undefined
}

function sanitizeDirectFn(direct: DirectFn): Record<string, unknown> {
  switch (direct.kind) {
    case 'div':
    case 'mod':
      return {kind: direct.kind, divisor: direct.divisor}
    case 'const':
      return {kind: 'const', value: direct.value}
    case 'recur': {
      const uses: Record<string, unknown> = {}
      for (const [k, fn] of Object.entries(direct.uses)) {
        uses[k] = sanitizeFnDef(fn)
      }
      return {
        kind: 'recur',
        name: direct.name,
        args: [...direct.args],
        zero: stripNonSerializable(direct.zero),
        next: stripNonSerializable(direct.next),
        uses,
      }
    }
  }
}

function sanitizeFnDef(fn: Fn): Record<string, unknown> {
  const out: Record<string, unknown> = {
    js: typeof fn.js === 'function' ? String(fn.js) : String(fn.js ?? ''),
  }
  if (typeof fn.lean === 'string') out.lean = fn.lean
  if (fn.recur !== undefined) out.recur = stripNonSerializable(fn.recur)
  if (typeof fn.arity === 'number') out.arity = fn.arity
  if (typeof fn.call === 'string') out.call = fn.call
  if (fn.direct !== undefined) out.direct = sanitizeDirectFn(fn.direct)
  return out
}

/**
 * Produces a clean, plain-JSON clone of a TypeScript `Machine` suitable for passing directly
 * across FFI/WASM into Rust's `gdp_wired_ir::Machine`:
 * - strips non-serializable JS function closures, symbols, and `undefined` fields,
 * - strips TS-only `direct.source` descriptors while preserving `DirectFn` semantics,
 * - preserves exact property insertion order of `state`, `maps`, `step.flags`, `step.state`, etc.
 */
export function sanitizeMachineForRust(m: Machine): Machine {
  const base = stripNonSerializable(m) as Record<string, unknown>
  if (!base.step || typeof base.step !== 'object') base.step = {}
  if (!Array.isArray(base.params)) base.params = []
  if (!Array.isArray(base.inputs)) base.inputs = []
  if (!base.state || typeof base.state !== 'object') base.state = {}
  if (m.fns) {
    const fns: Record<string, unknown> = {}
    for (const [k, v] of Object.entries(m.fns)) {
      fns[k] = sanitizeFnDef(v)
    }
    base.fns = fns
  }
  return base as unknown as Machine
}

function sanitizeLawForRust(law: Law): Law {
  return stripNonSerializable(law) as Law
}

function sanitizeStepLawForRust(sl: StepLaw): StepLaw {
  return stripNonSerializable(sl) as StepLaw
}

// =================================================================================================
// Proof Hydration (Rust -> TS `kernel/kernel.ts` compatible `LawsProof` & `StepProof`)
// =================================================================================================

interface RawVerdictDto {
  proven: boolean
  checked: boolean
  goal?: string
  stuck?: string
  witness?: Record<string, number>
  why?: string
  assumes?: string[]
  proof?: LawsProof
  step_proof?: StepProof
  columns?: Record<string, E>
  certificate?: Document
  inferred_laws?: Law[]
  k?: number
  rank?: E[]
}

function remapLin(raw: Record<string, number>, colMap: Map<string, string>): Lin {
  const out: Lin = Object.create(null)
  for (const [key, coef] of Object.entries(raw)) {
    let mapped = key
    if (colMap.size > 0 && key.includes('⟦')) {
      mapped = key.replace(/⟦\d+⟧/g, tok => colMap.get(tok) ?? tok)
    }
    out[mapped] = coef
  }
  return out
}

function remapTree(tree: Tree, colMap: Map<string, string>): Tree {
  if ('split' in tree) {
    return {
      split: remapLin(tree.split, colMap),
      yes: remapTree(tree.yes, colMap),
      no: remapTree(tree.no, colMap),
    }
  }
  return {
    leaf: tree.leaf as Step[],
    ...(tree.squares ? {squares: tree.squares.map(s => remapLin(s, colMap))} : {}),
    ...(tree.products ? {products: tree.products} : {}),
  }
}

function remapLawsProof(proof: LawsProof, colMap: Map<string, string>): LawsProof {
  const trees: Record<string, Tree> = {}
  for (const [name, t] of Object.entries(proof.trees)) {
    trees[name] = remapTree(t, colMap)
  }
  return {
    instances: proof.instances as Record<string, Instances>,
    trees,
  }
}

function remapStepProof(proof: StepProof, colMap: Map<string, string>): StepProof {
  const trees: Record<string, Tree> = {}
  for (const [name, t] of Object.entries(proof.trees)) {
    trees[name] = remapTree(t, colMap)
  }
  return {
    laws: remapLawsProof(proof.laws, colMap),
    instances: proof.instances,
    ...(proof.perStep ? {perStep: proof.perStep} : {}),
    trees,
  }
}

function hydrateVerdict(raw: RawVerdictDto): RustVerdict {
  let proof: LawsProof | undefined
  let stepProof: StepProof | undefined

  // Prefer official interchange decoding whenever a certificate is attached: it guarantees
  // exact term-column (`⟦n⟧`) registration in TS's `kernel/kernel.ts` and canonical `Lin` objects.
  if (raw.certificate) {
    try {
      const cert = fromInterchange(raw.certificate as Json)
      if (cert.kind === 'laws') {
        proof = cert.proof
      } else if (cert.kind === 'stepLaws' || cert.kind === 'kInduction' || cert.kind === 'liveness') {
        stepProof = cert.proof
        proof = cert.proof.laws
      } else if (cert.kind === 'loop' || cert.kind === 'fold') {
        proof = {instances: {}, trees: cert.trees}
      }
    } catch {
      // Fall through to direct column-remapped proof hydration below.
    }
  }

  if (!proof && !stepProof && (raw.proof || raw.step_proof)) {
    const colMap = new Map<string, string>()
    if (raw.columns) {
      for (const [rustTok, expr] of Object.entries(raw.columns)) {
        colMap.set(rustTok, termColumn(expr))
      }
    }
    if (raw.proof) proof = remapLawsProof(raw.proof, colMap)
    if (raw.step_proof) {
      stepProof = remapStepProof(raw.step_proof, colMap)
      if (!proof) proof = stepProof.laws
    }
  }

  const out: RustVerdict = {
    proven: raw.proven,
    checked: raw.checked,
  }
  if (raw.goal !== undefined) out.goal = raw.goal
  if (raw.stuck !== undefined) out.stuck = raw.stuck
  if (raw.witness !== undefined) out.witness = raw.witness
  if (raw.why !== undefined) out.why = raw.why
  if (raw.assumes !== undefined && raw.assumes.length > 0) out.assumes = raw.assumes
  if (proof !== undefined) out.proof = proof
  if (stepProof !== undefined) out.stepProof = stepProof
  if (raw.certificate !== undefined) out.certificate = raw.certificate
  if (raw.inferred_laws !== undefined) out.inferredLaws = raw.inferred_laws
  if (raw.k !== undefined) out.k = raw.k
  if (raw.rank !== undefined) out.rank = raw.rank
  return out
}

type RawBvVerdict =
  | {Proven: {checked: boolean, clauses: number, rup_steps: number, proof: unknown}}
  | {Counterexample: {inputs: Record<string, number>, trapped: boolean, reason: string}}
  | {Unknown: {why: string}}

function normalizeBvVerdict(raw: RawBvVerdict): RustBvVerdict {
  if ('Proven' in raw) {
    return {
      kind: 'proven',
      checked: raw.Proven.checked,
      clauses: raw.Proven.clauses,
      rupSteps: raw.Proven.rup_steps,
      proof: raw.Proven.proof,
    }
  }
  if ('Counterexample' in raw) {
    return {
      kind: 'counterexample',
      inputs: raw.Counterexample.inputs,
      trapped: raw.Counterexample.trapped,
      reason: raw.Counterexample.reason,
    }
  }
  return {
    kind: 'unknown',
    why: raw.Unknown.why,
  }
}

// =================================================================================================
// Bridge Factory (Shared across Native FFI & WASM)
// =================================================================================================

interface RpcResponseEnvelope<T = unknown> {
  ok: boolean
  result?: T
  error?: string
}

function createBridgeFromRaw(
  transport: 'native' | 'wasm',
  callRaw: (reqJson: string) => string,
  close: () => void,
): RustBridge {
  const call = <T = unknown>(req: Record<string, unknown>): T => {
    const rawResp = callRaw(JSON.stringify(req))
    let parsed: RpcResponseEnvelope<T>
    try {
      parsed = JSON.parse(rawResp) as RpcResponseEnvelope<T>
    } catch (e) {
      throw new Error(`Rust bridge returned invalid JSON: ${e instanceof Error ? e.message : String(e)}`)
    }
    if (!parsed.ok) {
      const opName = typeof req.op === 'string' ? req.op : 'unknown'
      throw new Error(`Rust core RPC error (${opName}): ${parsed.error ?? 'unknown error'}`)
    }
    return parsed.result as T
  }

  return {
    transport,
    callRaw,
    call,
    close,

    version(): RustVersionInfo {
      return call<RustVersionInfo>({op: 'version'})
    },

    checkDocument(doc: unknown): InterchangeReport {
      return call<InterchangeReport>({op: 'check_document', doc})
    },

    goalsOf(doc: unknown): Document {
      return call<Document>({op: 'goals_of', doc})
    },

    proveLaws(machine: Machine, laws: Law[], opts?: {budget?: number, infer?: boolean}): RustVerdict {
      const raw = call<RawVerdictDto>({
        op: 'prove_laws',
        machine: sanitizeMachineForRust(machine),
        laws: laws.map(sanitizeLawForRust),
        ...(opts?.budget !== undefined ? {budget: opts.budget} : {}),
        ...(opts?.infer !== undefined ? {infer: opts.infer} : {}),
      })
      return hydrateVerdict(raw)
    },

    proveStepLaws(machine: Machine, laws: Law[], stepLaws: StepLaw[], opts?: {budget?: number}): RustVerdict {
      const raw = call<RawVerdictDto>({
        op: 'prove_step_laws',
        machine: sanitizeMachineForRust(machine),
        laws: laws.map(sanitizeLawForRust),
        step_laws: stepLaws.map(sanitizeStepLawForRust),
        ...(opts?.budget !== undefined ? {budget: opts.budget} : {}),
      })
      return hydrateVerdict(raw)
    },

    proveLiveness(machine: Machine, laws: Law[], liveness: Liveness, opts?: {budget?: number}): RustVerdict {
      const raw = call<RawVerdictDto>({
        op: 'prove_liveness',
        machine: sanitizeMachineForRust(machine),
        laws: laws.map(sanitizeLawForRust),
        liveness: stripNonSerializable(liveness),
        ...(opts?.budget !== undefined ? {budget: opts.budget} : {}),
      })
      return hydrateVerdict(raw)
    },

    proveKInduction(machine: Machine, laws: Law[], target: Law, opts?: {maxK?: number, budget?: number}): RustVerdict {
      const raw = call<RawVerdictDto>({
        op: 'prove_k_induction',
        machine: sanitizeMachineForRust(machine),
        laws: laws.map(sanitizeLawForRust),
        target: sanitizeLawForRust(target),
        ...(opts?.maxK !== undefined ? {max_k: opts.maxK} : {}),
        ...(opts?.budget !== undefined ? {budget: opts.budget} : {}),
      })
      return hydrateVerdict(raw)
    },

    proveLoop(loopDef: Loop, laws: Law[], opts?: {rank?: E | E[], budget?: number}): RustVerdict {
      const raw = call<RawVerdictDto>({
        op: 'prove_loop',
        loop_def: stripNonSerializable(loopDef),
        laws: laws.map(sanitizeLawForRust),
        ...(opts?.rank !== undefined ? {rank: stripNonSerializable(opts.rank)} : {}),
        ...(opts?.budget !== undefined ? {budget: opts.budget} : {}),
      })
      return hydrateVerdict(raw)
    },

    proveFold(fold: Fold, laws: Law[], opts?: {budget?: number}): RustVerdict {
      const raw = call<RawVerdictDto>({
        op: 'prove_fold',
        fold: stripNonSerializable(fold),
        laws: laws.map(sanitizeLawForRust),
        ...(opts?.budget !== undefined ? {budget: opts.budget} : {}),
      })
      return hydrateVerdict(raw)
    },

    inferLaws(machine: Machine, laws: Law[], opts?: {budget?: number}): RustInferredResult {
      const raw = call<{
        laws: Law[]
        detailed: RustInferredLaw[]
        proven: boolean
        checked: boolean
        verdict: RawVerdictDto
      }>({
        op: 'infer_laws',
        machine: sanitizeMachineForRust(machine),
        laws: laws.map(sanitizeLawForRust),
        ...(opts?.budget !== undefined ? {budget: opts.budget} : {}),
      })
      return {
        laws: raw.laws,
        detailed: raw.detailed,
        proven: raw.proven,
        checked: raw.checked,
        verdict: hydrateVerdict(raw.verdict),
      }
    },

    search(
      machine: Machine,
      law: Law,
      opts?: {maxSteps?: number, maxRuns?: number, minimize?: boolean},
    ): RustCounterexample | null {
      return call<RustCounterexample | null>({
        op: 'search_counterexample',
        machine: sanitizeMachineForRust(machine),
        law: sanitizeLawForRust(law),
        ...(opts?.maxSteps !== undefined ? {max_steps: opts.maxSteps} : {}),
        ...(opts?.maxRuns !== undefined ? {max_runs: opts.maxRuns} : {}),
        ...(opts?.minimize !== undefined ? {minimize: opts.minimize} : {}),
      })
    },

    synthesizeGuard(
      machine: Machine,
      flag: string,
      laws: Law[],
      opts?: RustSynthesizeGuardOptions,
    ): RustSynthesizeGuardResult {
      const raw = call<{
        proven: boolean
        checked: boolean
        guard?: C
        guard_source?: string
        repaired?: Machine
        weakest: boolean
        tight_witness?: Record<string, number>
        why?: string
      }>({
        op: 'synthesize_guard',
        machine: sanitizeMachineForRust(machine),
        flag,
        laws: laws.map(sanitizeLawForRust),
        ...(opts?.reads !== undefined ? {reads: opts.reads} : {}),
        ...(opts?.checkWeakest !== undefined ? {check_weakest: opts.checkWeakest} : {}),
        ...(opts?.budget !== undefined ? {budget: opts.budget} : {}),
      })
      const out: RustSynthesizeGuardResult = {
        proven: raw.proven,
        checked: raw.checked,
        weakest: raw.weakest,
      }
      if (raw.guard !== undefined) out.guard = raw.guard
      if (raw.guard_source !== undefined) out.guardSource = raw.guard_source
      if (raw.repaired !== undefined) out.repaired = raw.repaired
      if (raw.tight_witness !== undefined) out.tightWitness = raw.tight_witness
      if (raw.why !== undefined) out.why = raw.why
      return out
    },

    auditMachine(
      machine: Machine,
      laws: Law[],
      opts?: {stepLaws?: StepLaw[], budget?: number},
    ): RustAuditReport {
      return call<RustAuditReport>({
        op: 'audit_machine',
        machine: sanitizeMachineForRust(machine),
        laws: laws.map(sanitizeLawForRust),
        ...(opts?.stepLaws !== undefined ? {step_laws: opts.stepLaws.map(sanitizeStepLawForRust)} : {}),
        ...(opts?.budget !== undefined ? {budget: opts.budget} : {}),
      })
    },

    boundsOf(
      machine: Machine,
      laws: Law[],
      target: E,
      basisParams: string[],
      opts?: {direction?: RustBoundDirection, budget?: number},
    ): RustBoundsReport {
      return call<RustBoundsReport>({
        op: 'bounds_of',
        machine: sanitizeMachineForRust(machine),
        laws: laws.map(sanitizeLawForRust),
        target: stripNonSerializable(target),
        basis_params: basisParams,
        ...(opts?.direction !== undefined ? {direction: opts.direction} : {}),
        ...(opts?.budget !== undefined ? {budget: opts.budget} : {}),
      })
    },

    diffMachines(oldMachine: Machine, newMachine: Machine, opts: RustDiffOptions): RustDiffResult {
      return call<RustDiffResult>({
        op: 'diff_machines',
        old_machine: sanitizeMachineForRust(oldMachine),
        new_machine: sanitizeMachineForRust(newMachine),
        compare_flag_old: opts.compareFlagOld,
        compare_flag_new: opts.compareFlagNew,
        ...(opts.oldLaws !== undefined ? {old_laws: opts.oldLaws.map(sanitizeLawForRust)} : {}),
        ...(opts.stateMap !== undefined ? {state_map: stripNonSerializable(opts.stateMap)} : {}),
        ...(opts.budget !== undefined ? {budget: opts.budget} : {}),
      })
    },

    proveMigration(v1: Machine, v2: Machine, opts: RustMigrationOptions): RustMigrationResult {
      return call<RustMigrationResult>({
        op: 'prove_migration',
        v1: sanitizeMachineForRust(v1),
        v2: sanitizeMachineForRust(v2),
        v1_laws: opts.v1Laws.map(sanitizeLawForRust),
        v2_laws: opts.v2Laws.map(sanitizeLawForRust),
        migrate: stripNonSerializable(opts.migrate),
        ...(opts.preserves !== undefined ? {preserves: stripNonSerializable(opts.preserves)} : {}),
        ...(opts.budget !== undefined ? {budget: opts.budget} : {}),
      })
    },

    checkConflicts(entries: RustMachineEntry[], opts?: {compareFlags?: string[]}): RustConflictReport {
      return call<RustConflictReport>({
        op: 'check_conflicts',
        entries: entries.map(e => ({
          name: e.name,
          machine: sanitizeMachineForRust(e.machine),
          laws: (e.laws ?? []).map(sanitizeLawForRust),
          step_laws: (e.stepLaws ?? []).map(sanitizeStepLawForRust),
          bindings: e.bindings ?? {},
        })),
        ...(opts?.compareFlags !== undefined ? {compare_flags: opts.compareFlags} : {}),
      })
    },

    proveBv(name: string, claim: BvCond, opts?: {checkTraps?: boolean, budget?: number}): RustBvVerdict {
      const raw = call<RawBvVerdict>({
        op: 'prove_bv',
        name,
        claim,
        ...(opts?.checkTraps !== undefined ? {check_traps: opts.checkTraps} : {}),
        ...(opts?.budget !== undefined ? {budget: opts.budget} : {}),
      })
      return normalizeBvVerdict(raw)
    },

    checkRustSafety(source: string): RustSafetyReport {
      return call<RustSafetyReport>({op: 'check_rust_safety', source})
    },

    verifyProphecy(source: string): RustProphecyReport {
      return call<RustProphecyReport>({op: 'verify_prophecy', source})
    },

    analyzeRustEffects(source: string, policy?: RustEffectPolicy): RustMirEffectReport {
      return call<RustMirEffectReport>({
        op: 'analyze_rust_effects',
        source,
        ...(policy !== undefined ? {policy} : {}),
      })
    },

    verifyRustFunctions(source: string, options?: RustFnVerifyOptions): RustUnifiedReport {
      return call<RustUnifiedReport>({
        op: 'verify_rust_functions',
        source,
        ...(options !== undefined ? {options} : {}),
      })
    },

    computeInvalidation(prev: RustDepGraph, next: RustDepGraph): RustInvalidationPlan {
      return call<RustInvalidationPlan>({op: 'compute_invalidation', prev, next})
    },

    emitRust(machine: Machine, opts?: RustEmitOptions): RustEmitResult {
      return call<RustEmitResult>({
        op: 'emit_rust',
        machine: sanitizeMachineForRust(machine),
        ...(opts?.moduleName !== undefined ? {module_name: opts.moduleName} : {}),
        ...(opts?.noStd !== undefined ? {no_std: opts.noStd} : {}),
        ...(opts?.provenanceLaws !== undefined ? {provenance_laws: opts.provenanceLaws} : {}),
      })
    },
  }
}

// =================================================================================================
// Native (`bun:ffi`) Loader
// =================================================================================================

function nativeLibFilename(suffix?: string): string {
  const plat = typeof process !== 'undefined' ? process.platform : 'linux'
  if (plat === 'win32') return 'gdp_wired_ffi.dll'
  const ext = suffix ?? (plat === 'darwin' ? 'dylib' : 'so')
  return `libgdp_wired_ffi.${ext}`
}

/**
 * Resolves the native `libgdp_wired_ffi` shared library path:
 *   1. Explicit `libPath` argument
 *   2. `GDP_WIRED_RUST_LIB` environment variable
 *   3. `$CARGO_TARGET_DIR/release/` or `<repo>/rust/target/release/` (with `debug/` fallback)
 */
export function resolveNativeLibPath(libPath?: string): string {
  // Lazy Node imports keep `loadWasmBridge` usable in pure browsers without Node polyfills.
  const fs = require('node:fs') as typeof import('node:fs')
  const path = require('node:path') as typeof import('node:path')
  const env = typeof process !== 'undefined' ? process.env : {}

  if (libPath) {
    if (!fs.existsSync(libPath)) {
      throw new Error(`Rust FFI library not found at explicit path: ${libPath}`)
    }
    return libPath
  }

  const fromEnv = env.GDP_WIRED_RUST_LIB
  if (fromEnv && fromEnv.trim().length > 0) {
    if (!fs.existsSync(fromEnv)) {
      throw new Error(`Rust FFI library not found at GDP_WIRED_RUST_LIB=${fromEnv}`)
    }
    return fromEnv
  }

  const filename = nativeLibFilename()
  const root = path.resolve(import.meta.dir, '..')
  const candidates: string[] = []
  if (env.CARGO_TARGET_DIR) {
    candidates.push(path.join(env.CARGO_TARGET_DIR, 'release', filename))
    candidates.push(path.join(env.CARGO_TARGET_DIR, 'debug', filename))
  }
  candidates.push(path.join(root, 'rust', 'target', 'release', filename))
  candidates.push(path.join(root, 'rust', 'target', 'debug', filename))

  for (const cand of candidates) {
    if (fs.existsSync(cand)) return cand
  }

  throw new Error(
    `Could not find ${filename}. Searched:\n  - ${candidates.join('\n  - ')}\n` +
    'Build it first with: bun scripts/build-rust-core.ts',
  )
}

/**
 * Loads the Rust `gdp-wired-ffi` shared library via `bun:ffi` `dlopen`.
 * Allocates and frees FFI buffers safely inside `try/finally` on every call.
 */
export function loadNativeBridge(libPath?: string): RustBridge {
  const ffi = require('bun:ffi') as typeof BunFfi
  const resolved = resolveNativeLibPath(libPath)
  const is64Bit = typeof process === 'undefined' || process.arch.includes('64')
  const usizeType = is64Bit ? ffi.FFIType.u64 : ffi.FFIType.u32
  const lib = ffi.dlopen(resolved, {
    gdp_wired_alloc: {
      args: [usizeType],
      returns: ffi.FFIType.ptr,
    },
    gdp_wired_free: {
      args: [ffi.FFIType.ptr, usizeType],
      returns: ffi.FFIType.void,
    },
    gdp_wired_call: {
      args: [ffi.FFIType.ptr, usizeType, ffi.FFIType.ptr],
      returns: ffi.FFIType.ptr,
    },
  })

  const outLenBuf = is64Bit ? new BigUint64Array(1) : new Uint32Array(1)
  const emptySentinel = new Uint8Array(1)

  const callRaw = (reqJson: string): string => {
    const reqBytes = encoder.encode(reqJson)
    const reqLen = reqBytes.byteLength
    const reqPtr = reqLen > 0 ? ffi.ptr(reqBytes) : ffi.ptr(emptySentinel)
    if (is64Bit) {
      ;(outLenBuf as BigUint64Array)[0] = 0n
    } else {
      ;(outLenBuf as Uint32Array)[0] = 0
    }
    const outLenPtr = ffi.ptr(outLenBuf)

    const resPtr = lib.symbols.gdp_wired_call(reqPtr, reqLen, outLenPtr)
    const outLen = Number(outLenBuf[0] ?? 0)

    if (!resPtr || outLen <= 0) {
      if (resPtr && outLen > 0) lib.symbols.gdp_wired_free(resPtr, outLen)
      throw new Error('Native gdp_wired_call returned null or empty response buffer')
    }

    try {
      const view = new Uint8Array(ffi.toArrayBuffer(resPtr, 0, outLen))
      return decoder.decode(view)
    } finally {
      lib.symbols.gdp_wired_free(resPtr, outLen)
    }
  }

  return createBridgeFromRaw('native', callRaw, () => {
    lib.close()
  })
}

// =================================================================================================
// Pure Standard WebAssembly Loader (Zero `wasm-bindgen`, works in Node/Bun/Deno/Browsers)
// =================================================================================================

interface WasmCoreExports {
  memory?: WebAssembly.Memory
  gdp_wired_alloc?: (len: number) => number
  gdp_wired_free?: (ptr: number, len: number) => void
  gdp_wired_call?: (reqPtr: number, reqLen: number, outLenPtr: number) => number
}

/**
 * Instantiates a `wasm32-unknown-unknown` build of `gdp-wired-ffi` using pure standard
 * `WebAssembly.instantiate` (zero `wasm-bindgen` glue required).
 */
export async function loadWasmBridge(wasmBytes: Uint8Array | ArrayBuffer): Promise<RustBridge> {
  const bytes = wasmBytes instanceof Uint8Array ? wasmBytes : new Uint8Array(wasmBytes)
  const instantiated = await WebAssembly.instantiate(bytes, {})
  const instance = 'instance' in instantiated ? instantiated.instance : instantiated
  const exports = instance.exports as unknown as WasmCoreExports

  if (
    !(exports.memory instanceof WebAssembly.Memory) ||
    typeof exports.gdp_wired_alloc !== 'function' ||
    typeof exports.gdp_wired_free !== 'function' ||
    typeof exports.gdp_wired_call !== 'function'
  ) {
    throw new Error(
      'WASM module missing required exports: memory, gdp_wired_alloc, gdp_wired_free, gdp_wired_call',
    )
  }

  const memory = exports.memory
  const wasmAlloc = exports.gdp_wired_alloc
  const wasmFree = exports.gdp_wired_free
  const wasmCall = exports.gdp_wired_call

  const callRaw = (reqJson: string): string => {
    const reqBytes = encoder.encode(reqJson)
    const reqLen = reqBytes.byteLength
    const reqPtr = reqLen > 0 ? (wasmAlloc(reqLen) >>> 0) : 0
    if (reqLen > 0 && reqPtr === 0) {
      throw new Error(`WASM gdp_wired_alloc(${reqLen}) returned null`)
    }
    const outLenPtr = wasmAlloc(4) >>> 0
    if (outLenPtr === 0) {
      if (reqPtr !== 0) wasmFree(reqPtr, reqLen)
      throw new Error('WASM gdp_wired_alloc(4) returned null')
    }

    let resPtr = 0
    let outLen = 0
    try {
      if (reqLen > 0) {
        new Uint8Array(memory.buffer, reqPtr, reqLen).set(reqBytes)
      }
      new DataView(memory.buffer).setUint32(outLenPtr, 0, true)

      resPtr = wasmCall(reqPtr, reqLen, outLenPtr) >>> 0
      // Always re-read `memory.buffer` after WASM calls because `memory.grow` detaches old views.
      outLen = new DataView(memory.buffer).getUint32(outLenPtr, true)
      if (resPtr === 0 || outLen === 0) {
        throw new Error('WASM gdp_wired_call returned null or empty response buffer')
      }
      return decoder.decode(new Uint8Array(memory.buffer, resPtr, outLen))
    } finally {
      if (resPtr !== 0 && outLen > 0) wasmFree(resPtr, outLen)
      wasmFree(outLenPtr, 4)
      if (reqPtr !== 0 && reqLen > 0) wasmFree(reqPtr, reqLen)
    }
  }

  return createBridgeFromRaw('wasm', callRaw, () => {})
}

// =================================================================================================
// Default Singleton & Top-Level Convenience API
// =================================================================================================

let defaultBridge: RustBridge | null = null

export function getDefaultBridge(): RustBridge {
  if (!defaultBridge) {
    defaultBridge = loadNativeBridge()
  }
  return defaultBridge
}

export function setDefaultBridge(bridge: RustBridge | null): void {
  defaultBridge = bridge
}

export const rustVersion = (): RustVersionInfo => getDefaultBridge().version()
export const rustCheckDocument = (doc: unknown): InterchangeReport => getDefaultBridge().checkDocument(doc)
export const rustGoalsOf = (doc: unknown): Document => getDefaultBridge().goalsOf(doc)
export const rustProveLaws = (machine: Machine, laws: Law[], opts?: {budget?: number, infer?: boolean}): RustVerdict =>
  getDefaultBridge().proveLaws(machine, laws, opts)
export const rustProveStepLaws = (machine: Machine, laws: Law[], stepLaws: StepLaw[], opts?: {budget?: number}): RustVerdict =>
  getDefaultBridge().proveStepLaws(machine, laws, stepLaws, opts)
export const rustProveLiveness = (machine: Machine, laws: Law[], liveness: Liveness, opts?: {budget?: number}): RustVerdict =>
  getDefaultBridge().proveLiveness(machine, laws, liveness, opts)
export const rustProveKInduction = (machine: Machine, laws: Law[], target: Law, opts?: {maxK?: number, budget?: number}): RustVerdict =>
  getDefaultBridge().proveKInduction(machine, laws, target, opts)
export const rustProveLoop = (loopDef: Loop, laws: Law[], opts?: {rank?: E | E[], budget?: number}): RustVerdict =>
  getDefaultBridge().proveLoop(loopDef, laws, opts)
export const rustProveFold = (fold: Fold, laws: Law[], opts?: {budget?: number}): RustVerdict =>
  getDefaultBridge().proveFold(fold, laws, opts)
export const rustInferLaws = (machine: Machine, laws: Law[], opts?: {budget?: number}): RustInferredResult =>
  getDefaultBridge().inferLaws(machine, laws, opts)
export const rustSearch = (
  machine: Machine,
  law: Law,
  opts?: {maxSteps?: number, maxRuns?: number, minimize?: boolean},
): RustCounterexample | null => getDefaultBridge().search(machine, law, opts)
export const rustSynthesizeGuard = (
  machine: Machine,
  flag: string,
  laws: Law[],
  opts?: RustSynthesizeGuardOptions,
): RustSynthesizeGuardResult => getDefaultBridge().synthesizeGuard(machine, flag, laws, opts)
export const rustAuditMachine = (
  machine: Machine,
  laws: Law[],
  opts?: {stepLaws?: StepLaw[], budget?: number},
): RustAuditReport => getDefaultBridge().auditMachine(machine, laws, opts)
export const rustBoundsOf = (
  machine: Machine,
  laws: Law[],
  target: E,
  basisParams: string[],
  opts?: {direction?: RustBoundDirection, budget?: number},
): RustBoundsReport => getDefaultBridge().boundsOf(machine, laws, target, basisParams, opts)
export const rustDiffMachines = (oldMachine: Machine, newMachine: Machine, opts: RustDiffOptions): RustDiffResult =>
  getDefaultBridge().diffMachines(oldMachine, newMachine, opts)
export const rustProveMigration = (v1: Machine, v2: Machine, opts: RustMigrationOptions): RustMigrationResult =>
  getDefaultBridge().proveMigration(v1, v2, opts)
export const rustCheckConflicts = (entries: RustMachineEntry[], opts?: {compareFlags?: string[]}): RustConflictReport =>
  getDefaultBridge().checkConflicts(entries, opts)
export const rustProveBv = (name: string, claim: BvCond, opts?: {checkTraps?: boolean, budget?: number}): RustBvVerdict =>
  getDefaultBridge().proveBv(name, claim, opts)
export const rustCheckRustSafety = (source: string): RustSafetyReport => getDefaultBridge().checkRustSafety(source)
export const rustVerifyProphecy = (source: string): RustProphecyReport => getDefaultBridge().verifyProphecy(source)
export const rustAnalyzeEffects = (source: string, policy?: RustEffectPolicy): RustMirEffectReport =>
  getDefaultBridge().analyzeRustEffects(source, policy)
export const rustVerifyFunctions = (source: string, options?: RustFnVerifyOptions): RustUnifiedReport =>
  getDefaultBridge().verifyRustFunctions(source, options)
export const rustComputeInvalidation = (prev: RustDepGraph, next: RustDepGraph): RustInvalidationPlan =>
  getDefaultBridge().computeInvalidation(prev, next)
export const rustEmitRust = (machine: Machine, opts?: RustEmitOptions): RustEmitResult =>
  getDefaultBridge().emitRust(machine, opts)
