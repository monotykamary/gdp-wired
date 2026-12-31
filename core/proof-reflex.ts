// Untrusted Proof-Reflex Priority Table (`core/proof-reflex.ts`).
//
// Inspired by Heuristic Learning ("Beating Neural Nets with Code"):
//   1. Extracts structural proof-trace features strictly from kernel-accepted, minimized proofs
//      (comparison shapes, key-arity patterns, guard templates, surviving cut divisors, and
//      split-atom features that survived compression vs. pruned/wasted candidates).
//   2. Distills those contrast statistics into a tiny, deterministic, static zero-token priority
//      table (`ProofReflexTable`) with canonical JSON + FIPS 180-4 SHA-256 lineage hashing.
//   3. Exposes pure, zero-wall-clock, browser-safe scoring helpers wired into `core/infer.ts`
//      (candidate scoring) and `kernel/cdcl.ts` (initial split preference).
//
// Zero-solver-trust invariant:
//   - Nothing in this module is trusted. Every proof accepted during feature extraction is first
//     re-verified through `kernel/kernel.ts` (`check`, `compressSplitTree`) or `kernel/dag-cert.ts`
//     (`checkDagCert`). Every decision influenced by these scores still produces certificates that
//     must pass the trusted kernel unchanged.
import type {C, E, Law, Machine} from './machine.ts'
import {type Lin, env} from './solver.ts'
import {type Goal, type Tree} from '../kernel/kernel.ts'
import {type DagCert, checkDagCert} from '../kernel/dag-cert.ts'
import {compressSplitTree} from './proof-summary.ts'

export const PROOF_REFLEX_SCHEMA = 'gdp-wired/proof-reflex/v1' as const

export const COMPARISON_SHAPES = [
  'var_le_const',
  'var_le_param',
  'var_le_var',
  'sum2_le_var',
  'sum3_plus',
  'scaled_linear',
  'cell_bound',
  'cell_relation',
  'relational_cube',
  'mod_remainder',
  'unreachable_mode',
] as const
export type ComparisonShape = (typeof COMPARISON_SHAPES)[number]

export const KEY_ARITY_BUCKETS = ['k0', 'k1', 'k2', 'k3p'] as const
export type KeyArityBucket = (typeof KEY_ARITY_BUCKETS)[number]

export const GUARD_TEMPLATES = [
  'none',
  'mode_eq',
  'key_neq',
  'written_cell',
  'linear_when',
  'compound',
] as const
export type GuardTemplate = (typeof GUARD_TEMPLATES)[number]

export const SPLIT_ATOM_KINDS = [
  'unary_zero',
  'unary_bound',
  'binary_diff',
  'binary_key_diff',
  'binary_sum',
  'multi_var',
  'scaled_split',
  'term_col',
  'map_cell',
  'monomial',
] as const
export type SplitAtomKind = (typeof SPLIT_ATOM_KINDS)[number]

export type CandidateFeatures = Readonly<{
  shape: ComparisonShape
  keyArity: KeyArityBucket
  guard: GuardTemplate
  termCount: number
  maxAbsCoef: number
  hasParam: boolean
  hasConstOffset: boolean
  cutDivisor?: number
  cubeLen?: number
}>

export type SplitAtomFeatures = Readonly<{
  kind: SplitAtomKind
  arity: number
  maxAbsCoef: number
  constBucket: 0 | 1 | 2 | 3
  hasTermCol: boolean
  hasMapCell: boolean
  hasMonomial: boolean
  isPair: boolean
}>

export type CandidateTuning = Readonly<{
  unitCoefBonus: number
  paramBoundBonus: number
  mirrorPairBonus: number
  termPenaltyPerExtra: number
  cubeLen2Bonus: number
  cubeLen3Penalty: number
}>

export type SplitTuning = Readonly<{
  constZeroBonus: number
  constOneBonus: number
  largeConstPenalty: number
  termColPenalty: number
  monomialPenalty: number
}>

export type ProtocolTuning = Readonly<{
  /** Multi-key scalar Houdini budget share of remaining time (legacy default: 0.25). */
  houdiniMultiKeyShare: number
  /** Scalar join budget share when the protocol/relational engine follows (legacy default: 0.60). */
  engineJoinShare: number
  /** Consecutive vacuous non-caller form drops before exiting scalar join early when engine follows (0 = off). */
  joinMaxVacuousDrops: number
  /** Top-down Houdini initial query budget fraction of `joinQueryMs` (legacy default: 0.125). */
  tdQueryRatio: number
  /** Maximum minimal pool size eligible for top-down Houdini (legacy default: 64). */
  tdMaxPool: number
  /** CDCL zero-activity first-tier reflex promotion margin fraction of `splitMaxInitAct` (legacy default: 0.25). */
  cdclTierMargin: number
  /** Score bonus in `scoreCubeCandidate` for cubes reading a map referenced in the caller's safety law (legacy default: 4). */
  cubeNearCallerBonus: number
  /** Score bonus in `scoreCubeCandidate` for cubes reading at least one map cell (legacy default: 2). */
  cubeMapReadBonus: number
}>

export const DEFAULT_PROTOCOL_TUNING: ProtocolTuning = {
  houdiniMultiKeyShare: 0.25,
  engineJoinShare: 0.6,
  joinMaxVacuousDrops: 0,
  tdQueryRatio: 0.125,
  tdMaxPool: 64,
  cdclTierMargin: 0.25,
  cubeNearCallerBonus: 4,
  cubeMapReadBonus: 2,
}

export type ProofReflexProvenance = Readonly<{
  fitSplitSha256?: string
  tracesUsed?: number
  survivingHelpers?: number
  wastedCandidates?: number
  survivingSplits?: number
  prunedSplits?: number
}>

export type ProofReflexTable = Readonly<{
  schema: typeof PROOF_REFLEX_SCHEMA
  version: string
  enabled: boolean
  candidateScale: number
  candidateCap: number
  splitMaxInitAct: number
  shapeWeights: Readonly<Record<ComparisonShape, number>>
  keyArityWeights: Readonly<Record<KeyArityBucket, number>>
  guardWeights: Readonly<Record<GuardTemplate, number>>
  cutDivisorWeights: Readonly<Record<string, number>>
  candidateTuning: CandidateTuning
  splitKindWeights: Readonly<Record<SplitAtomKind, number>>
  splitTuning: SplitTuning
  protocolTuning?: ProtocolTuning
  provenance?: ProofReflexProvenance
}>

export type TreeTraceFeatures = Readonly<{
  goalName: string
  kernelChecked: boolean
  survivingSplits: readonly SplitAtomFeatures[]
  prunedSplits: readonly SplitAtomFeatures[]
  survivingCutDivisors: readonly number[]
  prunedCutDivisors: readonly number[]
  survivingYesShallow: number
  survivingNoShallow: number
  originalNodes: number
  compressedNodes: number
}>

export type ProofTraceRecord = Readonly<{
  id: string
  machine?: Machine
  goals?: readonly {goal: Goal, tree?: Tree, dagCert?: DagCert}[]
  survivingHelpers?: readonly Law[]
  wastedCandidates?: readonly Law[]
  survivingCandidateFeatures?: readonly CandidateFeatures[]
  wastedCandidateFeatures?: readonly CandidateFeatures[]
}>

export type ProofTraceSummary = Readonly<{
  id: string
  verifiedGoals: number
  rejectedGoals: number
  survivingCandidates: readonly CandidateFeatures[]
  wastedCandidates: readonly CandidateFeatures[]
  survivingSplits: readonly SplitAtomFeatures[]
  prunedSplits: readonly SplitAtomFeatures[]
  survivingCutDivisors: readonly number[]
  prunedCutDivisors: readonly number[]
}>

export type DistillOptions = Readonly<{
  version?: string
  alpha?: number
  candidateScale?: number
  candidateCap?: number
  splitMaxInitAct?: number
  fitSplitSha256?: string
}>

// --- Pure browser-safe FIPS 180-4 SHA-256 (zero node:* imports) -----------------------------------------------------

const SHA256_K = new Uint32Array([
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
])

function utf8Bytes(text: string): Uint8Array {
  const bytes: number[] = []
  for (let i = 0; i < text.length; i++) {
    let code = text.charCodeAt(i)
    if (code >= 0xd800 && code <= 0xdbff && i + 1 < text.length) {
      const next = text.charCodeAt(i + 1)
      if (next >= 0xdc00 && next <= 0xdfff) {
        code = ((code - 0xd800) << 10) + (next - 0xdc00) + 0x10000
        i++
      }
    }
    if (code <= 0x7f) {
      bytes.push(code)
    } else if (code <= 0x7ff) {
      bytes.push(0xc0 | (code >> 6), 0x80 | (code & 0x3f))
    } else if (code <= 0xffff) {
      bytes.push(0xe0 | (code >> 12), 0x80 | ((code >> 6) & 0x3f), 0x80 | (code & 0x3f))
    } else {
      bytes.push(
        0xf0 | (code >> 18),
        0x80 | ((code >> 12) & 0x3f),
        0x80 | ((code >> 6) & 0x3f),
        0x80 | (code & 0x3f),
      )
    }
  }
  return new Uint8Array(bytes)
}

const rotr = (x: number, n: number) => (x >>> n) | (x << (32 - n))

export function sha256Hex(text: string): string {
  const data = utf8Bytes(text)
  const bitLenHi = Math.floor((data.length * 8) / 0x1_0000_0000)
  const bitLenLo = (data.length * 8) >>> 0
  const paddedLen = ((data.length + 9 + 63) >> 6) << 6
  const buf = new Uint8Array(paddedLen)
  buf.set(data)
  buf[data.length] = 0x80
  const dv = new DataView(buf.buffer)
  dv.setUint32(paddedLen - 8, bitLenHi, false)
  dv.setUint32(paddedLen - 4, bitLenLo, false)

  let h0 = 0x6a09e667
  let h1 = 0xbb67ae85
  let h2 = 0x3c6ef372
  let h3 = 0xa54ff53a
  let h4 = 0x510e527f
  let h5 = 0x9b05688c
  let h6 = 0x1f83d9ab
  let h7 = 0x5be0cd19
  const w = new Uint32Array(64)

  for (let off = 0; off < paddedLen; off += 64) {
    for (let i = 0; i < 16; i++) w[i] = dv.getUint32(off + i * 4, false)
    for (let i = 16; i < 64; i++) {
      const s0 = rotr(w[i - 15]!, 7) ^ rotr(w[i - 15]!, 18) ^ (w[i - 15]! >>> 3)
      const s1 = rotr(w[i - 2]!, 17) ^ rotr(w[i - 2]!, 19) ^ (w[i - 2]! >>> 10)
      w[i] = (w[i - 16]! + s0 + w[i - 7]! + s1) >>> 0
    }
    let a = h0, b = h1, c = h2, d = h3, e = h4, f = h5, g = h6, h = h7
    for (let i = 0; i < 64; i++) {
      const S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)
      const ch = (e & f) ^ (~e & g)
      const t1 = (h + S1 + ch + SHA256_K[i]! + w[i]!) >>> 0
      const S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)
      const maj = (a & b) ^ (a & c) ^ (b & c)
      const t2 = (S0 + maj) >>> 0
      h = g; g = f; f = e; e = (d + t1) >>> 0
      d = c; c = b; b = a; a = (t1 + t2) >>> 0
    }
    h0 = (h0 + a) >>> 0; h1 = (h1 + b) >>> 0; h2 = (h2 + c) >>> 0; h3 = (h3 + d) >>> 0
    h4 = (h4 + e) >>> 0; h5 = (h5 + f) >>> 0; h6 = (h6 + g) >>> 0; h7 = (h7 + h) >>> 0
  }
  return [h0, h1, h2, h3, h4, h5, h6, h7].map(x => x.toString(16).padStart(8, '0')).join('')
}

// --- Canonical JSON & table hashing (1:1 twin of Rust `canonical_table_json`) ---------------------------------------

function sortedRecord<K extends string>(keys: readonly K[], rec: Readonly<Record<K, number>>): Record<string, number> {
  const out: Record<string, number> = {}
  for (const k of keys) out[k] = rec[k]
  return out
}

function sortedCutRecord(rec: Readonly<Record<string, number>>): Record<string, number> {
  const out: Record<string, number> = {}
  for (const k of Object.keys(rec).sort((a, b) => Number(a) - Number(b) || a.localeCompare(b))) {
    out[k] = rec[k]!
  }
  return out
}

export function canonicalTableJson(table: ProofReflexTable): string {
  const canonical = {
    schema: table.schema,
    version: table.version,
    enabled: table.enabled,
    candidateScale: table.candidateScale,
    candidateCap: table.candidateCap,
    splitMaxInitAct: table.splitMaxInitAct,
    shapeWeights: sortedRecord(COMPARISON_SHAPES, table.shapeWeights),
    keyArityWeights: sortedRecord(KEY_ARITY_BUCKETS, table.keyArityWeights),
    guardWeights: sortedRecord(GUARD_TEMPLATES, table.guardWeights),
    cutDivisorWeights: sortedCutRecord(table.cutDivisorWeights),
    candidateTuning: {
      unitCoefBonus: table.candidateTuning.unitCoefBonus,
      paramBoundBonus: table.candidateTuning.paramBoundBonus,
      mirrorPairBonus: table.candidateTuning.mirrorPairBonus,
      termPenaltyPerExtra: table.candidateTuning.termPenaltyPerExtra,
      cubeLen2Bonus: table.candidateTuning.cubeLen2Bonus,
      cubeLen3Penalty: table.candidateTuning.cubeLen3Penalty,
    },
    splitKindWeights: sortedRecord(SPLIT_ATOM_KINDS, table.splitKindWeights),
    splitTuning: {
      constZeroBonus: table.splitTuning.constZeroBonus,
      constOneBonus: table.splitTuning.constOneBonus,
      largeConstPenalty: table.splitTuning.largeConstPenalty,
      termColPenalty: table.splitTuning.termColPenalty,
      monomialPenalty: table.splitTuning.monomialPenalty,
    },
    ...(table.protocolTuning
      ? {
          protocolTuning: {
            houdiniMultiKeyShare: table.protocolTuning.houdiniMultiKeyShare,
            engineJoinShare: table.protocolTuning.engineJoinShare,
            joinMaxVacuousDrops: table.protocolTuning.joinMaxVacuousDrops,
            tdQueryRatio: table.protocolTuning.tdQueryRatio,
            tdMaxPool: table.protocolTuning.tdMaxPool,
            cdclTierMargin: table.protocolTuning.cdclTierMargin,
            cubeNearCallerBonus: table.protocolTuning.cubeNearCallerBonus,
            cubeMapReadBonus: table.protocolTuning.cubeMapReadBonus,
          },
        }
      : {}),
  }
  return JSON.stringify(canonical)
}

export function proofReflexTableHash(table: ProofReflexTable): string {
  return sha256Hex(canonicalTableJson(table))
}

// --- Static Zero-Token Tables ---------------------------------------------------------------------------------------

export const BASELINE_PROOF_REFLEX_TABLE: ProofReflexTable = {
  schema: PROOF_REFLEX_SCHEMA,
  version: 'baseline-0',
  enabled: false,
  candidateScale: 0,
  candidateCap: 0,
  splitMaxInitAct: 0,
  shapeWeights: {
    var_le_const: 0,
    var_le_param: 0,
    var_le_var: 0,
    sum2_le_var: 0,
    sum3_plus: 0,
    scaled_linear: 0,
    cell_bound: 0,
    cell_relation: 0,
    relational_cube: 0,
    mod_remainder: 0,
    unreachable_mode: 0,
  },
  keyArityWeights: {k0: 0, k1: 0, k2: 0, k3p: 0},
  guardWeights: {
    none: 0,
    mode_eq: 0,
    key_neq: 0,
    written_cell: 0,
    linear_when: 0,
    compound: 0,
  },
  cutDivisorWeights: {},
  candidateTuning: {
    unitCoefBonus: 0,
    paramBoundBonus: 0,
    mirrorPairBonus: 0,
    termPenaltyPerExtra: 0,
    cubeLen2Bonus: 0,
    cubeLen3Penalty: 0,
  },
  splitKindWeights: {
    unary_zero: 0,
    unary_bound: 0,
    binary_diff: 0,
    binary_key_diff: 0,
    binary_sum: 0,
    multi_var: 0,
    scaled_split: 0,
    term_col: 0,
    map_cell: 0,
    monomial: 0,
  },
  splitTuning: {
    constZeroBonus: 0,
    constOneBonus: 0,
    largeConstPenalty: 0,
    termColPenalty: 0,
    monomialPenalty: 0,
  },
}

// Empirically distilled zero-token Proof-Reflex champion selected across Sessions 0–9 on the
// stratified `dev` split (fit-extracted traces, zero held-out leakage; see `research/hl-tuner/lineage.csv`).
export const DEFAULT_PROOF_REFLEX_TABLE: ProofReflexTable = {
  schema: PROOF_REFLEX_SCHEMA,
  version: 'reflex-v2-champion',
  enabled: true,
  candidateScale: 1,
  candidateCap: 40,
  splitMaxInitAct: 0.14,
  shapeWeights: {
    var_le_const: 8,
    var_le_param: 8,
    var_le_var: 18,
    sum2_le_var: 22,
    sum3_plus: 22,
    scaled_linear: -20,
    cell_bound: 12,
    cell_relation: 10,
    relational_cube: 6,
    mod_remainder: 4,
    unreachable_mode: 4,
  },
  keyArityWeights: {
    k0: 0,
    k1: 0,
    k2: 2,
    k3p: 0,
  },
  guardWeights: {
    none: 8,
    mode_eq: 4,
    key_neq: 6,
    written_cell: 2,
    linear_when: -6,
    compound: -10,
  },
  cutDivisorWeights: {
    '2': 6,
    '4': 4,
  },
  candidateTuning: {
    unitCoefBonus: 6,
    paramBoundBonus: 2,
    mirrorPairBonus: 4,
    termPenaltyPerExtra: 2,
    cubeLen2Bonus: 4,
    cubeLen3Penalty: 2,
  },
  splitKindWeights: {
    unary_zero: 28,
    unary_bound: 24,
    binary_diff: 26,
    binary_key_diff: 30,
    binary_sum: 24,
    multi_var: 24,
    scaled_split: 2,
    term_col: 2,
    map_cell: 26,
    monomial: 0,
  },
  splitTuning: {
    constZeroBonus: 2,
    constOneBonus: 0,
    largeConstPenalty: 4,
    termColPenalty: 6,
    monomialPenalty: 10,
  },
  protocolTuning: {
    houdiniMultiKeyShare: 0.12,
    engineJoinShare: 0.48,
    joinMaxVacuousDrops: 3,
    tdQueryRatio: 0.125,
    tdMaxPool: 64,
    cdclTierMargin: 0.18,
    cubeNearCallerBonus: 4,
    cubeMapReadBonus: 2,
  },
}

// --- Structural Feature Extraction: Split Atoms ---------------------------------------------------------------------

function constBucketOf(absConst: number): 0 | 1 | 2 | 3 {
  if (absConst === 0) return 0
  if (absConst === 1) return 1
  if (absConst <= 16) return 2
  return 3
}

function isKeyLikeVar(name: string): boolean {
  return name.startsWith('k$') || name.startsWith('key') || name === 'k' || name === 'k1' || name === 'k2' || name === 'x' || name === 'y'
}

/** Pure zero-meter check matching `kernel/kernel.ts`'s `isMonomial` without charging `observeTableCells`. */
function hasTopLevelStar(name: string): boolean {
  let depth = 0
  for (let i = 0; i < name.length; i++) {
    const ch = name[i]
    if (ch === '[') depth++
    else if (ch === ']') depth--
    else if (ch === '*' && depth === 0) return true
  }
  return false
}

export function classifySplitAtom(
  lin: Lin,
  terms?: readonly [string, number][],
  hasTermCol?: boolean,
  isPair = false,
): SplitAtomFeatures {
  let arity = 0
  let maxAbsCoef = 0
  let termCol = hasTermCol ?? false
  let mapCell = false
  let monomial = false
  let posCount = 0
  let negCount = 0
  let keyVars = 0
  const absConst = Math.abs(lin['1'] ?? 0)

  if (terms) {
    for (let i = 0; i < terms.length; i++) {
      const [name, coef] = terms[i]!
      if (coef === 0) continue
      arity++
      const ac = Math.abs(coef)
      if (ac > maxAbsCoef) maxAbsCoef = ac
      if (coef > 0) posCount++; else negCount++
      if (!hasTermCol && name.startsWith('⟦')) termCol = true
      if (name.includes('[')) mapCell = true
      if (hasTopLevelStar(name)) monomial = true
      if (isKeyLikeVar(name)) keyVars++
    }
  } else {
    for (const key in lin) {
      if (key === '1') continue
      const coef = lin[key]!
      if (coef === 0) continue
      arity++
      const ac = Math.abs(coef)
      if (ac > maxAbsCoef) maxAbsCoef = ac
      if (coef > 0) posCount++; else negCount++
      if (key.startsWith('⟦')) termCol = true
      if (key.includes('[')) mapCell = true
      if (hasTopLevelStar(key)) monomial = true
      if (isKeyLikeVar(key)) keyVars++
    }
  }

  let kind: SplitAtomKind
  if (monomial) {
    kind = 'monomial'
  } else if (termCol) {
    kind = 'term_col'
  } else if (isPair || (arity === 2 && posCount === 1 && negCount === 1 && maxAbsCoef === 1 && keyVars === 2 && absConst <= 1)) {
    kind = 'binary_key_diff'
  } else if (mapCell && arity <= 2) {
    kind = 'map_cell'
  } else if (arity <= 1) {
    kind = maxAbsCoef <= 1 && absConst <= 1 ? 'unary_zero' : 'unary_bound'
  } else if (maxAbsCoef >= 2) {
    kind = 'scaled_split'
  } else if (arity === 2) {
    kind = posCount === 1 && negCount === 1 ? 'binary_diff' : 'binary_sum'
  } else {
    kind = 'multi_var'
  }

  return {
    kind,
    arity,
    maxAbsCoef,
    constBucket: constBucketOf(absConst),
    hasTermCol: termCol,
    hasMapCell: mapCell,
    hasMonomial: monomial,
    isPair,
  }
}

// --- Structural Feature Extraction: Kernel-Verified Proof Trees & DAG Certs -----------------------------------------

function countTreeNodes(tree: Tree): number {
  return 'leaf' in tree ? 1 : 1 + countTreeNodes(tree.yes) + countTreeNodes(tree.no)
}

function collectTreeSplitsAndCuts(tree: Tree): {
  splits: SplitAtomFeatures[]
  cuts: number[]
  yesShallow: number
  noShallow: number
} {
  const splits: SplitAtomFeatures[] = []
  const cuts: number[] = []
  let yesShallow = 0
  let noShallow = 0

  const visit = (node: Tree): number => {
    if ('leaf' in node) {
      for (const st of node.leaf) {
        if (st.kind === 'cut' && st.g > 1) cuts.push(st.g)
      }
      return 1
    }
    splits.push(classifySplitAtom(node.split))
    const yn = visit(node.yes)
    const nn = visit(node.no)
    if (yn < nn) yesShallow++
    else if (nn < yn) noShallow++
    return 1 + yn + nn
  }

  visit(tree)
  return {splits, cuts, yesShallow, noShallow}
}

function multisetDiffSplits(
  original: readonly SplitAtomFeatures[],
  surviving: readonly SplitAtomFeatures[],
): SplitAtomFeatures[] {
  const counts = new Map<string, number>()
  const keyOf = (s: SplitAtomFeatures) =>
    `${s.kind}|${s.arity}|${s.maxAbsCoef}|${s.constBucket}|${Number(s.hasTermCol)}|${Number(s.hasMapCell)}|${Number(s.hasMonomial)}`
  for (const s of surviving) {
    const k = keyOf(s)
    counts.set(k, (counts.get(k) ?? 0) + 1)
  }
  const pruned: SplitAtomFeatures[] = []
  for (const s of original) {
    const k = keyOf(s)
    const n = counts.get(k) ?? 0
    if (n > 0) counts.set(k, n - 1)
    else pruned.push(s)
  }
  return pruned
}

function multisetDiffNums(original: readonly number[], surviving: readonly number[]): number[] {
  const counts = new Map<number, number>()
  for (const g of surviving) counts.set(g, (counts.get(g) ?? 0) + 1)
  const pruned: number[] = []
  for (const g of original) {
    const n = counts.get(g) ?? 0
    if (n > 0) counts.set(g, n - 1)
    else pruned.push(g)
  }
  return pruned
}

/** Extracts split-atom and cut-divisor survival features strictly from a kernel-checked, compressed proof tree. */
export function extractTreeFeatures(goal: Goal, tree: Tree): TreeTraceFeatures {
  const compressed = compressSplitTree(goal, tree)
  if (!compressed.checked) {
    return {
      goalName: goal.name,
      kernelChecked: false,
      survivingSplits: [],
      prunedSplits: [],
      survivingCutDivisors: [],
      prunedCutDivisors: [],
      survivingYesShallow: 0,
      survivingNoShallow: 0,
      originalNodes: countTreeNodes(tree),
      compressedNodes: compressed.stats.compressedNodes,
    }
  }
  const orig = collectTreeSplitsAndCuts(tree)
  const surv = collectTreeSplitsAndCuts(compressed.tree)
  return {
    goalName: goal.name,
    kernelChecked: true,
    survivingSplits: surv.splits,
    prunedSplits: multisetDiffSplits(orig.splits, surv.splits),
    survivingCutDivisors: surv.cuts,
    prunedCutDivisors: multisetDiffNums(orig.cuts, surv.cuts),
    survivingYesShallow: surv.yesShallow,
    survivingNoShallow: surv.noShallow,
    originalNodes: compressed.stats.originalNodes,
    compressedNodes: compressed.stats.compressedNodes,
  }
}

/** Extracts split-atom and cut-divisor features strictly from a kernel-verified `DagCert`. */
export function extractDagCertFeatures(goal: Goal, cert: DagCert): TreeTraceFeatures {
  if (!checkDagCert(goal, cert)) {
    return {
      goalName: goal.name,
      kernelChecked: false,
      survivingSplits: [],
      prunedSplits: [],
      survivingCutDivisors: [],
      prunedCutDivisors: [],
      survivingYesShallow: 0,
      survivingNoShallow: 0,
      originalNodes: cert.nodes.length,
      compressedNodes: 0,
    }
  }
  // Reachable nodes from the root (final node deriving the empty clause).
  const reachable = new Set<number>()
  const stack: number[] = cert.nodes.length ? [cert.nodes.length - 1] : []
  while (stack.length) {
    const idx = stack.pop()!
    if (reachable.has(idx)) continue
    reachable.add(idx)
    const node = cert.nodes[idx]
    if (node && node.kind === 'res') {
      stack.push(node.yes, node.no)
    }
  }
  const survivingSplits: SplitAtomFeatures[] = []
  const prunedSplits: SplitAtomFeatures[] = []
  const survivingCutDivisors: number[] = []
  const prunedCutDivisors: number[] = []

  for (let i = 0; i < cert.nodes.length; i++) {
    const node = cert.nodes[i]!
    const live = reachable.has(i)
    if (node.kind === 'res') {
      const f = classifySplitAtom(node.pivot)
      if (live) survivingSplits.push(f)
      else prunedSplits.push(f)
    } else {
      for (const st of node.leaf) {
        if (st.kind === 'cut' && st.g > 1) {
          if (live) survivingCutDivisors.push(st.g)
          else prunedCutDivisors.push(st.g)
        }
      }
    }
  }
  return {
    goalName: goal.name,
    kernelChecked: true,
    survivingSplits,
    prunedSplits,
    survivingCutDivisors,
    prunedCutDivisors,
    survivingYesShallow: 0,
    survivingNoShallow: 0,
    originalNodes: cert.nodes.length,
    compressedNodes: reachable.size,
  }
}

// --- Structural Feature Extraction: Law Candidates ------------------------------------------------------------------

export function keyArityBucketOf(n: number): KeyArityBucket {
  if (n <= 0) return 'k0'
  if (n === 1) return 'k1'
  if (n === 2) return 'k2'
  return 'k3p'
}

type ExprStats = {
  vars: Set<string>
  maps: Set<string>
  modDivisor?: number
  maxCoef: number
  termCount: number
  hasConst: boolean
}

function collectExprStats(e: E, out: ExprStats, scale = 1): void {
  switch (e.op) {
    case 'var':
      out.vars.add(e.name)
      out.termCount++
      if (scale > out.maxCoef) out.maxCoef = scale
      break
    case 'const':
      if (e.value !== 0) out.hasConst = true
      break
    case 'mul':
      collectExprStats(e.a, out, scale * Math.abs(e.k))
      break
    case 'add':
    case 'sub':
    case 'min':
    case 'max':
    case 'prod':
    case 'tup':
      collectExprStats(e.a, out, scale)
      collectExprStats(e.b, out, scale)
      break
    case 'proj':
      collectExprStats(e.a, out, scale)
      break
    case 'if':
      collectExprStats(e.then, out, scale)
      collectExprStats(e.else, out, scale)
      break
    case 'get': {
      if (e.map.startsWith('mod$')) {
        const d = Number(e.map.slice(4))
        if (Number.isInteger(d) && d >= 2) out.modDivisor = d
      } else {
        out.maps.add(e.map)
        out.termCount++
        if (scale > out.maxCoef) out.maxCoef = scale
      }
      collectExprStats(e.key, out, 1)
      break
    }
  }
}

function unwrapGuard(c: C, boundKeys: ReadonlySet<string>): {guard: GuardTemplate, body: C, cubeLen?: number} {
  // Cube form: `not(and(l1, l2, ...))`
  if (c.op === 'not' && c.x.op === 'and' && c.x.xs.length >= 2) {
    return {guard: 'none', body: c, cubeLen: c.x.xs.length}
  }
  // Implication encoded as `or(g1, g2, ..., body)`
  if (c.op === 'or' && c.xs.length >= 2) {
    const premises = c.xs.slice(0, -1)
    const body = c.xs[c.xs.length - 1]!
    if (premises.length > 1) {
      return {guard: 'compound', body}
    }
    const p = premises[0]!
    // `k = owner or body` -> key_neq guard
    if (p.op === '=' && ((p.a.op === 'var' && boundKeys.has(p.a.name)) || (p.b.op === 'var' && boundKeys.has(p.b.name)))) {
      return {guard: 'key_neq', body}
    }
    // `M[k] <= 0 or body` -> written_cell guard
    if (p.op === '<=' && p.a.op === 'get' && p.b.op === 'const' && p.b.value === 0) {
      return {guard: 'written_cell', body}
    }
    // Mode / constant equality guard: `not(x = c)` or `x <= c` or `flag`
    const isSimpleMode = (x: C): boolean => {
      if (x.op === 'flag') return true
      if (x.op === 'not') return isSimpleMode(x.x)
      if (x.op === '=' || x.op === '<=' || x.op === '<') {
        const aSimple = x.a.op === 'var' || x.a.op === 'const'
        const bSimple = x.b.op === 'var' || x.b.op === 'const'
        return aSimple && bSimple && (x.a.op === 'const' || x.b.op === 'const')
      }
      return false
    }
    if (isSimpleMode(p)) return {guard: 'mode_eq', body}
    return {guard: 'linear_when', body}
  }
  return {guard: 'none', body: c}
}

/** Extracts structural candidate features from any `Law` AST. */
export function extractLawCandidateFeatures(law: Law, machine?: Machine): CandidateFeatures {
  const boundKeys = new Set<string>()
  if (law.forall) boundKeys.add(law.forall)
  for (const k of law.keys ?? []) boundKeys.add(k)
  const keyArity = keyArityBucketOf(boundKeys.size)
  const paramSet = new Set<string>(machine?.params ?? [])

  const {guard, body, cubeLen} = unwrapGuard(law.holds, boundKeys)

  // Relational cube (`not(and(...))` with quantified keys)
  if (cubeLen !== undefined && boundKeys.size >= 1) {
    return {
      shape: 'relational_cube',
      keyArity,
      guard,
      termCount: cubeLen,
      maxAbsCoef: 1,
      hasParam: false,
      hasConstOffset: false,
      cubeLen,
    }
  }

  // Unreachable mode: `not(x = c)` or `not(and(x = c1, y = c2))` without map reads
  if (body.op === 'not' && (body.x.op === '=' || body.x.op === 'and')) {
    const stats: ExprStats = {vars: new Set(), maps: new Set(), maxCoef: 1, termCount: 0, hasConst: false}
    const visitC = (x: C): void => {
      switch (x.op) {
        case '<=': case '<': case '=':
          collectExprStats(x.a, stats); collectExprStats(x.b, stats); break
        case 'and': case 'or':
          for (const ch of x.xs) visitC(ch); break
        case 'not': visitC(x.x); break
        case 'all': visitC(x.c); break
        case 'flag': break
      }
    }
    visitC(body.x)
    if (stats.maps.size === 0 && stats.hasConst) {
      return {
        shape: 'unreachable_mode',
        keyArity,
        guard,
        termCount: Math.max(1, stats.vars.size),
        maxAbsCoef: stats.maxCoef,
        hasParam: [...stats.vars].some(v => paramSet.has(v)),
        hasConstOffset: true,
      }
    }
  }

  // Collect expression stats over the body comparison
  const stats: ExprStats = {vars: new Set(), maps: new Set(), maxCoef: 1, termCount: 0, hasConst: false}
  const collectC = (x: C): void => {
    switch (x.op) {
      case '<=': case '<': case '=':
        collectExprStats(x.a, stats); collectExprStats(x.b, stats); break
      case 'and': case 'or':
        for (const ch of x.xs) collectC(ch); break
      case 'not': collectC(x.x); break
      case 'all': collectC(x.c); break
      case 'flag': break
    }
  }
  collectC(body)

  // Drop bound key variables from scalar term counts
  const freeVars = [...stats.vars].filter(v => !boundKeys.has(v))
  const hasParam = freeVars.some(v => paramSet.has(v))
  const nonParamVars = freeVars.filter(v => !paramSet.has(v))

  let shape: ComparisonShape
  let cutDivisor = stats.modDivisor

  if (cutDivisor !== undefined || (law.some?.length && stats.maxCoef >= 2)) {
    shape = 'mod_remainder'
    cutDivisor ??= stats.maxCoef
  } else if (stats.maps.size >= 2) {
    shape = 'cell_relation'
  } else if (stats.maps.size === 1) {
    shape = 'cell_bound'
  } else if (stats.maxCoef >= 2) {
    shape = 'scaled_linear'
  } else if (freeVars.length >= 3) {
    shape = freeVars.length >= 4 ? 'sum3_plus' : 'sum2_le_var'
  } else if (freeVars.length === 2) {
    shape = hasParam && nonParamVars.length === 1 ? 'var_le_param' : 'var_le_var'
  } else if (freeVars.length === 1) {
    shape = hasParam ? 'var_le_param' : 'var_le_const'
  } else {
    shape = 'unreachable_mode'
  }

  return {
    shape,
    keyArity,
    guard,
    termCount: Math.max(1, freeVars.length + stats.maps.size),
    maxAbsCoef: stats.maxCoef,
    hasParam,
    hasConstOffset: stats.hasConst,
    ...(cutDivisor !== undefined ? {cutDivisor} : {}),
  }
}

export type InferFormSpec = Readonly<{
  coef: readonly [number, number][]
  d: number
  cells: boolean
  viewArity?: number
  hasGuard: boolean
  guardIsKeyNot?: boolean
  guardIsWritten?: boolean
  hasWhen?: boolean
  hasAlso?: boolean
  hasNever?: boolean
  hasNevers?: boolean
  hasUnreachable?: boolean
  cubeLen?: number
  modDivisor?: number
  congMod?: number
  isParamAt: (atomIdx: number) => boolean
  isCellAt: (atomIdx: number) => boolean
}>

/** Fast zero-AST classifier directly for `core/infer.ts` `Form` objects. */
export function classifyInferCandidate(spec: InferFormSpec): CandidateFeatures {
  const keyArity: KeyArityBucket = spec.viewArity !== undefined
    ? keyArityBucketOf(spec.viewArity)
    : spec.cells
      ? 'k1'
      : 'k0'

  let guard: GuardTemplate
  if (spec.hasAlso || spec.hasNevers) guard = 'compound'
  else if (spec.hasWhen) guard = 'linear_when'
  else if (spec.guardIsWritten) guard = 'written_cell'
  else if (spec.guardIsKeyNot) guard = 'key_neq'
  else if (spec.hasGuard) guard = 'mode_eq'
  else guard = 'none'

  if (spec.cubeLen !== undefined && spec.cubeLen > 0) {
    return {
      shape: 'relational_cube',
      keyArity,
      guard,
      termCount: spec.cubeLen,
      maxAbsCoef: 1,
      hasParam: false,
      hasConstOffset: false,
      cubeLen: spec.cubeLen,
    }
  }
  if (spec.hasUnreachable || spec.hasNever || spec.hasNevers) {
    return {
      shape: 'unreachable_mode',
      keyArity,
      guard,
      termCount: 1,
      maxAbsCoef: 1,
      hasParam: false,
      hasConstOffset: true,
    }
  }
  const modDiv = spec.modDivisor ?? spec.congMod
  let maxAbsCoef = 1
  let cellCount = 0
  let paramCount = 0
  let scalarCount = 0
  for (let i = 0; i < spec.coef.length; i++) {
    const [idx, c] = spec.coef[i]!
    const ac = Math.abs(c)
    if (ac > maxAbsCoef) maxAbsCoef = ac
    if (spec.isCellAt(idx)) cellCount++
    else if (spec.isParamAt(idx)) paramCount++
    else scalarCount++
  }
  const termCount = spec.coef.length
  const hasParam = paramCount > 0
  const hasConstOffset = spec.d !== 0

  let shape: ComparisonShape
  if (modDiv !== undefined) {
    shape = 'mod_remainder'
  } else if (cellCount >= 2) {
    shape = 'cell_relation'
  } else if (cellCount === 1 || spec.cells) {
    shape = 'cell_bound'
  } else if (maxAbsCoef >= 2) {
    shape = 'scaled_linear'
  } else if (termCount >= 4) {
    shape = 'sum3_plus'
  } else if (termCount === 3) {
    shape = 'sum2_le_var'
  } else if (termCount === 2) {
    shape = hasParam && scalarCount === 1 ? 'var_le_param' : 'var_le_var'
  } else {
    shape = hasParam ? 'var_le_param' : 'var_le_const'
  }

  return {
    shape,
    keyArity,
    guard,
    termCount: Math.max(1, termCount),
    maxAbsCoef,
    hasParam,
    hasConstOffset,
    ...(modDiv !== undefined ? {cutDivisor: modDiv} : {}),
  }
}

// --- Proof Trace Aggregation & Distillation -------------------------------------------------------------------------

/** Extracts a verified proof-trace summary from a trace record (discarding any unaccepted proofs). */
export function extractProofTrace(record: ProofTraceRecord): ProofTraceSummary {
  let verifiedGoals = 0
  let rejectedGoals = 0
  const survivingSplits: SplitAtomFeatures[] = []
  const prunedSplits: SplitAtomFeatures[] = []
  const survivingCutDivisors: number[] = []
  const prunedCutDivisors: number[] = []

  for (const item of record.goals ?? []) {
    if (item.tree) {
      const tf = extractTreeFeatures(item.goal, item.tree)
      if (tf.kernelChecked) {
        verifiedGoals++
        survivingSplits.push(...tf.survivingSplits)
        prunedSplits.push(...tf.prunedSplits)
        survivingCutDivisors.push(...tf.survivingCutDivisors)
        prunedCutDivisors.push(...tf.prunedCutDivisors)
      } else {
        rejectedGoals++
      }
    }
    if (item.dagCert) {
      const df = extractDagCertFeatures(item.goal, item.dagCert)
      if (df.kernelChecked) {
        verifiedGoals++
        survivingSplits.push(...df.survivingSplits)
        prunedSplits.push(...df.prunedSplits)
        survivingCutDivisors.push(...df.survivingCutDivisors)
        prunedCutDivisors.push(...df.prunedCutDivisors)
      } else {
        rejectedGoals++
      }
    }
  }

  const survivingCandidates: CandidateFeatures[] = [
    ...(record.survivingCandidateFeatures ?? []),
    ...(record.survivingHelpers ?? []).map(l => extractLawCandidateFeatures(l, record.machine)),
  ]
  const wastedCandidates: CandidateFeatures[] = [
    ...(record.wastedCandidateFeatures ?? []),
    ...(record.wastedCandidates ?? []).map(l => extractLawCandidateFeatures(l, record.machine)),
  ]

  return {
    id: record.id,
    verifiedGoals,
    rejectedGoals,
    survivingCandidates,
    wastedCandidates,
    survivingSplits,
    prunedSplits,
    survivingCutDivisors,
    prunedCutDivisors,
  }
}

function smoothedLogOdds(surv: number, totalSurv: number, waste: number, totalWaste: number, alpha: number): number {
  if (totalSurv <= 0 || totalWaste <= 0) return 0
  const n = surv + waste
  if (n <= 0) return 0
  // Zero-bias Beta-Binomial survival lift: unseen or average-rate features have EXACTLY 0 lift,
  // regardless of class imbalance (S << W).
  const q0 = Math.max(1e-6, Math.min(1 - 1e-6, totalSurv / (totalSurv + totalWaste)))
  const qHat = Math.max(1e-6, Math.min(1 - 1e-6, (surv + alpha * q0) / (n + alpha)))
  return Math.log((qHat / (1 - qHat)) / (q0 / (1 - q0)))
}

function clampInt(x: number, lo: number, hi: number): number {
  return Math.max(lo, Math.min(hi, Math.round(x)))
}

/** Distills verified proof-trace summaries (strictly from the fit split) into a tiny deterministic `ProofReflexTable`. */
export function distillProofReflexTable(
  traces: readonly ProofTraceSummary[],
  opts: DistillOptions = {},
): ProofReflexTable {
  const alpha = Math.max(0.5, opts.alpha ?? 2.0)
  const candidateScale = opts.candidateScale ?? 1
  const candidateCap = opts.candidateCap ?? 45
  const splitMaxInitAct = Math.max(0, Math.min(0.45, opts.splitMaxInitAct ?? 0.15))

  const survShape = Object.fromEntries(COMPARISON_SHAPES.map(k => [k, 0])) as Record<ComparisonShape, number>
  const wasteShape = Object.fromEntries(COMPARISON_SHAPES.map(k => [k, 0])) as Record<ComparisonShape, number>
  const survArity = Object.fromEntries(KEY_ARITY_BUCKETS.map(k => [k, 0])) as Record<KeyArityBucket, number>
  const wasteArity = Object.fromEntries(KEY_ARITY_BUCKETS.map(k => [k, 0])) as Record<KeyArityBucket, number>
  const survGuard = Object.fromEntries(GUARD_TEMPLATES.map(k => [k, 0])) as Record<GuardTemplate, number>
  const wasteGuard = Object.fromEntries(GUARD_TEMPLATES.map(k => [k, 0])) as Record<GuardTemplate, number>

  const survSplit = Object.fromEntries(SPLIT_ATOM_KINDS.map(k => [k, 0])) as Record<SplitAtomKind, number>
  const wasteSplit = Object.fromEntries(SPLIT_ATOM_KINDS.map(k => [k, 0])) as Record<SplitAtomKind, number>

  const survCuts = new Map<number, number>()
  const wasteCuts = new Map<number, number>()

  let totalSurvCand = 0
  let totalWasteCand = 0
  let survUnit = 0, wasteUnit = 0
  let survParam = 0, wasteParam = 0
  let survCube2 = 0, wasteCube2 = 0
  let survCube3 = 0, wasteCube3 = 0
  let totalSurvSplit = 0
  let totalWasteSplit = 0
  let survConst0 = 0, wasteConst0 = 0
  let survConst1 = 0, wasteConst1 = 0
  let survLargeConst = 0, wasteLargeConst = 0
  let survTermCol = 0, wasteTermCol = 0
  let survMono = 0, wasteMono = 0

  for (const tr of traces) {
    for (const c of tr.survivingCandidates) {
      totalSurvCand++
      survShape[c.shape]++
      survArity[c.keyArity]++
      survGuard[c.guard]++
      if (c.maxAbsCoef <= 1) survUnit++
      if (c.hasParam) survParam++
      if (c.cubeLen === 2) survCube2++
      if (c.cubeLen !== undefined && c.cubeLen >= 3) survCube3++
      if (c.cutDivisor !== undefined && c.cutDivisor >= 2) {
        survCuts.set(c.cutDivisor, (survCuts.get(c.cutDivisor) ?? 0) + 1)
      }
    }
    for (const c of tr.wastedCandidates) {
      totalWasteCand++
      wasteShape[c.shape]++
      wasteArity[c.keyArity]++
      wasteGuard[c.guard]++
      if (c.maxAbsCoef <= 1) wasteUnit++
      if (c.hasParam) wasteParam++
      if (c.cubeLen === 2) wasteCube2++
      if (c.cubeLen !== undefined && c.cubeLen >= 3) wasteCube3++
      if (c.cutDivisor !== undefined && c.cutDivisor >= 2) {
        wasteCuts.set(c.cutDivisor, (wasteCuts.get(c.cutDivisor) ?? 0) + 1)
      }
    }
    for (const s of tr.survivingSplits) {
      totalSurvSplit++
      survSplit[s.kind]++
      if (s.constBucket === 0) survConst0++
      if (s.constBucket === 1) survConst1++
      if (s.constBucket === 3) survLargeConst++
      if (s.hasTermCol) survTermCol++
      if (s.hasMonomial) survMono++
    }
    for (const s of tr.prunedSplits) {
      totalWasteSplit++
      wasteSplit[s.kind]++
      if (s.constBucket === 0) wasteConst0++
      if (s.constBucket === 1) wasteConst1++
      if (s.constBucket === 3) wasteLargeConst++
      if (s.hasTermCol) wasteTermCol++
      if (s.hasMonomial) wasteMono++
    }
    for (const g of tr.survivingCutDivisors) survCuts.set(g, (survCuts.get(g) ?? 0) + 1)
    for (const g of tr.prunedCutDivisors) wasteCuts.set(g, (wasteCuts.get(g) ?? 0) + 1)
  }

  const shapeWeights = Object.fromEntries(
    COMPARISON_SHAPES.map(k => [
      k,
      clampInt(
        DEFAULT_PROOF_REFLEX_TABLE.shapeWeights[k] * 0.35 +
          smoothedLogOdds(survShape[k], totalSurvCand, wasteShape[k], totalWasteCand, alpha) * 12,
        -24,
        24,
      ),
    ]),
  ) as Record<ComparisonShape, number>

  const keyArityWeights = Object.fromEntries(
    KEY_ARITY_BUCKETS.map(k => [
      k,
      clampInt(
        DEFAULT_PROOF_REFLEX_TABLE.keyArityWeights[k] * 0.35 +
          smoothedLogOdds(survArity[k], totalSurvCand, wasteArity[k], totalWasteCand, alpha) * 8,
        -14,
        14,
      ),
    ]),
  ) as Record<KeyArityBucket, number>

  const guardWeights = Object.fromEntries(
    GUARD_TEMPLATES.map(k => [
      k,
      clampInt(
        DEFAULT_PROOF_REFLEX_TABLE.guardWeights[k] * 0.35 +
          smoothedLogOdds(survGuard[k], totalSurvCand, wasteGuard[k], totalWasteCand, alpha) * 10,
        -16,
        16,
      ),
    ]),
  ) as Record<GuardTemplate, number>

  const cutDivisorWeights: Record<string, number> = {}
  const allDivs = [...new Set([...survCuts.keys(), ...wasteCuts.keys()])].sort((a, b) => a - b)
  const totalSurvCuts = [...survCuts.values()].reduce((a, b) => a + b, 0)
  const totalWasteCuts = [...wasteCuts.values()].reduce((a, b) => a + b, 0)
  for (const g of allDivs.slice(0, 8)) {
    const s = survCuts.get(g) ?? 0
    const w = wasteCuts.get(g) ?? 0
    const lo = smoothedLogOdds(s, totalSurvCuts, w, totalWasteCuts, alpha)
    const weight = clampInt(lo * 8 + (s > 0 ? 4 : 0), -12, 16)
    if (weight !== 0) cutDivisorWeights[String(g)] = weight
  }
  if (Object.keys(cutDivisorWeights).length === 0) {
    cutDivisorWeights['2'] = 8
    cutDivisorWeights['4'] = 4
  }

  // Split kind weights are non-negative integers in [0, 32] (higher = higher initial CDCL priority).
  const splitKindWeights = Object.fromEntries(
    SPLIT_ATOM_KINDS.map(k => {
      // Combine survival frequency share AND survival-vs-pruned log-odds so frequent surviving split shapes stay prioritized.
      const freqRate = totalSurvSplit > 0 ? (survSplit[k] + 0.5) / (totalSurvSplit + SPLIT_ATOM_KINDS.length * 0.5) : 0.1
      const contrast = totalWasteSplit > 0
        ? smoothedLogOdds(survSplit[k], totalSurvSplit, wasteSplit[k], totalWasteSplit, alpha)
        : 0
      const prior = DEFAULT_PROOF_REFLEX_TABLE.splitKindWeights[k]
      const raw = prior * 0.4 + Math.min(18, freqRate * 60) + contrast * 6
      return [k, clampInt(raw, 0, 32)]
    }),
  ) as Record<SplitAtomKind, number>

  const candidateTuning: CandidateTuning = {
    unitCoefBonus: clampInt(4 + smoothedLogOdds(survUnit, totalSurvCand, wasteUnit, totalWasteCand, alpha) * 4, 0, 12),
    paramBoundBonus: clampInt(3 + smoothedLogOdds(survParam, totalSurvCand, wasteParam, totalWasteCand, alpha) * 4, 0, 10),
    mirrorPairBonus: DEFAULT_PROOF_REFLEX_TABLE.candidateTuning.mirrorPairBonus,
    termPenaltyPerExtra: DEFAULT_PROOF_REFLEX_TABLE.candidateTuning.termPenaltyPerExtra,
    cubeLen2Bonus: clampInt(6 + smoothedLogOdds(survCube2, totalSurvCand, wasteCube2, totalWasteCand, alpha) * 4, 0, 14),
    cubeLen3Penalty: clampInt(3 - smoothedLogOdds(survCube3, totalSurvCand, wasteCube3, totalWasteCand, alpha) * 4, 0, 12),
  }

  const splitTuning: SplitTuning = {
    constZeroBonus: clampInt(4 + smoothedLogOdds(survConst0, totalSurvSplit, wasteConst0, totalWasteSplit, alpha) * 4, 0, 10),
    constOneBonus: clampInt(3 + smoothedLogOdds(survConst1, totalSurvSplit, wasteConst1, totalWasteSplit, alpha) * 4, 0, 8),
    largeConstPenalty: clampInt(4 - smoothedLogOdds(survLargeConst, totalSurvSplit, wasteLargeConst, totalWasteSplit, alpha) * 4, 0, 10),
    termColPenalty: clampInt(4 - smoothedLogOdds(survTermCol, totalSurvSplit, wasteTermCol, totalWasteSplit, alpha) * 4, 0, 10),
    monomialPenalty: clampInt(8 - smoothedLogOdds(survMono, totalSurvSplit, wasteMono, totalWasteSplit, alpha) * 4, 0, 14),
  }

  return {
    schema: PROOF_REFLEX_SCHEMA,
    version: opts.version ?? 'reflex-distilled',
    enabled: true,
    candidateScale,
    candidateCap,
    splitMaxInitAct,
    shapeWeights,
    keyArityWeights,
    guardWeights,
    cutDivisorWeights,
    candidateTuning,
    splitKindWeights,
    splitTuning,
    provenance: {
      ...(opts.fitSplitSha256 ? {fitSplitSha256: opts.fitSplitSha256} : {}),
      tracesUsed: traces.length,
      survivingHelpers: totalSurvCand,
      wastedCandidates: totalWasteCand,
      survivingSplits: totalSurvSplit,
      prunedSplits: totalWasteSplit,
    },
  }
}

// --- Active Table Resolution & Validation ---------------------------------------------------------------------------

function finiteNum(v: unknown, fallback: number, lo: number, hi: number): number {
  const n = typeof v === 'number' && Number.isFinite(v) ? v : fallback
  return Math.max(lo, Math.min(hi, n))
}

export function parseProofReflexTable(raw: unknown): ProofReflexTable {
  const obj = (typeof raw === 'string' ? JSON.parse(raw) : raw) as Record<string, unknown>
  if (!obj || typeof obj !== 'object') throw new Error('ProofReflexTable must be a JSON object')
  if (obj.schema !== PROOF_REFLEX_SCHEMA) {
    throw new Error(`unsupported ProofReflexTable schema: ${String(obj.schema)}`)
  }
  const base = DEFAULT_PROOF_REFLEX_TABLE
  const readMap = <K extends string>(
    keys: readonly K[],
    src: unknown,
    def: Readonly<Record<K, number>>,
    lo: number,
    hi: number,
  ): Record<K, number> => {
    const rec = (src && typeof src === 'object' ? src : {}) as Record<string, unknown>
    const out = {} as Record<K, number>
    for (const k of keys) out[k] = finiteNum(rec[k], def[k], lo, hi)
    return out
  }
  const rawCuts = (obj.cutDivisorWeights && typeof obj.cutDivisorWeights === 'object'
    ? obj.cutDivisorWeights
    : {}) as Record<string, unknown>
  const cutDivisorWeights: Record<string, number> = {}
  for (const [k, v] of Object.entries(rawCuts)) {
    const d = Number(k)
    if (Number.isInteger(d) && d >= 2 && typeof v === 'number' && Number.isFinite(v)) {
      cutDivisorWeights[String(d)] = Math.max(-20, Math.min(20, Math.round(v)))
    }
  }
  const ct = (obj.candidateTuning && typeof obj.candidateTuning === 'object'
    ? obj.candidateTuning
    : {}) as Record<string, unknown>
  const st = (obj.splitTuning && typeof obj.splitTuning === 'object'
    ? obj.splitTuning
    : {}) as Record<string, unknown>
  const round3 = (v: number) => Math.round(v * 1000) / 1000
  let protocolTuning: ProtocolTuning | undefined
  if (obj.protocolTuning && typeof obj.protocolTuning === 'object') {
    const pt = obj.protocolTuning as Record<string, unknown>
    const dpt = DEFAULT_PROTOCOL_TUNING
    protocolTuning = {
      houdiniMultiKeyShare: round3(finiteNum(pt.houdiniMultiKeyShare, dpt.houdiniMultiKeyShare, 0.01, 0.35)),
      engineJoinShare: round3(finiteNum(pt.engineJoinShare, dpt.engineJoinShare, 0.05, 0.75)),
      joinMaxVacuousDrops: Math.round(finiteNum(pt.joinMaxVacuousDrops, dpt.joinMaxVacuousDrops, 0, 32)),
      tdQueryRatio: round3(finiteNum(pt.tdQueryRatio, dpt.tdQueryRatio, 0.04, 0.5)),
      tdMaxPool: Math.round(finiteNum(pt.tdMaxPool, dpt.tdMaxPool, 24, 160)),
      cdclTierMargin: round3(finiteNum(pt.cdclTierMargin, dpt.cdclTierMargin, 0.05, 0.9)),
      cubeNearCallerBonus: Math.round(finiteNum(pt.cubeNearCallerBonus, dpt.cubeNearCallerBonus, 0, 20)),
      cubeMapReadBonus: Math.round(finiteNum(pt.cubeMapReadBonus, dpt.cubeMapReadBonus, 0, 20)),
    }
  }

  const parsed: ProofReflexTable = {
    schema: PROOF_REFLEX_SCHEMA,
    version: typeof obj.version === 'string' && obj.version.length ? obj.version : 'custom',
    enabled: obj.enabled !== false,
    candidateScale: finiteNum(obj.candidateScale, base.candidateScale, 0, 5),
    candidateCap: finiteNum(obj.candidateCap, base.candidateCap, 0, 200),
    splitMaxInitAct: finiteNum(obj.splitMaxInitAct, base.splitMaxInitAct, 0, 0.49),
    shapeWeights: readMap(COMPARISON_SHAPES, obj.shapeWeights, base.shapeWeights, -40, 40),
    keyArityWeights: readMap(KEY_ARITY_BUCKETS, obj.keyArityWeights, base.keyArityWeights, -25, 25),
    guardWeights: readMap(GUARD_TEMPLATES, obj.guardWeights, base.guardWeights, -25, 25),
    cutDivisorWeights,
    candidateTuning: {
      unitCoefBonus: finiteNum(ct.unitCoefBonus, base.candidateTuning.unitCoefBonus, -20, 20),
      paramBoundBonus: finiteNum(ct.paramBoundBonus, base.candidateTuning.paramBoundBonus, -20, 20),
      mirrorPairBonus: finiteNum(ct.mirrorPairBonus, base.candidateTuning.mirrorPairBonus, -20, 20),
      termPenaltyPerExtra: finiteNum(ct.termPenaltyPerExtra, base.candidateTuning.termPenaltyPerExtra, 0, 20),
      cubeLen2Bonus: finiteNum(ct.cubeLen2Bonus, base.candidateTuning.cubeLen2Bonus, -20, 20),
      cubeLen3Penalty: finiteNum(ct.cubeLen3Penalty, base.candidateTuning.cubeLen3Penalty, -20, 20),
    },
    splitKindWeights: readMap(SPLIT_ATOM_KINDS, obj.splitKindWeights, base.splitKindWeights, 0, 64),
    splitTuning: {
      constZeroBonus: finiteNum(st.constZeroBonus, base.splitTuning.constZeroBonus, -20, 20),
      constOneBonus: finiteNum(st.constOneBonus, base.splitTuning.constOneBonus, -20, 20),
      largeConstPenalty: finiteNum(st.largeConstPenalty, base.splitTuning.largeConstPenalty, -20, 20),
      termColPenalty: finiteNum(st.termColPenalty, base.splitTuning.termColPenalty, -20, 20),
      monomialPenalty: finiteNum(st.monomialPenalty, base.splitTuning.monomialPenalty, -20, 20),
    },
    ...(protocolTuning ? {protocolTuning} : {}),
  }
  return parsed
}

function initialTableFromEnv(): ProofReflexTable {
  if (env.GDP_PROOF_REFLEX === '0') return BASELINE_PROOF_REFLEX_TABLE
  const raw = env.GDP_PROOF_REFLEX_TABLE
  if (raw && raw.trim().startsWith('{')) {
    return parseProofReflexTable(raw)
  }
  return DEFAULT_PROOF_REFLEX_TABLE
}

let activeTable: ProofReflexTable = initialTableFromEnv()

export function getActiveProofReflexTable(): ProofReflexTable {
  if (env.GDP_PROOF_REFLEX === '0') return BASELINE_PROOF_REFLEX_TABLE
  return activeTable
}

export function setProofReflexTable(table: ProofReflexTable): void {
  activeTable = table
}

export function withProofReflexTable<T>(table: ProofReflexTable, fn: () => T): T {
  const prev = activeTable
  const prevEnv = env.GDP_PROOF_REFLEX
  activeTable = table
  if (table.enabled && prevEnv === '0') env.GDP_PROOF_REFLEX = '1'
  try {
    return fn()
  } finally {
    activeTable = prev
    if (prevEnv === undefined) delete env.GDP_PROOF_REFLEX
    else env.GDP_PROOF_REFLEX = prevEnv
  }
}

// --- Zero-Token Deterministic Scoring Functions ---------------------------------------------------------------------

/** Scores candidate features into a bounded bonus/penalty `[-candidateCap, +candidateCap]` (higher = higher priority). */
export function scoreCandidateFeatures(
  feat: CandidateFeatures,
  table: ProofReflexTable = getActiveProofReflexTable(),
): number {
  if (!table.enabled || table.candidateScale <= 0 || table.candidateCap <= 0) return 0
  let s =
    table.shapeWeights[feat.shape] +
    table.keyArityWeights[feat.keyArity] +
    table.guardWeights[feat.guard]

  if (feat.maxAbsCoef <= 1) s += table.candidateTuning.unitCoefBonus
  if (feat.hasParam) s += table.candidateTuning.paramBoundBonus
  if (feat.termCount > 2) s -= (feat.termCount - 2) * table.candidateTuning.termPenaltyPerExtra
  if (feat.cubeLen === 2) s += table.candidateTuning.cubeLen2Bonus
  else if (feat.cubeLen !== undefined && feat.cubeLen >= 3) s -= table.candidateTuning.cubeLen3Penalty
  if (feat.cutDivisor !== undefined) {
    s += table.cutDivisorWeights[String(feat.cutDivisor)] ?? 0
  }
  const scaled = Math.round(s * table.candidateScale)
  return Math.max(-table.candidateCap, Math.min(table.candidateCap, scaled))
}

/** Scores a `Law` candidate directly. */
export function scoreLawCandidate(
  law: Law,
  machine?: Machine,
  table: ProofReflexTable = getActiveProofReflexTable(),
): number {
  if (!table.enabled || table.candidateScale <= 0 || table.candidateCap <= 0) return 0
  return scoreCandidateFeatures(extractLawCandidateFeatures(law, machine), table)
}

export function getProtocolTuning(table: ProofReflexTable = getActiveProofReflexTable()): ProtocolTuning {
  if (!table.enabled || !table.protocolTuning) return DEFAULT_PROTOCOL_TUNING
  return table.protocolTuning
}

/** Scores a relational/protocol cube candidate for `core/infer.ts`'s `blockers` and `relevant` tie-breaking. */
export function scoreCubeCandidate(
  cubeLen: number,
  keyArity: number,
  hasMapRead: boolean,
  nearCaller: boolean,
  table: ProofReflexTable = getActiveProofReflexTable(),
): number {
  if (!table.enabled || table.candidateScale <= 0 || table.candidateCap <= 0) return 0
  const pt = getProtocolTuning(table)
  let s =
    table.shapeWeights.relational_cube +
    table.keyArityWeights[keyArityBucketOf(keyArity)] +
    table.guardWeights.none
  if (cubeLen <= 2) s += table.candidateTuning.cubeLen2Bonus
  else s -= (cubeLen - 2) * table.candidateTuning.cubeLen3Penalty
  if (hasMapRead) s += pt.cubeMapReadBonus
  if (nearCaller) s += pt.cubeNearCallerBonus
  const scaled = Math.round(s * table.candidateScale)
  return Math.max(-table.candidateCap, Math.min(table.candidateCap, scaled))
}

/**
 * Computes a tiny bounded initial VSIDS activity in `[0, table.splitMaxInitAct]` for a newly registered
 * CDCL atom in `kernel/cdcl.ts`. Because `splitMaxInitAct < 0.5 < inc = 1.0`, this steers initial split
 * choices before conflicts accumulate without overriding VSIDS conflict-driven activity once search runs.
 */
export function scoreSplitAtom(
  lin: Lin,
  terms?: readonly [string, number][],
  hasTermCol?: boolean,
  isPair = false,
  table: ProofReflexTable = getActiveProofReflexTable(),
): number {
  if (!table.enabled || table.splitMaxInitAct <= 0) return 0
  const feat = classifySplitAtom(lin, terms, hasTermCol, isPair)
  let raw = table.splitKindWeights[feat.kind]
  if (feat.constBucket === 0) raw += table.splitTuning.constZeroBonus
  else if (feat.constBucket === 1) raw += table.splitTuning.constOneBonus
  else if (feat.constBucket === 3) raw -= table.splitTuning.largeConstPenalty
  if (feat.hasTermCol) raw -= table.splitTuning.termColPenalty
  if (feat.hasMonomial) raw -= table.splitTuning.monomialPenalty
  if (raw <= 0) return 0
  // Normalize over fixed denominator 40 so scores stay deterministic and strictly in [0, splitMaxInitAct].
  const norm = Math.min(1, raw / 40)
  return Math.round(norm * table.splitMaxInitAct * 10_000) / 10_000
}
