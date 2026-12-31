// Trusted DAG / lemma-indexed certificate checker (1:1 TypeScript twin of lean-kernel/DagCert.lean).
//
// Zero solver imports: only `core/check.ts`, `core/meter.ts`, and `kernel/kernel.ts` are read at runtime.
// A `DagCert` is a topologically ordered list of nodes checked in a single linear pass:
//   - `leaf`: asserts a nogood clause `lits` (non-constant signed linear atoms) refuted by a Cert derivation
//     over `withProducts(leafConstraints(goal, root ++ lits), products, squares)`.
//   - `res`: resolves two strictly earlier nodes `yes < i` and `no < i` on a non-constant linear `pivot`,
//     checking `(pivot, true) ∈ C_yes` and `(pivot, false) ∈ C_no`, deriving
//     `(C_yes \ {(pivot, true)}) ∪ (C_no \ {(pivot, false)})` without collapsing opposite polarities.
// Accepted iff every node replays cleanly and the final node derives the empty clause `[]`.
import {checkRefutation} from '../core/check.ts'
import {observeCheckStep, observeTableCells} from '../core/meter.ts'
import type {Lin, Step} from '../core/solver.ts'
import {type Goal, type Path, type Tree, canon, leafConstraints, withProducts} from './kernel.ts'

export type DagLit = {lin: Lin, holds: boolean}

export type DagCertNode =
  | {kind: 'leaf', lits: DagLit[], leaf: Step[], products?: [number, number][], squares?: Lin[]}
  | {kind: 'res', yes: number, no: number, pivot: Lin}

export type DagCert = {nodes: DagCertNode[]}

export const DAG_CERT_FORMAT = 'gdp-wired/dag-cert'
export const DAG_CERT_VERSION = '1.0'

function isPlainObject(x: unknown): x is Record<string, unknown> {
  if (!x || typeof x !== 'object' || Array.isArray(x)) return false
  const proto: unknown = Object.getPrototypeOf(x)
  return proto === Object.prototype || proto === null
}

function isSafeLin(x: unknown): x is Lin {
  if (!isPlainObject(x)) return false
  for (const key of Object.keys(x)) {
    observeTableCells(key.length + 1)
    const c = x[key]
    if (typeof c !== 'number' || !Number.isSafeInteger(c)) return false
  }
  return true
}

// A valid non-constant literal linear form: every coefficient is a safe integer, its negation and
// `1 - const` stay safe integers (so `flip(lin) = 1 - lin` never rounds), and at least one variable
// has a nonzero coefficient (matching Lean's `!allZero l.coefs`).
function isValidLitLin(x: unknown): x is Lin {
  if (!isSafeLin(x)) return false
  let hasVar = false
  let c1 = 0
  for (const key of Object.keys(x)) {
    const c = x[key]!
    if (!Number.isSafeInteger(-c)) return false
    if (key === '1') c1 = c
    else if (c !== 0) hasVar = true
  }
  return hasVar && Number.isSafeInteger(1 - c1)
}

// Clean null-prototype copy with zero coefficients stripped.
function normalizeLin(lin: Lin): Lin {
  const out: Lin = Object.create(null)
  for (const key of Object.keys(lin)) {
    const c = lin[key]!
    if (c !== 0) out[key] = c
  }
  return out
}

// Canonical signed literal key matching Lean's `sameLit`:
//   (l, holds) ~ (l', holds) when l == l' on nonzero entries,
//   (l, holds) ~ (1 - l, !holds) over the integers.
// Returns `+<atom>` or `-<atom>` so opposite polarities of the same atom never collide.
export function dagLitKey(lin: Lin, holds: boolean): string {
  observeTableCells()
  const keys = Object.keys(lin).filter(k => lin[k] !== 0)
  keys.sort()
  const aParts: string[] = []
  for (let i = 0; i < keys.length; i++) {
    const key = keys[i]!
    observeTableCells(key.length + 1)
    aParts.push(`${key}:${lin[key]}`)
  }
  const a = aParts.join(',')

  const flipKeys = keys.includes('1') ? keys : [...keys, '1'].sort()
  const bParts: string[] = []
  for (let i = 0; i < flipKeys.length; i++) {
    const key = flipKeys[i]!
    observeTableCells(key.length + 1)
    const c = key === '1' ? 1 - (lin['1'] ?? 0) : -lin[key]!
    if (c !== 0) bParts.push(`${key}:${c}`)
  }
  const b = bParts.join(',')

  const flipped = b < a
  const atom = flipped ? b : a
  const normHolds = flipped ? !holds : holds
  return `${normHolds ? '+' : '-'}${atom}`
}

// Builds `root ++ lits` preserving Lean's list semantics (every atom emitted as a row, first-wins lookup).
function buildLeafPath(root: Path, lits: DagLit[]): Path {
  const out: Path = new Map()
  let dup = 0
  for (const a of root.values()) {
    const id = canon(a.lin)
    out.set(out.has(id) ? `@${dup++}` : id, a)
  }
  for (let i = 0; i < lits.length; i++) {
    const lit = lits[i]!
    const norm = normalizeLin(lit.lin)
    const id = canon(norm)
    out.set(out.has(id) ? `@${dup++}` : id, {lin: norm, holds: lit.holds})
  }
  return out
}

function validStepsShape(steps: unknown): steps is Step[] {
  if (!Array.isArray(steps)) return false
  for (let i = 0; i < steps.length; i++) {
    const s = steps[i]
    if (!isPlainObject(s)) return false
    if (s.kind === 'input') {
      if (typeof s.index !== 'number' || !Number.isInteger(s.index) || s.index < 0) return false
    } else if (s.kind === 'combine') {
      if (typeof s.a !== 'number' || !Number.isInteger(s.a) || s.a < 0) return false
      if (typeof s.b !== 'number' || !Number.isInteger(s.b) || s.b < 0) return false
      if (typeof s.ma !== 'number' || !Number.isSafeInteger(s.ma) || s.ma <= 0) return false
      if (typeof s.mb !== 'number' || !Number.isSafeInteger(s.mb) || s.mb <= 0) return false
    } else if (s.kind === 'cut') {
      if (typeof s.of !== 'number' || !Number.isInteger(s.of) || s.of < 0) return false
      if (typeof s.g !== 'number' || !Number.isSafeInteger(s.g) || s.g <= 0) return false
    } else {
      return false
    }
  }
  return true
}

function validProducts(products: unknown, baseLen: number): products is [number, number][] {
  if (!Array.isArray(products)) return false
  for (let i = 0; i < products.length; i++) {
    const pair = products[i]
    if (!Array.isArray(pair) || pair.length !== 2) return false
    const a = pair[0], b = pair[1]
    const limit = baseLen + i
    if (typeof a !== 'number' || !Number.isInteger(a) || a < 0 || a >= limit) return false
    if (typeof b !== 'number' || !Number.isInteger(b) || b < 0 || b >= limit) return false
  }
  return true
}

function validSquares(squares: unknown): squares is Lin[] {
  if (!Array.isArray(squares)) return false
  for (let i = 0; i < squares.length; i++) {
    if (!isSafeLin(squares[i])) return false
  }
  return true
}

/**
 * Verifies a `DagCert` against `goal` below `root` in a single linear pass over `cert.nodes`.
 * Mirror of `Kern.checkDag` in `lean-kernel/DagCert.lean`. Fail-closed on any malformed input.
 */
export function checkDagCert(goal: Goal, cert: DagCert, root: Path = new Map()): boolean {
  try {
    if (!isPlainObject(cert) || !Array.isArray(cert.nodes) || cert.nodes.length === 0) return false
    if (!(root instanceof Map)) return false

    const derived: Set<string>[] = []
    for (let i = 0; i < cert.nodes.length; i++) {
      observeCheckStep()
      const node = cert.nodes[i]
      if (!isPlainObject(node)) return false

      if (node.kind === 'leaf') {
        if (!Array.isArray(node.lits) || !validStepsShape(node.leaf)) return false
        if (node.squares !== undefined && !validSquares(node.squares)) return false

        const cleanLits: DagLit[] = []
        const clause = new Set<string>()
        for (let j = 0; j < node.lits.length; j++) {
          const lit = node.lits[j]
          if (!isPlainObject(lit) || typeof lit.holds !== 'boolean' || !isValidLitLin(lit.lin)) return false
          cleanLits.push({lin: lit.lin, holds: lit.holds})
          clause.add(dagLitKey(lit.lin, lit.holds))
        }

        const leafPath = buildLeafPath(root, cleanLits)
        const baseRows = leafConstraints(goal, leafPath)
        const squares = node.squares ? node.squares.map(normalizeLin) : []
        const products = node.products ?? []
        if (node.products !== undefined && !validProducts(products, baseRows.length + squares.length)) return false

        const rows = withProducts(baseRows, products, squares)
        if (!checkRefutation(rows, node.leaf, true)) return false
        derived.push(clause)
      } else if (node.kind === 'res') {
        if (typeof node.yes !== 'number' || !Number.isInteger(node.yes) || node.yes < 0 || node.yes >= i) return false
        if (typeof node.no !== 'number' || !Number.isInteger(node.no) || node.no < 0 || node.no >= i) return false
        if (!isValidLitLin(node.pivot)) return false

        const cy = derived[node.yes]!
        const cn = derived[node.no]!
        const yesKey = dagLitKey(node.pivot, true)
        const noKey = dagLitKey(node.pivot, false)
        if (!cy.has(yesKey) || !cn.has(noKey)) return false

        const cres = new Set<string>()
        for (const k of cy) if (k !== yesKey) cres.add(k)
        for (const k of cn) if (k !== noKey) cres.add(k)
        derived.push(cres)
      } else {
        return false
      }
    }

    return derived[derived.length - 1]!.size === 0
  } catch {
    return false
  }
}

/** Top-level DAG certificate checker from an empty root path (mirror of `Kern.checkDagGoal`). */
export function checkDagGoal(goal: Goal, cert: DagCert): boolean {
  return checkDagCert(goal, cert, new Map())
}

/** Converts any ordinary kernel split `Tree` into an equivalent linear-size `DagCert`. */
export function treeToDagCert(tree: Tree): DagCert {
  const nodes: DagCertNode[] = []
  const path: DagLit[] = []
  const go = (t: Tree): number => {
    if ('leaf' in t) {
      const idx = nodes.length
      nodes.push({
        kind: 'leaf',
        lits: path.map(lit => ({lin: lit.lin, holds: lit.holds})),
        leaf: t.leaf,
        ...(t.products ? {products: t.products} : {}),
        ...(t.squares ? {squares: t.squares} : {}),
      })
      return idx
    }
    path.push({lin: t.split, holds: true})
    const yes = go(t.yes)
    path.pop()
    path.push({lin: t.split, holds: false})
    const no = go(t.no)
    path.pop()
    const idx = nodes.length
    nodes.push({kind: 'res', yes, no, pivot: t.split})
    return idx
  }
  go(tree)
  return {nodes}
}

// --- Canonical JSON interchange with `sameJson` round-trip guard ----------------------------------------------------

function sameJson(a: unknown, b: unknown): boolean {
  if (Object.is(a, b)) return true
  if (typeof a !== typeof b || a === null || b === null || typeof a !== 'object') return false
  if (Array.isArray(a) || Array.isArray(b)) {
    if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false
    for (let i = 0; i < a.length; i++) if (!sameJson(a[i], b[i])) return false
    return true
  }
  const ao = a as Record<string, unknown>, bo = b as Record<string, unknown>
  const ak = Object.keys(ao), bk = Object.keys(bo)
  if (ak.length !== bk.length) return false
  for (let i = 0; i < ak.length; i++) {
    const k = ak[i]!
    if (!Object.prototype.hasOwnProperty.call(bo, k) || !sameJson(ao[k], bo[k])) return false
  }
  return true
}

function encodeLinJson(lin: Lin): Record<string, number> {
  const out: Record<string, number> = Object.create(null)
  for (const key of Object.keys(lin)) {
    const c = lin[key]!
    if (c !== 0) out[key] = c
  }
  return out
}

function encodeStepJson(step: Step): Record<string, unknown> {
  if (step.kind === 'input') return {kind: 'input', index: step.index}
  if (step.kind === 'combine') return {kind: 'combine', a: step.a, b: step.b, ma: step.ma, mb: step.mb}
  return {kind: 'cut', of: step.of, g: step.g}
}

function encodeDagCertValue(cert: DagCert): Record<string, unknown> {
  return {
    format: DAG_CERT_FORMAT,
    version: DAG_CERT_VERSION,
    nodes: cert.nodes.map(nd => {
      if (nd.kind === 'res') return {kind: 'res', yes: nd.yes, no: nd.no, pivot: encodeLinJson(nd.pivot)}
      const out: Record<string, unknown> = {
        kind: 'leaf',
        lits: nd.lits.map(lit => ({lin: encodeLinJson(lit.lin), holds: lit.holds})),
        leaf: nd.leaf.map(encodeStepJson),
      }
      if (nd.products && nd.products.length > 0) out.products = nd.products.map(([a, b]) => [a, b])
      if (nd.squares && nd.squares.length > 0) out.squares = nd.squares.map(encodeLinJson)
      return out
    }),
  }
}

function exactKeys(o: Record<string, unknown>, allowed: readonly string[]): boolean {
  for (const k of Object.keys(o)) if (!allowed.includes(k)) return false
  return true
}

function decodeLinJson(raw: unknown): Lin | undefined {
  if (!isPlainObject(raw)) return undefined
  const out: Lin = Object.create(null)
  for (const k of Object.keys(raw)) {
    const v = raw[k]
    if (typeof v !== 'number' || !Number.isSafeInteger(v) || Object.is(v, -0)) return undefined
    out[k] = v
  }
  return out
}

function decodeStepJson(raw: unknown): Step | undefined {
  if (!isPlainObject(raw)) return undefined
  if (raw.kind === 'input') {
    if (!exactKeys(raw, ['kind', 'index'])) return undefined
    if (typeof raw.index !== 'number' || !Number.isInteger(raw.index) || raw.index < 0 || Object.is(raw.index, -0)) return undefined
    return {kind: 'input', index: raw.index}
  }
  if (raw.kind === 'combine') {
    if (!exactKeys(raw, ['kind', 'a', 'b', 'ma', 'mb'])) return undefined
    for (const f of ['a', 'b', 'ma', 'mb'] as const) {
      const v = raw[f]
      if (typeof v !== 'number' || !Number.isSafeInteger(v) || Object.is(v, -0)) return undefined
    }
    const a = raw.a as number, b = raw.b as number, ma = raw.ma as number, mb = raw.mb as number
    if (a < 0 || b < 0 || ma <= 0 || mb <= 0) return undefined
    return {kind: 'combine', a, b, ma, mb}
  }
  if (raw.kind === 'cut') {
    if (!exactKeys(raw, ['kind', 'of', 'g'])) return undefined
    const of = raw.of, g = raw.g
    if (typeof of !== 'number' || !Number.isInteger(of) || of < 0 || Object.is(of, -0)) return undefined
    if (typeof g !== 'number' || !Number.isSafeInteger(g) || g <= 0 || Object.is(g, -0)) return undefined
    return {kind: 'cut', of, g}
  }
  return undefined
}

function decodeDagCertValue(raw: unknown): DagCert | undefined {
  if (!isPlainObject(raw) || !exactKeys(raw, ['format', 'version', 'nodes'])) return undefined
  if (raw.format !== DAG_CERT_FORMAT || raw.version !== DAG_CERT_VERSION) return undefined
  if (!Array.isArray(raw.nodes)) return undefined

  const nodes: DagCertNode[] = []
  for (let i = 0; i < raw.nodes.length; i++) {
    const nd = raw.nodes[i]
    if (!isPlainObject(nd)) return undefined
    if (nd.kind === 'res') {
      if (!exactKeys(nd, ['kind', 'yes', 'no', 'pivot'])) return undefined
      if (typeof nd.yes !== 'number' || !Number.isInteger(nd.yes) || nd.yes < 0 || Object.is(nd.yes, -0)) return undefined
      if (typeof nd.no !== 'number' || !Number.isInteger(nd.no) || nd.no < 0 || Object.is(nd.no, -0)) return undefined
      const pivot = decodeLinJson(nd.pivot)
      if (!pivot) return undefined
      nodes.push({kind: 'res', yes: nd.yes, no: nd.no, pivot})
    } else if (nd.kind === 'leaf') {
      if (!exactKeys(nd, ['kind', 'lits', 'leaf', 'products', 'squares'])) return undefined
      if (!Array.isArray(nd.lits) || !Array.isArray(nd.leaf)) return undefined
      const lits: DagLit[] = []
      for (let j = 0; j < nd.lits.length; j++) {
        const l = nd.lits[j]
        if (!isPlainObject(l) || !exactKeys(l, ['lin', 'holds']) || typeof l.holds !== 'boolean') return undefined
        const lin = decodeLinJson(l.lin)
        if (!lin) return undefined
        lits.push({lin, holds: l.holds})
      }
      const leaf: Step[] = []
      for (let j = 0; j < nd.leaf.length; j++) {
        const st = decodeStepJson(nd.leaf[j])
        if (!st) return undefined
        leaf.push(st)
      }
      let products: [number, number][] | undefined
      if (nd.products !== undefined) {
        if (!Array.isArray(nd.products)) return undefined
        products = []
        for (let j = 0; j < nd.products.length; j++) {
          const pair = nd.products[j]
          if (!Array.isArray(pair) || pair.length !== 2) return undefined
          const a = pair[0], b = pair[1]
          if (typeof a !== 'number' || !Number.isInteger(a) || a < 0 || Object.is(a, -0)) return undefined
          if (typeof b !== 'number' || !Number.isInteger(b) || b < 0 || Object.is(b, -0)) return undefined
          products.push([a, b])
        }
      }
      let squares: Lin[] | undefined
      if (nd.squares !== undefined) {
        if (!Array.isArray(nd.squares)) return undefined
        squares = []
        for (let j = 0; j < nd.squares.length; j++) {
          const sq = decodeLinJson(nd.squares[j])
          if (!sq) return undefined
          squares.push(sq)
        }
      }
      nodes.push({
        kind: 'leaf',
        lits,
        leaf,
        ...(products && products.length > 0 ? {products} : {}),
        ...(squares && squares.length > 0 ? {squares} : {}),
      })
    } else {
      return undefined
    }
  }
  return {nodes}
}

export function encodeDagCertJson(cert: DagCert): string {
  return JSON.stringify(encodeDagCertValue(cert))
}

/**
 * Decodes a canonical `DagCert` JSON document with a `sameJson` round-trip guard:
 * rejects any document whose re-encoded canonical JSON does not match the parsed input exactly.
 */
export function decodeDagCertJson(text: string): DagCert | undefined {
  let raw: unknown
  try { raw = JSON.parse(text) } catch { return undefined }
  const cert = decodeDagCertValue(raw)
  if (!cert) return undefined
  const roundTripped = encodeDagCertValue(cert)
  return sameJson(raw, roundTripped) ? cert : undefined
}

export function checkDagCertJson(goal: Goal, text: string, root: Path = new Map()): boolean {
  const cert = decodeDagCertJson(text)
  return cert !== undefined && checkDagCert(goal, cert, root)
}
