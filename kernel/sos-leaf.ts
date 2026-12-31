// Trusted SOS / S-procedure quadratic leaf checker (1:1 TypeScript twin of
// `lean-kernel/foundations/QuadraticForm.lean` and `lean-kernel/SosLeaf.lean`).
//
// Zero solver imports: only `core/check.ts`, `core/meter.ts`, type-only `core/solver.ts`,
// and `kernel/kernel.ts` are read. All polynomial arithmetic runs in exact `bigint`
// (mirroring Lean's `Int`), and every entry point is strictly fail-closed.
import {checkRefutation} from '../core/check.ts'
import {observeCheckStep, observeTableCells} from '../core/meter.ts'
import type {Lin, Step} from '../core/solver.ts'
import {type Goal, type Path, canon, factorsOf, leafConstraints, withProducts} from './kernel.ts'

export type IntLike = bigint | number
export type LinTerm = readonly [number, IntLike]
export type QuadTerm = readonly [number, number, IntLike]

export type AffineForm = {
  readonly coefs: readonly LinTerm[]
  readonly const: IntLike
}

export type QuadPoly = {
  readonly quad: readonly QuadTerm[]
  readonly lin: readonly LinTerm[]
  readonly const: IntLike
}

export type SosTerm = {
  readonly weight: IntLike
  readonly form: AffineForm
}

export type SosCert = {
  readonly scale: IntLike
  readonly terms: readonly SosTerm[]
}

export type QuadImpliesCert = {
  readonly scale: IntLike
  readonly mults: readonly IntLike[]
  readonly sos: readonly SosTerm[]
}

export type SosLeafData = {
  readonly rows?: readonly number[]
  readonly rowProds?: readonly (readonly [number, number])[]
  readonly varOrder: readonly string[]
  readonly cert: QuadImpliesCert
}

export type SosTree =
  | {readonly split: Lin, readonly yes: SosTree, readonly no: SosTree}
  | {readonly leaf: Step[], readonly products?: [number, number][], readonly squares?: Lin[]}
  | {readonly leafSos: SosLeafData}

export type BigAffineForm = {
  readonly coefs: readonly (readonly [number, bigint])[]
  readonly const: bigint
}

export type BigQuadPoly = {
  readonly quad: readonly (readonly [number, number, bigint])[]
  readonly lin: readonly (readonly [number, bigint])[]
  readonly const: bigint
}

export const NEG_ONE_POLY: QuadPoly = {quad: [], lin: [], const: -1n}

function isPlainObject(x: unknown): x is Record<string, unknown> {
  if (!x || typeof x !== 'object' || Array.isArray(x)) return false
  const proto: unknown = Object.getPrototypeOf(x)
  return proto === Object.prototype || proto === null
}

function toExactBigInt(x: unknown): bigint | undefined {
  if (typeof x === 'bigint') return x
  if (typeof x === 'number' && Number.isSafeInteger(x)) return BigInt(x)
  return undefined
}

function toVarIndex(x: unknown): number | undefined {
  if (typeof x !== 'number' || !Number.isSafeInteger(x) || x < 0) return undefined
  return x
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

function isValidSplitLin(x: unknown): x is Lin {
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

function validStepsShape(steps: unknown): steps is Step[] {
  if (!Array.isArray(steps)) return false
  for (let i = 0; i < steps.length; i++) {
    const s = steps[i]
    if (!isPlainObject(s)) return false
    if (s.kind === 'input') {
      if (typeof s.index !== 'number' || !Number.isSafeInteger(s.index) || s.index < 0) return false
    } else if (s.kind === 'combine') {
      if (typeof s.a !== 'number' || !Number.isSafeInteger(s.a) || s.a < 0) return false
      if (typeof s.b !== 'number' || !Number.isSafeInteger(s.b) || s.b < 0) return false
      if (typeof s.ma !== 'number' || !Number.isSafeInteger(s.ma) || s.ma <= 0) return false
      if (typeof s.mb !== 'number' || !Number.isSafeInteger(s.mb) || s.mb <= 0) return false
    } else if (s.kind === 'cut') {
      if (typeof s.of !== 'number' || !Number.isSafeInteger(s.of) || s.of < 0) return false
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
    if (typeof a !== 'number' || !Number.isSafeInteger(a) || a < 0 || a >= limit) return false
    if (typeof b !== 'number' || !Number.isSafeInteger(b) || b < 0 || b >= limit) return false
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

function parseAffine(f: unknown): BigAffineForm | undefined {
  if (!isPlainObject(f) || !Array.isArray(f.coefs)) return undefined
  const c0 = toExactBigInt(f.const)
  if (c0 === undefined) return undefined
  const coefs: [number, bigint][] = []
  for (let i = 0; i < f.coefs.length; i++) {
    observeTableCells()
    const item: unknown = f.coefs[i]
    if (!Array.isArray(item) || item.length !== 2) return undefined
    const idx = toVarIndex(item[0])
    const coef = toExactBigInt(item[1])
    if (idx === undefined || coef === undefined) return undefined
    coefs.push([idx, coef])
  }
  return {coefs, const: c0}
}

function parseQuadPoly(p: unknown): BigQuadPoly | undefined {
  if (!isPlainObject(p) || !Array.isArray(p.quad) || !Array.isArray(p.lin)) return undefined
  const c0 = toExactBigInt(p.const)
  if (c0 === undefined) return undefined
  const quad: [number, number, bigint][] = []
  for (let i = 0; i < p.quad.length; i++) {
    observeTableCells()
    const item: unknown = p.quad[i]
    if (!Array.isArray(item) || item.length !== 3) return undefined
    const a = toVarIndex(item[0])
    const b = toVarIndex(item[1])
    const coef = toExactBigInt(item[2])
    if (a === undefined || b === undefined || coef === undefined) return undefined
    quad.push([a, b, coef])
  }
  const lin: [number, bigint][] = []
  for (let i = 0; i < p.lin.length; i++) {
    observeTableCells()
    const item: unknown = p.lin[i]
    if (!Array.isArray(item) || item.length !== 2) return undefined
    const a = toVarIndex(item[0])
    const coef = toExactBigInt(item[1])
    if (a === undefined || coef === undefined) return undefined
    lin.push([a, coef])
  }
  return {quad, lin, const: c0}
}

type BigSosTerm = {readonly weight: bigint, readonly form: BigAffineForm}

function parseSosTerms(ts: unknown): BigSosTerm[] | undefined {
  if (!Array.isArray(ts)) return undefined
  const out: BigSosTerm[] = []
  for (let i = 0; i < ts.length; i++) {
    observeTableCells()
    const item: unknown = ts[i]
    if (!isPlainObject(item)) return undefined
    const w = toExactBigInt(item.weight)
    const form = parseAffine(item.form)
    if (w === undefined || form === undefined) return undefined
    out.push({weight: w, form})
  }
  return out
}

// Canonical upper-triangular degree-2 polynomial (sorted quad with i <= j, sorted lin, zeros dropped).
// Mirrors `GdpFoundations.QuadraticForm.canonPoly` 1:1.
export function canonBigPoly(p: BigQuadPoly): BigQuadPoly {
  const quadMap = new Map<string, [number, number, bigint]>()
  for (let k = 0; k < p.quad.length; k++) {
    observeTableCells()
    const [i0, j0, c] = p.quad[k]!
    if (c === 0n) continue
    const u = i0 <= j0 ? i0 : j0
    const v = i0 <= j0 ? j0 : i0
    const key = `${u}:${v}`
    const prev = quadMap.get(key)
    if (prev) prev[2] += c
    else quadMap.set(key, [u, v, c])
  }
  const quad: [number, number, bigint][] = []
  for (const entry of quadMap.values()) {
    if (entry[2] !== 0n) quad.push(entry)
  }
  quad.sort((a, b) => (a[0] !== b[0] ? a[0] - b[0] : a[1] - b[1]))

  const linMap = new Map<number, bigint>()
  for (let k = 0; k < p.lin.length; k++) {
    observeTableCells()
    const [i, c] = p.lin[k]!
    if (c === 0n) continue
    linMap.set(i, (linMap.get(i) ?? 0n) + c)
  }
  const lin: [number, bigint][] = []
  for (const [i, c] of linMap.entries()) {
    if (c !== 0n) lin.push([i, c])
  }
  lin.sort((a, b) => a[0] - b[0])

  return {quad, lin, const: p.const}
}

export function canonPoly(p: QuadPoly): BigQuadPoly | undefined {
  const parsed = parseQuadPoly(p)
  return parsed ? canonBigPoly(parsed) : undefined
}

export function sameCanonPoly(a: BigQuadPoly, b: BigQuadPoly): boolean {
  if (a.const !== b.const) return false
  if (a.quad.length !== b.quad.length || a.lin.length !== b.lin.length) return false
  for (let i = 0; i < a.quad.length; i++) {
    const qa = a.quad[i]!, qb = b.quad[i]!
    if (qa[0] !== qb[0] || qa[1] !== qb[1] || qa[2] !== qb[2]) return false
  }
  for (let i = 0; i < a.lin.length; i++) {
    const la = a.lin[i]!, lb = b.lin[i]!
    if (la[0] !== lb[0] || la[1] !== lb[1]) return false
  }
  return true
}

export function quadZero(): BigQuadPoly {
  return {quad: [], lin: [], const: 0n}
}

export function quadAdd(a: BigQuadPoly, b: BigQuadPoly): BigQuadPoly {
  return {
    quad: [...a.quad, ...b.quad],
    lin: [...a.lin, ...b.lin],
    const: a.const + b.const,
  }
}

export function quadScale(s: bigint, p: BigQuadPoly): BigQuadPoly {
  return {
    quad: p.quad.map(([i, j, c]) => [i, j, s * c] as const),
    lin: p.lin.map(([i, c]) => [i, s * c] as const),
    const: s * p.const,
  }
}

export function squareAffine(weight: bigint, f: BigAffineForm): BigQuadPoly {
  const quad: [number, number, bigint][] = []
  for (let a = 0; a < f.coefs.length; a++) {
    const [i, ci] = f.coefs[a]!
    for (let b = 0; b < f.coefs.length; b++) {
      const [j, cj] = f.coefs[b]!
      observeTableCells()
      quad.push([i, j, weight * ci * cj])
    }
  }
  const lin: [number, bigint][] = []
  const twoWC = 2n * weight * f.const
  for (let a = 0; a < f.coefs.length; a++) {
    const [i, ci] = f.coefs[a]!
    observeTableCells()
    lin.push([i, twoWC * ci])
  }
  return {quad, lin, const: weight * f.const * f.const}
}

export function mulAffine(f: BigAffineForm, g: BigAffineForm): BigQuadPoly {
  const quad: [number, number, bigint][] = []
  for (let a = 0; a < f.coefs.length; a++) {
    const [i, ci] = f.coefs[a]!
    for (let b = 0; b < g.coefs.length; b++) {
      const [j, cj] = g.coefs[b]!
      observeTableCells()
      quad.push([i, j, ci * cj])
    }
  }
  const lin: [number, bigint][] = []
  for (let a = 0; a < f.coefs.length; a++) {
    const [i, ci] = f.coefs[a]!
    observeTableCells()
    lin.push([i, g.const * ci])
  }
  for (let b = 0; b < g.coefs.length; b++) {
    const [j, cj] = g.coefs[b]!
    observeTableCells()
    lin.push([j, f.const * cj])
  }
  return {quad, lin, const: f.const * g.const}
}

function expandSosTerms(terms: readonly BigSosTerm[]): BigQuadPoly {
  let acc = quadZero()
  for (let i = 0; i < terms.length; i++) {
    const t = terms[i]!
    acc = quadAdd(acc, squareAffine(t.weight, t.form))
  }
  return acc
}

function combineHyps(mults: readonly bigint[], hyps: readonly BigQuadPoly[]): BigQuadPoly {
  let acc = quadZero()
  const len = Math.min(mults.length, hyps.length)
  for (let i = 0; i < len; i++) {
    const m = mults[i]!
    if (m !== 0n) acc = quadAdd(acc, quadScale(m, hyps[i]!))
  }
  return acc
}

/** Exact integer evaluation of an `AffineForm` at a valuation `x`. */
export function evalAffine(f: AffineForm, x: readonly bigint[] | ((i: number) => bigint)): bigint {
  const parsed = parseAffine(f)
  if (!parsed) throw new RangeError('evalAffine: invalid affine form')
  const lookup = typeof x === 'function' ? x : (i: number) => x[i] ?? 0n
  let total = parsed.const
  for (let i = 0; i < parsed.coefs.length; i++) {
    const [idx, c] = parsed.coefs[i]!
    total += c * lookup(idx)
  }
  return total
}

/** Exact integer evaluation of a `QuadPoly` at a valuation `x`. */
export function evalQuad(p: QuadPoly, x: readonly bigint[] | ((i: number) => bigint)): bigint {
  const parsed = parseQuadPoly(p)
  if (!parsed) throw new RangeError('evalQuad: invalid quadratic polynomial')
  const lookup = typeof x === 'function' ? x : (i: number) => x[i] ?? 0n
  let total = parsed.const
  for (let i = 0; i < parsed.quad.length; i++) {
    const [u, v, c] = parsed.quad[i]!
    total += c * lookup(u) * lookup(v)
  }
  for (let i = 0; i < parsed.lin.length; i++) {
    const [u, c] = parsed.lin[i]!
    total += c * lookup(u)
  }
  return total
}

/**
 * Trusted SOS checker proving `0 <= evalQuad(p, x)` for all `x : Nat -> Int`.
 * Exact 1:1 mirror of `GdpFoundations.QuadraticForm.checkSos` / `Kern.SosLeaf.checkIntSos`.
 */
export function checkSos(p: QuadPoly, cert: SosCert): boolean {
  try {
    observeCheckStep()
    const poly = parseQuadPoly(p)
    if (!poly || !isPlainObject(cert)) return false
    const scale = toExactBigInt(cert.scale)
    const terms = parseSosTerms(cert.terms)
    if (scale === undefined || scale < 1n || !terms) return false
    for (let i = 0; i < terms.length; i++) {
      if (terms[i]!.weight < 0n) return false
    }
    const lhs = canonBigPoly(quadScale(scale, poly))
    const rhs = canonBigPoly(expandSosTerms(terms))
    return sameCanonPoly(lhs, rhs)
  } catch {
    return false
  }
}

/**
 * Trusted S-procedure checker proving `(∀ H ∈ hyps, 0 <= H(x)) -> 0 <= goal(x)` for all `x : Nat -> Int`.
 * Exact 1:1 mirror of `GdpFoundations.QuadraticForm.checkQuadImplies` / `Kern.SosLeaf.checkIntQuadImplies`.
 */
export function checkQuadImplies(
  hyps: readonly QuadPoly[],
  goal: QuadPoly,
  cert: QuadImpliesCert,
): boolean {
  try {
    observeCheckStep()
    if (!Array.isArray(hyps) || !isPlainObject(cert) || !Array.isArray(cert.mults)) return false
    const goalPoly = parseQuadPoly(goal)
    if (!goalPoly) return false
    const scale = toExactBigInt(cert.scale)
    const sos = parseSosTerms(cert.sos)
    if (scale === undefined || scale < 1n || !sos) return false
    for (let i = 0; i < sos.length; i++) {
      if (sos[i]!.weight < 0n) return false
    }
    const mults: bigint[] = []
    for (let i = 0; i < cert.mults.length; i++) {
      const m = toExactBigInt(cert.mults[i])
      if (m === undefined || m < 0n) return false
      mults.push(m)
    }
    const parsedHyps: BigQuadPoly[] = []
    for (let i = 0; i < hyps.length; i++) {
      const hp = parseQuadPoly(hyps[i])
      if (!hp) return false
      parsedHyps.push(hp)
    }
    const lhs = canonBigPoly(quadScale(scale, goalPoly))
    const rhs = canonBigPoly(quadAdd(combineHyps(mults, parsedHyps), expandSosTerms(sos)))
    return sameCanonPoly(lhs, rhs)
  } catch {
    return false
  }
}

/**
 * Trusted SOS / S-procedure refutation checker proving `¬ ∀ H ∈ hyps, 0 <= H(x)`.
 * Exact 1:1 mirror of `Kern.SosLeaf.checkIntSosRefute`.
 */
export function checkSosRefute(hyps: readonly QuadPoly[], cert: QuadImpliesCert): boolean {
  return checkQuadImplies(hyps, NEG_ONE_POLY, cert)
}

function buildVarIndex(varOrder: unknown): Map<string, number> | undefined {
  if (!Array.isArray(varOrder)) return undefined
  const index = new Map<string, number>()
  for (let i = 0; i < varOrder.length; i++) {
    const name: unknown = varOrder[i]
    if (typeof name !== 'string' || name.length === 0 || name === '1') return undefined
    if (factorsOf(name).length === 2) return undefined
    if (index.has(name)) return undefined
    index.set(name, i)
  }
  return index
}

function linToNegQuad(lin: Lin, varIndex: ReadonlyMap<string, number>): BigQuadPoly | undefined {
  const quad: [number, number, bigint][] = []
  const linear: [number, bigint][] = []
  let constant = 0n
  for (const key of Object.keys(lin)) {
    observeTableCells(key.length + 1)
    const c = lin[key]
    if (typeof c !== 'number' || !Number.isSafeInteger(c)) return undefined
    if (c === 0) continue
    const negC = -BigInt(c)
    if (key === '1') {
      constant += negC
      continue
    }
    const fs = factorsOf(key)
    if (fs.length === 1) {
      const idx = varIndex.get(fs[0]!)
      if (idx === undefined) return undefined
      linear.push([idx, negC])
    } else if (fs.length === 2) {
      const u = varIndex.get(fs[0]!)
      const v = varIndex.get(fs[1]!)
      if (u === undefined || v === undefined) return undefined
      quad.push([u, v, negC])
    } else {
      const idx = varIndex.get(key)
      if (idx === undefined) return undefined
      linear.push([idx, negC])
    }
  }
  return {quad, lin: linear, const: constant}
}

function linToNegAffine(lin: Lin, varIndex: ReadonlyMap<string, number>): BigAffineForm | undefined {
  const coefs: [number, bigint][] = []
  let constant = 0n
  for (const key of Object.keys(lin)) {
    observeTableCells(key.length + 1)
    const c = lin[key]
    if (typeof c !== 'number' || !Number.isSafeInteger(c)) return undefined
    if (c === 0) continue
    const negC = -BigInt(c)
    if (key === '1') {
      constant += negC
      continue
    }
    const fs = factorsOf(key)
    if (fs.length !== 1) return undefined
    const idx = varIndex.get(fs[0]!)
    if (idx === undefined) return undefined
    coefs.push([idx, negC])
  }
  return {coefs, const: constant}
}

function checkLeafSos(goal: Goal, path: Path, leafSos: SosLeafData): boolean {
  if (!isPlainObject(leafSos)) return false
  const varIndex = buildVarIndex(leafSos.varOrder)
  if (!varIndex) return false

  const baseRows = leafConstraints(goal, path)
  const selectedLins: Lin[] = []
  if (leafSos.rows !== undefined) {
    if (!Array.isArray(leafSos.rows)) return false
    for (let i = 0; i < leafSos.rows.length; i++) {
      const idx: unknown = leafSos.rows[i]
      if (typeof idx !== 'number' || !Number.isSafeInteger(idx) || idx < 0 || idx >= baseRows.length) return false
      selectedLins.push(baseRows[idx]!.lin)
    }
  } else {
    for (let i = 0; i < baseRows.length; i++) {
      selectedLins.push(baseRows[i]!.lin)
    }
  }

  const quadHyps: BigQuadPoly[] = []
  for (let i = 0; i < selectedLins.length; i++) {
    const qp = linToNegQuad(selectedLins[i]!, varIndex)
    if (!qp) return false
    quadHyps.push(qp)
  }

  if (leafSos.rowProds !== undefined) {
    if (!Array.isArray(leafSos.rowProds)) return false
    for (let i = 0; i < leafSos.rowProds.length; i++) {
      const pair: unknown = leafSos.rowProds[i]
      if (!Array.isArray(pair) || pair.length !== 2) return false
      const a: unknown = pair[0], b: unknown = pair[1]
      if (typeof a !== 'number' || !Number.isSafeInteger(a) || a < 0 || a >= selectedLins.length) return false
      if (typeof b !== 'number' || !Number.isSafeInteger(b) || b < 0 || b >= selectedLins.length) return false
      const fa = linToNegAffine(selectedLins[a]!, varIndex)
      const fb = linToNegAffine(selectedLins[b]!, varIndex)
      if (!fa || !fb) return false
      quadHyps.push(mulAffine(fa, fb))
    }
  }

  return checkSosRefute(quadHyps, leafSos.cert)
}

/**
 * Trusted SOS-enabled proof-tree checker for a `Kern.Goal`.
 * Exact 1:1 TypeScript mirror of `Kern.SosLeaf.checkSosGoal`. Fail-closed on any malformed input.
 */
export function checkSosGoal(goal: Goal, tree: SosTree, path: Path = new Map()): boolean {
  try {
    observeCheckStep()
    if (!isPlainObject(goal) || !Array.isArray(goal.hyps) || !isPlainObject(tree)) return false
    if (!(path instanceof Map)) return false

    if ('leafSos' in tree) {
      return checkLeafSos(goal, path, tree.leafSos)
    }
    if ('leaf' in tree) {
      if (!validStepsShape(tree.leaf)) return false
      if (tree.squares !== undefined && !validSquares(tree.squares)) return false
      const base = leafConstraints(goal, path)
      const sqLen = tree.squares?.length ?? 0
      if (tree.products !== undefined && !validProducts(tree.products, base.length + sqLen)) return false
      return checkRefutation(withProducts(base, tree.products ?? [], tree.squares), tree.leaf)
    }
    if ('split' in tree) {
      if (!isValidSplitLin(tree.split)) return false
      const id = canon(tree.split)
      if (path.has(id)) return false
      const yes = new Map(path).set(id, {lin: tree.split, holds: true})
      const no = new Map(path).set(id, {lin: tree.split, holds: false})
      return checkSosGoal(goal, tree.yes, yes) && checkSosGoal(goal, tree.no, no)
    }
    return false
  } catch {
    return false
  }
}
