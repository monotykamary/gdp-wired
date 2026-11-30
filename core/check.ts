// The trusted part, in TypeScript (bendtt-style twin: check.lean is the same checker with its soundness proof).
// A derivation refutes its constraints when every step replays: an input is that constraint, a combination adds two
// earlier rows with positive integer multipliers (strict when either row is), a cut divides every variable coefficient
// of an earlier row by g > 0 (each must be divisible) and rounds the constant up, and the last row has no variable and
// a positive constant, or (over the rationals) a constant >= 0 and is strict (0 < 0 is false).
// One check for both domains: over the rationals (`integral` false: Rationals.lean's checkQ) a derivation is a Farkas
// certificate with strict rows, and a cut, the one step whose soundness needs an integer point (Cert.lean's cut_sound),
// is refused; over the integers (the default: Cert.lean's check, exactly) a cut is allowed and no row is strict (a
// strict row over the integers is lin + 1 <= 0), so the naturals and the integers are the rationals plus that rule.
// Rows over the rationals come with integer coefficients (a leaf's linear forms over a positive denominator,
// kernel.ts), and in both domains every coefficient read or made must stay a safe integer, so none is rounded (a
// float past 2^53 would let a row of a true constraint read as a false one).
// A witness satisfies its constraints when every one of them evaluates to at most 0 at it, every value, product and
// partial sum a safe integer (else it is not taken: a rounded sum may read a positive row as 0).
import type {BigConstraint, BigLin, BigStep, Constraint, Lin, Step} from './solver.ts'
import {observeCheckStep, observeTableCells} from './meter.ts'

const vars = (lin: Lin) => Object.keys(lin).filter(key => (observeTableCells(), key !== '1'))
const exact = (lin: Lin) => Object.values(lin).every(c => (observeTableCells(), Number.isSafeInteger(c)))

export function checkRefutation(constraints: Constraint[], steps: Step[], integral = true): boolean {
  const rows: Lin[] = [], strict: boolean[] = []
  for (const [i, s] of steps.entries()) {
    observeCheckStep()
    if (s.kind === 'input') {
      if (!(Number.isInteger(s.index) && s.index >= 0 && s.index < constraints.length)) return false
      const c = constraints[s.index]!
      if (!exact(c.lin)) return false
      rows.push(c.lin); strict.push(!integral && c.strict === true)
    } else if (s.kind === 'combine') {
      if (!(s.a < i && s.b < i && Number.isSafeInteger(s.ma) && Number.isSafeInteger(s.mb) && s.ma > 0 && s.mb > 0)) return false
      if (!integral && !(Number.isInteger(s.a) && Number.isInteger(s.b) && s.a >= 0 && s.b >= 0)) return false
      // (on no prototype: a row's variable named __proto__ is summed like any other, never dropped)
      const out: Lin = Object.create(null)
      // Each product safe too: a rounded one is past 2^53, but the other row's could bring the sum back under it.
      for (const [lin, m] of [[rows[s.a]!, s.ma], [rows[s.b]!, s.mb]] as const) for (const [key, c] of Object.entries(lin)) { observeTableCells(); if (!Number.isSafeInteger(m * c)) return false; out[key] = (out[key] ?? 0) + m * c }
      if (!exact(out)) return false
      rows.push(out); strict.push(strict[s.a]! || strict[s.b]!)
    } else {
      if (!integral) return false
      // (c / g rounded is never an integer c / g isn't, nor past the next one, for a safe c: its ceiling is exact.)
      const row = rows[s.of]
      if (!(row !== undefined && s.of < i && Number.isSafeInteger(s.g) && s.g > 0 && vars(row).every(key => row[key]! % s.g === 0))) return false
      rows.push({...Object.fromEntries(vars(row).map(key => [key, row[key]! / s.g])), 1: Math.ceil((row['1'] ?? 0) / s.g)}); strict.push(false)
    }
  }
  const last = rows.at(-1), constant = last?.['1'] ?? 0
  return last !== undefined && vars(last).every(key => last[key] === 0) && (constant > 0 || (strict.at(-1)! && constant >= 0))
}

export function checkWitness(constraints: Constraint[], witness: Record<string, number>): boolean {
  return constraints.every(c => {
    observeCheckStep()
    let sum = 0
    for (const [key, a] of Object.entries(c.lin)) {
      observeTableCells()
      const value = key === '1' ? 1 : Object.hasOwn(witness, key) ? witness[key] : undefined, term = a * value!
      if (!(Number.isSafeInteger(a) && Number.isSafeInteger(value) && Number.isSafeInteger(term) && Number.isSafeInteger(sum + term))) return false
      sum += term
    }
    return sum <= 0
  })
}

// Arbitrary-precision bigint twin of checkRefutation / checkWitness (Cert.lean's Int arithmetic without the 2^53 bound).
const bvars = (lin: BigLin) => Object.keys(lin).filter(key => (observeTableCells(), key !== '1'))
const bexact = (lin: BigLin) => Object.values(lin).every(c => (observeTableCells(), typeof c === 'bigint'))
const bceilDiv = (a: bigint, b: bigint): bigint => (a >= 0n ? (a + b - 1n) / b : -((-a) / b))

export function checkRefutationBig(constraints: BigConstraint[], steps: BigStep[], integral = true): boolean {
  const rows: BigLin[] = [], strict: boolean[] = []
  for (const [i, s] of steps.entries()) {
    observeCheckStep()
    if (s.kind === 'input') {
      if (!(Number.isInteger(s.index) && s.index >= 0 && s.index < constraints.length)) return false
      const c = constraints[s.index]!
      if (!bexact(c.lin)) return false
      rows.push(c.lin); strict.push(!integral && c.strict === true)
    } else if (s.kind === 'combine') {
      if (!(Number.isInteger(s.a) && Number.isInteger(s.b) && s.a >= 0 && s.b >= 0 && s.a < i && s.b < i && typeof s.ma === 'bigint' && typeof s.mb === 'bigint' && s.ma > 0n && s.mb > 0n)) return false
      const out: BigLin = Object.create(null)
      for (const [lin, m] of [[rows[s.a]!, s.ma], [rows[s.b]!, s.mb]] as const) {
        for (const [key, c] of Object.entries(lin)) { observeTableCells(); out[key] = (out[key] ?? 0n) + m * c }
      }
      rows.push(out); strict.push(strict[s.a]! || strict[s.b]!)
    } else {
      if (!integral) return false
      const row = Number.isInteger(s.of) && s.of >= 0 && s.of < i ? rows[s.of] : undefined
      if (!(row !== undefined && typeof s.g === 'bigint' && s.g > 0n && bvars(row).every(key => row[key]! % s.g === 0n))) return false
      const out: BigLin = Object.create(null)
      for (const key of bvars(row)) out[key] = row[key]! / s.g
      out['1'] = bceilDiv(row['1'] ?? 0n, s.g)
      rows.push(out); strict.push(false)
    }
  }
  const last = rows.at(-1), constant = last?.['1'] ?? 0n
  return last !== undefined && bvars(last).every(key => last[key] === 0n) && (constant > 0n || (strict.at(-1)! && constant >= 0n))
}

export function checkWitnessBig(constraints: BigConstraint[], witness: Record<string, bigint>): boolean {
  return constraints.every(c => {
    observeCheckStep()
    let sum = 0n
    for (const [key, a] of Object.entries(c.lin)) {
      observeTableCells()
      const value = key === '1' ? 1n : Object.hasOwn(witness, key) ? witness[key] : undefined
      if (typeof a !== 'bigint' || typeof value !== 'bigint') return false
      sum += a * value
    }
    return sum <= 0n
  })
}
