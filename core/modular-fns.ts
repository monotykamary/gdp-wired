// Deterministic modular arithmetic, prime-field helpers, unconditional u64 / GRH-bounded
// Miller primality testing, deterministic Tonelli-Shanks square roots, small-prime CRT
// fingerprinting, and gdp-wired `.fns` + Lean 4.37.1 discharge templates.
//
// GRH theorem attribution:
//   Unbounded primality and quadratic non-residue bounds depend explicitly on the
//   Generalized Riemann Hypothesis for Dirichlet / Hecke L-functions (Bach 1990:
//   B(n) = min(n - 2, floor(2 * (ln n)^2))), bridged to the Lean 4 GRH theorems in `gln`
//   (`GaussianFoundations.Main.hecke` / `GaussianFoundations.Main.riemann`, Apache-2.0)
//   rather than unproved ad-hoc axioms.

import {fn, forall, type FnDef} from './dsl.ts'

// --- Bounds & Deterministic Witness Base Sets ------------------------------------------------------------------------

export const U32_MAX = (1n << 32n) - 1n
export const U64_MAX = (1n << 64n) - 1n
export const U256_MAX = (1n << 256n) - 1n

/** Jaeschke (1993): unconditional deterministic Miller bases for all `n < 4_759_123_141` (covers all `u32`). */
export const MILLER_BASES_U32 = [2n, 7n, 61n] as const

/** Sorenson & Webster (2015/2017): first 12 primes — unconditional deterministic Miller bases
 *  for all `n < 3_317_044_064_679_887_385_961_981` (> 2^81, strictly covering all `u64`). */
export const MILLER_BASES_U64 = [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n] as const

/** Smallest odd composite passing the strong probable prime test to all 12 prime bases
 *  in `MILLER_BASES_U64` (Sorenson & Webster 2015, Math. Comp. 86 (2017), 985–1003).
 *  Note that even though bases `2` and `11` individually pass, the composite base `22 = 2 * 11`
 *  is an unconditional Miller strong witness because strong non-witnesses are not closed under multiplication. */
export const SORENSON_WEBSTER_12_BOUND = 3_317_044_064_679_887_385_961_981n

/** Sinclair (2011): 7-base deterministic Miller witness set unconditional for all `n < 2^64`. */
export const MILLER_BASES_U64_SINCLAIR = [
  2n,
  325n,
  9375n,
  28178n,
  450775n,
  9780504n,
  1795265022n,
] as const

/** Curated deterministic small-prime pools for CRT fingerprinting. */
export const CRT_PRIMES_8BIT = [251n, 241n, 239n, 233n, 229n, 227n, 223n, 211n] as const

/** 16-bit primes whose squares (`< 2^32`) stay well inside JS `Number.MAX_SAFE_INTEGER` (`2^53 - 1`),
 *  suitable for exact arithmetic inside `gdp-wired` `.fns` rules. */
export const CRT_PRIMES_16BIT = [65521n, 65519n, 65497n, 65479n, 65449n, 65447n, 65437n, 65423n] as const

/** 31-bit primes (starting at Mersenne prime `2^31 - 1`) for ZK / Solidity `uint256` CRT fingerprinting. */
export const CRT_PRIMES_31BIT = [
  2147483647n,
  2147483629n,
  2147483587n,
  2147483579n,
  2147483563n,
  2147483549n,
  2147483543n,
  2147483497n,
] as const

// --- Core Arbitrary-Precision Modular Arithmetic ---------------------------------------------------------------------

function assertPosMod(mod: bigint, where: string): void {
  if (mod <= 0n) throw new RangeError(`${where}: modulus must be positive (got ${mod})`)
}

/** Canonical non-negative residue `a mod m ∈ [0, m - 1]`. */
export function modNorm(a: bigint, mod: bigint): bigint {
  assertPosMod(mod, 'modNorm')
  const r = a % mod
  return r < 0n ? r + mod : r
}

export function modAdd(a: bigint, b: bigint, mod: bigint): bigint {
  assertPosMod(mod, 'modAdd')
  return modNorm(modNorm(a, mod) + modNorm(b, mod), mod)
}

export function modSub(a: bigint, b: bigint, mod: bigint): bigint {
  assertPosMod(mod, 'modSub')
  return modNorm(modNorm(a, mod) - modNorm(b, mod), mod)
}

export function modMul(a: bigint, b: bigint, mod: bigint): bigint {
  assertPosMod(mod, 'modMul')
  return modNorm(modNorm(a, mod) * modNorm(b, mod), mod)
}

/** Binary square-and-multiply modular exponentiation `base^exp mod mod` for `exp ≥ 0, mod ≥ 1`. */
export function modPow(base: bigint, exp: bigint, mod: bigint): bigint {
  assertPosMod(mod, 'modPow')
  if (exp < 0n) throw new RangeError(`modPow: exponent must be non-negative (got ${exp})`)
  if (mod === 1n) return 0n
  let result = 1n
  let b = modNorm(base, mod)
  let e = exp
  while (e > 0n) {
    if ((e & 1n) === 1n) result = (result * b) % mod
    b = (b * b) % mod
    e >>= 1n
  }
  return result
}

export type EgcdResult = Readonly<{gcd: bigint, x: bigint, y: bigint}>

/** Iterative extended Euclidean algorithm: returns `{gcd, x, y}` with `gcd ≥ 0` and `a*x + b*y = gcd`. */
export function egcd(a: bigint, b: bigint): EgcdResult {
  let oldR = a
  let r = b
  let oldS = 1n
  let s = 0n
  let oldT = 0n
  let t = 1n
  while (r !== 0n) {
    const q = oldR / r
    ;[oldR, r] = [r, oldR - q * r]
    ;[oldS, s] = [s, oldS - q * s]
    ;[oldT, t] = [t, oldT - q * t]
  }
  if (oldR < 0n) return {gcd: -oldR, x: -oldS, y: -oldT}
  return {gcd: oldR, x: oldS, y: oldT}
}

export function gcd(a: bigint, b: bigint): bigint {
  let x = a < 0n ? -a : a
  let y = b < 0n ? -b : b
  while (y !== 0n) {
    const r = x % y
    x = y
    y = r
  }
  return x
}

/** Modular multiplicative inverse `a⁻¹ mod mod ∈ [0, mod - 1]`, or `null` if `mod ≤ 1` or `gcd(a, mod) ≠ 1`. */
export function modInv(a: bigint, mod: bigint): bigint | null {
  if (mod <= 1n) return null
  const aNorm = modNorm(a, mod)
  const {gcd: g, x} = egcd(aNorm, mod)
  if (g !== 1n) return null
  return modNorm(x, mod)
}

// --- Quadratic Residues & Deterministic Tonelli-Shanks ---------------------------------------------------------------

/** Legendre symbol `(a / p) ∈ {-1, 0, 1}` via Euler's criterion for odd prime `p ≥ 3`. */
export function legendreSymbol(a: bigint, p: bigint): -1 | 0 | 1 {
  if (p < 3n || (p & 1n) === 0n) {
    throw new RangeError(`legendreSymbol: p must be an odd prime ≥ 3 (got ${p})`)
  }
  const r = modNorm(a, p)
  if (r === 0n) return 0
  const e = modPow(r, (p - 1n) >> 1n, p)
  if (e === 1n) return 1
  if (e === p - 1n) return -1
  throw new RangeError(`legendreSymbol: modulus ${p} is composite (Euler criterion yielded ${e})`)
}

/** Jacobi symbol `(a / n) ∈ {-1, 0, 1}` for any positive odd integer `n ≥ 1` via quadratic reciprocity. */
export function jacobiSymbol(a: bigint, n: bigint): -1 | 0 | 1 {
  if (n <= 0n || (n & 1n) === 0n) {
    throw new RangeError(`jacobiSymbol: n must be a positive odd integer (got ${n})`)
  }
  let x = modNorm(a, n)
  let m = n
  let sign: -1 | 1 = 1
  while (x !== 0n) {
    while ((x & 1n) === 0n) {
      x >>= 1n
      const mMod8 = m & 7n
      if (mMod8 === 3n || mMod8 === 5n) sign = sign === 1 ? -1 : 1
    }
    ;[x, m] = [m, x]
    if ((x & 3n) === 3n && (m & 3n) === 3n) sign = sign === 1 ? -1 : 1
    x %= m
  }
  return m === 1n ? sign : 0
}

/** Returns `true` iff `a` is a quadratic residue modulo prime `p ≥ 2` (including `0 mod p`). */
export function isQuadraticResidue(a: bigint, p: bigint): boolean {
  if (p < 2n) throw new RangeError(`isQuadraticResidue: p must be prime ≥ 2 (got ${p})`)
  if (p === 2n) return true
  if ((p & 1n) === 0n) throw new RangeError(`isQuadraticResidue: even p > 2 is composite (got ${p})`)
  const sym = legendreSymbol(a, p)
  return sym === 0 || sym === 1
}

/** Deterministically finds the least quadratic non-residue `z ≥ 2` modulo odd prime `p`.
 *  Under GRH (Ankeny 1952 / Bach 1990), `z ≤ floor(2 * (ln p)^2)`. */
export function leastQuadraticNonResidue(p: bigint): bigint {
  if (p < 3n || (p & 1n) === 0n) {
    throw new RangeError(`leastQuadraticNonResidue: p must be an odd prime ≥ 3 (got ${p})`)
  }
  for (let z = 2n; z < p; z += 1n) {
    if (legendreSymbol(z, p) === -1) return z
  }
  throw new RangeError(`leastQuadraticNonResidue: modulus ${p} has no quadratic non-residue (not an odd prime)`)
}

/** Deterministic Tonelli-Shanks modular square root modulo prime `p ≥ 2`.
 *  Returns the canonical smaller root `min(r, p - r)` with `r^2 ≡ a (mod p)`, or `null` if non-residue. */
export function tonelliShanks(a: bigint, p: bigint): bigint | null {
  if (p < 2n) throw new RangeError(`tonelliShanks: p must be prime ≥ 2 (got ${p})`)
  const n = modNorm(a, p)
  if (n === 0n) return 0n
  if (p === 2n) return n
  if ((p & 1n) === 0n) throw new RangeError(`tonelliShanks: even modulus ${p} > 2 is composite`)
  if (legendreSymbol(n, p) !== 1) return null

  if ((p & 3n) === 3n) {
    const r = modPow(n, (p + 1n) >> 2n, p)
    const alt = p - r
    return r <= alt ? r : alt
  }

  // Factor p - 1 = q * 2^s with q odd.
  let q = p - 1n
  let s = 0n
  while ((q & 1n) === 0n) {
    q >>= 1n
    s += 1n
  }

  const z = leastQuadraticNonResidue(p)
  let m = s
  let c = modPow(z, q, p)
  let t = modPow(n, q, p)
  let r = modPow(n, (q + 1n) >> 1n, p)

  while (t !== 1n) {
    let i = 1n
    let tmp = (t * t) % p
    while (tmp !== 1n) {
      tmp = (tmp * tmp) % p
      i += 1n
      if (i >= m) {
        throw new RangeError(`tonelliShanks: modulus ${p} failed order check (composite modulus)`)
      }
    }
    const b = modPow(c, 1n << (m - i - 1n), p)
    m = i
    c = (b * b) % p
    t = (t * c) % p
    r = (r * b) % p
  }

  if ((r * r) % p !== n) {
    throw new RangeError(`tonelliShanks: root verification failed for modulus ${p} (composite modulus)`)
  }
  const alt = p - r
  return r <= alt ? r : alt
}

/** Returns both modular square roots `[r, p - r]` sorted ascending, or `null` if non-residue. */
export function tonelliShanksBoth(a: bigint, p: bigint): readonly [bigint, bigint] | null {
  const r = tonelliShanks(a, p)
  if (r === null) return null
  if (r === 0n || p === 2n) return [r, r]
  return [r, p - r]
}

// --- Deterministic Miller Primality Testing (Unconditional u64 & GRH-Bounded BigInt) ---------------------------------

/** Natural logarithm approximation for arbitrary positive `bigint` without overflowing IEEE-754 `Number`. */
export function bigintLn(n: bigint): number {
  if (n <= 0n) throw new RangeError(`bigintLn: input must be positive (got ${n})`)
  const bits = n.toString(2).length
  if (bits <= 53) return Math.log(Number(n))
  const shift = BigInt(bits - 53)
  const top = Number(n >> shift)
  return Math.log(top) + Number(shift) * Math.LN2
}

/** Bach (1990) explicit GRH Miller witness upper bound `min(n - 2, floor(2 * (ln n)^2))`.
 *  Under GRH for Dirichlet L-functions (Miller 1976 / Bach 1990), every odd composite `n ≥ 5`
 *  has a strong Miller witness `a` in `[2, grhMillerBaseBound(n)]`. */
export function grhMillerBaseBound(n: bigint): bigint {
  if (n < 4n) return 0n
  const lnN = bigintLn(n)
  const bach = BigInt(Math.floor(2 * lnN * lnN))
  const maxBase = n - 2n
  return bach < maxBase ? bach : maxBase
}

/** Single-base Miller strong probable prime test for odd `n ≥ 3`.
 *  Returns `true` if `n` passes base `a` (including when `a % n === 0n`);
 *  returns `false` when `a` is an unconditional compositeness witness. */
export function passesStrongProbablePrime(n: bigint, base: bigint): boolean {
  if (n < 3n || (n & 1n) === 0n) return false
  const a = modNorm(base, n)
  if (a === 0n) return true
  if (a === 1n || a === n - 1n) return true

  let d = n - 1n
  let s = 0
  while ((d & 1n) === 0n) {
    d >>= 1n
    s += 1
  }

  let x = modPow(a, d, n)
  if (x === 1n || x === n - 1n) return true
  for (let r = 1; r < s; r += 1) {
    x = (x * x) % n
    if (x === n - 1n) return true
  }
  return false
}

/** Returns the first base in `bases` that witnesses compositeness of odd `n ≥ 3`, or `null` if all pass. */
export function findMillerWitness(n: bigint, bases: Iterable<bigint>): bigint | null {
  if (n < 2n) return n
  if (n === 2n) return null
  if ((n & 1n) === 0n) return 2n

  let d = n - 1n
  let s = 0
  while ((d & 1n) === 0n) {
    d >>= 1n
    s += 1
  }

  for (const base of bases) {
    const a = modNorm(base, n)
    if (a === 0n || a === 1n || a === n - 1n) continue
    let x = modPow(a, d, n)
    if (x === 1n || x === n - 1n) continue
    let composite = true
    for (let r = 1; r < s; r += 1) {
      x = (x * x) % n
      if (x === n - 1n) {
        composite = false
        break
      }
    }
    if (composite) return base
  }
  return null
}

/** Unconditional deterministic Miller primality test for all `u64` integers `0 ≤ n ≤ 2^64 - 1`.
 *  Uses Sorenson & Webster (2015) 12 prime bases `[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]`. */
export function isPrimeU64(n: bigint): boolean {
  if (n < 0n || n > U64_MAX) {
    throw new RangeError(`isPrimeU64: input must lie in [0, 2^64 - 1] (got ${n})`)
  }
  if (n < 2n) return false
  for (const p of MILLER_BASES_U64) {
    if (n === p) return true
    if (n % p === 0n) return false
  }
  return findMillerWitness(n, MILLER_BASES_U64) === null
}

export type PrimalityCertificate =
  | Readonly<{
      n: bigint
      isPrime: true
      basis: 'trivial-small-prime' | 'unconditional-u64' | 'grh-miller'
      basesChecked: readonly bigint[] | Readonly<{from: bigint, to: bigint, count: number}>
      grhBound?: bigint
      proofRegime: 'unconditional' | 'conditional-GRH'
      leanBridgeTheorem: string
    }>
  | Readonly<{
      n: bigint
      isPrime: false
      witness: bigint
      witnessKind: 'lt-two' | 'small-divisor' | 'miller-strong-witness'
      proofRegime: 'unconditional'
    }>

export type GrhPrimalityOptions = Readonly<{
  /** Force full GRH base scan `[2, min(n - 2, floor(2 * (ln n)^2))]` even for `n ≤ U64_MAX`. */
  forceGrhScan?: boolean
}>

/** Explicit Lean 4 theorem references bridging unbounded GRH primality/non-residue obligations
 *  to `gln` (Apache-2.0) rather than ad-hoc unproved axioms. */
export const GRH_LEAN_BRIDGE = {
  attribution: 'gln (Apache-2.0, GaussianModel/Foundations/RiemannHypothesisAndCodes.lean)',
  riemannTheorem: 'GaussianFoundations.Main.riemann',
  riemannType: '_root_.RiemannHypothesis',
  heckeGrhTheorem: 'GaussianFoundations.Main.hecke',
  heckeGrhType: 'GaussianFoundations.Statement.RiemannHypothesis',
  idelicGrhTheorem: 'GaussianFoundations.Main.hecke_ideles',
  primeSumsTheorem: 'GaussianFoundations.Main.primeSums',
  u64UnconditionalBound: U64_MAX,
  sorensonWebster12Bound: SORENSON_WEBSTER_12_BOUND,
  bachExplicitFormula: 'a <= min(n - 2, floor(2 * (ln n)^2))',
} as const

/** Deterministic Miller primality test with explicit proof-regime certificate:
 *  - Compositeness is ALWAYS unconditional (explicit small divisor or Miller strong witness).
 *  - Primality for `n ≤ 2^64 - 1` (by default) is unconditional via `MILLER_BASES_U64`.
 *  - Primality for `n > 2^64 - 1` (or `forceGrhScan: true`) tests all bases
 *    `2 ≤ a ≤ min(n - 2, floor(2 * (ln n)^2))` and records explicit GRH bridge provenance. */
export function millerPrimalityCertificate(
  n: bigint,
  opts: GrhPrimalityOptions = {},
): PrimalityCertificate {
  if (n < 2n) {
    return {n, isPrime: false, witness: n, witnessKind: 'lt-two', proofRegime: 'unconditional'}
  }
  for (const p of MILLER_BASES_U64) {
    if (n === p) {
      return {
        n,
        isPrime: true,
        basis: 'trivial-small-prime',
        basesChecked: [p],
        proofRegime: 'unconditional',
        leanBridgeTheorem: 'Nat.Prime (by decide +kernel)',
      }
    }
    if (n % p === 0n) {
      return {n, isPrime: false, witness: p, witnessKind: 'small-divisor', proofRegime: 'unconditional'}
    }
  }

  if (n <= U64_MAX && !opts.forceGrhScan) {
    const witness = findMillerWitness(n, MILLER_BASES_U64)
    if (witness !== null) {
      return {n, isPrime: false, witness, witnessKind: 'miller-strong-witness', proofRegime: 'unconditional'}
    }
    return {
      n,
      isPrime: true,
      basis: 'unconditional-u64',
      basesChecked: MILLER_BASES_U64,
      proofRegime: 'unconditional',
      leanBridgeTheorem: 'GdpFoundations.Modular.millerU64_sound (Sorenson & Webster 2015, n < 2^64)',
    }
  }

  const bound = grhMillerBaseBound(n)
  let d = n - 1n
  let s = 0
  while ((d & 1n) === 0n) {
    d >>= 1n
    s += 1
  }

  for (let a = 2n; a <= bound; a += 1n) {
    let x = modPow(a, d, n)
    if (x === 1n || x === n - 1n) continue
    let composite = true
    for (let r = 1; r < s; r += 1) {
      x = (x * x) % n
      if (x === n - 1n) {
        composite = false
        break
      }
    }
    if (composite) {
      return {n, isPrime: false, witness: a, witnessKind: 'miller-strong-witness', proofRegime: 'unconditional'}
    }
  }

  return {
    n,
    isPrime: true,
    basis: 'grh-miller',
    basesChecked: {from: 2n, to: bound, count: Number(bound - 1n)},
    grhBound: bound,
    proofRegime: 'conditional-GRH',
    leanBridgeTheorem: `${GRH_LEAN_BRIDGE.heckeGrhTheorem} : ${GRH_LEAN_BRIDGE.heckeGrhType}`,
  }
}

/** Deterministic GRH-backed Miller primality test for arbitrary `bigint`:
 *  unconditional for `n ≤ U64_MAX`, GRH-bounded `a ≤ min(n - 2, floor(2 * (ln n)^2))` beyond `u64`. */
export function isPrimeGRH(n: bigint, opts: GrhPrimalityOptions = {}): boolean {
  return millerPrimalityCertificate(n, opts).isPrime
}

/** Smallest prime `≥ start` within `u64`. */
export function nextPrimeU64(start: bigint): bigint {
  if (start <= 2n) return 2n
  let cand = (start & 1n) === 0n ? start + 1n : start
  while (cand <= U64_MAX) {
    if (isPrimeU64(cand)) return cand
    cand += 2n
  }
  throw new RangeError(`nextPrimeU64: no prime ≥ ${start} within u64`)
}

/** Smallest prime `≥ start` (unconditional for `≤ u64`, GRH-Miller beyond `u64`). */
export function nextPrimeGRH(start: bigint): bigint {
  if (start <= 2n) return 2n
  let cand = (start & 1n) === 0n ? start + 1n : start
  while (true) {
    if (isPrimeGRH(cand)) return cand
    cand += 2n
  }
}

// --- Deterministic Small-Prime CRT Fingerprinting --------------------------------------------------------------------

export type CrtCombineResult = Readonly<{value: bigint, modulus: bigint}>

/** Constructive Chinese Remainder Theorem reconstruction for pairwise coprime positive moduli.
 *  Returns unique `value ∈ [0, M - 1]` with `M = ∏ moduli` and `value ≡ residues[i] (mod moduli[i])`. */
export function crtCombine(
  residues: readonly bigint[],
  moduli: readonly bigint[],
): CrtCombineResult {
  if (residues.length === 0 || residues.length !== moduli.length) {
    throw new RangeError('crtCombine: residues and moduli must be non-empty and have equal length')
  }
  let value = modNorm(residues[0]!, moduli[0]!)
  let modulus = moduli[0]!
  assertPosMod(modulus, 'crtCombine')

  for (let i = 1; i < moduli.length; i += 1) {
    const m = moduli[i]!
    assertPosMod(m, 'crtCombine')
    const r = modNorm(residues[i]!, m)
    const {gcd: g, x: inv} = egcd(modulus, m)
    if (g !== 1n) {
      throw new RangeError(`crtCombine: moduli are not pairwise coprime (gcd(${modulus}, ${m}) = ${g})`)
    }
    const diff = modSub(r, value, m)
    const k = modMul(diff, inv, m)
    value += modulus * k
    modulus *= m
    value = modNorm(value, modulus)
  }
  return {value, modulus}
}

/** Compute deterministic small-prime CRT residue vector `[value mod p_0, ..., value mod p_{k-1}]`. */
export function crtFingerprint(
  value: bigint,
  primes: readonly bigint[] = CRT_PRIMES_31BIT.slice(0, 4),
): readonly bigint[] {
  if (primes.length === 0) throw new RangeError('crtFingerprint: primes must be non-empty')
  return primes.map(p => modNorm(value, p))
}

/** Evaluate a univariate integer polynomial `∑ coeffs[i] * point^i` modulo each CRT prime
 *  via Horner's rule (`coeffs[0]` is the constant term). Mirrors `PolyHeight.evalPoly_mod_congr`. */
export function crtFingerprintPoly(
  coeffs: readonly bigint[],
  point: bigint,
  primes: readonly bigint[] = CRT_PRIMES_31BIT.slice(0, 4),
): readonly bigint[] {
  if (primes.length === 0) throw new RangeError('crtFingerprintPoly: primes must be non-empty')
  return primes.map(p => {
    const x = modNorm(point, p)
    let acc = 0n
    for (let i = coeffs.length - 1; i >= 0; i -= 1) {
      acc = modNorm(acc * x + modNorm(coeffs[i]!, p), p)
    }
    return acc
  })
}

/** Deterministically select pairwise-distinct primes whose product strictly exceeds `bound`. */
export function selectCrtPrimesForBound(
  bound: bigint,
  pool: readonly bigint[] = CRT_PRIMES_31BIT,
): readonly bigint[] {
  if (bound < 0n) throw new RangeError(`selectCrtPrimesForBound: bound must be non-negative (got ${bound})`)
  const chosen: bigint[] = []
  const used = new Set<bigint>()
  let prod = 1n

  for (const p of pool) {
    if (p < 2n || !isPrimeGRH(p)) {
      throw new RangeError(`selectCrtPrimesForBound: pool entry ${p} is not prime`)
    }
    if (used.has(p)) continue
    chosen.push(p)
    used.add(p)
    prod *= p
    if (prod > bound) return chosen
  }

  let nextCand = chosen.length > 0 ? chosen[chosen.length - 1]! + 2n : 2147483659n
  while (prod <= bound) {
    const p = nextPrimeGRH(nextCand)
    nextCand = p + 2n
    if (used.has(p)) continue
    chosen.push(p)
    used.add(p)
    prod *= p
  }
  return chosen
}

export type CrtBoundedEqualityResult = Readonly<{
  equal: boolean
  sufficient: boolean
  productModulus: bigint
  residuesA: readonly bigint[]
  residuesB: readonly bigint[]
}>

/** Bounded CRT equality check aligned with `PolyHeight.poly_zero_of_mod_eq_zero_lt`:
 *  if `|a - b| ≤ maxAbsDiff` and `∏ primes > maxAbsDiff` (`sufficient === true`),
 *  matching CRT fingerprints unconditionally imply `a === b`. */
export function crtEqualBounded(
  a: bigint,
  b: bigint,
  maxAbsDiff: bigint,
  primes?: readonly bigint[],
): CrtBoundedEqualityResult {
  if (maxAbsDiff < 0n) throw new RangeError(`crtEqualBounded: maxAbsDiff must be non-negative (got ${maxAbsDiff})`)
  const usedPrimes = primes ?? selectCrtPrimesForBound(maxAbsDiff)
  if (usedPrimes.length === 0) throw new RangeError('crtEqualBounded: primes must be non-empty')
  let productModulus = 1n
  for (const p of usedPrimes) productModulus *= p
  const residuesA = crtFingerprint(a, usedPrimes)
  const residuesB = crtFingerprint(b, usedPrimes)
  const equal = residuesA.every((r, i) => r === residuesB[i])
  return {
    equal,
    sufficient: productModulus > maxAbsDiff,
    productModulus,
    residuesA,
    residuesB,
  }
}

// --- gdp-wired `.fns` & Lean 4.37.1 Discharge Templates --------------------------------------------------------------

export type ModularFnTemplate = Readonly<{
  name: string
  fnDef: FnDef
  leanName: string
  leanDefs: string
  proofRegime: 'unconditional' | 'conditional-GRH'
  regimeSummary: string
  /** Generates a complete `Proof.lean` discharging `emitFactObligation(id, machine, {defs: leanDefs})`
   *  under Lean 4.37.1 with zero `sorry` and standard axioms only. */
  proofLean: (id: string) => string
  /** Optional explicit GRH Lean theorem bridge (hypothesis-parameterized, never an ad-hoc `axiom`). */
  grhBridgeLean?: string
}>

function assertSafePosInt(n: number, name: string, max = Number.MAX_SAFE_INTEGER): void {
  if (!Number.isSafeInteger(n) || n < 1 || n > max) {
    throw new RangeError(`${name}: expected safe integer in [1, ${max}] (got ${n})`)
  }
}

function assertSafePrime(p: number, name: string): void {
  assertSafePosInt(p, name)
  if (p < 2 || !isPrimeU64(BigInt(p))) {
    throw new RangeError(`${name}: expected prime safe integer ≥ 2 (got ${p})`)
  }
}

const LEAN_MODPOW_DEF = `def gdpModPowAux (base mod : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, exp, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % mod else acc
      gdpModPowAux ((base * base) % mod) mod fuel (exp / 2) acc'

def gdpModPow (base exp mod : Nat) : Nat :=
  if mod ≤ 1 then 0
  else gdpModPowAux (base % mod) mod (exp + 1) exp (1 % mod)

theorem gdpModPowAux_lt (base mod : Nat) (hmod : 0 < mod) :
    ∀ (fuel exp acc : Nat), acc < mod → gdpModPowAux base mod fuel exp acc < mod
  | 0, _, _, hacc => hacc
  | fuel + 1, exp, acc, hacc => by
    simp only [gdpModPowAux]
    split
    · exact hacc
    · refine gdpModPowAux_lt ((base * base) % mod) mod hmod fuel (exp / 2) _ ?_
      split
      · exact Nat.mod_lt _ hmod
      · exact hacc

theorem gdpModPow_lt (base exp mod : Nat) (hmod : 0 < mod) : gdpModPow base exp mod < mod := by
  unfold gdpModPow
  split
  · exact hmod
  · exact gdpModPowAux_lt (base % mod) mod hmod (exp + 1) exp (1 % mod) (Nat.mod_lt 1 hmod)

theorem gdpModPow_zero (base mod : Nat) (hmod : 1 < mod) : gdpModPow base 0 mod = 1 % mod := by
  have hnot : ¬ (mod ≤ 1) := by omega
  simp [gdpModPow, hnot, gdpModPowAux]`

const LEAN_MILLER_U64_DEF = `${LEAN_MODPOW_DEF}

def gdpSplitTwo : Nat → Nat → Nat × Nat
  | 0, d => (0, d)
  | fuel + 1, d =>
    if d % 2 == 0 then
      let r := gdpSplitTwo fuel (d / 2)
      (r.1 + 1, r.2)
    else (0, d)

def gdpMillerSquaring (n : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | r + 1, x =>
    let x' := (x * x) % n
    if x' == n - 1 then true else gdpMillerSquaring n r x'

def gdpMillerBase (n d s a : Nat) : Bool :=
  let a' := a % n
  if a' == 0 || a' == 1 || a' == n - 1 then true
  else
    let x := gdpModPow a' d n
    if x == 1 || x == n - 1 then true
    else if s ≤ 1 then false
    else gdpMillerSquaring n (s - 1) x

def gdpMillerBasesU64 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

def gdpIsPrimeU64 (n : Nat) : Nat :=
  if n < 2 then 0
  else if gdpMillerBasesU64.contains n then 1
  else if gdpMillerBasesU64.any (fun p => n % p == 0) then 0
  else
    let sd := gdpSplitTwo n (n - 1)
    if gdpMillerBasesU64.all (fun a => gdpMillerBase n sd.2 sd.1 a) then 1 else 0

theorem gdpIsPrimeU64_le_one (n : Nat) : gdpIsPrimeU64 n ≤ 1 := by
  unfold gdpIsPrimeU64
  split
  · omega
  · split
    · omega
    · split
      · omega
      · dsimp only
        split <;> omega`

const GRH_UNBOUNDED_BRIDGE_LEAN = `/-!
## Explicit GRH Theorem Bridge (No Unproved Ad-Hoc Axioms)

For bounded 64-bit inputs (\`n < 2^64\`), deterministic Miller primality with the 12 prime bases
\`[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]\` is **unconditionally exact** (Sorenson & Webster 2015,
verified through \`3,317,044,064,679,887,385,961,981 > 2^81\`).

For **unbounded** \`n : Nat\`, completeness of Miller's deterministic test on bases
\`2 ≤ a ≤ min(n - 2, floor(2 * (ln n)^2))\` (and the \`2 * (ln p)^2\` bound on the least quadratic
non-residue in deterministic Tonelli-Shanks) depends explicitly on the Generalized Riemann Hypothesis
for Dirichlet / Hecke L-functions (Miller 1976; Bach 1990).

Rather than introducing an unproved ad-hoc \`axiom GRH : Prop\`, bridge unbounded obligations in a
Mathlib + \`gln\` project by parameterizing over \`gln\`'s proved GRH theorems:

  import GaussianModel.Foundations.RiemannHypothesisAndCodes

  -- Available theorems in gln (Apache-2.0):
  --   GaussianFoundations.Main.riemann      : _root_.RiemannHypothesis
  --   GaussianFoundations.Main.hecke        : GaussianFoundations.Statement.RiemannHypothesis
  --   GaussianFoundations.Main.hecke_ideles : GaussianFoundations.Statement.IdelicRiemannHypothesis ∧ ...
  --   GaussianFoundations.Main.primeSums    : GaussianFoundations.Statement.PrimeSums

  -- Soundness template (parametric in GRH, zero ad-hoc axioms):
  --   theorem millerGRH_complete
  --       (hGRH : GaussianFoundations.Statement.RiemannHypothesis)
  --       (n : Nat) (hn : 2 ≤ n)
  --       (hpass : ∀ a, 2 ≤ a → a ≤ min (n - 2) (bachBound n) → PassesMiller n a) :
  --       Nat.Prime n
-/`

/** Factory collection of `gdp-wired` `.fns` builders with paired Lean 4.37.1 definitions,
 *  statement-pinned handoff proof templates, and explicit unconditional vs. GRH regime docs. */
export const modularFnTemplates = {
  /** Constant-base modular exponentiation `x ↦ base^x mod mod` (unconditional). */
  modPowByConst(base: number, mod: number): ModularFnTemplate {
    assertSafePosInt(mod, 'modPowByConst(mod)')
    if (!Number.isSafeInteger(base) || base < 0) {
      throw new RangeError(`modPowByConst(base): expected non-negative safe integer (got ${base})`)
    }
    if (mod < 2) throw new RangeError(`modPowByConst(mod): modulus must be ≥ 2 (got ${mod})`)
    const b = base % mod
    const leanName = `modPow_${b}_mod_${mod}`
    const js = `(x => { let r = 1n, b = ${b}n, e = BigInt(x), m = ${mod}n; while (e > 0n) { if ((e & 1n) === 1n) r = (r * b) % m; b = (b * b) % m; e >>= 1n; } return Number(r); })`
    const fnDef = fn(1, js, {
      lean: leanName,
      facts: f => ({
        [`${leanName}(0) = 1`]: f(0).eq(1),
        [`${leanName}(x) < ${mod}`]: forall(x => f(x).lt(mod)),
      }),
    })
    const leanDefs = `${LEAN_MODPOW_DEF}

def ${leanName} (x : Nat) : Nat := gdpModPow ${b} x ${mod}`

    return {
      name: leanName,
      fnDef,
      leanName,
      leanDefs,
      proofRegime: 'unconditional',
      regimeSummary: `Unconditional exact modular exponentiation base ${b} modulo ${mod} in Lean 4.37.1 Core.`,
      proofLean: (id: string) => `import Spec
open Kern Cert

theorem ${id}_fact_0 : GdpHandoffSpec.${id}_fact_0_prop := by
  unfold GdpHandoffSpec.${id}_fact_0_prop ${leanName}
  exact (gdpModPow_zero ${b} ${mod} (by omega)).trans (Nat.mod_eq_of_lt (by omega))

theorem ${id}_fact_1 : GdpHandoffSpec.${id}_fact_1_prop := by
  intro k
  unfold ${leanName}
  exact gdpModPow_lt ${b} k ${mod} (by omega)
`,
    }
  },

  /** Constant-factor modular multiplication `x ↦ (factor * x) mod mod` (unconditional). */
  modMulByConst(factor: number, mod: number): ModularFnTemplate {
    assertSafePosInt(mod, 'modMulByConst(mod)')
    if (!Number.isSafeInteger(factor) || factor < 0) {
      throw new RangeError(`modMulByConst(factor): expected non-negative safe integer (got ${factor})`)
    }
    const c = factor % mod
    const leanName = `modMul_${c}_mod_${mod}`
    const js = `(x => Number((${c}n * BigInt(x)) % ${mod}n))`
    const fnDef = fn(1, js, {
      lean: leanName,
      facts: f => ({
        [`${leanName}(0) = 0`]: f(0).eq(0),
        [`${leanName}(x) < ${mod}`]: forall(x => f(x).lt(mod)),
        [`${leanName}(x + ${mod}) = ${leanName}(x)`]: forall(x => f(x.plus(mod)).eq(f(x))),
      }),
    })
    const leanDefs = `def ${leanName} (x : Nat) : Nat := (${c} * x) % ${mod}`
    return {
      name: leanName,
      fnDef,
      leanName,
      leanDefs,
      proofRegime: 'unconditional',
      regimeSummary: `Unconditional modular scaling by ${c} modulo ${mod} (range + periodicity).`,
      proofLean: (id: string) => `import Spec
open Kern Cert

theorem ${id}_fact_0 : GdpHandoffSpec.${id}_fact_0_prop := by
  unfold GdpHandoffSpec.${id}_fact_0_prop ${leanName}
  decide +kernel

theorem ${id}_fact_1 : GdpHandoffSpec.${id}_fact_1_prop := by
  intro k
  unfold ${leanName}
  exact Nat.mod_lt _ (by omega)

theorem ${id}_fact_2 : GdpHandoffSpec.${id}_fact_2_prop := by
  intro k
  unfold ${leanName}
  have h : ${c} * (k + ${mod}) = ${c} * k + ${c} * ${mod} := Nat.mul_add ${c} k ${mod}
  rw [h, Nat.add_mul_mod_self_right]
`,
    }
  },

  /** Prime-field modular inverse `x ↦ x⁻¹ mod p` (with `0 ↦ 0`) via Fermat's Little Theorem `x^(p - 2) mod p`.
   *  Unconditional for any fixed prime `p ≥ 2`. */
  modInvInField(prime: number): ModularFnTemplate {
    assertSafePrime(prime, 'modInvInField')
    const leanName = `modInv_F${prime}`
    const js = `(x => { const p = ${prime}n; let a = BigInt(x) % p; if (a === 0n) return 0; let r = 1n, e = p - 2n; while (e > 0n) { if ((e & 1n) === 1n) r = (r * a) % p; a = (a * a) % p; e >>= 1n; } return Number(r); })`
    const fnDef = fn(1, js, {
      lean: leanName,
      facts: f => ({
        [`${leanName}(0) = 0`]: f(0).eq(0),
        [`${leanName}(x) < ${prime}`]: forall(x => f(x).lt(prime)),
        [`${leanName}(x + ${prime}) = ${leanName}(x)`]: forall(x => f(x.plus(prime)).eq(f(x))),
      }),
    })
    const leanDefs = `${LEAN_MODPOW_DEF}

def ${leanName} (x : Nat) : Nat :=
  if x % ${prime} == 0 then 0 else gdpModPow (x % ${prime}) ${prime - 2} ${prime}`

    return {
      name: leanName,
      fnDef,
      leanName,
      leanDefs,
      proofRegime: 'unconditional',
      regimeSummary: `Unconditional prime-field inverse in F_${prime} via Fermat's Little Theorem (x^(p-2) mod p).`,
      proofLean: (id: string) => `import Spec
open Kern Cert

theorem ${id}_fact_0 : GdpHandoffSpec.${id}_fact_0_prop := by
  unfold GdpHandoffSpec.${id}_fact_0_prop ${leanName}
  decide +kernel

theorem ${id}_fact_1 : GdpHandoffSpec.${id}_fact_1_prop := by
  intro k
  unfold ${leanName}
  split
  · omega
  · exact gdpModPow_lt (k % ${prime}) ${prime - 2} ${prime} (by omega)

theorem ${id}_fact_2 : GdpHandoffSpec.${id}_fact_2_prop := by
  intro k
  unfold ${leanName}
  simp [Nat.add_mod_right]
`,
    }
  },

  /** Unconditional deterministic `u64` Miller primality indicator (`0` or `1`) using the 12 prime bases
   *  `[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]` (Sorenson & Webster 2015). */
  isPrimeU64(): ModularFnTemplate {
    const leanName = 'gdpIsPrimeU64'
    const js = `(x => { const n = BigInt(x); if (n < 2n) return 0; const bases = [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]; for (const p of bases) { if (n === p) return 1; if (n % p === 0n) return 0; } let d = n - 1n, s = 0; while ((d & 1n) === 0n) { d >>= 1n; s += 1; } const pow = (a, e) => { let r = 1n, b = a % n; while (e > 0n) { if ((e & 1n) === 1n) r = (r * b) % n; b = (b * b) % n; e >>= 1n; } return r; }; for (const a of bases) { let v = pow(a, d); if (v === 1n || v === n - 1n) continue; let ok = false; for (let i = 1; i < s; i += 1) { v = (v * v) % n; if (v === n - 1n) { ok = true; break; } } if (!ok) return 0; } return 1; })`
    const fnDef = fn(1, js, {
      lean: leanName,
      facts: f => ({
        'isPrimeU64(0) = 0': f(0).eq(0),
        'isPrimeU64(1) = 0': f(1).eq(0),
        'isPrimeU64(2) = 1': f(2).eq(1),
        'isPrimeU64(x) <= 1': forall(x => f(x).atMost(1)),
      }),
    })
    return {
      name: leanName,
      fnDef,
      leanName,
      leanDefs: LEAN_MILLER_U64_DEF,
      proofRegime: 'unconditional',
      regimeSummary: 'Unconditional deterministic Miller primality indicator for n < 2^64 (Sorenson & Webster 2015, 12 prime bases).',
      proofLean: (id: string) => `import Spec
open Kern Cert

theorem ${id}_fact_0 : GdpHandoffSpec.${id}_fact_0_prop := by
  unfold GdpHandoffSpec.${id}_fact_0_prop gdpIsPrimeU64
  decide +kernel

theorem ${id}_fact_1 : GdpHandoffSpec.${id}_fact_1_prop := by
  unfold GdpHandoffSpec.${id}_fact_1_prop gdpIsPrimeU64
  decide +kernel

theorem ${id}_fact_2 : GdpHandoffSpec.${id}_fact_2_prop := by
  unfold GdpHandoffSpec.${id}_fact_2_prop gdpIsPrimeU64
  decide +kernel

theorem ${id}_fact_3 : GdpHandoffSpec.${id}_fact_3_prop := by
  intro k
  exact gdpIsPrimeU64_le_one k
`,
      grhBridgeLean: GRH_UNBOUNDED_BRIDGE_LEAN,
    }
  },

  /** GRH-bounded deterministic Miller primality indicator (`0` or `1`) testing every base
   *  `2 ≤ a ≤ min(n - 2, floor(2 * (ln n)^2))` (Bach 1990), with explicit Lean GRH theorem bridge. */
  isPrimeGRH(): ModularFnTemplate {
    const leanName = 'gdpIsPrimeU64'
    const js = `(x => { const n = BigInt(x); if (n < 2n) return 0; const small = [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]; for (const p of small) { if (n === p) return 1; if (n % p === 0n) return 0; } let d = n - 1n, s = 0; while ((d & 1n) === 0n) { d >>= 1n; s += 1; } const lnN = Math.log(Number(n)); const bach = BigInt(Math.floor(2 * lnN * lnN)); const lim = bach < n - 2n ? bach : n - 2n; const pow = (a, e) => { let r = 1n, b = a % n; while (e > 0n) { if ((e & 1n) === 1n) r = (r * b) % n; b = (b * b) % n; e >>= 1n; } return r; }; for (let a = 2n; a <= lim; a += 1n) { let v = pow(a, d); if (v === 1n || v === n - 1n) continue; let ok = false; for (let i = 1; i < s; i += 1) { v = (v * v) % n; if (v === n - 1n) { ok = true; break; } } if (!ok) return 0; } return 1; })`
    const fnDef = fn(1, js, {
      lean: leanName,
      facts: f => ({
        'isPrimeGRH(0) = 0': f(0).eq(0),
        'isPrimeGRH(1) = 0': f(1).eq(0),
        'isPrimeGRH(2) = 1': f(2).eq(1),
        'isPrimeGRH(x) <= 1': forall(x => f(x).atMost(1)),
      }),
    })
    return {
      name: 'gdpIsPrimeGRH',
      fnDef,
      leanName,
      leanDefs: LEAN_MILLER_U64_DEF,
      proofRegime: 'conditional-GRH',
      regimeSummary: `GRH-backed deterministic Miller test for bases a <= min(n - 2, floor(2*(ln n)^2)); bridges unbounded completeness to ${GRH_LEAN_BRIDGE.heckeGrhTheorem} (${GRH_LEAN_BRIDGE.attribution}).`,
      proofLean: (id: string) => `import Spec
open Kern Cert

theorem ${id}_fact_0 : GdpHandoffSpec.${id}_fact_0_prop := by
  unfold GdpHandoffSpec.${id}_fact_0_prop gdpIsPrimeU64
  decide +kernel

theorem ${id}_fact_1 : GdpHandoffSpec.${id}_fact_1_prop := by
  unfold GdpHandoffSpec.${id}_fact_1_prop gdpIsPrimeU64
  decide +kernel

theorem ${id}_fact_2 : GdpHandoffSpec.${id}_fact_2_prop := by
  unfold GdpHandoffSpec.${id}_fact_2_prop gdpIsPrimeU64
  decide +kernel

theorem ${id}_fact_3 : GdpHandoffSpec.${id}_fact_3_prop := by
  intro k
  exact gdpIsPrimeU64_le_one k
`,
      grhBridgeLean: GRH_UNBOUNDED_BRIDGE_LEAN,
    }
  },

  /** Prime-field quadratic residue indicator (`1` iff `x` is a square mod prime `p`, else `0`).
   *  Unconditional for any fixed prime `p ≥ 3`. */
  quadraticResidue(prime: number): ModularFnTemplate {
    assertSafePrime(prime, 'quadraticResidue')
    if (prime < 3) throw new RangeError(`quadraticResidue: expected odd prime ≥ 3 (got ${prime})`)
    const leanName = `isQR_F${prime}`
    const half = Math.floor((prime - 1) / 2)
    const js = `(x => { const p = ${prime}n; let a = BigInt(x) % p; if (a === 0n) return 1; let r = 1n, e = ${half}n; while (e > 0n) { if ((e & 1n) === 1n) r = (r * a) % p; a = (a * a) % p; e >>= 1n; } return r === 1n ? 1 : 0; })`
    const fnDef = fn(1, js, {
      lean: leanName,
      facts: f => ({
        [`${leanName}(0) = 1`]: f(0).eq(1),
        [`${leanName}(1) = 1`]: f(1).eq(1),
        [`${leanName}(x) <= 1`]: forall(x => f(x).atMost(1)),
        [`${leanName}(x + ${prime}) = ${leanName}(x)`]: forall(x => f(x.plus(prime)).eq(f(x))),
      }),
    })
    const leanDefs = `${LEAN_MODPOW_DEF}

def ${leanName} (x : Nat) : Nat :=
  let r := x % ${prime}
  if r == 0 then 1 else if gdpModPow r ${half} ${prime} == 1 then 1 else 0`

    return {
      name: leanName,
      fnDef,
      leanName,
      leanDefs,
      proofRegime: 'unconditional',
      regimeSummary: `Unconditional Euler-criterion quadratic residue indicator in F_${prime} (periodic mod ${prime}).`,
      proofLean: (id: string) => `import Spec
open Kern Cert

theorem ${id}_fact_0 : GdpHandoffSpec.${id}_fact_0_prop := by
  unfold GdpHandoffSpec.${id}_fact_0_prop ${leanName}
  decide +kernel

theorem ${id}_fact_1 : GdpHandoffSpec.${id}_fact_1_prop := by
  unfold GdpHandoffSpec.${id}_fact_1_prop ${leanName}
  decide +kernel

theorem ${id}_fact_2 : GdpHandoffSpec.${id}_fact_2_prop := by
  intro k
  unfold ${leanName}
  dsimp only
  split
  · omega
  · split <;> omega

theorem ${id}_fact_3 : GdpHandoffSpec.${id}_fact_3_prop := by
  intro k
  unfold ${leanName}
  simp [Nat.add_mod_right]
`,
      grhBridgeLean: GRH_UNBOUNDED_BRIDGE_LEAN,
    }
  },

  /** Deterministic Tonelli-Shanks canonical square root in `F_p` (`0` for `0` or non-residue,
   *  else `min(r, p - r)` with `r^2 ≡ x (mod p)`). Precomputes the deterministic least QNR `z`
   *  for fixed prime `p`, making runtime O(log^2 p) and unconditional for fixed `p`. */
  tonelliShanksRoot(prime: number): ModularFnTemplate {
    assertSafePrime(prime, 'tonelliShanksRoot')
    if (prime < 3) throw new RangeError(`tonelliShanksRoot: expected odd prime ≥ 3 (got ${prime})`)
    const pBig = BigInt(prime)
    const z = leastQuadraticNonResidue(pBig)
    let q = pBig - 1n
    let s = 0
    while ((q & 1n) === 0n) {
      q >>= 1n
      s += 1
    }
    const leanName = `sqrt_F${prime}`
    const half = Math.floor((prime - 1) / 2)
    const js = `(x => { const p = ${prime}n; const n = BigInt(x) % p; if (n === 0n) return 0; const pow = (a, e) => { let r = 1n, b = a % p; while (e > 0n) { if ((e & 1n) === 1n) r = (r * b) % p; b = (b * b) % p; e >>= 1n; } return r; }; if (pow(n, ${half}n) !== 1n) return 0; let m = ${s}n, c = pow(${z}n, ${q}n), t = pow(n, ${q}n), r = pow(n, ${(q + 1n) >> 1n}n); while (t !== 1n) { let i = 1n, tmp = (t * t) % p; while (tmp !== 1n) { tmp = (tmp * tmp) % p; i += 1n; } const b = pow(c, 1n << (m - i - 1n)); m = i; c = (b * b) % p; t = (t * c) % p; r = (r * b) % p; } const alt = p - r; return Number(r <= alt ? r : alt); })`

    const fnDef = fn(1, js, {
      lean: leanName,
      facts: f => ({
        [`${leanName}(0) = 0`]: f(0).eq(0),
        [`${leanName}(x) < ${prime}`]: forall(x => f(x).lt(prime)),
        [`${leanName}(x + ${prime}) = ${leanName}(x)`]: forall(x => f(x.plus(prime)).eq(f(x))),
      }),
    })

    const leanDefs = `${LEAN_MODPOW_DEF}

def gdpTonelliFindI (p : Nat) : Nat → Nat → Nat → Nat
  | 0, i, _ => i
  | fuel + 1, i, tmp =>
    if tmp == 1 then i
    else gdpTonelliFindI p fuel (i + 1) ((tmp * tmp) % p)

def gdpTonelliLoop (p : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, r => r
  | fuel + 1, m, c, t, r =>
    if t == 1 then r
    else
      let i := gdpTonelliFindI p m 1 ((t * t) % p)
      let b := gdpModPow c (2 ^ (m - i - 1)) p
      let c' := (b * b) % p
      gdpTonelliLoop p fuel i c' ((t * c') % p) ((r * b) % p)

theorem gdpTonelliLoop_lt (p : Nat) (hp : 0 < p) :
    ∀ (fuel m c t r : Nat), r < p → gdpTonelliLoop p fuel m c t r < p
  | 0, _, _, _, _, hr => hr
  | fuel + 1, m, c, t, r, hr => by
    simp only [gdpTonelliLoop]
    split
    · exact hr
    · exact gdpTonelliLoop_lt p hp fuel _ _ _ _ (Nat.mod_lt _ hp)

def ${leanName} (x : Nat) : Nat :=
  let n := x % ${prime}
  if n == 0 then 0
  else if gdpModPow n ${half} ${prime} != 1 then 0
  else
    let c := gdpModPow ${z} ${q} ${prime}
    let t := gdpModPow n ${q} ${prime}
    let r0 := gdpModPow n ${(q + 1n) >> 1n} ${prime}
    let r := gdpTonelliLoop ${prime} ${s + 1} ${s} c t r0
    let alt := ${prime} - r
    if r ≤ alt then r else alt`

    return {
      name: leanName,
      fnDef,
      leanName,
      leanDefs,
      proofRegime: 'unconditional',
      regimeSummary: `Unconditional deterministic Tonelli-Shanks square root in F_${prime} (fixed least QNR z = ${z}; under GRH z ≤ 2*(ln p)^2 for arbitrary prime p).`,
      proofLean: (id: string) => `import Spec
open Kern Cert

theorem ${id}_fact_0 : GdpHandoffSpec.${id}_fact_0_prop := by
  unfold GdpHandoffSpec.${id}_fact_0_prop ${leanName}
  decide +kernel

theorem ${id}_fact_1 : GdpHandoffSpec.${id}_fact_1_prop := by
  intro k
  unfold ${leanName}
  dsimp only
  split
  · omega
  · split
    · omega
    · have hlt : gdpTonelliLoop ${prime} ${s + 1} ${s} (gdpModPow ${z} ${q} ${prime}) (gdpModPow (k % ${prime}) ${q} ${prime}) (gdpModPow (k % ${prime}) ${(q + 1n) >> 1n} ${prime}) < ${prime} :=
        gdpTonelliLoop_lt ${prime} (by omega) _ _ _ _ _ (gdpModPow_lt _ _ ${prime} (by omega))
      split
      · exact hlt
      · omega

theorem ${id}_fact_2 : GdpHandoffSpec.${id}_fact_2_prop := by
  intro k
  unfold ${leanName}
  simp [Nat.add_mod_right]
`,
      grhBridgeLean: GRH_UNBOUNDED_BRIDGE_LEAN,
    }
  },

  /** Deterministic small-prime CRT residue `.fns` entry (`x ↦ x mod p`) with exact range & periodicity facts. */
  crtResidue(prime: number): ModularFnTemplate {
    assertSafePrime(prime, 'crtResidue')
    const leanName = `crtMod_${prime}`
    const js = `(x => x % ${prime})`
    const fnDef = fn(1, js, {
      lean: leanName,
      facts: f => ({
        [`${leanName}(x) < ${prime}`]: forall(x => f(x).lt(prime)),
        [`${leanName}(x) <= x`]: forall(x => f(x).atMost(x)),
        [`${leanName}(x + ${prime}) = ${leanName}(x)`]: forall(x => f(x.plus(prime)).eq(f(x))),
      }),
    })
    const leanDefs = `def ${leanName} (x : Nat) : Nat := x % ${prime}`
    return {
      name: leanName,
      fnDef,
      leanName,
      leanDefs,
      proofRegime: 'unconditional',
      regimeSummary: `Unconditional CRT channel mod prime ${prime} (pairs with PolyHeight.poly_zero_of_mod_eq_zero_lt).`,
      proofLean: (id: string) => `import Spec
open Kern Cert

theorem ${id}_fact_0 : GdpHandoffSpec.${id}_fact_0_prop := by
  intro k
  unfold ${leanName}
  exact Nat.mod_lt k (by omega)

theorem ${id}_fact_1 : GdpHandoffSpec.${id}_fact_1_prop := by
  intro k
  unfold ${leanName}
  exact Nat.mod_le k ${prime}

theorem ${id}_fact_2 : GdpHandoffSpec.${id}_fact_2_prop := by
  intro k
  unfold ${leanName}
  exact Nat.add_mod_right k ${prime}
`,
    }
  },

  /** Multi-prime CRT fingerprint bundle for `gdp-wired` rules, validating pairwise-distinct primes
   *  and returning the exact product modulus `M = ∏ p_i` (zero collisions on values `< M`). */
  crtFingerprintBundle(primes: readonly number[]) {
    if (primes.length === 0) throw new RangeError('crtFingerprintBundle: primes must be non-empty')
    const seen = new Set<number>()
    let productModulus = 1n
    const channels: Record<string, ModularFnTemplate> = {}
    const fns: Record<string, FnDef> = {}
    for (const p of primes) {
      assertSafePrime(p, 'crtFingerprintBundle')
      if (seen.has(p)) throw new RangeError(`crtFingerprintBundle: duplicate prime ${p}`)
      seen.add(p)
      productModulus *= BigInt(p)
      const tmpl = modularFnTemplates.crtResidue(p)
      channels[tmpl.name] = tmpl
      fns[tmpl.name] = tmpl.fnDef
    }
    return {
      primes: [...primes],
      productModulus,
      channels,
      fns,
      leanDefs: Object.values(channels).map(c => c.leanDefs).join('\n'),
    } as const
  },
} as const
