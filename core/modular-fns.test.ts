import {describe, expect, test} from 'bun:test'
import {fun, nat, proveDecision, proveRule, rule, when} from './dsl.ts'
import {interpret, loadJs} from './machine.ts'
import {toLean} from '../lean-kernel/emit.ts'
import {emitFactObligation, specSha256} from '../lean-kernel/handoff.ts'
import {
  CRT_PRIMES_16BIT,
  CRT_PRIMES_31BIT,
  CRT_PRIMES_8BIT,
  GRH_LEAN_BRIDGE,
  MILLER_BASES_U32,
  MILLER_BASES_U64,
  MILLER_BASES_U64_SINCLAIR,
  SORENSON_WEBSTER_12_BOUND,
  U32_MAX,
  U64_MAX,
  bigintLn,
  crtCombine,
  crtEqualBounded,
  crtFingerprint,
  crtFingerprintPoly,
  egcd,
  findMillerWitness,
  gcd,
  grhMillerBaseBound,
  isPrimeGRH,
  isPrimeU64,
  isQuadraticResidue,
  jacobiSymbol,
  leastQuadraticNonResidue,
  legendreSymbol,
  millerPrimalityCertificate,
  modAdd,
  modInv,
  modMul,
  modNorm,
  modPow,
  modSub,
  modularFnTemplates,
  nextPrimeGRH,
  nextPrimeU64,
  passesStrongProbablePrime,
  selectCrtPrimesForBound,
  tonelliShanks,
  tonelliShanksBoth,
} from './modular-fns.ts'

function trialIsPrime(n: number): boolean {
  if (n < 2) return false
  if (n % 2 === 0) return n === 2
  for (let d = 3; d * d <= n; d += 2) {
    if (n % d === 0) return false
  }
  return true
}

describe('modular arithmetic primitives', () => {
  test('modNorm, modAdd, modSub, modMul handle negative and large values cleanly', () => {
    expect(modNorm(-1n, 7n)).toBe(6n)
    expect(modNorm(-14n, 7n)).toBe(0n)
    expect(modNorm(15n, 7n)).toBe(1n)
    expect(modAdd(5n, 6n, 7n)).toBe(4n)
    expect(modSub(2n, 5n, 7n)).toBe(4n)
    expect(modMul(-3n, 5n, 7n)).toBe(6n)
    expect(() => modNorm(1n, 0n)).toThrow(RangeError)
    expect(() => modNorm(1n, -5n)).toThrow(RangeError)
  })

  test('modPow handles edge cases and Fermat Little Theorem over 256-bit primes', () => {
    expect(modPow(123n, 456n, 1n)).toBe(0n)
    expect(modPow(0n, 0n, 7n)).toBe(1n)
    expect(modPow(2n, 10n, 1000n)).toBe(24n)
    expect(modPow(-2n, 3n, 7n)).toBe(6n)
    expect(() => modPow(2n, -1n, 7n)).toThrow(RangeError)

    // secp256k1 field prime: p = 2^256 - 2^32 - 977
    const secpP = (1n << 256n) - (1n << 32n) - 977n
    expect(modPow(5n, secpP - 1n, secpP)).toBe(1n)
    expect(modPow(secpP - 3n, secpP - 1n, secpP)).toBe(1n)
  })

  test('egcd and modInv satisfy Bezout identity and invertibility conditions', () => {
    const pairs: readonly (readonly [bigint, bigint])[] = [
      [0n, 0n],
      [0n, 17n],
      [-24n, 18n],
      [1071n, 462n],
      [65537n, (1n << 61n) - 1n],
      [(1n << 128n) + 51n, (1n << 127n) - 1n],
    ]
    for (const [a, b] of pairs) {
      const {gcd: g, x, y} = egcd(a, b)
      expect(g).toBeGreaterThanOrEqual(0n)
      expect(g).toBe(gcd(a, b))
      expect(a * x + b * y).toBe(g)
    }

    expect(modInv(3n, 11n)).toBe(4n)
    expect(modInv(-3n, 11n)).toBe(7n)
    expect(modInv(6n, 9n)).toBeNull()
    expect(modInv(5n, 1n)).toBeNull()
    expect(modInv(5n, 0n)).toBeNull()

    // BN254 scalar field prime r
    const bn254R = 21888242871839275222246405745257275088548364400416034343698204186575808495617n
    const inv = modInv(123456789012345678901n, bn254R)
    expect(inv).not.toBeNull()
    expect(modMul(123456789012345678901n, inv!, bn254R)).toBe(1n)
  })
})

describe('deterministic Miller primality (u64 unconditional & GRH-bounded)', () => {
  test('agrees with exact trial division on all integers 0..2000 for both u64 and forced GRH scan', () => {
    for (let n = 0; n <= 2000; n += 1) {
      const expected = trialIsPrime(n)
      expect(isPrimeU64(BigInt(n))).toBe(expected)
      expect(isPrimeGRH(BigInt(n), {forceGrhScan: true})).toBe(expected)
    }
  })

  test('rejects Carmichael numbers unconditionally with valid witnesses', () => {
    const carmichaels = [
      561n,
      1105n,
      1729n,
      2465n,
      2821n,
      6601n,
      8911n,
      41041n,
      172081n,
      56052361n,
      118901521n,
      172947529n,
      216821881n,
      228842209n,
      1299963601n,
      2301745249n,
      9624742921n,
    ]
    for (const c of carmichaels) {
      expect(isPrimeU64(c)).toBe(false)
      const cert = millerPrimalityCertificate(c)
      expect(cert.isPrime).toBe(false)
      expect(cert.proofRegime).toBe('unconditional')
      if (!cert.isPrime && cert.witnessKind === 'miller-strong-witness') {
        expect(passesStrongProbablePrime(c, cert.witness)).toBe(false)
      }
    }
  })

  test('rejects famous strong pseudoprimes including >2^64 and Sorenson-Webster 12-base bound', () => {
    // 2047 = 23 * 89 is spsp(2) and has small prime divisor 23; direct Miller check catches base 3.
    expect(findMillerWitness(2047n, [2n, 3n])).toBe(3n)
    const cert2047 = millerPrimalityCertificate(2047n, {forceGrhScan: true})
    expect(cert2047).toMatchObject({isPrime: false, witness: 23n, witnessKind: 'small-divisor', proofRegime: 'unconditional'})

    const strongPseudoprimes: readonly (readonly [bigint, bigint])[] = [
      [1_373_653n, 5n], // OEIS A014233 a(2): spsp(2, 3)
      [25_326_001n, 7n], // a(3): spsp(2, 3, 5)
      [3_215_031_751n, 11n], // a(4): spsp(2..7)
      [2_152_302_898_747n, 13n], // a(5): spsp(2..11)
      [3_474_749_660_383n, 17n], // a(6): spsp(2..13)
      [341_550_071_728_321n, 23n], // a(7) = a(8): spsp(2..19), first witness 23
      [3_825_123_056_546_413_051n, 37n], // a(9) = a(10) = a(11): spsp(2..31), first witness 37
      [318_665_857_834_031_151_167_461n, 14n], // > 2^64, spsp(2..31); composite base 14 = 2*7 is a strong witness!
      [SORENSON_WEBSTER_12_BOUND, 22n], // > 2^81, spsp(2..37); composite base 22 = 2*11 is a strong witness!
    ]

    for (const [n, expectedWitness] of strongPseudoprimes) {
      if (n <= U64_MAX) {
        expect(isPrimeU64(n)).toBe(false)
        expect(findMillerWitness(n, MILLER_BASES_U64_SINCLAIR)).not.toBeNull()
      }
      const cert = millerPrimalityCertificate(n, {forceGrhScan: true})
      expect(cert.isPrime).toBe(false)
      expect(cert.proofRegime).toBe('unconditional')
      if (!cert.isPrime) {
        expect(cert.witnessKind).toBe('miller-strong-witness')
        expect(cert.witness).toBe(expectedWitness)
        expect(passesStrongProbablePrime(n, cert.witness)).toBe(false)
      }
    }

    // Confirm Sorenson-Webster bound genuinely fools the 12 prime bases (including 2 and 11 individually)
    // yet is caught unconditionally by composite base 22 = 2 * 11 in the GRH integer-range scan.
    expect(findMillerWitness(SORENSON_WEBSTER_12_BOUND, MILLER_BASES_U64)).toBeNull()
    expect(passesStrongProbablePrime(SORENSON_WEBSTER_12_BOUND, 2n)).toBe(true)
    expect(passesStrongProbablePrime(SORENSON_WEBSTER_12_BOUND, 11n)).toBe(true)
    expect(passesStrongProbablePrime(SORENSON_WEBSTER_12_BOUND, 22n)).toBe(false)
    expect(isPrimeGRH(SORENSON_WEBSTER_12_BOUND)).toBe(false)
  })

  test('certifies boundary u32/u64 primes unconditionally and >u64 primes under explicit GRH regime', () => {
    const u64Primes = [
      (1n << 31n) - 1n, // Mersenne prime M31
      U32_MAX - 4n, // largest u32 prime: 2^32 - 5
      (1n << 61n) - 1n, // Mersenne prime M61
      U64_MAX - 58n, // largest u64 prime: 2^64 - 59
    ]
    for (const p of u64Primes) {
      expect(isPrimeU64(p)).toBe(true)
      const cert = millerPrimalityCertificate(p)
      expect(cert.isPrime).toBe(true)
      expect(cert.proofRegime).toBe('unconditional')
      if (p <= U32_MAX) {
        expect(findMillerWitness(p, MILLER_BASES_U32)).toBeNull()
      }
    }

    expect(isPrimeU64(U64_MAX)).toBe(false)
    expect(() => isPrimeU64(-1n)).toThrow(RangeError)
    expect(() => isPrimeU64(U64_MAX + 1n)).toThrow(RangeError)

    // Beyond u64: Mersenne primes M89 and M107
    const m89 = (1n << 89n) - 1n
    const cert89 = millerPrimalityCertificate(m89)
    expect(cert89.isPrime).toBe(true)
    expect(cert89.proofRegime).toBe('conditional-GRH')
    if (cert89.isPrime) {
      expect(cert89.basis).toBe('grh-miller')
      expect(cert89.grhBound).toBe(grhMillerBaseBound(m89))
      expect(cert89.leanBridgeTheorem).toContain(GRH_LEAN_BRIDGE.heckeGrhTheorem)
    }

    // M89 + 2 is composite and refuted unconditionally even past u64
    const comp89 = millerPrimalityCertificate(m89 + 2n)
    expect(comp89.isPrime).toBe(false)
    expect(comp89.proofRegime).toBe('unconditional')

    // Large bigint log/bound does not overflow IEEE-754 Number
    const huge = (1n << 2048n) + 1n
    expect(Number.isFinite(bigintLn(huge))).toBe(true)
    const hugeBound = grhMillerBaseBound(huge)
    expect(hugeBound).toBeGreaterThan(4_000_000n)
    expect(hugeBound).toBeLessThan(4_100_000n)

    expect(nextPrimeU64(100n)).toBe(101n)
    expect(nextPrimeGRH(U64_MAX)).toBe(U64_MAX + 14n) // 2^64 + 13 is prime
  })
})

describe('quadratic residues & deterministic Tonelli-Shanks', () => {
  test('matches exact squares exhaustively across primes covering all residue classes mod 8', () => {
    const primes = [2n, 3n, 5n, 7n, 13n, 17n, 29n, 37n, 41n, 97n, 113n, 257n]
    for (const p of primes) {
      const squares = new Set<bigint>()
      for (let x = 0n; x < p; x += 1n) squares.add((x * x) % p)

      for (let a = 0n; a < p; a += 1n) {
        const expectedQR = squares.has(a)
        expect(isQuadraticResidue(a, p)).toBe(expectedQR)
        if (p > 2n) {
          const leg = legendreSymbol(a, p)
          const jac = jacobiSymbol(a, p)
          expect(jac).toBe(leg)
          expect(leg === 0 || leg === 1).toBe(expectedQR)
        }
        const root = tonelliShanks(a, p)
        if (expectedQR) {
          expect(root).not.toBeNull()
          expect((root! * root!) % p).toBe(a)
          expect(root!).toBeLessThanOrEqual(p - root!)
          const both = tonelliShanksBoth(a, p)
          expect(both).not.toBeNull()
          expect((both![0] * both![0]) % p).toBe(a)
          expect((both![1] * both![1]) % p).toBe(a)
        } else {
          expect(root).toBeNull()
          expect(tonelliShanksBoth(a, p)).toBeNull()
        }
      }

      if (p >= 5n) {
        const z = leastQuadraticNonResidue(p)
        expect(legendreSymbol(z, p)).toBe(-1)
        expect(z).toBeLessThanOrEqual(grhMillerBaseBound(p))
      }
    }
  })

  test('computes deterministic square roots in 256-bit ZK / Ethereum prime fields (BN254 & secp256k1)', () => {
    // BN254 scalar field r: r - 1 is divisible by 2^28 (stresses deep Tonelli-Shanks loop!)
    const bn254R = 21888242871839275222246405745257275088548364400416034343698204186575808495617n
    const x = 98765432109876543210987654321n
    const sq = modMul(x, x, bn254R)
    const root = tonelliShanks(sq, bn254R)
    expect(root).not.toBeNull()
    expect(modMul(root!, root!, bn254R)).toBe(sq)
    expect(root === x || root === bn254R - x).toBe(true)

    // Non-residue modulo BN254 scalar field returns null
    const qnr = leastQuadraticNonResidue(bn254R)
    expect(tonelliShanks(qnr, bn254R)).toBeNull()

    // secp256k1 prime p ≡ 3 (mod 4) fast path
    const secpP = (1n << 256n) - (1n << 32n) - 977n
    const sq2 = modMul(x, x, secpP)
    const root2 = tonelliShanks(sq2, secpP)
    expect(root2).not.toBeNull()
    expect(modMul(root2!, root2!, secpP)).toBe(sq2)
  })
})

describe('deterministic small-prime CRT fingerprinting', () => {
  test('crtCombine reconstructs exact values and rejects non-coprime moduli', () => {
    const primes = CRT_PRIMES_16BIT.slice(0, 4)
    const prod = primes.reduce((a, b) => a * b, 1n)
    const sample = 123456789012345678n % prod
    const fp = crtFingerprint(sample, primes)
    const combined = crtCombine(fp, primes)
    expect(combined.modulus).toBe(prod)
    expect(combined.value).toBe(sample)

    expect(() => crtCombine([1n, 2n], [6n, 9n])).toThrow(RangeError)
    expect(() => crtCombine([1n], [3n, 5n])).toThrow(RangeError)
  })

  test('crtFingerprintPoly matches exact polynomial evaluation mod every prime', () => {
    // P(x) = 7 - 3x + 11x^2 + 5x^3
    const coeffs = [7n, -3n, 11n, 5n]
    const x = 100_003n
    const exact = 7n - 3n * x + 11n * x * x + 5n * x * x * x
    const primes = CRT_PRIMES_31BIT.slice(0, 4)
    const polyFp = crtFingerprintPoly(coeffs, x, primes)
    const directFp = crtFingerprint(exact, primes)
    expect(polyFp).toEqual(directFp)
  })

  test('crtEqualBounded certifies bounded equality and flags insufficient modulus products', () => {
    const bound = 1n << 128n
    const primes = selectCrtPrimesForBound(bound)
    expect(primes.reduce((a, b) => a * b, 1n)).toBeGreaterThan(bound)

    const a = (1n << 120n) + 42n
    const eqRes = crtEqualBounded(a, a, bound, primes)
    expect(eqRes.equal).toBe(true)
    expect(eqRes.sufficient).toBe(true)

    const neqRes = crtEqualBounded(a, a + 1n, bound, primes)
    expect(neqRes.equal).toBe(false)
    expect(neqRes.sufficient).toBe(true)

    // Insufficient product: two 8-bit primes have product 251 * 241 = 60491 < 100000
    const tinyPrimes = CRT_PRIMES_8BIT.slice(0, 2)
    const prodTiny = tinyPrimes[0]! * tinyPrimes[1]!
    const collision = crtEqualBounded(5n, 5n + prodTiny, 100_000n, tinyPrimes)
    expect(collision.equal).toBe(true)
    expect(collision.sufficient).toBe(false)

    // Extending beyond a tiny pool automatically generates fresh deterministic primes
    const extended = selectCrtPrimesForBound(1n << 80n, CRT_PRIMES_8BIT.slice(0, 2))
    expect(extended.reduce((acc, p) => acc * p, 1n)).toBeGreaterThan(1n << 80n)
    expect(new Set(extended).size).toBe(extended.length)
  })
})

describe('gdp-wired .fns integration & Lean 4.37.1 handoff templates', () => {
  test('proves stateful rules & decisions using modularFnTemplates and refutes broken variants', () => {
    const p = 97
    const powTmpl = modularFnTemplates.modPowByConst(5, p)
    const invTmpl = modularFnTemplates.modInvInField(p)
    const mulTmpl = modularFnTemplates.modMulByConst(13, p)
    const qrTmpl = modularFnTemplates.quadraticResidue(p)
    const sqrtTmpl = modularFnTemplates.tonelliShanksRoot(p)
    const primeTmpl = modularFnTemplates.isPrimeU64()

    // 1. Field accumulator rule: state always stays strictly within F_97.
    const fieldAcc = (bug?: 'unreduced') =>
      rule('field-acc')
        .inputs({x: nat})
        .state({acc: 1, invVal: 0, rootVal: 0, qrVal: 1, primeVal: 0})
        .fns({
          pow: powTmpl.fnDef,
          inv: invTmpl.fnDef,
          mul: mulTmpl.fnDef,
          qr: qrTmpl.fnDef,
          sqrt: sqrtTmpl.fnDef,
          isP: primeTmpl.fnDef,
        })
        .step(({x, acc, pow, inv, mul, qr, sqrt, isP}) => ({
          acc: bug ? acc.plus(x).plus(1) : mul(pow(x)),
          invVal: inv(x),
          rootVal: sqrt(x),
          qrVal: qr(x),
          primeVal: isP(x),
        }))

    const ok = fieldAcc()
    const okLaws = [
      ok.law('acc stays in F_97', ({acc}) => acc.lt(p)),
      ok.law('inv stays in F_97', ({invVal}) => invVal.lt(p)),
      ok.law('sqrt stays in F_97', ({rootVal}) => rootVal.lt(p)),
      ok.law('qr indicator is boolean', ({qrVal}) => qrVal.atMost(1)),
      ok.law('prime indicator is boolean', ({primeVal}) => primeVal.atMost(1)),
    ]
    expect(proveRule(ok, okLaws, {search: false})).toMatchObject({proven: true, checked: true})

    // Broken variant fails proof
    const bad = fieldAcc('unreduced')
    const badLaw = bad.law('acc stays in F_97', ({acc}) => acc.lt(p))
    expect(proveRule(bad, [badLaw], {search: {ms: 1000}}).proven).toBe(false)

    // Interpreter and compiled JS runtimes agree across inputs and match BigInt oracle!
    const m = ok.machine
    const interp = interpret(m)
    const comp = loadJs(m)
    let stI = interp.init({})
    let stC = comp.init({})
    for (const x of [0, 1, 2, 3, 4, 17, 42, 96, 97, 98, 561, 1009]) {
      stI = interp.step({}, stI, {x})
      stC = comp.step({}, stC, {x})
      expect(stC.scalars).toEqual(stI.scalars)
      const pBig = BigInt(p)
      expect(stI.scalars.acc).toBe(Number(modMul(13n, modPow(5n, BigInt(x), pBig), pBig)))
      expect(stI.scalars.invVal).toBe(Number(modInv(BigInt(x), pBig) ?? 0n))
      expect(stI.scalars.rootVal).toBe(Number(tonelliShanks(BigInt(x), pBig) ?? 0n))
      expect(stI.scalars.qrVal).toBe(isQuadraticResidue(BigInt(x), pBig) ? 1 : 0)
      expect(stI.scalars.primeVal).toBe(isPrimeU64(BigInt(x)) ? 1 : 0)
    }
  })

  test('CRT fingerprint bundle proves bounded residue invariants & decision laws', () => {
    const bundle = modularFnTemplates.crtFingerprintBundle([251, 241, 239])
    expect(bundle.productModulus).toBe(251n * 241n * 239n)

    const hashFn = fun('crtHash')
      .inputs({v: nat})
      .fns(bundle.fns)
      .returns(({v, crtMod_251, crtMod_241, crtMod_239}) => ({
        r0: crtMod_251!(v),
        r1: crtMod_241!(v),
        r2: crtMod_239!(v),
      }))

    const bounded = hashFn.law(
      'residues lie below each CRT prime',
      () => [],
      o => o.r0.lt(251).and(o.r1.lt(241)).and(o.r2.lt(239)),
    )
    expect(proveDecision(bounded)).toMatchObject({proven: true, checked: true})
    const expected = {
      r0: 1_000_000 % 251,
      r1: 1_000_000 % 241,
      r2: 1_000_000 % 239,
    }
    expect(hashFn.compiled()({v: 1_000_000})).toEqual(expected)
    const interpHash = interpret(hashFn.rule.machine)
    const stHash = interpHash.step({}, interpHash.init({}), {v: 1_000_000})
    expect({r0: stHash.scalars['out.r0'], r1: stHash.scalars['out.r1'], r2: stHash.scalars['out.r2']}).toEqual(expected)
  })

  test('emitFactObligation and toLean produce deterministic, sorry-free handoff bundles for every template', () => {
    const templates = [
      modularFnTemplates.modPowByConst(5, 97),
      modularFnTemplates.modMulByConst(13, 97),
      modularFnTemplates.modInvInField(97),
      modularFnTemplates.isPrimeU64(),
      modularFnTemplates.isPrimeGRH(),
      modularFnTemplates.quadraticResidue(97),
      modularFnTemplates.tonelliShanksRoot(97),
      modularFnTemplates.crtResidue(251),
    ]

    for (const [idx, tmpl] of templates.entries()) {
      const id = `modTmpl_${idx}`
      const r = rule(id)
        .inputs({x: nat})
        .state({y: 0})
        .fns({f: tmpl.fnDef})
        .step(({x, f}) => ({y: when(x.eq(0), f(0), f(x))}))
      const ob1 = emitFactObligation(id, r.machine, {defs: tmpl.leanDefs})
      const ob2 = emitFactObligation(id, r.machine, {defs: tmpl.leanDefs})
      expect(specSha256(ob1)).toBe(specSha256(ob2))
      expect(ob1.obligations.length).toBeGreaterThanOrEqual(2)

      const proof = tmpl.proofLean(id)
      expect(proof).not.toContain('sorry')
      expect(proof).not.toContain('admit')
      expect(proof).not.toContain('axiom ')
      for (const item of ob1.obligations) {
        expect(proof).toContain(`theorem ${item.theoremName}`)
      }

      const law = r.law('step stays defined', ({y}) => y.atLeast(0))
      const leanFile = toLean([{id, machine: r.machine, laws: [law], lean: {defs: tmpl.leanDefs, factsProof: proof}}])
      expect(leanFile).toContain('namespace GdpHandoffSpec')
      expect(leanFile).toContain(`#print axioms ${id}_facts_hold`)
    }

    // Verify GRH template explicitly references gln theorems (no ad-hoc axioms)
    const grhTmpl = modularFnTemplates.isPrimeGRH()
    expect(grhTmpl.proofRegime).toBe('conditional-GRH')
    expect(grhTmpl.grhBridgeLean).toContain('GaussianFoundations.Main.hecke')
    expect(grhTmpl.grhBridgeLean).toContain('_root_.RiemannHypothesis')
    expect(grhTmpl.grhBridgeLean).not.toMatch(/^\s*axiom\s+/m)
  })
})
