# Math Foundations & Deterministic Modular / GRH `.fns` Reference

This document summarizes `gdp-wired`'s self-contained Lean 4.37.1 mathematical foundation modules (`lean-kernel/foundations/`) and deterministic modular / prime-field / GRH-Miller `.fns` helpers (`core/modular-fns.ts`).

Every Lean foundation module compiles standalone on pinned **Lean 4.37.1** (`Init` Core only — **zero Mathlib dependency**, **zero `sorry`**, **zero warnings**), replays cleanly through `leanchecker --fresh`, and depends exclusively on Lean's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound` — never `Lean.ofReduceBool`, `Lean.trustCompiler`, or ad-hoc axioms).

---

## 1. Attribution & License

Portions of the Lean foundation designs and GRH theorem bridge are adapted from the open-source **`gln`** repository (`ForMathlib/` and `GaussianModel/Foundations/`), licensed under the **Apache License, Version 2.0**:

| `gdp-wired` Module | Adapted / Referenced `gln` Source (Apache-2.0) | Modifications for `gdp-wired` |
|---|---|---|
| `lean-kernel/foundations/SortedArray.lean` | `ForMathlib/Circuit/SortedArray.lean`, `ForMathlib/Circuit/Code.lean` | Re-implemented in pure Lean 4.37.1 Core (`Init` only); extended with FIFO-stable `insertSorted`, `popBest`, `removeFirst`, binary-search `lowerBound`, and order-book price-time priority (`askLe`, `bidLe`, `crossing_iff_best_crosses`). |
| `lean-kernel/foundations/QuadraticForm.lean` | `ForMathlib/LinearAlgebra/PositiveForm/WeaklyReduced.lean`, `IntegralVectors.lean` | Re-implemented over `Int` in pure Lean 4.37.1 Core (`sumFin`, `gramCols`, `IsWeaklyReduced`, `int_natAbs_le_sq`); added elementary integer PSD Cauchy-Schwarz and `decide +kernel`-friendly SOS (`checkSos`) & S-procedure (`checkQuadImplies`) checkers for AMM and Lyapunov invariants. |
| `lean-kernel/foundations/LatticeBounds.lean` | `ForMathlib/GeometryOfNumbers/Minkowski.lean`, `SmallKernel.lean` | Re-implemented without `MeasureTheory` or `Real`; self-contained `egcdNat`/`egcdInt`/`bezoutList`, primitive-vector extraction (`exists_eq_smul_dot_eq_one`), Chvátal-Gomory & Diophantine cut soundness, unimodular LLL primitives (`elemAdd`, `elemSwap`, `checkUnimodular`), and constructive finite pigeonhole + Siegel's Small-Kernel Lemma (`siegel_small_kernel`). |
| `lean-kernel/foundations/PolyHeight.lean` | `ForMathlib/Elimination/Ball.lean`, `DegreeHeightBounds.lean`, `SameSmallRelations.lean` | Re-implemented for `MvPoly` over `Int` in pure Lean 4.37.1 Core (`PolySizeLE`, degree & `ℓ₁`/`ℓ∞` height closure, `evalPoly_natAbs_le`, `evalPoly_mod_congr`, CRT zero-testing `poly_zero_of_height_bound_mod`, and `SameSmallRelations`). |
| `core/modular-fns.ts` (GRH bridge) | `GaussianModel/Foundations/RiemannHypothesisAndCodes.lean`, `Statement/HeckeRiemannHypothesis.lean` | Documents exact theorem bridge (`GaussianFoundations.Main.hecke`, `GaussianFoundations.Main.riemann`) for unbounded GRH-Miller primality and least quadratic non-residue bounds instead of introducing unproved ad-hoc axioms. |

---

## 2. Pure Lean 4.37.1 Foundation Modules (`lean-kernel/foundations/`)

### 2.1 `SortedArray.lean` (`GdpFoundations.SortedArray`)
Supports trading / order-book price-time priority rules and fixed-capacity sorted slot arrays.

- **Slot-array characterization:** `places`, `IsBefore`, `IsBefore.trans`, `exists_places_eq`, `forall_isBefore_iff`, `forall_isBefore_of_adjacent` (local adjacent checks imply global strict order & left-packing).
- **Order-preserving list operations:** `insertSorted` (FIFO-stable), `insertSorted_sorted`, `insertSorted_strict`, `best?_le_all`, `popBest_preserves_sorted`, `removeFirst_sorted`.
- **Verified binary search:** `lowerBound` and `lowerBound_spec` on `Array α`.
- **Price-time priority order book:** `Order`, `askLe` / `bidLe`, `insertAsk_preserves_priority`, `insertBid_preserves_priority`, `bestAsk_optimal`, `bestBid_optimal`, `crossing_iff_best_crosses` (an order pair crosses iff best bid and best ask cross), plus `decide +kernel`-checked `isSortedB_sound` (`sampleAskBook_sorted`).

**Audited axioms (12 theorems, 0 warnings, `leanchecker --fresh` passed):**
- `[propext]`: `insertSorted_sorted`, `insertSorted_strict`, `removeFirst_sorted`, `isSortedB_sound`
- `[propext, Classical.choice, Quot.sound]`: `exists_places_eq`, `forall_isBefore_iff`, `forall_isBefore_of_adjacent`, `lowerBound_spec`, `insertAsk_preserves_priority`, `insertBid_preserves_priority`, `crossing_iff_best_crosses`, `sampleAskBook_sorted`

### 2.2 `QuadraticForm.lean` (`GdpFoundations.QuadraticForm`)
Supports degree-2 Lyapunov invariants, AMM constant-product swaps, and integer PSD bounds.

- **Elementary inequalities:** `sq_nonneg`, `two_mul_le_sq_add_sq` (AM-GM), `four_mul_le_add_sq` (sum-form AM-GM), `int_natAbs_le_sq` (`|m| ≤ m²`), and exact `List Int` `cauchy_schwarz`.
- **Kernel-checkable SOS & S-procedure certificates (`decide +kernel` friendly):**
  - `checkSos (p : QuadPoly) (cert : SosCert) : Bool` with `checkSos_sound` (supports positive integer scale `s ≥ 1` so rational Cholesky / `LDLᵀ` certificates verify over exact `Int`!).
  - `checkQuadImplies (hyps : List QuadPoly) (goal : QuadPoly) (cert : QuadImpliesCert) : Bool` with `checkQuadImplies_sound` (proves `s · goal(x) = ∑ λᵢ Hᵢ(x) + ∑ wₖ (Lₖ(x))²` with `λᵢ ≥ 0, wₖ ≥ 0, s ≥ 1`).
  - Built-in verified examples via `decide +kernel`: `exPsd2_nonneg` (`2x² - 2xy + y² ≥ 0`), `ammSwap_constant_product` (Uniswap v2 no-arbitrage constant-product swap invariant `(x + Δx)(y - Δy) ≥ xy`), and `lyapunovDrop_nonneg`.
- **Matrix PSD & weakly reduced forms:** `IsPosSemidef` (`add`, `smul`, `diagonal`, `gramCols` for `Pᵀ Q P`, and general integer `IsPosSemidef.cauchy_schwarz`) plus `IsWeaklyReduced` (`mono`, `diagonal`).

**Audited axioms (13 theorems, 0 warnings, `leanchecker --fresh` passed):**
- `[propext, Classical.choice, Quot.sound]`: `two_mul_le_sq_add_sq`, `four_mul_le_add_sq`, `int_natAbs_le_sq`, `cauchy_schwarz`, `checkSos_sound`, `checkQuadImplies_sound`, `IsPosSemidef.cauchy_schwarz`, `IsPosSemidef.gramCols`, `IsPosSemidef.diagonal`, `IsWeaklyReduced.diagonal`, `exPsd2_nonneg`, `ammSwap_constant_product`, `lyapunovDrop_nonneg`

### 2.3 `LatticeBounds.lean` (`GdpFoundations.LatticeBounds`)
Backs Chvátal-Gomory cuts, LLL unimodular basis changes, and integer small-kernel existence without `MeasureTheory`.

- **GCD & multivariate Bézout:** self-contained `egcdNat`, `egcdInt`, `bezoutList`, and `exists_eq_smul_dot_eq_one` (primitive-vector extraction `a = d • m` with `u · m = 1`).
- **Cut soundness:** `cg_cut_sound` (exact integer Chvátal-Gomory / GCD cut strengthening matching `Cert.cutOk`) and `diophantine_infeasible_of_gcd_not_dvd`.
- **Unimodular change of basis:** `IsUnimodular` (`id`, `symm`, `trans`), LLL primitives `elemAdd_unimodular` (`I + k E_{p,q}`) and `elemSwap_unimodular`, `unimodular_preserves_sat`, `unimodular_cut_pullback`, and `decide +kernel`-friendly `checkUnimodular_sound` (`sampleU_unimodular`).
- **Constructive Pigeonhole & Siegel's Small-Kernel Lemma:** `fin_pigeonhole` and `siegel_small_kernel` (for any `m × n` integer matrix `A` with `|A i j| ≤ M` and `(n * M * H + 1)^m < (H + 1)^n`, there exists nonzero `z ∈ ker(A)` with `‖z‖_∞ ≤ H`).

**Audited axioms (15 theorems, 0 warnings, `leanchecker --fresh` passed):**
- `[propext, Quot.sound]`: `checkUnimodular_sound`, `sampleU_unimodular`
- `[propext, Classical.choice, Quot.sound]`: `egcdInt_bezout`, `egcdInt_dvd`, `bezoutList_dot`, `bezoutList_dvd`, `exists_eq_smul_dot_eq_one`, `cg_cut_sound`, `diophantine_infeasible_of_gcd_not_dvd`, `elemAdd_unimodular`, `elemSwap_unimodular`, `unimodular_preserves_sat`, `unimodular_cut_pullback`, `fin_pigeonhole`, `siegel_small_kernel`

### 2.4 `PolyHeight.lean` (`GdpFoundations.PolyHeight`)
Backs nonlinear `.fns` handoffs and bounded-height modular / CRT polynomial zero-testing.

- **Polynomial representation & norms:** `Mono`, `MvPoly`, `evalPoly`, `totalDegree`, `l1Height` (`∑ |cᵢ|`), `maxHeight` (`max |cᵢ|`), and `PolySizeLE g p := totalDegree p ≤ g ∧ l1Height p ≤ 2^g`.
- **Closure laws:** `evalPoly_{add,neg,scale,mul,pow}`, `totalDegree_{add,mul,pow}_le`, `l1Height_{add,scale,mul,pow}`, and `PolySizeLE.{mono,add,neg,mul}`.
- **Evaluation & CRT zero-testing:** `evalPoly_natAbs_le` (`|P(x)| ≤ l1Height P · B^(totalDegree P)`), `PolySizeLE.eval_natAbs_le`, `evalPoly_mod_congr`, `poly_zero_of_mod_eq_zero_lt`, `poly_zero_of_height_bound_mod`, `SameSmallRelations`, and `decide +kernel`-friendly `checkPolySizeB_sound` (`pairingPoly_size` for Cantor pairing `(a + b)² + b`).

**Audited axioms (13 theorems, 0 warnings, `leanchecker --fresh` passed):**
- `[propext]`: `evalPoly_mod_congr`, `checkPolySizeB_sound`, `pairingPoly_size`
- `[propext, Classical.choice, Quot.sound]`: `evalMono_natAbs_le`, `evalPoly_mul`, `totalDegree_mul_le`, `l1Height_mul`, `PolySizeLE.add`, `PolySizeLE.mul`, `evalPoly_natAbs_le`, `PolySizeLE.eval_natAbs_le`, `poly_zero_of_height_bound_mod`, `SameSmallRelations.mono`

---

## 3. Deterministic Modular / Prime-Field / GRH-Miller `.fns` (`core/modular-fns.ts`)

### 3.1 Arbitrary-Precision `bigint` Primitives
- **Modular arithmetic:** `modNorm`, `modAdd`, `modSub`, `modMul`, `modPow`, `egcd`, `gcd`, `modInv`.
- **Quadratic residues & deterministic Tonelli-Shanks:** `legendreSymbol`, `jacobiSymbol`, `isQuadraticResidue`, `leastQuadraticNonResidue`, `tonelliShanks` (canonical root `min(r, p - r)`), `tonelliShanksBoth`. Tested across small primes and 256-bit Ethereum/ZK primes (BN254 scalar field with `2^28 ∣ (r - 1)`, secp256k1 field).
- **Deterministic Miller primality (`isPrimeU64`, `isPrimeGRH`, `millerPrimalityCertificate`):**
  - **Compositeness** is **always unconditional**: returns an explicit small divisor or strong Miller witness `a` with `passesStrongProbablePrime(n, a) === false`.
  - **Bounded `u64` primality (`n ≤ 2^64 - 1`):** **unconditional** via `MILLER_BASES_U64 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]` (Sorenson & Webster 2015, exact for all `n < 3,317,044,064,679,887,385,961,981 > 2^81`). `MILLER_BASES_U32` (`[2, 7, 61]`) and `MILLER_BASES_U64_SINCLAIR` (7 bases) are also exported.
  - **General unbounded `bigint` primality (`n > 2^64 - 1`):** scans all integer bases `2 ≤ a ≤ min(n - 2, floor(2 * (ln n)^2))` (`grhMillerBaseBound`, using overflow-safe `bigintLn`), and returns a certificate explicitly tagged `proofRegime: 'conditional-GRH'` referencing `GRH_LEAN_BRIDGE`. Scanning all integers (not only primes) is strictly stronger because strong Miller non-witnesses are not closed under multiplication (for example, `SORENSON_WEBSTER_12_BOUND` passes all 12 prime bases `2..37`, including `2` and `11`, yet fails composite base `22 = 2 * 11`).
- **Small-prime CRT fingerprinting:** `CRT_PRIMES_8BIT`, `CRT_PRIMES_16BIT` (safe in JS `number` rules: `p² < 2^32 ≪ 2^53`), `CRT_PRIMES_31BIT`, `crtCombine`, `crtFingerprint`, `crtFingerprintPoly`, `selectCrtPrimesForBound`, and `crtEqualBounded` (directly paired with `PolyHeight.poly_zero_of_mod_eq_zero_lt` by reporting `sufficient: productModulus > maxAbsDiff`).

### 3.2 Consuming `modularFnTemplates` in `gdp-wired` Rules & Lean Handoffs

`modularFnTemplates` provides source-free `FnDef`s with matching Lean 4.37.1 definitions (`leanDefs`) and statement-pinned `Proof.lean` discharge scripts (`proofLean(id)`), all verified end-to-end with `verifyFactProof` + `leanchecker --fresh`:

- `modularFnTemplates.modPowByConst(base, mod)` — `x ↦ base^x mod mod` (unconditional)
- `modularFnTemplates.modMulByConst(factor, mod)` — `x ↦ (factor * x) mod mod` (unconditional)
- `modularFnTemplates.modInvInField(prime)` — `x ↦ x⁻¹ mod p` via `x^(p-2) mod p` (unconditional)
- `modularFnTemplates.isPrimeU64()` — `0`/`1` deterministic `u64` Miller indicator (unconditional for `n < 2^64`)
- `modularFnTemplates.isPrimeGRH()` — `0`/`1` GRH-Miller indicator (`conditional-GRH` with `grhBridgeLean`)
- `modularFnTemplates.quadraticResidue(prime)` — `0`/`1` Euler-criterion indicator (unconditional for fixed `p`)
- `modularFnTemplates.tonelliShanksRoot(prime)` — deterministic canonical square root in `F_p` (unconditional for fixed `p`, GRH note for least QNR bound)
- `modularFnTemplates.crtResidue(prime)` & `modularFnTemplates.crtFingerprintBundle(primes)` — multi-prime CRT residue channels with exact `productModulus`

```ts
import {nat, proveRule, rule, when} from 'gdp-wired'
import {modularFnTemplates} from './core/modular-fns.ts'
import {verifyFactProof} from 'gdp-wired/lean-handoff'

const inv97 = modularFnTemplates.modInvInField(97)
const r = rule('fieldInv')
  .inputs({x: nat})
  .state({y: 0})
  .fns({inv: inv97.fnDef})
  .step(({x, inv}) => ({y: when(x.eq(0), 0, inv(x))}))

const law = r.law('stays in F_97', ({y}) => y.lt(97))
const verdict = proveRule(r, [law]) // {proven: true, checked: true}

// Statement-pinned Lean 4.37.1 discharge + leanchecker --fresh replay:
const handoff = await verifyFactProof('fieldInv', r.machine, inv97.proofLean('fieldInv'), {
  defs: inv97.leanDefs,
})
// handoff.kind === 'lean-discharged' && handoff.receipt.leanchecker === true
```

### 3.3 Explicit Unconditional vs. GRH Trust Boundary

| Claim | Proof Regime | Verification / Bridge |
|---|---|---|
| Compositeness of any `n` | **Unconditional** | Concrete small divisor or Miller strong witness `a` checked directly in `Nat`/`Int`. |
| Primality of `n < 2^64` (up to `3.317 × 10^24`) | **Unconditional** | Deterministic 12-base Miller test (Sorenson & Webster 2015). |
| Fixed-prime `F_p` ops (`modPow`, `modInv`, `isQR`, `tonelliShanks`, `crtResidue`) | **Unconditional** | Pure Lean 4.37.1 proofs (`verifyFactProof` + `leanchecker --fresh`, standard axioms only). |
| Unbounded `n` Miller primality & arbitrary-`p` least QNR `≤ 2(ln p)²` | **Conditional on GRH** | Parameterized over `GaussianFoundations.Main.hecke : GaussianFoundations.Statement.RiemannHypothesis` and `GaussianFoundations.Main.riemann : _root_.RiemannHypothesis` in `gln` (Apache-2.0) — **zero unproved ad-hoc axioms**. |

---

## 4. Reproducing Verification

```sh
# Compile & leanchecker-replay all 4 foundation modules on Lean 4.37.1:
for m in SortedArray QuadraticForm LatticeBounds PolyHeight; do
  lean -o /tmp/$m.olean lean-kernel/foundations/$m.lean
  LEAN_PATH="/tmp:$(lean --print-libdir)" "$(lean --print-prefix)/bin/leanchecker" --fresh "$m"
done

# Run modular/GRH/CRT & gdp-wired integration tests:
bun test core/modular-fns.test.ts
```
