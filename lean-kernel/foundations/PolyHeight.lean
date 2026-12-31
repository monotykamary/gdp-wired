/-!
# PolyHeight: Pure Lean 4.37.1 Multivariate Integer Polynomial Height & Evaluation Bounds

Self-contained Lean 4.37.1 foundation module (zero Mathlib dependency, standard axioms only).

Portions of the polynomial size predicate (`PolySizeLE`: total degree ≤ `g` and `ℓ₁` coefficient
norm ≤ `2^g`), degree/height closure lemmas, and bounded-size polynomial relation equivalence
(`SameSmallRelations`) are adapted from `gln/ForMathlib/Elimination/Ball.lean`,
`gln/ForMathlib/Elimination/DegreeHeightBounds.lean`, and
`gln/ForMathlib/Elimination/SameSmallRelations.lean`, licensed under the Apache License,
Version 2.0. Modified and re-implemented in pure Lean 4 Core (`Init` only) to back nonlinear
`.fns` handoffs and modular/CRT polynomial zero-testing in `gdp-wired`.
-/

namespace GdpFoundations.PolyHeight

/-! ## 1. Monomials & Evaluation Bounds -/

/-- A monomial represented as a list of `(variableIndex, exponent)` pairs. -/
abbrev Mono := List (Nat × Nat)

/-- Integer exponentiation `x ^ k` defined directly on `Int` and `Nat`. -/
def intPow (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => x * intPow x k

theorem intPow_natAbs (x : Int) : ∀ k : Nat, (intPow x k).natAbs = x.natAbs ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [intPow, Int.natAbs_mul, intPow_natAbs x k, Nat.pow_succ, Nat.mul_comm]

theorem intPow_mod_congr {a b m : Int} (h : a % m = b % m) :
    ∀ k : Nat, intPow a k % m = intPow b k % m
  | 0 => rfl
  | k + 1 => by
    simp only [intPow]
    rw [Int.mul_emod, h, intPow_mod_congr h k, ← Int.mul_emod]

/-- Evaluate a monomial at an integer environment `env : Nat → Int`. -/
def evalMono : Mono → (Nat → Int) → Int
  | [], _ => 1
  | (v, e) :: rest, env => intPow (env v) e * evalMono rest env

/-- Total degree of a monomial (sum of its exponents). -/
def monoDeg : Mono → Nat
  | [] => 0
  | (_, e) :: rest => e + monoDeg rest

theorem evalMono_append (m1 m2 : Mono) (env : Nat → Int) :
    evalMono (m1 ++ m2) env = evalMono m1 env * evalMono m2 env := by
  induction m1 with
  | nil => simp [evalMono]
  | cons p rest ih =>
    rcases p with ⟨v, e⟩
    simp only [List.cons_append, evalMono, ih, Int.mul_assoc]

theorem monoDeg_append (m1 m2 : Mono) :
    monoDeg (m1 ++ m2) = monoDeg m1 + monoDeg m2 := by
  induction m1 with
  | nil => simp [monoDeg]
  | cons p rest ih =>
    rcases p with ⟨v, e⟩
    simp only [List.cons_append, monoDeg, ih]
    omega

theorem evalMono_natAbs_le {env : Nat → Int} {B : Nat} (hB : 1 ≤ B)
    (henv : ∀ v, (env v).natAbs ≤ B) :
    ∀ m : Mono, (evalMono m env).natAbs ≤ B ^ monoDeg m
  | [] => by simp [evalMono, monoDeg]
  | (v, e) :: rest => by
    simp only [evalMono, monoDeg, Int.natAbs_mul, intPow_natAbs, Nat.pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (henv v) e) (evalMono_natAbs_le hB henv rest)

theorem evalMono_mod_congr {env1 env2 : Nat → Int} {m : Int}
    (h : ∀ v, env1 v % m = env2 v % m) :
    ∀ mon : Mono, evalMono mon env1 % m = evalMono mon env2 % m
  | [] => rfl
  | (v, e) :: rest => by
    simp only [evalMono]
    rw [Int.mul_emod, intPow_mod_congr (h v) e, evalMono_mod_congr h rest, ← Int.mul_emod]

/-! ## 2. Multivariate Integer Polynomials, Degrees & Heights -/

/-- A multivariate integer polynomial as a list of `(coefficient, monomial)` terms. -/
abbrev MvPoly := List (Int × Mono)

def evalPoly : MvPoly → (Nat → Int) → Int
  | [], _ => 0
  | (c, m) :: rest, env => c * evalMono m env + evalPoly rest env

/-- Total degree (maximum monomial degree across all terms). -/
def totalDegree : MvPoly → Nat
  | [] => 0
  | (_, m) :: rest => max (monoDeg m) (totalDegree rest)

/-- `ℓ₁` coefficient norm (length) `∑ |cᵢ|`, matching `gln`'s `∑ (P.coeff a).natAbs`. -/
def l1Height : MvPoly → Nat
  | [] => 0
  | (c, _) :: rest => c.natAbs + l1Height rest

/-- `ℓ∞` naive coefficient height `max |cᵢ|`. -/
def maxHeight : MvPoly → Nat
  | [] => 0
  | (c, _) :: rest => max c.natAbs (maxHeight rest)

/-- Pure-Lean counterpart of `gln/ForMathlib/Elimination/Ball.lean`'s `Size.PolySizeLE`:
total degree `≤ g` and `ℓ₁` coefficient norm `≤ 2 ^ g`. -/
def PolySizeLE (g : Nat) (p : MvPoly) : Prop :=
  totalDegree p ≤ g ∧ l1Height p ≤ 2 ^ g

theorem maxHeight_le_l1Height : ∀ p : MvPoly, maxHeight p ≤ l1Height p
  | [] => Nat.le_refl 0
  | (c, _) :: rest => by
    simp only [maxHeight, l1Height]
    have ih := maxHeight_le_l1Height rest
    omega

/-! ### Polynomial Ring Operations -/

def polyZero : MvPoly := []
def polyConst (c : Int) : MvPoly := [(c, [])]
def polyVar (v : Nat) : MvPoly := [(1, [(v, 1)])]
def polyNeg (p : MvPoly) : MvPoly := p.map (fun (c, m) => (-c, m))
def polyScale (k : Int) (p : MvPoly) : MvPoly := p.map (fun (c, m) => (k * c, m))
def polyAdd (p q : MvPoly) : MvPoly := p ++ q

def polyMulTerm (c : Int) (m : Mono) (q : MvPoly) : MvPoly :=
  q.map (fun (d, m') => (c * d, m ++ m'))

def polyMul : MvPoly → MvPoly → MvPoly
  | [], _ => []
  | (c, m) :: rest, q => polyMulTerm c m q ++ polyMul rest q

def polyPow (p : MvPoly) : Nat → MvPoly
  | 0 => polyConst 1
  | k + 1 => polyMul p (polyPow p k)

/-! ### Evaluation Homomorphism Laws -/

theorem evalPoly_zero (env : Nat → Int) : evalPoly polyZero env = 0 := rfl

theorem evalPoly_const (c : Int) (env : Nat → Int) : evalPoly (polyConst c) env = c := by
  simp [polyConst, evalPoly, evalMono]

theorem evalPoly_var (v : Nat) (env : Nat → Int) : evalPoly (polyVar v) env = env v := by
  simp [polyVar, evalPoly, evalMono, intPow]

theorem evalPoly_append (p q : MvPoly) (env : Nat → Int) :
    evalPoly (p ++ q) env = evalPoly p env + evalPoly q env := by
  induction p with
  | nil => simp [evalPoly]
  | cons t rest ih =>
    rcases t with ⟨c, m⟩
    simp only [List.cons_append, evalPoly, ih]; omega

theorem evalPoly_add (p q : MvPoly) (env : Nat → Int) :
    evalPoly (polyAdd p q) env = evalPoly p env + evalPoly q env :=
  evalPoly_append p q env

theorem evalPoly_neg (p : MvPoly) (env : Nat → Int) :
    evalPoly (polyNeg p) env = -evalPoly p env := by
  induction p with
  | nil => simp [polyNeg, evalPoly]
  | cons t rest ih =>
    rcases t with ⟨c, m⟩
    unfold polyNeg at ih ⊢
    simp only [List.map_cons, evalPoly, Int.neg_mul]
    rw [ih]; omega

theorem evalPoly_scale (k : Int) (p : MvPoly) (env : Nat → Int) :
    evalPoly (polyScale k p) env = k * evalPoly p env := by
  induction p with
  | nil => simp [polyScale, evalPoly]
  | cons t rest ih =>
    rcases t with ⟨c, m⟩
    unfold polyScale at ih ⊢
    simp only [List.map_cons, evalPoly, Int.mul_add, Int.mul_assoc]
    rw [ih]

theorem evalPoly_mulTerm (c : Int) (m : Mono) (q : MvPoly) (env : Nat → Int) :
    evalPoly (polyMulTerm c m q) env = c * evalMono m env * evalPoly q env := by
  induction q with
  | nil => simp [polyMulTerm, evalPoly]
  | cons t rest ih =>
    rcases t with ⟨d, m'⟩
    simp only [polyMulTerm, List.map_cons, evalPoly, evalMono_append] at ih ⊢
    rw [ih, Int.mul_add]
    have hm : c * d * (evalMono m env * evalMono m' env) =
        c * evalMono m env * (d * evalMono m' env) := by
      calc c * d * (evalMono m env * evalMono m' env)
        _ = c * (d * (evalMono m env * evalMono m' env)) := Int.mul_assoc _ _ _
        _ = c * (evalMono m env * (d * evalMono m' env)) := by
              congr 1; rw [← Int.mul_assoc, Int.mul_comm d (evalMono m env), Int.mul_assoc]
        _ = c * evalMono m env * (d * evalMono m' env) := (Int.mul_assoc _ _ _).symm
    omega

theorem evalPoly_mul (p q : MvPoly) (env : Nat → Int) :
    evalPoly (polyMul p q) env = evalPoly p env * evalPoly q env := by
  induction p with
  | nil => simp [polyMul, evalPoly]
  | cons t rest ih =>
    rcases t with ⟨c, m⟩
    simp only [polyMul, evalPoly_append, evalPoly_mulTerm, ih, evalPoly, Int.add_mul]

theorem evalPoly_pow (p : MvPoly) (env : Nat → Int) :
    ∀ k : Nat, evalPoly (polyPow p k) env = intPow (evalPoly p env) k
  | 0 => by simp [polyPow, evalPoly_const, intPow]
  | k + 1 => by simp only [polyPow, evalPoly_mul, evalPoly_pow p env k, intPow]

/-! ## 3. Degree & Coefficient-Height Closure Theorems (adapted from `gln/ForMathlib/Elimination/`) -/

theorem totalDegree_append (p q : MvPoly) :
    totalDegree (p ++ q) = max (totalDegree p) (totalDegree q) := by
  induction p with
  | nil => simp [totalDegree]
  | cons t rest ih =>
    rcases t with ⟨c, m⟩
    simp only [List.cons_append, totalDegree, ih]
    omega

theorem totalDegree_add_le (p q : MvPoly) :
    totalDegree (polyAdd p q) ≤ max (totalDegree p) (totalDegree q) := by
  rw [polyAdd, totalDegree_append]; exact Nat.le_refl _

theorem l1Height_append (p q : MvPoly) :
    l1Height (p ++ q) = l1Height p + l1Height q := by
  induction p with
  | nil => simp [l1Height]
  | cons t rest ih =>
    rcases t with ⟨c, m⟩
    simp only [List.cons_append, l1Height, ih]; omega

theorem l1Height_add (p q : MvPoly) :
    l1Height (polyAdd p q) = l1Height p + l1Height q :=
  l1Height_append p q

theorem totalDegree_neg (p : MvPoly) : totalDegree (polyNeg p) = totalDegree p := by
  induction p with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨c, m⟩
    unfold polyNeg at ih ⊢
    simp only [List.map_cons, totalDegree, ih]

theorem l1Height_neg (p : MvPoly) : l1Height (polyNeg p) = l1Height p := by
  induction p with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨c, m⟩
    unfold polyNeg at ih ⊢
    simp only [List.map_cons, l1Height, Int.natAbs_neg, ih]

theorem totalDegree_scale (k : Int) (p : MvPoly) : totalDegree (polyScale k p) = totalDegree p := by
  induction p with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨c, m⟩
    unfold polyScale at ih ⊢
    simp only [List.map_cons, totalDegree, ih]

theorem l1Height_scale (k : Int) (p : MvPoly) :
    l1Height (polyScale k p) = k.natAbs * l1Height p := by
  induction p with
  | nil => simp [polyScale, l1Height]
  | cons t rest ih =>
    rcases t with ⟨c, m⟩
    unfold polyScale at ih ⊢
    simp only [List.map_cons, l1Height, Int.natAbs_mul, ih, Nat.mul_add]

theorem totalDegree_mulTerm_le (c : Int) (m : Mono) (q : MvPoly) :
    totalDegree (polyMulTerm c m q) ≤ monoDeg m + totalDegree q := by
  induction q with
  | nil => simp [polyMulTerm, totalDegree]
  | cons t rest ih =>
    rcases t with ⟨d, m'⟩
    unfold polyMulTerm at ih ⊢
    simp only [List.map_cons, totalDegree, monoDeg_append] at ih ⊢
    omega

theorem l1Height_mulTerm (c : Int) (m : Mono) (q : MvPoly) :
    l1Height (polyMulTerm c m q) = c.natAbs * l1Height q := by
  induction q with
  | nil => simp [polyMulTerm, l1Height]
  | cons t rest ih =>
    rcases t with ⟨d, m'⟩
    unfold polyMulTerm at ih ⊢
    simp only [List.map_cons, l1Height, Int.natAbs_mul, ih, Nat.mul_add]

theorem totalDegree_mul_le (p q : MvPoly) :
    totalDegree (polyMul p q) ≤ totalDegree p + totalDegree q := by
  induction p with
  | nil => simp [polyMul, totalDegree]
  | cons t rest ih =>
    rcases t with ⟨c, m⟩
    simp only [polyMul, totalDegree_append, totalDegree]
    have h1 := totalDegree_mulTerm_le c m q
    omega

theorem l1Height_mul (p q : MvPoly) :
    l1Height (polyMul p q) = l1Height p * l1Height q := by
  induction p with
  | nil => simp [polyMul, l1Height]
  | cons t rest ih =>
    rcases t with ⟨c, m⟩
    simp only [polyMul, l1Height_append, l1Height_mulTerm, ih, l1Height, Nat.add_mul]

theorem totalDegree_pow_le (p : MvPoly) : ∀ k : Nat,
    totalDegree (polyPow p k) ≤ k * totalDegree p
  | 0 => by simp [polyPow, polyConst, totalDegree, monoDeg]
  | k + 1 => by
    simp only [polyPow]
    have h1 := totalDegree_mul_le p (polyPow p k)
    have h2 := totalDegree_pow_le p k
    have h3 : (k + 1) * totalDegree p = totalDegree p + k * totalDegree p := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega

theorem l1Height_pow (p : MvPoly) : ∀ k : Nat,
    l1Height (polyPow p k) = l1Height p ^ k
  | 0 => by simp [polyPow, polyConst, l1Height]
  | k + 1 => by
    simp only [polyPow, l1Height_mul, l1Height_pow p k, Nat.pow_succ, Nat.mul_comm]

/-! ### `PolySizeLE` Closure (matching `gln/ForMathlib/Elimination/Ball.lean`) -/

theorem PolySizeLE.mono {g g' : Nat} {p : MvPoly} (hle : g ≤ g') (hp : PolySizeLE g p) :
    PolySizeLE g' p :=
  ⟨Nat.le_trans hp.1 hle, Nat.le_trans hp.2 (Nat.pow_le_pow_right (by omega) hle)⟩

theorem PolySizeLE.add {g : Nat} {p q : MvPoly} (hp : PolySizeLE g p) (hq : PolySizeLE g q) :
    PolySizeLE (g + 1) (polyAdd p q) := by
  refine ⟨?_, ?_⟩
  · have h1 := totalDegree_add_le p q
    have h2 := hp.1
    have h3 := hq.1
    omega
  · rw [l1Height_add, Nat.pow_succ]
    have := hp.2; have := hq.2; omega

theorem PolySizeLE.neg {g : Nat} {p : MvPoly} (hp : PolySizeLE g p) :
    PolySizeLE g (polyNeg p) := by
  refine ⟨by rw [totalDegree_neg]; exact hp.1, by rw [l1Height_neg]; exact hp.2⟩

theorem PolySizeLE.mul {g1 g2 : Nat} {p q : MvPoly}
    (hp : PolySizeLE g1 p) (hq : PolySizeLE g2 q) :
    PolySizeLE (g1 + g2) (polyMul p q) := by
  refine ⟨?_, ?_⟩
  · have h1 := totalDegree_mul_le p q
    have h2 := hp.1
    have h3 := hq.1
    omega
  · rw [l1Height_mul, Nat.pow_add]
    exact Nat.mul_le_mul hp.2 hq.2

/-! ## 4. Master Evaluation Height Bound & Modular Congruence / CRT Zero-Testing -/

theorem natAbs_add_le (a b : Int) : (a + b).natAbs ≤ a.natAbs + b.natAbs := by
  omega

/-- Master evaluation bound: if every variable satisfies `|env v| ≤ B` (with `1 ≤ B`),
then `|evalPoly p env| ≤ l1Height p * B ^ totalDegree p`. -/
theorem evalPoly_natAbs_le {env : Nat → Int} {B : Nat} (hB : 1 ≤ B)
    (henv : ∀ v, (env v).natAbs ≤ B) :
    ∀ p : MvPoly, (evalPoly p env).natAbs ≤ l1Height p * B ^ totalDegree p
  | [] => by simp [evalPoly, l1Height]
  | (c, m) :: rest => by
    simp only [evalPoly, l1Height, totalDegree]
    have hadd := natAbs_add_le (c * evalMono m env) (evalPoly rest env)
    have hterm : (c * evalMono m env).natAbs ≤ c.natAbs * B ^ monoDeg m := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_left c.natAbs (evalMono_natAbs_le hB henv m)
    have h1 : c.natAbs * B ^ monoDeg m ≤ c.natAbs * B ^ max (monoDeg m) (totalDegree rest) :=
      Nat.mul_le_mul_left c.natAbs (Nat.pow_le_pow_right hB (Nat.le_max_left _ _))
    have h2 : (evalPoly rest env).natAbs ≤ l1Height rest * B ^ max (monoDeg m) (totalDegree rest) :=
      Nat.le_trans (evalPoly_natAbs_le hB henv rest)
        (Nat.mul_le_mul_left (l1Height rest) (Nat.pow_le_pow_right hB (Nat.le_max_right _ _)))
    rw [Nat.add_mul]
    omega

/-- Corollary for `PolySizeLE g p`: `|evalPoly p env| ≤ 2 ^ g * B ^ g`. -/
theorem PolySizeLE.eval_natAbs_le {g B : Nat} {p : MvPoly} {env : Nat → Int}
    (hp : PolySizeLE g p) (hB : 1 ≤ B) (henv : ∀ v, (env v).natAbs ≤ B) :
    (evalPoly p env).natAbs ≤ 2 ^ g * B ^ g :=
  Nat.le_trans (evalPoly_natAbs_le hB henv p)
    (Nat.mul_le_mul hp.2 (Nat.pow_le_pow_right hB hp.1))

/-- Modular congruence invariance of polynomial evaluation (backs CRT fingerprinting). -/
theorem evalPoly_mod_congr {env1 env2 : Nat → Int} {m : Int}
    (h : ∀ v, env1 v % m = env2 v % m) :
    ∀ p : MvPoly, evalPoly p env1 % m = evalPoly p env2 % m
  | [] => rfl
  | (c, mon) :: rest => by
    simp only [evalPoly]
    rw [Int.add_emod, Int.mul_emod c (evalMono mon env1) m,
        evalMono_mod_congr h mon, ← Int.mul_emod c (evalMono mon env2) m,
        evalPoly_mod_congr h rest, ← Int.add_emod]

/-- CRT / modular zero-testing soundness: if `evalPoly p env ≡ 0 [ZMOD m]` and
`|evalPoly p env| < m` (e.g. `l1Height p * B ^ totalDegree p < m`), then `evalPoly p env = 0`. -/
theorem poly_zero_of_mod_eq_zero_lt {p : MvPoly} {env : Nat → Int} {m : Nat}
    (hmod : evalPoly p env % (m : Int) = 0) (hlt : (evalPoly p env).natAbs < m) :
    evalPoly p env = 0 := by
  let z := evalPoly p env
  change z % (m : Int) = 0 at hmod
  change z.natAbs < m at hlt
  change z = 0
  have hdvd : (m : Int) ∣ z := Int.dvd_of_emod_eq_zero hmod
  obtain ⟨k, hk⟩ := hdvd
  have habs : z.natAbs = m * k.natAbs := by
    rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
  have hk0 : k.natAbs = 0 := by
    cases hkn : k.natAbs with
    | zero => rfl
    | succ k' =>
      rw [hkn] at habs
      have : m * 1 ≤ m * (k' + 1) := Nat.mul_le_mul_left m (Nat.succ_le_succ (Nat.zero_le k'))
      omega
  have hk_zero : k = 0 := by omega
  rw [hk, hk_zero, Int.mul_zero]

/-- Combined bounded-height CRT zero-testing theorem: if `l1Height p * B ^ totalDegree p < m`,
every variable satisfies `|env v| ≤ B`, and `evalPoly p env % m = 0`, then `evalPoly p env = 0`. -/
theorem poly_zero_of_height_bound_mod {p : MvPoly} {env : Nat → Int} {B m : Nat}
    (hB : 1 ≤ B) (henv : ∀ v, (env v).natAbs ≤ B)
    (hmod : evalPoly p env % (m : Int) = 0)
    (hcap : l1Height p * B ^ totalDegree p < m) :
    evalPoly p env = 0 :=
  poly_zero_of_mod_eq_zero_lt hmod
    (Nat.lt_of_le_of_lt (evalPoly_natAbs_le hB henv p) hcap)

/-! ## 5. Bounded-Size Relations (`SameSmallRelations`, adapted from `gln`) -/

/-- Two environments satisfy the same polynomial relations up to size `g`
(pure-Lean adaptation of `gln/ForMathlib/Elimination/SameSmallRelations.lean`). -/
def SameSmallRelations (g : Nat) (env1 env2 : Nat → Int) : Prop :=
  ∀ p : MvPoly, PolySizeLE g p → (evalPoly p env1 = 0 ↔ evalPoly p env2 = 0)

theorem SameSmallRelations.mono {g g' : Nat} {env1 env2 : Nat → Int}
    (hle : g ≤ g') (h : SameSmallRelations g' env1 env2) :
    SameSmallRelations g env1 env2 :=
  fun p hp => h p (hp.mono hle)

theorem SameSmallRelations.refl (g : Nat) (env : Nat → Int) :
    SameSmallRelations g env env :=
  fun _ _ => Iff.rfl

theorem SameSmallRelations.symm {g : Nat} {env1 env2 : Nat → Int}
    (h : SameSmallRelations g env1 env2) : SameSmallRelations g env2 env1 :=
  fun p hp => (h p hp).symm

theorem SameSmallRelations.trans {g : Nat} {e1 e2 e3 : Nat → Int}
    (h1 : SameSmallRelations g e1 e2) (h2 : SameSmallRelations g e2 e3) :
    SameSmallRelations g e1 e3 :=
  fun p hp => (h1 p hp).trans (h2 p hp)

/-- Computable `decide +kernel`-friendly checker for `PolySizeLE g p`. -/
def checkPolySizeB (g : Nat) (p : MvPoly) : Bool :=
  decide (totalDegree p ≤ g) && decide (l1Height p ≤ 2 ^ g)

theorem checkPolySizeB_sound {g : Nat} {p : MvPoly} (h : checkPolySizeB g p = true) :
    PolySizeLE g p := by
  simp only [checkPolySizeB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- Concrete `decide +kernel` sanity check: Cantor pairing polynomial `(a + b)² + b`
has `PolySizeLE 3` (total degree 2 ≤ 3, ℓ₁ height 5 ≤ 8). -/
def pairingPoly : MvPoly :=
  -- a^2 + 2ab + b^2 + b
  [(1, [(0, 2)]), (2, [(0, 1), (1, 1)]), (1, [(1, 2)]), (1, [(1, 1)])]

theorem pairingPoly_size : PolySizeLE 3 pairingPoly :=
  checkPolySizeB_sound (by decide +kernel)

end GdpFoundations.PolyHeight

#print axioms GdpFoundations.PolyHeight.evalMono_natAbs_le
#print axioms GdpFoundations.PolyHeight.evalPoly_mul
#print axioms GdpFoundations.PolyHeight.totalDegree_mul_le
#print axioms GdpFoundations.PolyHeight.l1Height_mul
#print axioms GdpFoundations.PolyHeight.PolySizeLE.add
#print axioms GdpFoundations.PolyHeight.PolySizeLE.mul
#print axioms GdpFoundations.PolyHeight.evalPoly_natAbs_le
#print axioms GdpFoundations.PolyHeight.PolySizeLE.eval_natAbs_le
#print axioms GdpFoundations.PolyHeight.evalPoly_mod_congr
#print axioms GdpFoundations.PolyHeight.poly_zero_of_height_bound_mod
#print axioms GdpFoundations.PolyHeight.SameSmallRelations.mono
#print axioms GdpFoundations.PolyHeight.checkPolySizeB_sound
#print axioms GdpFoundations.PolyHeight.pairingPoly_size
