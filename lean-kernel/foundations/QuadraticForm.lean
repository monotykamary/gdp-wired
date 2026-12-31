/-!
# QuadraticForm: Pure Lean 4.37.1 PSD / SOS / Cauchy-Schwarz & AM-GM Certificate Checker

Self-contained Lean 4.37.1 foundation module (zero Mathlib dependency, standard axioms only).

Portions of the positive-semidefinite quadratic form, Gram-matrix pullback (`gramCols`),
integer square bound (`int_natAbs_le_sq`), and weakly-reduced form (`IsWeaklyReduced`)
results are adapted from `gln/ForMathlib/LinearAlgebra/PositiveForm/WeaklyReduced.lean`
and `gln/ForMathlib/LinearAlgebra/PositiveForm/IntegralVectors.lean`, licensed under the
Apache License, Version 2.0. Modified and re-implemented in pure Lean 4 Core (`Init` only)
for `gdp-wired`, extended with a `decide +kernel`-friendly Sum-of-Squares (SOS) and
S-procedure quadratic inequality certificate checker for degree-2 Lyapunov and AMM invariants.
-/

namespace GdpFoundations.QuadraticForm

/-! ## 1. Elementary Integer Quadratic & AM-GM Inequalities -/

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have eq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← eq]
    exact Int.mul_nonneg hneg hneg

theorem nonneg_of_pos_mul_nonneg {s v : Int} (hs : 0 < s) (hsv : 0 ≤ s * v) : 0 ≤ v := by
  cases Int.le_total 0 v with
  | inl h => exact h
  | inr hv =>
    by_cases hvz : v = 0
    · omega
    · have hneg : 0 < -v := by omega
      have hpos : 0 < s * (-v) := Int.mul_pos hs hneg
      rw [Int.mul_neg] at hpos
      omega

/-- Integer AM-GM inequality: `2ab ≤ a² + b²`. -/
theorem two_mul_le_sq_add_sq (a b : Int) : 2 * (a * b) ≤ a * a + b * b := by
  have h : 0 ≤ (a - b) * (a - b) := sq_nonneg (a - b)
  have hexp : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
    omega
  omega

/-- Sum-form AM-GM inequality: `4ab ≤ (a + b)²` (key for constant-product AMM bounds). -/
theorem four_mul_le_add_sq (a b : Int) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  have h : 0 ≤ (a - b) * (a - b) := sq_nonneg (a - b)
  have h1 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
    omega
  have h2 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
    omega
  omega

/-- Integer absolute-value-to-square bound `|m| ≤ m²`
(pure Lean 4 adaptation of `gln`'s `Int.abs_cast_le_sq`). -/
theorem int_natAbs_le_sq (m : Int) : (m.natAbs : Int) ≤ m * m := by
  have hnat : m.natAbs ≤ m.natAbs * m.natAbs := by
    cases hn : m.natAbs with
    | zero => exact Nat.le_refl 0
    | succ k =>
      have : (k + 1) * 1 ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_left (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
      omega
  have hcast : (m.natAbs : Int) ≤ ((m.natAbs * m.natAbs : Nat) : Int) := Int.ofNat_le.mpr hnat
  have hsq : ((m.natAbs * m.natAbs : Nat) : Int) = m * m := by
    rw [Int.natCast_mul]
    by_cases hm : 0 ≤ m
    · rw [Int.natAbs_of_nonneg hm]
    · have hneg : 0 ≤ -m := by omega
      have habs : (m.natAbs : Int) = -m := by rw [← Int.natAbs_neg m]; exact Int.natAbs_of_nonneg hneg
      rw [habs, Int.neg_mul_neg]
  omega

/-! ## 2. Vector Cauchy-Schwarz over `List Int` -/

def dotVec : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotVec as bs

def normSq (v : List Int) : Int :=
  dotVec v v

theorem normSq_nonneg : ∀ v : List Int, 0 ≤ normSq v
  | [] => by simp [normSq, dotVec]
  | a :: as => by
    simp only [normSq, dotVec]
    have h1 := sq_nonneg a
    have h2 : 0 ≤ dotVec as as := normSq_nonneg as
    omega

/-- Exact integer Cauchy-Schwarz inequality over `List Int`: `(u · v)² ≤ ‖u‖² ‖v‖²`. -/
theorem cauchy_schwarz : ∀ (u v : List Int), u.length = v.length →
    dotVec u v * dotVec u v ≤ normSq u * normSq v
  | [], [], _ => by simp [dotVec, normSq]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | a :: us, b :: vs, h => by
    simp only [List.length_cons] at h
    have ih : dotVec us vs * dotVec us vs ≤ dotVec us us * dotVec vs vs :=
      cauchy_schwarz us vs (by omega)
    simp only [dotVec, normSq]
    let A := dotVec us us
    let B := dotVec vs vs
    let D := dotVec us vs
    change (a * b + D) * (a * b + D) ≤ (a * a + A) * (b * b + B)
    change D * D ≤ A * B at ih
    have hA : 0 ≤ A := normSq_nonneg us
    have hB : 0 ≤ B := normSq_nonneg vs
    have hdiff : (a * a + A) * (b * b + B) - (a * b + D) * (a * b + D) =
        (a * a * B + b * b * A - 2 * a * b * D) + (A * B - D * D) := by
      have e1 : (a * a + A) * (b * b + B) = a * a * (b * b) + a * a * B + A * (b * b) + A * B := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
      have e2 : (a * b + D) * (a * b + D) = (a * b) * (a * b) + 2 * (a * b * D) + D * D := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm D (a * b)]; omega
      have e3 : a * a * (b * b) = (a * b) * (a * b) := by
        calc a * a * (b * b) = a * (a * (b * b)) := Int.mul_assoc _ _ _
          _ = a * ((a * b) * b) := by rw [← Int.mul_assoc a b b]
          _ = a * (b * (a * b)) := by rw [Int.mul_comm (a * b) b]
          _ = (a * b) * (a * b) := by rw [← Int.mul_assoc]
      have e4 : A * (b * b) = b * b * A := Int.mul_comm A (b * b)
      have e5 : 2 * (a * b * D) = 2 * a * b * D := by
        calc 2 * (a * b * D) = 2 * (a * b) * D := (Int.mul_assoc 2 (a * b) D).symm
          _ = 2 * a * b * D := by rw [Int.mul_assoc 2 a b]
      omega
    have hcross : 0 ≤ a * a * B + b * b * A - 2 * a * b * D := by
      by_cases hBz : B = 0
      · rw [hBz] at ih ⊢
        have hDsq : D * D ≤ 0 := by simpa using ih
        have hDn : 0 ≤ D * D := sq_nonneg D
        have hD0 : D * D = 0 := by omega
        have hD : D = 0 := by
          rcases Int.mul_eq_zero.mp hD0 with hd | hd <;> exact hd
        rw [hD]
        have hbb : 0 ≤ b * b := sq_nonneg b
        have hba : 0 ≤ b * b * A := Int.mul_nonneg hbb hA
        simp only [Int.mul_zero, Int.zero_add, Int.sub_zero]
        exact hba
      · have hBpos : 0 < B := by omega
        have hid : B * (a * a * B + b * b * A - 2 * a * b * D) =
            (a * B - b * D) * (a * B - b * D) + b * b * (A * B - D * D) := by
          have l1 : B * (a * a * B + b * b * A - 2 * a * b * D) =
              B * (a * a * B) + B * (b * b * A) - B * (2 * a * b * D) := by
            rw [Int.mul_sub, Int.mul_add]
          have r1 : (a * B - b * D) * (a * B - b * D) =
              (a * B) * (a * B) - 2 * ((a * B) * (b * D)) + (b * D) * (b * D) := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (b * D) (a * B)]; omega
          have r2 : b * b * (A * B - D * D) = b * b * (A * B) - b * b * (D * D) := Int.mul_sub _ _ _
          have m1 : B * (a * a * B) = (a * B) * (a * B) := by
            calc B * (a * a * B) = (a * a * B) * B := Int.mul_comm _ _
              _ = a * a * (B * B) := Int.mul_assoc _ _ _
              _ = a * (a * (B * B)) := Int.mul_assoc _ _ _
              _ = a * ((a * B) * B) := by rw [← Int.mul_assoc a B B]
              _ = a * (B * (a * B)) := by rw [Int.mul_comm (a * B) B]
              _ = (a * B) * (a * B) := by rw [← Int.mul_assoc]
          have m2 : B * (b * b * A) = b * b * (A * B) := by
            calc B * (b * b * A) = (b * b * A) * B := Int.mul_comm _ _
              _ = b * b * (A * B) := Int.mul_assoc _ _ _
          have m3 : B * (2 * a * b * D) = 2 * ((a * B) * (b * D)) := by
            calc B * (2 * a * b * D) = 2 * a * b * D * B := Int.mul_comm _ _
              _ = 2 * (a * (b * (D * B))) := by
                    calc 2 * a * b * D * B = 2 * a * b * (D * B) := Int.mul_assoc _ _ _
                      _ = 2 * a * (b * (D * B)) := Int.mul_assoc _ _ _
                      _ = 2 * (a * (b * (D * B))) := Int.mul_assoc _ _ _
              _ = 2 * (a * (B * (b * D))) := by
                    congr 2; calc b * (D * B) = b * (B * D) := by rw [Int.mul_comm D B]
                      _ = (b * B) * D := by rw [← Int.mul_assoc]
                      _ = (B * b) * D := by rw [Int.mul_comm b B]
                      _ = B * (b * D) := Int.mul_assoc _ _ _
              _ = 2 * ((a * B) * (b * D)) := by rw [← Int.mul_assoc a B (b * D)]
          have m4 : (b * D) * (b * D) = b * b * (D * D) := by
            calc (b * D) * (b * D) = b * (D * (b * D)) := Int.mul_assoc _ _ _
              _ = b * ((b * D) * D) := by rw [Int.mul_comm D (b * D)]
              _ = b * (b * (D * D)) := by rw [Int.mul_assoc b D D]
              _ = b * b * (D * D) := by rw [← Int.mul_assoc]
          omega
        have hsq1 : 0 ≤ (a * B - b * D) * (a * B - b * D) := sq_nonneg _
        have hsq2 : 0 ≤ b * b * (A * B - D * D) := Int.mul_nonneg (sq_nonneg b) (by omega)
        exact nonneg_of_pos_mul_nonneg hBpos (by omega)
    omega

/-! ## 3. Sum-of-Squares (SOS) & S-Procedure Quadratic Certificate Checker (`decide +kernel` friendly) -/

/-- Sparse linear form `∑ (i, c) ↦ c * x i`. -/
abbrev LinForm := List (Nat × Int)

/-- Affine form `L(x) + const`. -/
structure AffineForm where
  coefs : LinForm
  const : Int
deriving DecidableEq, Repr

/-- Sparse degree-2 multivariate polynomial `∑ c_{ij} x_i x_j + ∑ c_i x_i + c_0`. -/
structure QuadPoly where
  quad  : List (Nat × Nat × Int)
  lin   : List (Nat × Int)
  const : Int
deriving DecidableEq, Repr

def evalLin (l : LinForm) (x : Nat → Int) : Int :=
  match l with
  | [] => 0
  | (i, c) :: rest => c * x i + evalLin rest x

def evalAffine (f : AffineForm) (x : Nat → Int) : Int :=
  evalLin f.coefs x + f.const

def evalQuadTerms (q : List (Nat × Nat × Int)) (x : Nat → Int) : Int :=
  match q with
  | [] => 0
  | (i, j, c) :: rest => c * x i * x j + evalQuadTerms rest x

def evalQuad (p : QuadPoly) (x : Nat → Int) : Int :=
  evalQuadTerms p.quad x + evalLin p.lin x + p.const

/-- Canonical insertion into a sorted linear term list, summing duplicate indices and dropping zeros. -/
def insertLin (i : Nat) (c : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => if c == 0 then [] else [(i, c)]
  | (a, d) :: rest =>
    if c == 0 then (a, d) :: rest
    else if i < a then (i, c) :: (a, d) :: rest
    else if i == a then
      if c + d == 0 then rest else (a, c + d) :: rest
    else (a, d) :: insertLin i c rest

theorem evalLin_insertLin (i : Nat) (c : Int) (x : Nat → Int) :
    ∀ l : List (Nat × Int), evalLin (insertLin i c l) x = c * x i + evalLin l x
  | [] => by
    simp only [insertLin]
    split
    · rename_i hc; simp at hc; subst hc; simp [evalLin]
    · simp [evalLin]
  | (a, d) :: rest => by
    simp only [insertLin]
    split
    · rename_i hc; simp at hc; subst hc; simp [evalLin]
    · split
      · simp [evalLin]
      · split
        · rename_i hia
          simp at hia; subst hia
          split
          · rename_i hsum
            simp only [beq_iff_eq] at hsum
            simp only [evalLin]
            have : c * x i + d * x i = 0 := by rw [← Int.add_mul, hsum, Int.zero_mul]
            omega
          · simp only [evalLin, Int.add_mul]; omega
        · simp only [evalLin, evalLin_insertLin i c x rest]; omega

def canonLin : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | (i, c) :: rest => insertLin i c (canonLin rest)

theorem evalLin_canonLin (x : Nat → Int) : ∀ l : List (Nat × Int), evalLin (canonLin l) x = evalLin l x
  | [] => rfl
  | (i, c) :: rest => by
    simp only [canonLin, evalLin_insertLin, evalLin_canonLin x rest, evalLin]

/-- Canonical insertion into a sorted upper-triangular quadratic term list (`i ≤ j`),
summing duplicates and dropping zero coefficients. -/
def insertQuadNorm (u v : Nat) (c : Int) : List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | [] => if c == 0 then [] else [(u, v, c)]
  | (a, b, d) :: rest =>
    if c == 0 then (a, b, d) :: rest
    else if u < a || (u == a && v < b) then (u, v, c) :: (a, b, d) :: rest
    else if u == a && v == b then
      if c + d == 0 then rest else (a, b, c + d) :: rest
    else (a, b, d) :: insertQuadNorm u v c rest

def insertQuad (i j : Nat) (c : Int) (l : List (Nat × Nat × Int)) : List (Nat × Nat × Int) :=
  if i ≤ j then insertQuadNorm i j c l else insertQuadNorm j i c l

theorem evalQuadTerms_insertQuadNorm (u v : Nat) (c : Int) (x : Nat → Int) :
    ∀ l : List (Nat × Nat × Int),
      evalQuadTerms (insertQuadNorm u v c l) x = c * x u * x v + evalQuadTerms l x
  | [] => by
    simp only [insertQuadNorm]
    split
    · rename_i hc; simp at hc; subst hc; simp [evalQuadTerms]
    · simp [evalQuadTerms]
  | (a, b, d) :: rest => by
    simp only [insertQuadNorm]
    split
    · rename_i hc; simp at hc; subst hc; simp [evalQuadTerms]
    · split
      · simp [evalQuadTerms]
      · split
        · rename_i heq
          simp only [Bool.and_eq_true, beq_iff_eq] at heq
          rcases heq with ⟨rfl, rfl⟩
          split
          · rename_i hsum
            simp only [beq_iff_eq] at hsum
            simp only [evalQuadTerms]
            have : c * x u * x v + d * x u * x v = 0 := by
              rw [Int.mul_assoc c, Int.mul_assoc d, ← Int.add_mul, hsum, Int.zero_mul]
            omega
          · simp only [evalQuadTerms]
            have : (c + d) * x u * x v = c * x u * x v + d * x u * x v := by
              rw [Int.add_mul, Int.add_mul]
            omega
        · simp only [evalQuadTerms, evalQuadTerms_insertQuadNorm u v c x rest]; omega

theorem evalQuadTerms_insertQuad (i j : Nat) (c : Int) (x : Nat → Int) (l : List (Nat × Nat × Int)) :
    evalQuadTerms (insertQuad i j c l) x = c * x i * x j + evalQuadTerms l x := by
  unfold insertQuad
  split
  · exact evalQuadTerms_insertQuadNorm i j c x l
  · rw [evalQuadTerms_insertQuadNorm j i c x l]
    have hcomm : c * x j * x i = c * x i * x j := by
      rw [Int.mul_assoc, Int.mul_comm (x j) (x i), ← Int.mul_assoc]
    omega

def canonQuad : List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | [] => []
  | (i, j, c) :: rest => insertQuad i j c (canonQuad rest)

theorem evalQuadTerms_canonQuad (x : Nat → Int) :
    ∀ l : List (Nat × Nat × Int), evalQuadTerms (canonQuad l) x = evalQuadTerms l x
  | [] => rfl
  | (i, j, c) :: rest => by
    simp only [canonQuad, evalQuadTerms_insertQuad, evalQuadTerms_canonQuad x rest, evalQuadTerms]

def canonPoly (p : QuadPoly) : QuadPoly :=
  ⟨canonQuad p.quad, canonLin p.lin, p.const⟩

theorem evalQuad_canonPoly (p : QuadPoly) (x : Nat → Int) :
    evalQuad (canonPoly p) x = evalQuad p x := by
  simp only [evalQuad, canonPoly, evalQuadTerms_canonQuad, evalLin_canonLin]

/-- Quadratic polynomial operations (`zero`, `add`, `scale`). -/
def quadZero : QuadPoly := ⟨[], [], 0⟩

def quadAdd (p q : QuadPoly) : QuadPoly :=
  ⟨p.quad ++ q.quad, p.lin ++ q.lin, p.const + q.const⟩

def quadScale (s : Int) (p : QuadPoly) : QuadPoly :=
  ⟨p.quad.map (fun (i, j, c) => (i, j, s * c)),
   p.lin.map (fun (i, c) => (i, s * c)),
   s * p.const⟩

theorem evalLin_append (a b : LinForm) (x : Nat → Int) :
    evalLin (a ++ b) x = evalLin a x + evalLin b x := by
  induction a with
  | nil => simp [evalLin]
  | cons p rest ih => simp only [List.cons_append, evalLin, ih]; omega

theorem evalQuadTerms_append (a b : List (Nat × Nat × Int)) (x : Nat → Int) :
    evalQuadTerms (a ++ b) x = evalQuadTerms a x + evalQuadTerms b x := by
  induction a with
  | nil => simp [evalQuadTerms]
  | cons p rest ih => simp only [List.cons_append, evalQuadTerms, ih]; omega

theorem evalQuad_add (p q : QuadPoly) (x : Nat → Int) :
    evalQuad (quadAdd p q) x = evalQuad p x + evalQuad q x := by
  simp only [evalQuad, quadAdd, evalQuadTerms_append, evalLin_append]; omega

theorem evalLin_scale (s : Int) (l : LinForm) (x : Nat → Int) :
    evalLin (l.map (fun (i, c) => (i, s * c))) x = s * evalLin l x := by
  induction l with
  | nil => simp [evalLin]
  | cons p rest ih =>
    simp only [List.map_cons, evalLin, ih, Int.mul_add, Int.mul_assoc]

theorem evalQuadTerms_scale (s : Int) (q : List (Nat × Nat × Int)) (x : Nat → Int) :
    evalQuadTerms (q.map (fun (i, j, c) => (i, j, s * c))) x = s * evalQuadTerms q x := by
  induction q with
  | nil => simp [evalQuadTerms]
  | cons p rest ih =>
    simp only [List.map_cons, evalQuadTerms, ih, Int.mul_add, Int.mul_assoc]

theorem evalQuad_scale (s : Int) (p : QuadPoly) (x : Nat → Int) :
    evalQuad (quadScale s p) x = s * evalQuad p x := by
  simp only [evalQuad, quadScale, evalQuadTerms_scale, evalLin_scale, Int.mul_add]

/-- Expand `w * (L(x) + c0)²` into a `QuadPoly`. -/
def mulLinTerm (w : Int) (i : Nat) (a : Int) (l : LinForm) : List (Nat × Nat × Int) :=
  l.map (fun (j, b) => (i, j, w * a * b))

theorem evalQuadTerms_mulLinTerm (w : Int) (i : Nat) (a : Int) (l : LinForm) (x : Nat → Int) :
    evalQuadTerms (mulLinTerm w i a l) x = w * (a * x i) * evalLin l x := by
  induction l with
  | nil => simp [mulLinTerm, evalQuadTerms, evalLin]
  | cons p rest ih =>
    rcases p with ⟨j, b⟩
    simp only [mulLinTerm, List.map_cons, evalQuadTerms, evalLin] at ih ⊢
    rw [ih, Int.mul_add]
    have hm : w * a * b * x i * x j = w * (a * x i) * (b * x j) := by
      calc w * a * b * x i * x j
        _ = w * a * (b * x i) * x j := by rw [Int.mul_assoc (w * a) b (x i)]
        _ = w * a * (x i * b) * x j := by rw [Int.mul_comm b (x i)]
        _ = w * a * x i * b * x j := by rw [← Int.mul_assoc (w * a) (x i) b]
        _ = w * (a * x i) * b * x j := by rw [Int.mul_assoc w a (x i)]
        _ = w * (a * x i) * (b * x j) := Int.mul_assoc _ _ _
    omega

def crossLin (w : Int) (l1 l2 : LinForm) : List (Nat × Nat × Int) :=
  match l1 with
  | [] => []
  | (i, a) :: rest => mulLinTerm w i a l2 ++ crossLin w rest l2

theorem evalQuadTerms_crossLin (w : Int) (l1 l2 : LinForm) (x : Nat → Int) :
    evalQuadTerms (crossLin w l1 l2) x = w * evalLin l1 x * evalLin l2 x := by
  induction l1 with
  | nil => simp [crossLin, evalQuadTerms, evalLin]
  | cons p rest ih =>
    rcases p with ⟨i, a⟩
    simp only [crossLin, evalQuadTerms_append, evalQuadTerms_mulLinTerm, ih, evalLin]
    rw [Int.mul_add, Int.add_mul]

def squareAffine (w : Int) (f : AffineForm) : QuadPoly :=
  ⟨crossLin w f.coefs f.coefs,
   f.coefs.map (fun (i, a) => (i, 2 * w * f.const * a)),
   w * f.const * f.const⟩

theorem evalQuad_squareAffine (w : Int) (f : AffineForm) (x : Nat → Int) :
    evalQuad (squareAffine w f) x = w * (evalAffine f x * evalAffine f x) := by
  simp only [evalQuad, squareAffine, evalQuadTerms_crossLin, evalLin_scale, evalAffine]
  let L := evalLin f.coefs x
  let c := f.const
  change w * L * L + 2 * w * c * L + w * c * c = w * ((L + c) * (L + c))
  have h1 : w * ((L + c) * (L + c)) = w * (L * L) + 2 * w * c * L + w * c * c := by
    have ha : (L + c) * (L + c) = L * L + (c * L + c * L) + c * c := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm L c]; omega
    rw [ha, Int.mul_add, Int.mul_add, Int.mul_add]
    have h2 : w * (c * L) + w * (c * L) = 2 * w * c * L := by
      have : w * (c * L) = w * c * L := (Int.mul_assoc w c L).symm
      rw [this]
      have : 2 * w * c * L = (w * c * L) + (w * c * L) := by
        rw [Int.mul_assoc 2 w c, Int.mul_assoc 2 (w * c) L]
        have : ∀ z : Int, 2 * z = z + z := fun z => by omega
        exact this (w * c * L)
      omega
    have h3 : w * (c * c) = w * c * c := (Int.mul_assoc w c c).symm
    omega
  have h2 : w * L * L = w * (L * L) := Int.mul_assoc w L L
  omega

/-- A single weighted square `weight * (form(x))²` with `weight ≥ 0`. -/
structure SosTerm where
  weight : Int
  form   : AffineForm
deriving DecidableEq, Repr

/-- Integer Sum-of-Squares certificate proving `scale * P(x) = ∑_k w_k (L_k(x))²`
with `scale ≥ 1` and `∀ k, w_k ≥ 0`. Rational Cholesky/LDLᵀ certificates clear denominators into `scale`. -/
structure SosCert where
  scale : Int
  terms : List SosTerm
deriving DecidableEq, Repr

def expandSosTerms : List SosTerm → QuadPoly
  | [] => quadZero
  | t :: rest => quadAdd (squareAffine t.weight t.form) (expandSosTerms rest)

theorem evalQuad_expandSosTerms_nonneg :
    ∀ (ts : List SosTerm), (∀ t ∈ ts, 0 ≤ t.weight) →
      ∀ x : Nat → Int, 0 ≤ evalQuad (expandSosTerms ts) x
  | [], _, _ => by simp [expandSosTerms, quadZero, evalQuad, evalQuadTerms, evalLin]
  | t :: rest, hw, x => by
    simp only [expandSosTerms, evalQuad_add, evalQuad_squareAffine]
    have h1 : 0 ≤ t.weight * (evalAffine t.form x * evalAffine t.form x) :=
      Int.mul_nonneg (hw t (List.Mem.head _)) (sq_nonneg _)
    have h2 : 0 ≤ evalQuad (expandSosTerms rest) x :=
      evalQuad_expandSosTerms_nonneg rest (fun u hu => hw u (List.Mem.tail _ hu)) x
    omega

/-- Computable `decide +kernel`-friendly SOS checker. -/
def checkSos (p : QuadPoly) (cert : SosCert) : Bool :=
  decide (1 ≤ cert.scale) &&
  cert.terms.all (fun t => decide (0 ≤ t.weight)) &&
  (canonPoly (quadScale cert.scale p) == canonPoly (expandSosTerms cert.terms))

theorem checkSos_sound (p : QuadPoly) (cert : SosCert)
    (h : checkSos p cert = true) (x : Nat → Int) :
    0 ≤ evalQuad p x := by
  simp only [checkSos, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨hscale, hweights⟩, hcanon⟩
  have heq : evalQuad (quadScale cert.scale p) x = evalQuad (expandSosTerms cert.terms) x := by
    rw [← evalQuad_canonPoly (quadScale cert.scale p), hcanon, evalQuad_canonPoly]
  rw [evalQuad_scale] at heq
  have hnonneg : 0 ≤ evalQuad (expandSosTerms cert.terms) x :=
    evalQuad_expandSosTerms_nonneg cert.terms hweights x
  exact nonneg_of_pos_mul_nonneg (s := cert.scale) (by omega) (by omega)

/-- S-procedure certificate proving `(∀ H ∈ hyps, 0 ≤ H(x)) → 0 ≤ goal(x)` via
`scale * goal(x) = ∑_i mults[i] * hyps[i](x) + ∑_k w_k (L_k(x))²` with `scale ≥ 1`,
`mults[i] ≥ 0`, and `w_k ≥ 0`. -/
structure QuadImpliesCert where
  scale : Int
  mults : List Int
  sos   : List SosTerm
deriving DecidableEq, Repr

def combineHyps : List Int → List QuadPoly → QuadPoly
  | [], _ => quadZero
  | _, [] => quadZero
  | m :: ms, h :: hs => quadAdd (quadScale m h) (combineHyps ms hs)

theorem evalQuad_combineHyps_nonneg :
    ∀ (ms : List Int) (hs : List QuadPoly) (x : Nat → Int),
      (∀ m ∈ ms, 0 ≤ m) → (∀ h ∈ hs, 0 ≤ evalQuad h x) →
      0 ≤ evalQuad (combineHyps ms hs) x
  | [], _, _, _, _ => by simp [combineHyps, quadZero, evalQuad, evalQuadTerms, evalLin]
  | _ :: _, [], _, _, _ => by simp [combineHyps, quadZero, evalQuad, evalQuadTerms, evalLin]
  | m :: ms, h :: hs, x, hm, hh => by
    simp only [combineHyps, evalQuad_add, evalQuad_scale]
    have h1 := Int.mul_nonneg (hm m (List.Mem.head _)) (hh h (List.Mem.head _))
    have h2 := evalQuad_combineHyps_nonneg ms hs x
      (fun u hu => hm u (List.Mem.tail _ hu))
      (fun u hu => hh u (List.Mem.tail _ hu))
    omega

/-- Computable `decide +kernel`-friendly S-procedure checker for constrained degree-2 inequalities. -/
def checkQuadImplies (hyps : List QuadPoly) (goal : QuadPoly) (cert : QuadImpliesCert) : Bool :=
  decide (1 ≤ cert.scale) &&
  cert.mults.all (fun m => decide (0 ≤ m)) &&
  cert.sos.all (fun t => decide (0 ≤ t.weight)) &&
  (canonPoly (quadScale cert.scale goal) ==
    canonPoly (quadAdd (combineHyps cert.mults hyps) (expandSosTerms cert.sos)))

theorem checkQuadImplies_sound (hyps : List QuadPoly) (goal : QuadPoly) (cert : QuadImpliesCert)
    (h : checkQuadImplies hyps goal cert = true) (x : Nat → Int)
    (hhyps : ∀ H ∈ hyps, 0 ≤ evalQuad H x) :
    0 ≤ evalQuad goal x := by
  simp only [checkQuadImplies, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hscale, hmults⟩, hweights⟩, hcanon⟩
  have heq : evalQuad (quadScale cert.scale goal) x =
      evalQuad (quadAdd (combineHyps cert.mults hyps) (expandSosTerms cert.sos)) x := by
    rw [← evalQuad_canonPoly (quadScale cert.scale goal), hcanon, evalQuad_canonPoly]
  rw [evalQuad_scale, evalQuad_add] at heq
  have h1 := evalQuad_combineHyps_nonneg cert.mults hyps x hmults hhyps
  have h2 := evalQuad_expandSosTerms_nonneg cert.sos hweights x
  exact nonneg_of_pos_mul_nonneg (s := cert.scale) (by omega) (by omega)

/-! ## 4. Matrix PSD Forms, Gram Pullbacks & Weakly Reduced Forms (adapted from `gln`) -/

/-- Finite sum over `Fin n` in pure Lean 4 Core (zero Mathlib `Finset` dependency). -/
def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem sumFin_zero {n : Nat} : sumFin (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin, ih, Int.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin, ih, Int.add_mul]

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFin_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ sumFin f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem single_le_sumFin {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) (k : Fin n) :
    f k ≤ sumFin f := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    by_cases hk : k = Fin.last n
    · subst hk
      have h1 : 0 ≤ sumFin (fun i : Fin n => f i.castSucc) := sumFin_nonneg (fun i => h i.castSucc)
      omega
    · have hlt : k.val < n := by
        have := k.isLt
        have hne : k.val ≠ n := fun hv => hk (Fin.ext hv)
        omega
      let k' : Fin n := ⟨k.val, hlt⟩
      have hcast : k'.castSucc = k := Fin.ext rfl
      have h1 := ih (fun i => h i.castSucc) k'
      have h2 := h (Fin.last n)
      rw [hcast] at h1
      omega

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero => simp [sumFin, sumFin_zero]
  | succ m ih =>
    simp only [sumFin, ih]
    rw [← sumFin_add]

theorem sumFin_single {n : Nat} (i : Fin n) (c : Int) :
    sumFin (fun j : Fin n => if i = j then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [sumFin]
    by_cases hi : i = Fin.last n
    · subst hi
      have h0 : sumFin (fun j : Fin n => if Fin.last n = j.castSucc then c else 0) = 0 := by
        have hc : sumFin (fun j : Fin n => if Fin.last n = j.castSucc then c else 0) =
            sumFin (fun _ : Fin n => (0 : Int)) :=
          sumFin_congr (fun j => by
            have hne : Fin.last n ≠ j.castSucc := fun heq => by
              have := congrArg Fin.val heq; simp at this; omega
            simp [hne])
        rw [hc]
        exact sumFin_zero
      simp [h0]
    · have hlt : i.val < n := by
        have := i.isLt
        have hne : i.val ≠ n := fun hv => hi (Fin.ext hv)
        omega
      let i' : Fin n := ⟨i.val, hlt⟩
      have hcast : i'.castSucc = i := Fin.ext rfl
      have h0 : (if i = Fin.last n then c else 0) = 0 := by simp [hi]
      rw [h0, Int.add_zero]
      have hc : sumFin (fun j : Fin n => if i = j.castSucc then c else 0) =
          sumFin (fun j : Fin n => if i' = j then c else 0) :=
        sumFin_congr (fun j => by
          have heq : (i = j.castSucc) ↔ (i' = j) := by
            constructor
            · intro h; exact Fin.ext (by have := congrArg Fin.val h; simpa [i'] using this)
            · intro h; subst h; exact hcast.symm
          by_cases h : i' = j
          · simp [heq.mpr h, h]
          · simp [mt heq.mp h, h])
      rw [hc]
      exact ih i'

def dotFin {n : Nat} (u v : Fin n → Int) : Int :=
  sumFin (fun i => u i * v i)

def mulVecFin {m n : Nat} (A : Fin m → Fin n → Int) (v : Fin n → Int) (i : Fin m) : Int :=
  sumFin (fun j => A i j * v j)

def bilinearForm {n : Nat} (Q : Fin n → Fin n → Int) (u v : Fin n → Int) : Int :=
  dotFin u (mulVecFin Q v)

def quadForm {n : Nat} (Q : Fin n → Fin n → Int) (v : Fin n → Int) : Int :=
  bilinearForm Q v v

def IsSymm {n : Nat} (Q : Fin n → Fin n → Int) : Prop :=
  ∀ i j, Q i j = Q j i

/-- Positive semidefinite symmetric integer quadratic form. -/
structure IsPosSemidef {n : Nat} (Q : Fin n → Fin n → Int) : Prop where
  symm   : IsSymm Q
  nonneg : ∀ v : Fin n → Int, 0 ≤ quadForm Q v

theorem bilinear_symm {n : Nat} {Q : Fin n → Fin n → Int} (hs : IsSymm Q) (u v : Fin n → Int) :
    bilinearForm Q u v = bilinearForm Q v u := by
  unfold bilinearForm dotFin mulVecFin
  calc sumFin (fun i => u i * sumFin (fun j => Q i j * v j))
    _ = sumFin (fun i => sumFin (fun j => u i * (Q i j * v j))) :=
        sumFin_congr (fun i => (sumFin_mul_left (u i) _).symm)
    _ = sumFin (fun j => sumFin (fun i => u i * (Q i j * v j))) := sumFin_comm _
    _ = sumFin (fun j => sumFin (fun i => v j * (Q j i * u i))) :=
        sumFin_congr (fun j => sumFin_congr (fun i => by
          rw [hs i j]
          calc u i * (Q j i * v j) = Q j i * v j * u i := Int.mul_comm _ _
            _ = v j * Q j i * u i := by rw [Int.mul_comm (Q j i) (v j)]
            _ = v j * (Q j i * u i) := Int.mul_assoc _ _ _))
    _ = sumFin (fun j => v j * sumFin (fun i => Q j i * u i)) :=
        sumFin_congr (fun j => sumFin_mul_left (v j) _)

theorem quadForm_linComb {n : Nat} {Q : Fin n → Fin n → Int} (hs : IsSymm Q)
    (s t : Int) (u v : Fin n → Int) :
    quadForm Q (fun i => s * u i + t * v i) =
      s * s * quadForm Q u + 2 * s * t * bilinearForm Q u v + t * t * quadForm Q v := by
  have hmv : ∀ i, mulVecFin Q (fun j => s * u j + t * v j) i =
      s * mulVecFin Q u i + t * mulVecFin Q v i := by
    intro i
    unfold mulVecFin
    have hc : sumFin (fun j => Q i j * (s * u j + t * v j)) =
        sumFin (fun j => s * (Q i j * u j) + t * (Q i j * v j)) :=
      sumFin_congr (fun j => by
        rw [Int.mul_add]
        have h1 : Q i j * (s * u j) = s * (Q i j * u j) := by
          rw [← Int.mul_assoc, Int.mul_comm (Q i j) s, Int.mul_assoc]
        have h2 : Q i j * (t * v j) = t * (Q i j * v j) := by
          rw [← Int.mul_assoc, Int.mul_comm (Q i j) t, Int.mul_assoc]
        rw [h1, h2])
    rw [hc, sumFin_add, sumFin_mul_left, sumFin_mul_left]
  unfold quadForm bilinearForm dotFin
  have hc2 : sumFin (fun i => (s * u i + t * v i) * mulVecFin Q (fun j => s * u j + t * v j) i) =
      sumFin (fun i =>
        s * s * (u i * mulVecFin Q u i) + s * t * (u i * mulVecFin Q v i) +
        (s * t * (v i * mulVecFin Q u i) + t * t * (v i * mulVecFin Q v i))) :=
    sumFin_congr (fun i => by
      rw [hmv i, Int.add_mul, Int.mul_add, Int.mul_add]
      have e1 : s * u i * (s * mulVecFin Q u i) = s * s * (u i * mulVecFin Q u i) := by
        calc s * u i * (s * mulVecFin Q u i)
          _ = s * (u i * (s * mulVecFin Q u i)) := Int.mul_assoc _ _ _
          _ = s * (s * (u i * mulVecFin Q u i)) := by
                congr 1; rw [← Int.mul_assoc, Int.mul_comm (u i) s, Int.mul_assoc]
          _ = s * s * (u i * mulVecFin Q u i) := (Int.mul_assoc _ _ _).symm
      have e2 : s * u i * (t * mulVecFin Q v i) = s * t * (u i * mulVecFin Q v i) := by
        calc s * u i * (t * mulVecFin Q v i)
          _ = s * (u i * (t * mulVecFin Q v i)) := Int.mul_assoc _ _ _
          _ = s * (t * (u i * mulVecFin Q v i)) := by
                congr 1; rw [← Int.mul_assoc, Int.mul_comm (u i) t, Int.mul_assoc]
          _ = s * t * (u i * mulVecFin Q v i) := (Int.mul_assoc _ _ _).symm
      have e3 : t * v i * (s * mulVecFin Q u i) = s * t * (v i * mulVecFin Q u i) := by
        calc t * v i * (s * mulVecFin Q u i)
          _ = t * (v i * (s * mulVecFin Q u i)) := Int.mul_assoc _ _ _
          _ = t * (s * (v i * mulVecFin Q u i)) := by
                congr 1; rw [← Int.mul_assoc, Int.mul_comm (v i) s, Int.mul_assoc]
          _ = t * s * (v i * mulVecFin Q u i) := (Int.mul_assoc _ _ _).symm
          _ = s * t * (v i * mulVecFin Q u i) := by rw [Int.mul_comm t s]
      have e4 : t * v i * (t * mulVecFin Q v i) = t * t * (v i * mulVecFin Q v i) := by
        calc t * v i * (t * mulVecFin Q v i)
          _ = t * (v i * (t * mulVecFin Q v i)) := Int.mul_assoc _ _ _
          _ = t * (t * (v i * mulVecFin Q v i)) := by
                congr 1; rw [← Int.mul_assoc, Int.mul_comm (v i) t, Int.mul_assoc]
          _ = t * t * (v i * mulVecFin Q v i) := (Int.mul_assoc _ _ _).symm
      rw [e1, e2, e3, e4])
  rw [hc2, sumFin_add, sumFin_add, sumFin_add, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
  have hsym : sumFin (fun i => v i * mulVecFin Q u i) = sumFin (fun i => u i * mulVecFin Q v i) :=
    bilinear_symm hs v u
  rw [hsym]
  have h2 : s * t * sumFin (fun i => u i * mulVecFin Q v i) +
            s * t * sumFin (fun i => u i * mulVecFin Q v i) =
            2 * s * t * sumFin (fun i => u i * mulVecFin Q v i) := by
    let X := sumFin (fun i => u i * mulVecFin Q v i)
    change s * t * X + s * t * X = 2 * s * t * X
    have : 2 * s * t * X = 2 * (s * t * X) := by
      calc 2 * s * t * X = 2 * (s * t) * X := by rw [Int.mul_assoc 2 s t]
        _ = 2 * (s * t * X) := Int.mul_assoc 2 (s * t) X
    omega
  omega

/-- General PSD Cauchy-Schwarz inequality over `Int`: `(uᵀ Q v)² ≤ (uᵀ Q u)(vᵀ Q v)`.
Elementary integer proof (zero reals, zero division). -/
theorem IsPosSemidef.cauchy_schwarz {n : Nat} {Q : Fin n → Fin n → Int}
    (hQ : IsPosSemidef Q) (u v : Fin n → Int) :
    bilinearForm Q u v * bilinearForm Q u v ≤ quadForm Q u * quadForm Q v := by
  let A := quadForm Q u
  let B := quadForm Q v
  let C := bilinearForm Q u v
  change C * C ≤ A * B
  have hA : 0 ≤ A := hQ.nonneg u
  have hB : 0 ≤ B := hQ.nonneg v
  have hcomb : ∀ s t : Int, 0 ≤ s * s * A + 2 * s * t * C + t * t * B := by
    intro s t
    have := hQ.nonneg (fun i => s * u i + t * v i)
    rwa [quadForm_linComb hQ.symm s t u v] at this
  by_cases hAz : A = 0
  · have hC : C = 0 := by
      by_cases hpos : 0 < C
      · have h := hcomb (-(B + 1)) 1
        rw [hAz] at h
        have h1 : 2 * (-(B + 1)) * 1 * C = -(2 * (B + 1) * C) := by
          rw [Int.mul_one, Int.mul_neg, Int.neg_mul]
        have h2 : 2 * (B + 1) * 1 ≤ 2 * (B + 1) * C :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        simp only [Int.mul_zero, Int.zero_add, Int.one_mul] at h
        omega
      · by_cases hneg : C < 0
        · have h := hcomb (B + 1) 1
          rw [hAz] at h
          have h1 : 2 * (B + 1) * 1 * 1 ≤ 2 * (B + 1) * 1 * (-C) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          have h2 : 2 * (B + 1) * 1 * (-C) = -(2 * (B + 1) * 1 * C) := Int.mul_neg _ _
          simp only [Int.mul_zero, Int.zero_add, Int.one_mul] at h
          omega
        · omega
    rw [hC, hAz]; simp
  · have hApos : 0 < A := by omega
    have h := hcomb (-C) A
    have h1 : (-C) * (-C) * A = C * C * A := by rw [Int.neg_mul_neg]
    have h2 : 2 * (-C) * A * C = -(2 * (C * C * A)) := by
      calc 2 * (-C) * A * C = -(2 * C) * A * C := by rw [Int.mul_neg]
        _ = -(2 * C * A) * C := by rw [Int.neg_mul]
        _ = -(2 * C * A * C) := Int.neg_mul _ _
        _ = -(2 * (C * (A * C))) := by rw [Int.mul_assoc, Int.mul_assoc]
        _ = -(2 * (C * (C * A))) := by rw [Int.mul_comm A C]
        _ = -(2 * (C * C * A)) := by rw [← Int.mul_assoc C C A]
    have h3 : A * A * B = A * (A * B) := Int.mul_assoc A A B
    have h4 : C * C * A = A * (C * C) := Int.mul_comm (C * C) A
    have hprod : 0 ≤ A * (A * B - C * C) := by
      rw [Int.mul_sub]; omega
    have hdiff := nonneg_of_pos_mul_nonneg hApos hprod
    omega

/-- Gram pullback `Pᵀ Q P` (pure Lean 4 adaptation of `gln`'s `Matrix.gramCols`). -/
def gramCols {m n : Nat} (Q : Fin n → Fin n → Int) (P : Fin n → Fin m → Int) :
    Fin m → Fin m → Int :=
  fun i j => bilinearForm Q (fun r => P r i) (fun r => P r j)

theorem quadForm_gramCols {m n : Nat} (Q : Fin n → Fin n → Int) (P : Fin n → Fin m → Int)
    (v : Fin m → Int) :
    quadForm (gramCols Q P) v = quadForm Q (mulVecFin P v) := by
  unfold quadForm gramCols bilinearForm dotFin mulVecFin
  have hL :
      sumFin (fun i => v i * sumFin (fun j =>
        sumFin (fun r => P r i * sumFin (fun s => Q r s * P s j)) * v j)) =
      sumFin (fun r => sumFin (fun s =>
        Q r s * sumFin (fun i => P r i * v i) * sumFin (fun j => P s j * v j))) := by
    calc sumFin (fun i => v i * sumFin (fun j =>
          sumFin (fun r => P r i * sumFin (fun s => Q r s * P s j)) * v j))
      _ = sumFin (fun i => sumFin (fun j =>
            v i * (sumFin (fun r => P r i * sumFin (fun s => Q r s * P s j)) * v j))) :=
          sumFin_congr (fun i => (sumFin_mul_left (v i) _).symm)
      _ = sumFin (fun i => sumFin (fun j => sumFin (fun r => sumFin (fun s =>
            Q r s * (P r i * v i) * (P s j * v j))))) :=
          sumFin_congr (fun i => sumFin_congr (fun j => by
            rw [← sumFin_mul_right, ← sumFin_mul_left]
            refine sumFin_congr (fun r => ?_)
            rw [← sumFin_mul_left, ← sumFin_mul_right, ← sumFin_mul_left]
            refine sumFin_congr (fun s => ?_)
            calc v i * (P r i * (Q r s * P s j) * v j)
              _ = P r i * v i * (Q r s * P s j * v j) := by
                    calc v i * (P r i * (Q r s * P s j) * v j)
                      _ = v i * (P r i * (Q r s * P s j * v j)) := by rw [Int.mul_assoc (P r i)]
                      _ = (v i * P r i) * (Q r s * P s j * v j) := (Int.mul_assoc _ _ _).symm
                      _ = (P r i * v i) * (Q r s * P s j * v j) := by rw [Int.mul_comm (v i) (P r i)]
              _ = Q r s * (P r i * v i) * (P s j * v j) := by
                    calc (P r i * v i) * (Q r s * P s j * v j)
                      _ = (P r i * v i) * (Q r s * (P s j * v j)) := by rw [Int.mul_assoc (Q r s)]
                      _ = ((P r i * v i) * Q r s) * (P s j * v j) := (Int.mul_assoc _ _ _).symm
                      _ = (Q r s * (P r i * v i)) * (P s j * v j) := by rw [Int.mul_comm (P r i * v i) (Q r s)]))
      _ = sumFin (fun i => sumFin (fun r => sumFin (fun j => sumFin (fun s =>
            Q r s * (P r i * v i) * (P s j * v j))))) :=
          sumFin_congr (fun i => sumFin_comm _)
      _ = sumFin (fun r => sumFin (fun i => sumFin (fun j => sumFin (fun s =>
            Q r s * (P r i * v i) * (P s j * v j))))) := sumFin_comm _
      _ = sumFin (fun r => sumFin (fun i => sumFin (fun s => sumFin (fun j =>
            Q r s * (P r i * v i) * (P s j * v j))))) :=
          sumFin_congr (fun r => sumFin_congr (fun i => sumFin_comm _))
      _ = sumFin (fun r => sumFin (fun s => sumFin (fun i => sumFin (fun j =>
            Q r s * (P r i * v i) * (P s j * v j))))) :=
          sumFin_congr (fun r => sumFin_comm _)
      _ = sumFin (fun r => sumFin (fun s =>
            Q r s * sumFin (fun i => P r i * v i) * sumFin (fun j => P s j * v j))) :=
          sumFin_congr (fun r => sumFin_congr (fun s => by
            rw [sumFin_congr (fun i => sumFin_mul_left _ _), sumFin_mul_right, sumFin_mul_left]))
  have hR :
      sumFin (fun r => sumFin (fun i => P r i * v i) *
        sumFin (fun s => Q r s * sumFin (fun j => P s j * v j))) =
      sumFin (fun r => sumFin (fun s =>
        Q r s * sumFin (fun i => P r i * v i) * sumFin (fun j => P s j * v j))) := by
    refine sumFin_congr (fun r => ?_)
    rw [← sumFin_mul_left]
    refine sumFin_congr (fun s => ?_)
    calc sumFin (fun i => P r i * v i) * (Q r s * sumFin (fun j => P s j * v j))
      _ = (sumFin (fun i => P r i * v i) * Q r s) * sumFin (fun j => P s j * v j) :=
          (Int.mul_assoc _ _ _).symm
      _ = (Q r s * sumFin (fun i => P r i * v i)) * sumFin (fun j => P s j * v j) := by
          rw [Int.mul_comm _ (Q r s)]
  rw [hL, hR]

theorem IsPosSemidef.gramCols {m n : Nat} {Q : Fin n → Fin n → Int}
    (hQ : IsPosSemidef Q) (P : Fin n → Fin m → Int) :
    IsPosSemidef (gramCols Q P) where
  symm i j := bilinear_symm hQ.symm (fun r => P r i) (fun r => P r j)
  nonneg v := by
    rw [quadForm_gramCols]
    exact hQ.nonneg (mulVecFin P v)

theorem IsPosSemidef.add {n : Nat} {Q Q' : Fin n → Fin n → Int}
    (hQ : IsPosSemidef Q) (hQ' : IsPosSemidef Q') :
    IsPosSemidef (fun i j => Q i j + Q' i j) where
  symm i j := by dsimp only; rw [hQ.symm i j, hQ'.symm i j]
  nonneg v := by
    have heq : quadForm (fun i j => Q i j + Q' i j) v = quadForm Q v + quadForm Q' v := by
      unfold quadForm bilinearForm dotFin mulVecFin
      have hc : sumFin (fun i => v i * sumFin (fun j => (Q i j + Q' i j) * v j)) =
          sumFin (fun i => v i * sumFin (fun j => Q i j * v j) + v i * sumFin (fun j => Q' i j * v j)) :=
        sumFin_congr (fun i => by
          rw [sumFin_congr (fun j => Int.add_mul (Q i j) (Q' i j) (v j)), sumFin_add, Int.mul_add])
      rw [hc]
      exact sumFin_add _ _
    have h1 := hQ.nonneg v
    have h2 := hQ'.nonneg v
    omega

theorem IsPosSemidef.smul {n : Nat} {Q : Fin n → Fin n → Int}
    (hQ : IsPosSemidef Q) {c : Int} (hc : 0 ≤ c) :
    IsPosSemidef (fun i j => c * Q i j) where
  symm i j := by dsimp only; rw [hQ.symm i j]
  nonneg v := by
    have heq : quadForm (fun i j => c * Q i j) v = c * quadForm Q v := by
      unfold quadForm bilinearForm dotFin mulVecFin
      have h1 : sumFin (fun i => v i * sumFin (fun j => c * Q i j * v j)) =
          sumFin (fun i => c * (v i * sumFin (fun j => Q i j * v j))) :=
        sumFin_congr (fun i => by
          have h2 : sumFin (fun j => c * Q i j * v j) = c * sumFin (fun j => Q i j * v j) := by
            have h3 : sumFin (fun j => c * Q i j * v j) = sumFin (fun j => c * (Q i j * v j)) :=
              sumFin_congr (fun j => Int.mul_assoc c (Q i j) (v j))
            rw [h3, sumFin_mul_left]
          rw [h2, ← Int.mul_assoc, Int.mul_comm (v i) c, Int.mul_assoc])
      rw [h1]
      exact sumFin_mul_left c _
    rw [heq]
    exact Int.mul_nonneg hc (hQ.nonneg v)

def diagMat {n : Nat} (d : Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => if i = j then d i else 0

theorem quadForm_diagMat {n : Nat} (d v : Fin n → Int) :
    quadForm (diagMat d) v = sumFin (fun i => d i * (v i * v i)) := by
  unfold quadForm bilinearForm dotFin mulVecFin diagMat
  refine sumFin_congr (fun i => ?_)
  have hrow : sumFin (fun j => (if i = j then d i else 0) * v j) = d i * v i := by
    have hc : sumFin (fun j => (if i = j then d i else 0) * v j) =
        sumFin (fun j => if i = j then d i * v i else 0) :=
      sumFin_congr (fun j => by
        by_cases h : i = j
        · subst h; simp
        · simp [h])
    rw [hc]
    exact sumFin_single i (d i * v i)
  rw [hrow]
  calc v i * (d i * v i) = (v i * d i) * v i := (Int.mul_assoc _ _ _).symm
    _ = (d i * v i) * v i := by rw [Int.mul_comm (v i) (d i)]
    _ = d i * (v i * v i) := Int.mul_assoc _ _ _

theorem IsPosSemidef.diagonal {n : Nat} {d : Fin n → Int} (hd : ∀ i, 0 ≤ d i) :
    IsPosSemidef (diagMat d) where
  symm i j := by
    unfold diagMat
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun heq => h heq.symm
      simp [h, h']
  nonneg v := by
    rw [quadForm_diagMat]
    exact sumFin_nonneg (fun i => Int.mul_nonneg (hd i) (sq_nonneg (v i)))

/-- Pure-Lean adaptation of `gln`'s `Matrix.IsWeaklyReduced`:
`Q` is PSD and every coordinate of `Q *ᵥ m` is bounded by `C * (mᵀ Q m)`. -/
structure IsWeaklyReduced {n : Nat} (C : Int) (Q : Fin n → Fin n → Int) : Prop where
  posSemidef : IsPosSemidef Q
  abs_le     : ∀ (m : Fin n → Int) (i : Fin n), ((mulVecFin Q m i).natAbs : Int) ≤ C * quadForm Q m

theorem IsWeaklyReduced.mono {n : Nat} {C C' : Int} {Q : Fin n → Fin n → Int}
    (hQ : IsWeaklyReduced C Q) (hle : C ≤ C') : IsWeaklyReduced C' Q where
  posSemidef := hQ.posSemidef
  abs_le m i := Int.le_trans (hQ.abs_le m i)
    (Int.mul_le_mul_of_nonneg_right hle (hQ.posSemidef.nonneg m))

theorem IsWeaklyReduced.diagonal {n : Nat} {d : Fin n → Int} (hd : ∀ i, 0 ≤ d i) :
    IsWeaklyReduced 1 (diagMat d) where
  posSemidef := IsPosSemidef.diagonal hd
  abs_le m i := by
    rw [Int.one_mul, quadForm_diagMat]
    have hmv : mulVecFin (diagMat d) m i = d i * m i := by
      unfold mulVecFin diagMat
      have hc : sumFin (fun j => (if i = j then d i else 0) * m j) =
          sumFin (fun j => if i = j then d i * m i else 0) :=
        sumFin_congr (fun j => by
          by_cases h : i = j
          · subst h; simp
          · simp [h])
      rw [hc]
      exact sumFin_single i (d i * m i)
    rw [hmv, Int.natAbs_mul, Int.natCast_mul]
    have hd_abs : ((d i).natAbs : Int) = d i := Int.natAbs_of_nonneg (hd i)
    rw [hd_abs]
    have h1 : d i * ((m i).natAbs : Int) ≤ d i * (m i * m i) :=
      Int.mul_le_mul_of_nonneg_left (int_natAbs_le_sq (m i)) (hd i)
    have h2 : d i * (m i * m i) ≤ sumFin (fun j => d j * (m j * m j)) :=
      single_le_sumFin (fun j => Int.mul_nonneg (hd j) (sq_nonneg (m j))) i
    exact Int.le_trans h1 h2

/-! ## 5. Verified `decide +kernel` Examples (PSD, AMM Constant-Product, Lyapunov Descent) -/

/-- Example 1: `2x² - 2xy + y² ≥ 0`, certified via `2(2x² - 2xy + y²) = (2x - y)² + y²`. -/
def exPsd2 : QuadPoly :=
  ⟨[(0, 0, 2), (0, 1, -2), (1, 1, 1)], [], 0⟩

def exPsd2Cert : SosCert :=
  ⟨2, [⟨1, ⟨[(0, 2), (1, -1)], 0⟩⟩, ⟨1, ⟨[(1, 1)], 0⟩⟩]⟩

theorem exPsd2_nonneg (x : Nat → Int) : 0 ≤ evalQuad exPsd2 x :=
  checkSos_sound exPsd2 exPsd2Cert (by decide +kernel) x

/-- Example 2 (AMM Constant-Product Swap Invariant):
Variables: `x₀ = reserveX`, `x₁ = reserveY`, `x₂ = dx`, `x₃ = dy`.
Given `H0 : dx * y - (x + dx) * dy ≥ 0` (exact no-arbitrage pricing inequality `Δx·y ≥ (x + Δx)·Δy`),
prove `G : (x + dx)*(y - dy) - x*y ≥ 0` in one kernel-checked S-procedure step! -/
def ammSwapHyp : QuadPoly :=
  -- dx*y - x*dy - dx*dy
  ⟨[(2, 1, 1), (0, 3, -1), (2, 3, -1)], [], 0⟩

def ammSwapGoal : QuadPoly :=
  -- (x + dx)*(y - dy) - x*y = dx*y - x*dy - dx*dy
  ⟨[(1, 2, 1), (0, 3, -1), (2, 3, -1)], [], 0⟩

def ammSwapCert : QuadImpliesCert :=
  ⟨1, [1], []⟩

theorem ammSwap_constant_product (x y dx dy : Int)
    (hprice : 0 ≤ dx * y - x * dy - dx * dy) :
    0 ≤ (x + dx) * (y - dy) - x * y := by
  let env : Nat → Int := fun
    | 0 => x | 1 => y | 2 => dx | 3 => dy | _ => 0
  have hcheck := checkQuadImplies_sound [ammSwapHyp] ammSwapGoal ammSwapCert (by decide +kernel) env
    (by
      intro H hH
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
      subst hH
      simp only [ammSwapHyp, evalQuad, evalQuadTerms, evalLin, env]
      have : 1 * dx * y + (-1) * x * dy + (-1) * dx * dy + 0 + 0 + 0 = dx * y - x * dy - dx * dy := by
        simp [Int.one_mul, Int.neg_mul]; omega
      omega)
  simp only [ammSwapGoal, evalQuad, evalQuadTerms, evalLin, env] at hcheck
  have hexp : (x + dx) * (y - dy) - x * y = y * dx - x * dy - dx * dy := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm dx y]; omega
  have hnorm : 1 * y * dx + (-1) * x * dy + (-1) * dx * dy + 0 + 0 + 0 = y * dx - x * dy - dx * dy := by
    simp [Int.one_mul, Int.neg_mul]; omega
  omega

/-- Example 3 (Quadratic Lyapunov Contraction):
`V(x, y) = 2x² + 2y²`. For linear contraction step `x' = x - y`? No: consider `V(x, y) = x² + y²`
with `2x' = x + y`, `2y' = x - y`: then `4 V(x, y) - 4 V(x', y') = 2x² + 2y² ≥ 0`!
Here proved directly for arbitrary `(x, y)` in `2(x² + y²) - ((x+y)² + (x-y)²) = 0` or strictly
`3(x² + y²) - (x + y)² ≥ 0` via SOS: `3x² + 3y² - (x+y)² = 2x² - 2xy + 2y² = (x - y)² + x² + y² ≥ 0`. -/
def lyapunovDropPoly : QuadPoly :=
  ⟨[(0, 0, 2), (0, 1, -2), (1, 1, 2)], [], 0⟩

def lyapunovDropCert : SosCert :=
  ⟨1, [⟨1, ⟨[(0, 1), (1, -1)], 0⟩⟩, ⟨1, ⟨[(0, 1)], 0⟩⟩, ⟨1, ⟨[(1, 1)], 0⟩⟩]⟩

theorem lyapunovDrop_nonneg (x : Nat → Int) : 0 ≤ evalQuad lyapunovDropPoly x :=
  checkSos_sound lyapunovDropPoly lyapunovDropCert (by decide +kernel) x

end GdpFoundations.QuadraticForm

#print axioms GdpFoundations.QuadraticForm.two_mul_le_sq_add_sq
#print axioms GdpFoundations.QuadraticForm.four_mul_le_add_sq
#print axioms GdpFoundations.QuadraticForm.int_natAbs_le_sq
#print axioms GdpFoundations.QuadraticForm.cauchy_schwarz
#print axioms GdpFoundations.QuadraticForm.checkSos_sound
#print axioms GdpFoundations.QuadraticForm.checkQuadImplies_sound
#print axioms GdpFoundations.QuadraticForm.IsPosSemidef.cauchy_schwarz
#print axioms GdpFoundations.QuadraticForm.IsPosSemidef.gramCols
#print axioms GdpFoundations.QuadraticForm.IsPosSemidef.diagonal
#print axioms GdpFoundations.QuadraticForm.IsWeaklyReduced.diagonal
#print axioms GdpFoundations.QuadraticForm.exPsd2_nonneg
#print axioms GdpFoundations.QuadraticForm.ammSwap_constant_product
#print axioms GdpFoundations.QuadraticForm.lyapunovDrop_nonneg
