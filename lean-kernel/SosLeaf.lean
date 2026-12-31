import Kernel
import foundations.QuadraticForm

/-!
# SosLeaf: Kernel-Checked SOS / S-Procedure Quadratic Leaf Rule for `Kernel.lean`

Lean 4.37.1, core only (zero Mathlib dependency, zero `sorry`, standard axioms only:
`[propext, Classical.choice, Quot.sound]`).

Bridges `GdpFoundations.QuadraticForm`'s `checkSos_sound` and `checkQuadImplies_sound`
directly into `Kern.Goal` and arbitrary `Int` valuations:

1. **Direct `Int`-valuation checkers (`checkIntSos`, `checkIntQuadImplies`, `checkIntSosRefute`):**
   - Certifies degree-2 polynomial nonnegativity `0 ≤ P(x)`, S-procedure quadratic implication
     `(∀ H ∈ hyps, 0 ≤ H(x)) → 0 ≤ G(x)`, and Positivstellensatz refutation
     `¬ ∀ H ∈ hyps, 0 ≤ H(x)` via `scale * (-1) = ∑ λ_i H_i(x) + ∑ w_k L_k(x)²`
     (`scale ≥ 1`, `λ_i ≥ 0`, `w_k ≥ 0`).

2. **`Kern.Goal` bridge (`leafSosOk`, `SosTree`, `checkSosGoal`, `sos_goal_sound`):**
   - Converts each verified leaf `Cert.Row` (`eval r x ≤ 0`) into a `QuadPoly` (`0 ≤ -eval r x`),
     unpacking degree-2 monomial columns `VDef.mono [i, j]` (`x_i * x_j`) natively into quadratic
     terms without requiring extra monomial columns for SOS squares or affine row products.
   - Supports optional products `mulAffine (-r_a) (-r_b)` of affine leaf rows (`rowProds`),
     refusing degree ≥ 2 rows in `rowProds` fail-closed.
   - Discharges quadratic leaves (such as AMM constant-product swaps with fees, Lyapunov descent,
     and Cauchy-Schwarz / variance margin invariants) inside `SosTree` alongside standard linear
     `Kernel.leafOk` leaves and `split` branches.
-/

namespace Kern.SosLeaf

open Cert
open Kern
open GdpFoundations.QuadraticForm

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-! ## 1. Direct `Int`-Valuation SOS & S-Procedure Refutation -/

/-- Constant `-1` quadratic polynomial used as the contradiction target `0 ≤ -1`. -/
def negOnePoly : QuadPoly := ⟨[], [], -1⟩

/-- Direct `Int`-valuation SOS nonnegativity checker (`0 ≤ P(x)`). -/
def checkIntSos (p : QuadPoly) (cert : SosCert) : Bool :=
  checkSos p cert

theorem checkIntSos_sound (p : QuadPoly) (cert : SosCert)
    (h : checkIntSos p cert = true) (x : Nat → Int) :
    0 ≤ evalQuad p x :=
  checkSos_sound p cert h x

/-- Direct `Int`-valuation S-procedure implication checker (`(∀ H ∈ hyps, 0 ≤ H(x)) → 0 ≤ goal(x)`). -/
def checkIntQuadImplies (hyps : List QuadPoly) (goal : QuadPoly) (cert : QuadImpliesCert) : Bool :=
  checkQuadImplies hyps goal cert

theorem checkIntQuadImplies_sound (hyps : List QuadPoly) (goal : QuadPoly) (cert : QuadImpliesCert)
    (h : checkIntQuadImplies hyps goal cert = true) (x : Nat → Int)
    (hhyps : ∀ H ∈ hyps, 0 ≤ evalQuad H x) :
    0 ≤ evalQuad goal x :=
  checkQuadImplies_sound hyps goal cert h x hhyps

/-- Direct `Int`-valuation SOS / S-procedure refutation checker:
proves `hyps` cannot all be nonnegative by certifying `scale * (-1) = ∑ λ_i H_i + ∑ w_k L_k²`. -/
def checkIntSosRefute (hyps : List QuadPoly) (cert : QuadImpliesCert) : Bool :=
  checkQuadImplies hyps negOnePoly cert

theorem checkIntSosRefute_sound (hyps : List QuadPoly) (cert : QuadImpliesCert)
    (h : checkIntSosRefute hyps cert = true) (x : Nat → Int) :
    ¬ ∀ H ∈ hyps, 0 ≤ evalQuad H x := by
  intro hhyps
  have hneg : 0 ≤ evalQuad negOnePoly x :=
    checkQuadImplies_sound hyps negOnePoly cert h x hhyps
  simp only [negOnePoly, evalQuad, evalQuadTerms, evalLin] at hneg
  omega

/-! ## 2. Multiplication of Two Affine Forms into a `QuadPoly` -/

/-- Exact product `(L₁(x) + c₁) * (L₂(x) + c₂)` as a degree-2 `QuadPoly`. -/
def mulAffine (f g : AffineForm) : QuadPoly :=
  ⟨crossLin 1 f.coefs g.coefs,
   f.coefs.map (fun (i, a) => (i, g.const * a)) ++ g.coefs.map (fun (j, b) => (j, f.const * b)),
   f.const * g.const⟩

theorem evalQuad_mulAffine (f g : AffineForm) (x : Nat → Int) :
    evalQuad (mulAffine f g) x = evalAffine f x * evalAffine g x := by
  simp only [evalQuad, mulAffine, evalQuadTerms_crossLin, evalLin_append, evalLin_scale, evalAffine]
  let A := evalLin f.coefs x
  let B := evalLin g.coefs x
  let ca := f.const
  let cb := g.const
  change 1 * A * B + (cb * A + ca * B) + ca * cb = (A + ca) * (B + cb)
  have hexp : (A + ca) * (B + cb) = A * B + A * cb + ca * B + ca * cb := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h1 : 1 * A * B = A * B := by rw [Int.one_mul]
  have h2 : A * cb = cb * A := Int.mul_comm A cb
  omega

/-! ## 3. Bridge from `Kern.Goal` / `Cert.Row` to `QuadPoly` -/

/-- Total `Nat → Int` valuation extracted from a `Kernel` assignment `x : List Int`. -/
def valOf (x : List Int) : Nat → Int :=
  fun j => x.getD j 0

/-- Translate negated linear coefficients `-∑ c_k x_k` into a `QuadPoly`, unpacking degree-2
monomial columns `VDef.mono [i, j]` natively into quadratic terms `(i, j, -c)`. -/
def coefToNegQuad (tab : List VDef) : List (Nat × Int) → QuadPoly
  | [] => quadZero
  | (col, c) :: rest =>
    let term : QuadPoly :=
      match tab[col]? with
      | some (.mono []) => ⟨[], [], -c⟩
      | some (.mono [i]) => ⟨[], [(i, -c)], 0⟩
      | some (.mono [i, j]) => ⟨[(i, j, -c)], [], 0⟩
      | _ => ⟨[], [(col, -c)], 0⟩
    quadAdd term (coefToNegQuad tab rest)

/-- Translate a `Cert.Row` (`eval r x ≤ 0`) into a `QuadPoly` representing `0 ≤ -eval r x`. -/
def rowToNegQuad (tab : List VDef) (r : Row) : QuadPoly :=
  quadAdd (coefToNegQuad tab r.coefs) ⟨[], [], -r.const⟩

/-- Translate negated linear coefficients into an `AffineForm`, refusing degree ≥ 2 monomials
fail-closed (`none`) so multiplying two affine rows stays strictly within degree 2. -/
def coefToNegAffine (tab : List VDef) : List (Nat × Int) → Option AffineForm
  | [] => some ⟨[], 0⟩
  | (col, c) :: rest =>
    match coefToNegAffine tab rest with
    | none => none
    | some acc =>
      match tab[col]? with
      | some (.mono []) => some ⟨acc.coefs, acc.const - c⟩
      | some (.mono [i]) => some ⟨(i, -c) :: acc.coefs, acc.const⟩
      | some (.mono (_ :: _ :: _)) => none
      | _ => some ⟨(col, -c) :: acc.coefs, acc.const⟩

/-- Translate a degree ≤ 1 `Cert.Row` into an `AffineForm` representing `-eval r x`. -/
def rowToNegAffine (tab : List VDef) (r : Row) : Option AffineForm :=
  match coefToNegAffine tab r.coefs with
  | none => none
  | some f => some ⟨f.coefs, f.const - r.const⟩

/-- Build quadratic product hypotheses `(-r_a) * (-r_b) ≥ 0` from pairs of affine leaf rows. -/
def buildRowProds (tab : List VDef) (rows : List Row) : List (Nat × Nat) → Option (List QuadPoly)
  | [] => some []
  | (a, b) :: rest =>
    match rows[a]?, rows[b]? with
    | some ra, some rb =>
      match rowToNegAffine tab ra, rowToNegAffine tab rb, buildRowProds tab rows rest with
      | some fa, some fb, some qs => some (mulAffine fa fb :: qs)
      | _, _, _ => none
    | _, _ => none

section RowBridgeSoundness

variable {tab : List VDef} {env : Nat → Nat} {maps : Nat → Nat → Nat} {x : List Int}

theorem mono_nil_val (hM : Model tab env maps x) {col : Nat}
    (hcol : tab[col]? = some (.mono [])) : x.getD col 0 = 1 := by
  have hv := hM.1 col (.mono []) hcol
  simpa [valD, prodV] using hv

theorem mono_one_val (hM : Model tab env maps x) {col i : Nat}
    (hcol : tab[col]? = some (.mono [i])) : x.getD col 0 = x.getD i 0 := by
  have hv := hM.1 col (.mono [i]) hcol
  simp only [valD, prodV, Int.mul_one] at hv
  rw [Int.toNat_of_nonneg (hM.2 i)] at hv
  exact hv

theorem mono_two_val (hM : Model tab env maps x) {col i j : Nat}
    (hcol : tab[col]? = some (.mono [i, j])) : x.getD col 0 = x.getD i 0 * x.getD j 0 := by
  have hv := hM.1 col (.mono [i, j]) hcol
  simp only [valD, prodV, Int.mul_one] at hv
  rw [Int.toNat_of_nonneg (Int.mul_nonneg (hM.2 i) (hM.2 j))] at hv
  exact hv

theorem evalQuad_coefToNegQuad (hM : Model tab env maps x) :
    ∀ cs : List (Nat × Int), evalQuad (coefToNegQuad tab cs) (valOf x) = -(Cert.dot cs x)
  | [] => by simp [coefToNegQuad, quadZero, evalQuad, evalQuadTerms, evalLin, Cert.dot]
  | (col, c) :: rest => by
    simp only [coefToNegQuad, evalQuad_add, evalQuad_coefToNegQuad hM rest, Cert.dot]
    cases hcol : tab[col]? with
    | none =>
      simp only [evalQuad, evalQuadTerms, evalLin, valOf, Int.neg_mul]
      omega
    | some d =>
      cases d with
      | mono fs =>
        cases fs with
        | nil =>
          have h1 := mono_nil_val hM hcol
          simp only [evalQuad, evalQuadTerms, evalLin, h1, Int.mul_one]
          omega
        | cons i fs1 =>
          cases fs1 with
          | nil =>
            have h1 := mono_one_val hM hcol
            simp only [evalQuad, evalQuadTerms, evalLin, valOf, h1, Int.neg_mul]
            omega
          | cons j fs2 =>
            cases fs2 with
            | nil =>
              have h2 := mono_two_val hM hcol
              simp only [evalQuad, evalQuadTerms, evalLin, valOf, h2, Int.neg_mul, Int.mul_assoc]
              omega
            | cons _ _ =>
              simp only [evalQuad, evalQuadTerms, evalLin, valOf, Int.neg_mul]
              omega
      | var _ =>
        simp only [evalQuad, evalQuadTerms, evalLin, valOf, Int.neg_mul]
        omega
      | cell _ _ =>
        simp only [evalQuad, evalQuadTerms, evalLin, valOf, Int.neg_mul]
        omega
      | cellT _ _ =>
        simp only [evalQuad, evalQuadTerms, evalLin, valOf, Int.neg_mul]
        omega
      | term _ =>
        simp only [evalQuad, evalQuadTerms, evalLin, valOf, Int.neg_mul]
        omega

theorem evalQuad_rowToNegQuad (hM : Model tab env maps x) (r : Row) :
    evalQuad (rowToNegQuad tab r) (valOf x) = -(Cert.eval r x) := by
  simp only [rowToNegQuad, evalQuad_add, evalQuad_coefToNegQuad hM r.coefs, Cert.eval]
  simp only [evalQuad, evalQuadTerms, evalLin]
  omega

theorem evalAffine_coefToNegAffine (hM : Model tab env maps x) :
    ∀ (cs : List (Nat × Int)) (f : AffineForm),
      coefToNegAffine tab cs = some f → evalAffine f (valOf x) = -(Cert.dot cs x)
  | [], f, h => by
    simp only [coefToNegAffine, Option.some.injEq] at h
    subst h
    simp [evalAffine, evalLin, Cert.dot]
  | (col, c) :: rest, f, h => by
    simp only [coefToNegAffine] at h
    cases hrest : coefToNegAffine tab rest with
    | none => simp [hrest] at h
    | some acc =>
      rw [hrest] at h
      have ih := evalAffine_coefToNegAffine hM rest acc hrest
      simp only [evalAffine] at ih
      cases hcol : tab[col]? with
      | none =>
        rw [hcol] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [evalAffine, evalLin, valOf, Cert.dot, Int.neg_mul]
        omega
      | some d =>
        rw [hcol] at h
        cases d with
        | mono fs =>
          cases fs with
          | nil =>
            simp only [Option.some.injEq] at h
            subst h
            have h1 := mono_nil_val hM hcol
            simp only [evalAffine, Cert.dot, h1, Int.mul_one]
            omega
          | cons i fs1 =>
            cases fs1 with
            | nil =>
              simp only [Option.some.injEq] at h
              subst h
              have h1 := mono_one_val hM hcol
              simp only [evalAffine, evalLin, valOf, Cert.dot, h1, Int.neg_mul]
              omega
            | cons _ _ =>
              simp at h
        | var _ =>
          simp only [Option.some.injEq] at h
          subst h
          simp only [evalAffine, evalLin, valOf, Cert.dot, Int.neg_mul]
          omega
        | cell _ _ =>
          simp only [Option.some.injEq] at h
          subst h
          simp only [evalAffine, evalLin, valOf, Cert.dot, Int.neg_mul]
          omega
        | cellT _ _ =>
          simp only [Option.some.injEq] at h
          subst h
          simp only [evalAffine, evalLin, valOf, Cert.dot, Int.neg_mul]
          omega
        | term _ =>
          simp only [Option.some.injEq] at h
          subst h
          simp only [evalAffine, evalLin, valOf, Cert.dot, Int.neg_mul]
          omega

theorem evalAffine_rowToNegAffine (hM : Model tab env maps x) {r : Row} {f : AffineForm}
    (h : rowToNegAffine tab r = some f) :
    evalAffine f (valOf x) = -(Cert.eval r x) := by
  simp only [rowToNegAffine] at h
  cases hc : coefToNegAffine tab r.coefs with
  | none => simp [hc] at h
  | some acc =>
    rw [hc] at h
    simp only [Option.some.injEq] at h
    subst h
    have ha := evalAffine_coefToNegAffine hM r.coefs acc hc
    simp only [evalAffine] at ha ⊢
    simp only [Cert.eval]
    omega

theorem buildRowProds_nonneg (hM : Model tab env maps x) {rows : List Row}
    (hrows : ∀ r ∈ rows, Cert.eval r x ≤ 0) :
    ∀ (ps : List (Nat × Nat)) (qs : List QuadPoly),
      buildRowProds tab rows ps = some qs → ∀ q ∈ qs, 0 ≤ evalQuad q (valOf x)
  | [], qs, h => by
    simp only [buildRowProds, Option.some.injEq] at h
    subst h
    intro q hq
    cases hq
  | (a, b) :: rest, qs, h => by
    simp only [buildRowProds] at h
    cases ha : rows[a]? with
    | none => simp [ha] at h
    | some ra =>
      cases hb : rows[b]? with
      | none => simp [ha, hb] at h
      | some rb =>
        cases hfa : rowToNegAffine tab ra with
        | none => simp [ha, hb, hfa] at h
        | some fa =>
          cases hfb : rowToNegAffine tab rb with
          | none => simp [ha, hb, hfa, hfb] at h
          | some fb =>
            cases hrest : buildRowProds tab rows rest with
            | none => simp [ha, hb, hfa, hfb, hrest] at h
            | some qs' =>
              simp only [ha, hb, hfa, hfb, hrest, Option.some.injEq] at h
              subst h
              intro q hq
              rcases List.mem_cons.mp hq with rfl | hmem
              · rw [evalQuad_mulAffine, evalAffine_rowToNegAffine hM hfa, evalAffine_rowToNegAffine hM hfb]
                have era : Cert.eval ra x ≤ 0 := hrows ra (List.mem_of_getElem? ha)
                have erb : Cert.eval rb x ≤ 0 := hrows rb (List.mem_of_getElem? hb)
                exact Int.mul_nonneg (by omega) (by omega)
              · exact buildRowProds_nonneg hM hrows rest qs' hrest q hmem

end RowBridgeSoundness

/-! ## 4. SOS Leaf & Tree Checker for `Kern.Goal` -/

/-- SOS / S-procedure leaf checker for a `Kernel` leaf:
1. Every claimed `Row` in `rows` appears (up to `same`) in `leafRows tab path hyps eqs`.
2. Every `(a, b)` in `rowProds` multiplies two affine rows from `rows` into `(-r_a) * (-r_b) ≥ 0`.
3. `checkIntSosRefute` verifies `scale * (-1) = ∑ λ_i H_i + ∑ w_k L_k²` with `scale ≥ 1`, `λ_i ≥ 0`, `w_k ≥ 0`. -/
def leafSosOk (tab : List VDef) (path : Path) (hyps : List C) (rows : List Row)
    (eqs : List (Nat × Nat)) (rowProds : List (Nat × Nat)) (cert : QuadImpliesCert) : Bool :=
  let comp := leafRows tab path hyps eqs
  rows.all (fun r => comp.any (same r)) &&
    match buildRowProds tab rows rowProds with
    | some prodQuads =>
      let quadHyps := rows.map (rowToNegQuad tab) ++ prodQuads
      checkIntSosRefute quadHyps cert
    | none => false

/-- Proof tree supporting linear splits, standard `Cert` leaves, and SOS quadratic leaves. -/
inductive SosTree where
  | split (l : Row) (yes no : SosTree)
  | leaf (rows : List Row) (steps : List Step) (eqs : List (Nat × Nat)) (prods : List (Nat × Nat))
  | leafSos (rows : List Row) (eqs : List (Nat × Nat)) (rowProds : List (Nat × Nat)) (cert : QuadImpliesCert)

def checkSosT (tab : List VDef) (hyps : List C) : Path → SosTree → Bool
  | path, .split l y n =>
    checkSosT tab hyps ((l, true) :: path) y && checkSosT tab hyps ((l, false) :: path) n
  | path, .leaf rows steps eqs prods => leafOk tab path hyps rows steps eqs prods
  | path, .leafSos rows eqs rowProds cert => leafSosOk tab path hyps rows eqs rowProds cert

/-- Top-level SOS-enabled certificate checker for a `Kern.Goal`. -/
def checkSosGoal (g : Goal) (t : SosTree) : Bool :=
  wfTab 0 g.tab && checkSosT g.tab g.hyps [] t

section SosGoalSoundness

variable {tab : List VDef} {env : Nat → Nat} {maps : Nat → Nat → Nat} {x : List Int}

theorem leafSosOk_sound (hM : Model tab env maps x) {hyps : List C}
    (hH : ∀ c ∈ hyps, evalC env maps c = true) {path : Path} (hP : PathHolds path x)
    (rows : List Row) (eqs : List (Nat × Nat)) (rowProds : List (Nat × Nat))
    (cert : QuadImpliesCert) (h : leafSosOk tab path hyps rows eqs rowProds cert = true) : False := by
  simp only [leafSosOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨hrowsOk, hprod⟩ := h
  have hrowsHold : ∀ r ∈ rows, Cert.eval r x ≤ 0 := by
    intro r hr
    obtain ⟨c, hc, hs⟩ := hrowsOk r hr
    rw [same_eval hs]
    exact leafRows_sound hM hP hH eqs c hc
  cases hbp : buildRowProds tab rows rowProds with
  | none => simp [hbp] at hprod
  | some prodQuads =>
    rw [hbp] at hprod
    have hquadsHold : ∀ H ∈ rows.map (rowToNegQuad tab) ++ prodQuads, 0 ≤ evalQuad H (valOf x) := by
      intro H hmem
      rcases List.mem_append.mp hmem with hm | hp
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
        rw [evalQuad_rowToNegQuad hM r]
        have := hrowsHold r hr
        omega
      · exact buildRowProds_nonneg hM hrowsHold rowProds prodQuads hbp H hp
    exact checkIntSosRefute_sound (rows.map (rowToNegQuad tab) ++ prodQuads) cert hprod (valOf x) hquadsHold

theorem checkSosT_sound (hM : Model tab env maps x) {hyps : List C}
    (hH : ∀ c ∈ hyps, evalC env maps c = true) :
    ∀ (t : SosTree) (path : Path), PathHolds path x → checkSosT tab hyps path t = true → False
  | .split l y n, path, hP, h => by
    simp only [checkSosT, Bool.and_eq_true] at h
    by_cases hl : Cert.eval l x ≤ 0
    · refine checkSosT_sound hM hH y _ ?_ h.1
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simpa using hl
      · exact hP a ha
    · refine checkSosT_sound hM hH n _ ?_ h.2
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simpa using hl
      · exact hP a ha
  | .leaf rows steps eqs prods, path, hP, h =>
    checkT_sound hM hH (.leaf rows steps eqs prods) path hP h
  | .leafSos rows eqs rowProds cert, path, hP, h =>
    leafSosOk_sound hM hH hP rows eqs rowProds cert h

end SosGoalSoundness

/-- Master soundness theorem: any `Kern.Goal` accepted by `checkSosGoal` has no satisfying
assignment over naturals and maps. -/
theorem sos_goal_sound (g : Goal) (t : SosTree) (h : checkSosGoal g t = true)
    (env : Nat → Nat) (maps : Nat → Nat → Nat) :
    ¬ ∀ c ∈ g.hyps, evalC env maps c = true := by
  intro hH
  simp only [checkSosGoal, Bool.and_eq_true] at h
  have hv := build_valid env maps g.tab [] [] ⟨rfl, by simp, by simp⟩ (by simpa using h.1)
  simp only [List.nil_append] at hv
  exact checkSosT_sound (model_of_valid hv) hH t [] (by simp [PathHolds]) h.2

/-! ## 5. `decide +kernel` Valid & Tamper Conformance Tests -/

namespace SosLeafTests

-- Columns:
--   0: x (reserveX)
--   1: y (reserveY)
--   2: dx
--   3: dy
--   4: x*y   (mono [0, 1])
--   5: x*dy  (mono [0, 3])
--   6: y*dx  (mono [1, 2])
--   7: dx*dy (mono [2, 3])
private def ammTab : List VDef := [
  .var 0, .var 1, .var 2, .var 3,
  .mono [0, 1], .mono [0, 3], .mono [1, 2], .mono [2, 3]
]

-- Uniswap-v2 swap with 0.3% fee (997/1000):
--   H0: dy ≤ y
--   H1: 1000 * (x * dy) + 997 * (dx * dy) ≤ 997 * (dx * y)
--   Negated goal: (x + dx) * (y - dy) < x * y  (i.e. x*dy + dx*dy + 1 ≤ dx*y, since dy ≤ y)
-- Refutation:
--   row 0 (H0): dy - y ≤ 0          =>  y - dy ≥ 0
--   row 1 (nat dx): -dx ≤ 0         =>  dx ≥ 0
--   row 2 (H1): 1000*x*dy + 997*dx*dy - 997*dx*y ≤ 0  =>  997*dx*y - 1000*x*dy - 997*dx*dy ≥ 0
--   row 3 (neg goal): x*dy + dx*dy - dx*y + 1 ≤ 0     =>  dx*y - x*dy - dx*dy - 1 ≥ 0
--   Wait: neg goal is (x + dx)*(y - dy) < x*y <=> (x*y - dx*y + x*dy + dx*dy) >= x*y + 1
--     <=> x*dy + dx*dy + 1 ≤ dx*y, wait:
--     (x + dx)*(y - dy) = x*y + dx*y - x*dy - dx*dy < x*y
--     <=> dx*y < x*dy + dx*dy <=> dx*y + 1 ≤ x*dy + dx*dy!
--   So row 3 is: dx*y - x*dy - dx*dy + 1 ≤ 0  =>  x*dy + dx*dy - dx*y - 1 ≥ 0!
--   prod (0, 1): dx * (y - dy) = dx*y - dx*dy ≥ 0!
--   Check sum:
--     1 * (997*dx*y - 1000*x*dy - 997*dx*dy)
--     + 1000 * (x*dy + dx*dy - dx*y - 1)
--     + 3 * (dx*y - dx*dy)
--     = (997 - 1000 + 3)*dx*y + (-1000 + 1000)*x*dy + (-997 + 1000 - 3)*dx*dy - 1000
--     = -1000 = 1000 * (-1)!!
private def ammFeeGoal : Goal := {
  tab := ammTab
  hyps := [
    .le (.var 3) (.var 1),
    .le (.add (.mul 1000 (.prod (.var 0) (.var 3))) (.mul 997 (.prod (.var 2) (.var 3))))
        (.mul 997 (.prod (.var 2) (.var 1))),
    .lt (.prod (.var 2) (.var 1))
        (.add (.prod (.var 0) (.var 3)) (.prod (.var 2) (.var 3)))
  ]
}

private def ammRow0 : Row := sp [(1, -1), (3, 1)] 0                                    -- dy - y ≤ 0
private def ammRow1 : Row := sp [(2, -1)] 0                                            -- -dx ≤ 0
private def ammRow2 : Row := sp [(5, 1000), (6, -997), (7, 997)] 0                     -- 1000 x*dy - 997 y*dx + 997 dx*dy ≤ 0
private def ammRow3 : Row := sp [(5, -1), (6, 1), (7, -1)] 1                           -- y*dx - x*dy - dx*dy + 1 ≤ 0

private def ammFeeCert : QuadImpliesCert :=
  ⟨1000, [0, 0, 1, 1000, 3], []⟩

private def ammFeeTree : SosTree :=
  .leafSos [ammRow0, ammRow1, ammRow2, ammRow3] [] [(0, 1)] ammFeeCert

-- 1. Valid AMM constant-product swap with 0.3% fee conservation accepts under Lean's kernel!
example : checkSosGoal ammFeeGoal ammFeeTree = true := by decide +kernel

-- 2. Valid quadratic variance / Cauchy-Schwarz margin invariant on Kern.Goal:
--    2*(a^2 + b^2) >= (a + b)^2, i.e., refute (a + b)^2 >= 2*(a^2 + b^2) + 1
--    Expanded: 2*a*b - a^2 - b^2 - 1 >= 0  (row: a^2 + b^2 - 2*a*b + 1 <= 0? Wait:
--      negated goal: 2*(a^2 + b^2) < (a + b)^2 <=> 2*a^2 + 2*b^2 + 1 <= a^2 + 2*a*b + b^2
--      <=> a^2 + b^2 - 2*a*b + 1 <= 0  =>  -(row) = 2*a*b - a^2 - b^2 - 1 >= 0).
--    Adding SOS term (a - b)^2 = a^2 - 2*a*b + b^2 gives:
--      1 * (2*a*b - a^2 - b^2 - 1) + 1 * (a - b)^2 = -1!
private def varianceTab : List VDef := [
  .var 0, .var 1, .mono [0, 0], .mono [0, 1], .mono [1, 1]
]

private def varianceGoal : Goal := {
  tab := varianceTab
  hyps := [
    .lt (.add (.mul 2 (.prod (.var 0) (.var 0))) (.mul 2 (.prod (.var 1) (.var 1))))
        (.prod (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
  ]
}

private def varianceRow : Row := sp [(2, 1), (3, -2), (4, 1)] 1
private def varianceCert : QuadImpliesCert :=
  ⟨1, [1], [⟨1, ⟨[(0, 1), (1, -1)], 0⟩⟩]⟩

private def varianceTree : SosTree :=
  .leafSos [varianceRow] [] [] varianceCert

example : checkSosGoal varianceGoal varianceTree = true := by decide +kernel

-- 3. Valid quadratic Lyapunov descent over arbitrary `Int` (including negative states):
--    V(x, y) = 2x^2 + 2y^2, step 2x' = x + y, 2y' = x - y  =>  2 V(x,y) - 2 V(x',y') = 2x^2 + 2y^2 >= 0,
--    and 3x^2 - 2xy + 2y^2 >= 0 via 3*(3x^2 - 2xy + 2y^2) = (3x - y)^2 + 5*y^2.
private def lyapPoly : QuadPoly := ⟨[(0, 0, 3), (0, 1, -2), (1, 1, 2)], [], 0⟩
private def lyapCert : SosCert := ⟨3, [⟨1, ⟨[(0, 3), (1, -1)], 0⟩⟩, ⟨5, ⟨[(1, 1)], 0⟩⟩]⟩

example : checkIntSos lyapPoly lyapCert = true := by decide +kernel

-- 4. Valid integer-gap SOS refutation over `Int`: x^2 - x >= 0 (refute x - x^2 - 1 >= 0)
--    4*(x - x^2 - 1) + (2x - 1)^2 = -3 = 3 * (-1).
private def intGapHyp : QuadPoly := ⟨[(0, 0, -1)], [(0, 1)], -1⟩
private def intGapCert : QuadImpliesCert := ⟨3, [4], [⟨1, ⟨[(0, 2)], -1⟩⟩]⟩

example : checkIntSosRefute [intGapHyp] intGapCert = true := by decide +kernel

-- 5. Tamper: negative SOS weight rejected fail-closed!
example : checkIntSos lyapPoly ⟨3, [⟨1, ⟨[(0, 3), (1, -1)], 0⟩⟩, ⟨-5, ⟨[(1, 1)], 0⟩⟩]⟩ = false := by decide +kernel
example : checkSosGoal varianceGoal (.leafSos [varianceRow] [] [] ⟨1, [1], [⟨-1, ⟨[(0, 1), (1, -1)], 0⟩⟩]⟩) = false := by decide +kernel

-- 6. Tamper: zero / negative scale rejected fail-closed!
example : checkIntSos lyapPoly ⟨0, []⟩ = false := by decide +kernel
example : checkIntSos lyapPoly ⟨-3, [⟨1, ⟨[(0, 3), (1, -1)], 0⟩⟩, ⟨5, ⟨[(1, 1)], 0⟩⟩]⟩ = false := by decide +kernel
example : checkSosGoal ammFeeGoal (.leafSos [ammRow0, ammRow1, ammRow2, ammRow3] [] [(0, 1)] ⟨0, [0, 0, 1, 1000, 3], []⟩) = false := by decide +kernel

-- 7. Tamper: negative S-procedure multiplier rejected fail-closed!
example : checkSosGoal ammFeeGoal (.leafSos [ammRow0, ammRow1, ammRow2, ammRow3] [] [(0, 1)] ⟨1000, [0, 0, 1, 1000, -3], []⟩) = false := by decide +kernel

-- 8. Tamper: residual mismatch (wrong multiplier or altered affine coefficient) rejected fail-closed!
example : checkSosGoal ammFeeGoal (.leafSos [ammRow0, ammRow1, ammRow2, ammRow3] [] [(0, 1)] ⟨1000, [0, 0, 1, 1000, 4], []⟩) = false := by decide +kernel
example : checkSosGoal varianceGoal (.leafSos [varianceRow] [] [] ⟨1, [1], [⟨1, ⟨[(0, 1), (1, 1)], 0⟩⟩]⟩) = false := by decide +kernel

-- 9. Tamper: forged leaf row (not implied by goal hypotheses) rejected fail-closed!
example : checkSosGoal varianceGoal (.leafSos [lconst 1] [] [] ⟨1, [1], []⟩) = false := by decide +kernel

-- 10. Tamper: out-of-bounds `rowProds` index rejected fail-closed!
example : checkSosGoal ammFeeGoal (.leafSos [ammRow0, ammRow1, ammRow2, ammRow3] [] [(0, 99)] ammFeeCert) = false := by decide +kernel

-- 11. Tamper: degree-2 row smuggled into `rowProds` rejected fail-closed!
example : checkSosGoal ammFeeGoal (.leafSos [ammRow0, ammRow1, ammRow2, ammRow3] [] [(2, 3)] ammFeeCert) = false := by decide +kernel

-- 12. Tamper: false quadratic claim `x^2 - y^2 >= 0` rejected fail-closed!
private def indefinitePoly : QuadPoly := ⟨[(0, 0, 1), (1, 1, -1)], [], 0⟩
example : checkIntSos indefinitePoly ⟨1, [⟨1, ⟨[(0, 1)], 0⟩⟩, ⟨-1, ⟨[(1, 1)], 0⟩⟩]⟩ = false := by decide +kernel

end SosLeafTests

end Kern.SosLeaf

#print axioms Kern.SosLeaf.checkIntSos_sound
#print axioms Kern.SosLeaf.checkIntQuadImplies_sound
#print axioms Kern.SosLeaf.checkIntSosRefute_sound
#print axioms Kern.SosLeaf.evalQuad_mulAffine
#print axioms Kern.SosLeaf.evalQuad_rowToNegQuad
#print axioms Kern.SosLeaf.evalAffine_rowToNegAffine
#print axioms Kern.SosLeaf.leafSosOk_sound
#print axioms Kern.SosLeaf.checkSosT_sound
#print axioms Kern.SosLeaf.sos_goal_sound
