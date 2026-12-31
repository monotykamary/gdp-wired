/-!
# LatticeBounds: Pure Lean 4.37.1 Integer-Lattice GCD, Bézout, Unimodular & Small-Kernel Lemmas

Self-contained Lean 4.37.1 foundation module (zero Mathlib dependency, standard axioms only).

Portions of the primitive-vector extraction (`exists_eq_smul_dot_eq_one`) and bounded-integer
small-kernel bounds (`siegel_small_kernel`) are adapted from `gln/ForMathlib/GeometryOfNumbers/Minkowski.lean`
and `gln/ForMathlib/GeometryOfNumbers/SmallKernel.lean`, licensed under the Apache License, Version 2.0.
Modified and re-implemented in pure Lean 4 Core (`Init` only — zero `MeasureTheory`, zero `Real`)
using constructive finite pigeonhole to back `gdp-wired`'s Chvátal-Gomory / LLL lattice cuts.
-/

namespace GdpFoundations.LatticeBounds

/-! ## 1. Self-Contained Extended Euclidean Algorithm & Multivariate Bézout -/

/-- Extended Euclidean algorithm on `Nat`: returns `(g, x, y)` such that
`x * a + y * b = g` and `g` is the greatest common divisor of `a` and `b`. -/
def egcdNat : Nat → Nat → Nat × Int × Int
  | 0, b => (b, 0, 1)
  | a + 1, b =>
    let r := egcdNat (b % (a + 1)) (a + 1)
    (r.1, r.2.2 - ((b / (a + 1) : Nat) : Int) * r.2.1, r.2.1)
termination_by a _ => a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

theorem egcdNat_bezout : ∀ (a b : Nat),
    let r := egcdNat a b
    r.2.1 * (a : Int) + r.2.2 * (b : Int) = (r.1 : Int)
  | 0, b => by simp [egcdNat]
  | a + 1, b => by
    have ih := egcdNat_bezout (b % (a + 1)) (a + 1)
    simp only [egcdNat]
    let r := egcdNat (b % (a + 1)) (a + 1)
    change (r.2.2 - ((b / (a + 1) : Nat) : Int) * r.2.1) * ((a + 1 : Nat) : Int) + r.2.1 * (b : Int) = (r.1 : Int)
    change r.2.1 * ((b % (a + 1) : Nat) : Int) + r.2.2 * ((a + 1 : Nat) : Int) = (r.1 : Int) at ih
    have hdiv : ((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int) + ((b % (a + 1) : Nat) : Int) = (b : Int) := by
      have h := Nat.div_add_mod b (a + 1)
      have hc : (((a + 1) * (b / (a + 1)) + b % (a + 1) : Nat) : Int) = (b : Int) := congrArg Int.ofNat h
      simpa [Int.natCast_add, Int.natCast_mul] using hc
    have h1 : (r.2.2 - ((b / (a + 1) : Nat) : Int) * r.2.1) * ((a + 1 : Nat) : Int) + r.2.1 * (b : Int) =
        r.2.2 * ((a + 1 : Nat) : Int) + r.2.1 * ((b % (a + 1) : Nat) : Int) := by
      rw [Int.sub_mul, ← hdiv, Int.mul_add]
      have hm : ((b / (a + 1) : Nat) : Int) * r.2.1 * ((a + 1 : Nat) : Int) =
          r.2.1 * (((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int)) := by
        calc ((b / (a + 1) : Nat) : Int) * r.2.1 * ((a + 1 : Nat) : Int)
          _ = r.2.1 * ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int) := by rw [Int.mul_comm _ r.2.1]
          _ = r.2.1 * (((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int)) := Int.mul_assoc _ _ _
          _ = r.2.1 * (((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int)) := by rw [Int.mul_comm ((b / (a + 1) : Nat) : Int)]
      omega
    omega
termination_by a _ => a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

theorem egcdNat_dvd : ∀ (a b : Nat),
    let g := (egcdNat a b).1
    g ∣ a ∧ g ∣ b
  | 0, b => by simp [egcdNat]
  | a + 1, b => by
    have ih := egcdNat_dvd (b % (a + 1)) (a + 1)
    simp only [egcdNat]
    refine ⟨ih.2, ?_⟩
    have hdiv : (a + 1) * (b / (a + 1)) + b % (a + 1) = b := Nat.div_add_mod b (a + 1)
    have hsum : (egcdNat (b % (a + 1)) (a + 1)).1 ∣ (a + 1) * (b / (a + 1)) + b % (a + 1) :=
      Nat.dvd_add (Nat.dvd_trans ih.2 (Nat.dvd_mul_right (a + 1) _)) ih.1
    rwa [hdiv] at hsum
termination_by a _ => a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

/-- Sign of an integer: `signInt z * z = (z.natAbs : Int)`. -/
def signInt (z : Int) : Int :=
  if 0 ≤ z then 1 else -1

theorem signInt_mul (z : Int) : signInt z * z = (z.natAbs : Int) := by
  unfold signInt
  split
  · rename_i h
    rw [Int.one_mul, Int.natAbs_of_nonneg h]
  · rename_i h
    have hlt : z < 0 := by omega
    have hpos : 0 ≤ -z := by omega
    have habs : ((-z).natAbs : Int) = -z := Int.natAbs_of_nonneg hpos
    rw [Int.neg_mul, Int.one_mul, ← Int.natAbs_neg z, habs]

/-- Extended Euclidean algorithm on `Int`: returns `(g, u, v)` with `u * a + v * b = g`
and `g ∣ a ∧ g ∣ b`. -/
def egcdInt (a b : Int) : Nat × Int × Int :=
  let r := egcdNat a.natAbs b.natAbs
  (r.1, r.2.1 * signInt a, r.2.2 * signInt b)

theorem egcdInt_bezout (a b : Int) :
    let r := egcdInt a b
    r.2.1 * a + r.2.2 * b = (r.1 : Int) := by
  simp only [egcdInt]
  rw [Int.mul_assoc, signInt_mul, Int.mul_assoc, signInt_mul]
  exact egcdNat_bezout a.natAbs b.natAbs

theorem nat_dvd_int_of_natAbs {g : Nat} {z : Int} (h : g ∣ z.natAbs) : (g : Int) ∣ z := by
  obtain ⟨k, hk⟩ := h
  by_cases hz : 0 ≤ z
  · refine ⟨(k : Int), ?_⟩
    have h1 : (z.natAbs : Int) = z := Int.natAbs_of_nonneg hz
    have h2 : ((g * k : Nat) : Int) = (g : Int) * (k : Int) := Int.natCast_mul g k
    omega
  · refine ⟨-(k : Int), ?_⟩
    have hneg : 0 ≤ -z := by omega
    have h1 : (z.natAbs : Int) = -z := by rw [← Int.natAbs_neg z]; exact Int.natAbs_of_nonneg hneg
    have h2 : ((g * k : Nat) : Int) = (g : Int) * (k : Int) := Int.natCast_mul g k
    rw [Int.mul_neg]
    omega

theorem egcdInt_dvd (a b : Int) :
    let g := (egcdInt a b).1
    (g : Int) ∣ a ∧ (g : Int) ∣ b := by
  have h := egcdNat_dvd a.natAbs b.natAbs
  exact ⟨nat_dvd_int_of_natAbs h.1, nat_dvd_int_of_natAbs h.2⟩

theorem dvd_egcdInt {d a b : Int} (ha : d ∣ a) (hb : d ∣ b) : d ∣ ((egcdInt a b).1 : Int) := by
  rw [← egcdInt_bezout a b]
  exact Int.dvd_add (Int.dvd_trans ha (Int.dvd_mul_left _ a))
                    (Int.dvd_trans hb (Int.dvd_mul_left _ b))

/-- Dot product and scalar multiplication on integer lists. -/
def dotList : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotList as bs

def scaleList (d : Int) (l : List Int) : List Int :=
  l.map (fun x => d * x)

theorem dotList_scale_left (d : Int) : ∀ (a b : List Int),
    dotList (scaleList d a) b = d * dotList a b
  | [], _ => by simp [scaleList, dotList]
  | _ :: _, [] => by simp [scaleList, dotList]
  | x :: xs, y :: ys => by
    unfold scaleList
    simp only [List.map_cons, dotList, Int.mul_add, Int.mul_assoc]
    have ih := dotList_scale_left d xs ys
    unfold scaleList at ih
    rw [ih]

/-- Multivariate Bézout over an arbitrary `List Int`: computes `(g, u)` with `u.length = l.length`,
`dotList u l = g`, and `(g : Int)` dividing every entry of `l`. -/
def bezoutList : List Int → Nat × List Int
  | [] => (0, [])
  | a :: rest =>
    let (gRest, uRest) := bezoutList rest
    let (g, c1, c2) := egcdInt a (gRest : Int)
    (g, c1 :: scaleList c2 uRest)

theorem bezoutList_length : ∀ l : List Int, (bezoutList l).2.length = l.length
  | [] => rfl
  | a :: rest => by
    simp only [bezoutList, scaleList, List.length_cons, List.length_map]
    exact congrArg Nat.succ (bezoutList_length rest)

theorem bezoutList_dot : ∀ l : List Int, dotList (bezoutList l).2 l = ((bezoutList l).1 : Int)
  | [] => rfl
  | a :: rest => by
    have ih := bezoutList_dot rest
    simp only [bezoutList, dotList, dotList_scale_left, ih]
    exact egcdInt_bezout a ((bezoutList rest).1 : Int)

theorem bezoutList_dvd : ∀ (l : List Int) (x : Int), x ∈ l → ((bezoutList l).1 : Int) ∣ x
  | [], _, h => by cases h
  | a :: rest, x, h => by
    simp only [bezoutList]
    have hd := egcdInt_dvd a ((bezoutList rest).1 : Int)
    rcases List.mem_cons.mp h with rfl | hm
    · exact hd.1
    · exact Int.dvd_trans hd.2 (bezoutList_dvd rest x hm)

theorem dvd_bezoutList {d : Int} : ∀ {l : List Int},
    (∀ x ∈ l, d ∣ x) → d ∣ ((bezoutList l).1 : Int)
  | [], _ => ⟨0, by simp [bezoutList]⟩
  | a :: rest, hall => by
    have h1 := hall a (List.Mem.head _)
    have h2 := dvd_bezoutList (fun x hx => hall x (List.Mem.tail _ hx))
    exact dvd_egcdInt h1 h2

/-- Helper: exact division of an integer by a nonzero divisor `d`. -/
theorem mul_ediv_of_dvd {d x : Int} (h : d ∣ x) : d * (x / d) = x := by
  obtain ⟨k, rfl⟩ := h
  by_cases hd : d = 0
  · subst hd; simp
  · rw [Int.mul_ediv_cancel_left k hd]

/-- Primitive vector extraction over `List Int`
(pure Lean 4 adaptation of `gln/ForMathlib/GeometryOfNumbers/Minkowski.lean`'s
`Int.exists_eq_smul_dotProduct_eq_one`). -/
theorem exists_eq_smul_dot_eq_one (a : List Int) (hne : a ≠ []) :
    ∃ (d : Int) (m u : List Int),
      m.length = a.length ∧ u.length = a.length ∧
      a = scaleList d m ∧ dotList u m = 1 := by
  let g := (bezoutList a).1
  let u := (bezoutList a).2
  by_cases hg : g = 0
  · cases a with
    | nil => exact absurd rfl hne
    | cons x xs =>
      have hall : ∀ y ∈ x :: xs, y = 0 := by
        intro y hy
        have hdvd := bezoutList_dvd (x :: xs) y hy
        change (g : Int) ∣ y at hdvd
        rw [hg] at hdvd
        obtain ⟨k, hk⟩ := hdvd
        simp at hk; exact hk
      have hzero : x :: xs = scaleList 0 (1 :: xs.map (fun _ => 0)) := by
        simp only [scaleList, List.map_cons, List.map_map, Int.zero_mul]
        have hx0 : x = 0 := hall x (List.Mem.head _)
        rw [hx0]
        congr 1
        have auxZ : ∀ l : List Int, (∀ y ∈ l, y = 0) →
            l = l.map ((fun z : Int => (0 : Int)) ∘ fun _ : Int => (0 : Int)) := by
          intro l hl
          induction l with
          | nil => rfl
          | cons z zs ih =>
            simp only [List.map_cons, Function.comp_apply]
            rw [hl z (List.Mem.head _)]
            exact congrArg (List.cons 0) (ih (fun w hw => hl w (List.Mem.tail _ hw)))
        exact auxZ xs (fun y hy => hall y (List.Mem.tail _ hy))
      refine ⟨0, 1 :: xs.map (fun _ => 0), 1 :: xs.map (fun _ => 0), by simp, by simp, hzero, ?_⟩
      simp only [dotList, Int.one_mul]
      have hrest : ∀ k : List Int, dotList (k.map (fun _ => (0 : Int))) (k.map (fun _ => (0 : Int))) = 0 := by
        intro k
        induction k with
        | nil => rfl
        | cons _ ks ih => simp [dotList, ih]
      rw [hrest xs]; omega
  · let m := a.map (fun x => x / (g : Int))
    have ha_eq : a = scaleList (g : Int) m := by
      have aux : ∀ l : List Int, (∀ y ∈ l, (g : Int) ∣ y) →
          l = scaleList (g : Int) (l.map (fun x => x / (g : Int))) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons y ys ih =>
          simp only [scaleList, List.map_cons]
          congr 1
          · exact (mul_ediv_of_dvd (hl y (List.Mem.head _))).symm
          · exact ih (fun z hz => hl z (List.Mem.tail _ hz))
      exact aux a (fun y hy => bezoutList_dvd a y hy)
    have hdot : (g : Int) * dotList u m = (g : Int) := by
      have h1 : dotList u a = (g : Int) := bezoutList_dot a
      have h2 : dotList u (scaleList (g : Int) m) = (g : Int) * dotList u m := by
        have aux : ∀ (l1 l2 : List Int), dotList l1 (scaleList (g : Int) l2) = (g : Int) * dotList l1 l2 := by
          intro l1
          induction l1 with
          | nil => intro _; simp [dotList]
          | cons y ys ih =>
            intro l2
            cases l2 with
            | nil => simp [scaleList, dotList]
            | cons z zs =>
              unfold scaleList
              simp only [List.map_cons, dotList, Int.mul_add]
              have hih := ih zs
              unfold scaleList at hih
              rw [hih]
              have : y * ((g : Int) * z) = (g : Int) * (y * z) := by
                rw [← Int.mul_assoc, Int.mul_comm y (g : Int), Int.mul_assoc]
              omega
        exact aux u m
      rw [ha_eq] at h1
      rw [← h2, h1]
    have hg_ne : (g : Int) ≠ 0 := by omega
    have hdot1 : dotList u m = 1 := by
      have hmul : (g : Int) * dotList u m = (g : Int) * 1 := by simpa using hdot
      exact Int.eq_of_mul_eq_mul_left hg_ne hmul
    refine ⟨(g : Int), m, u, by simp [m], bezoutList_length a, ha_eq, hdot1⟩

/-! ## 2. Chvátal-Gomory & GCD Lattice Cut Soundness (backing `gdp-wired` `Cert`) -/

/-- Chvátal-Gomory / GCD cut soundness: if `g ≥ 1`, `a = g • q`, `a · x + c ≤ 0`, and
`g * c' ≤ c + g - 1`, then `q · x + c' ≤ 0`. -/
theorem cg_cut_sound {g c c' : Int} {a q x : List Int}
    (hg : 1 ≤ g) (hscale : a = scaleList g q) (hrow : dotList a x + c ≤ 0)
    (hcut : g * c' ≤ c + g - 1) :
    dotList q x + c' ≤ 0 := by
  rw [hscale, dotList_scale_left] at hrow
  have hmul : g * (dotList q x + c') ≤ g - 1 := by
    rw [Int.mul_add]; omega
  cases Int.le_total (dotList q x + c') 0 with
  | inl hle => exact hle
  | inr hge0 =>
    by_cases hz : dotList q x + c' = 0
    · omega
    · have hge : 1 ≤ dotList q x + c' := by omega
      have : g * 1 ≤ g * (dotList q x + c') := Int.mul_le_mul_of_nonneg_left hge (by omega)
      omega

/-- Exact Frobenius / linear Diophantine infeasibility criterion:
if `gcd(a)` does not divide `b`, then `a · x = b` has NO integer solution. -/
theorem diophantine_infeasible_of_gcd_not_dvd {a : List Int} {b : Int}
    (hndvd : ¬ (((bezoutList a).1 : Int) ∣ b)) :
    ∀ x : List Int, dotList a x ≠ b := by
  intro x hEq
  apply hndvd
  rw [← hEq]
  have aux : ∀ (l1 l2 : List Int) (g : Int), (∀ y ∈ l1, g ∣ y) → g ∣ dotList l1 l2 := by
    intro l1
    induction l1 with
    | nil => intro _ _ _; exact ⟨0, by simp [dotList]⟩
    | cons y ys ih =>
      intro l2 g hg
      cases l2 with
      | nil => exact ⟨0, by simp [dotList]⟩
      | cons z zs =>
        simp only [dotList]
        exact Int.dvd_add (Int.dvd_trans (hg y (List.Mem.head _)) (Int.dvd_mul_right y z))
          (ih zs g (fun w hw => hg w (List.Mem.tail _ hw)))
  exact aux a x ((bezoutList a).1 : Int) (fun y hy => bezoutList_dvd a y hy)

/-! ## 3. Unimodular Change of Basis & Elementary LLL Operations -/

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
  | succ n ih => simp only [sumFin, ih]; omega

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin, ih]; omega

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
  | succ n ih => simp only [sumFin, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero => simp [sumFin, sumFin_zero]
  | succ m ih =>
    simp only [sumFin, ih]
    rw [← sumFin_add]

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem sumFin_single_left {n : Nat} (i : Fin n) (c : Int) :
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

theorem sumFin_single_right {n : Nat} (i : Fin n) (c : Int) :
    sumFin (fun j : Fin n => if j = i then c else 0) = c := by
  have hc : sumFin (fun j : Fin n => if j = i then c else 0) =
      sumFin (fun j : Fin n => if i = j then c else 0) :=
    sumFin_congr (fun j => by
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := fun heq => h heq.symm
        simp [h, h'])
  rw [hc]
  exact sumFin_single_left i c

abbrev IntMat (m n : Nat) := Fin m → Fin n → Int

def matId (n : Nat) : IntMat n n := fun i j => if i = j then 1 else 0

def matTranspose {m n : Nat} (A : IntMat m n) : IntMat n m := fun i j => A j i

def matMul {m k n : Nat} (A : IntMat m k) (B : IntMat k n) : IntMat m n :=
  fun i j => sumFin (fun r => A i r * B r j)

def matMulVec {m n : Nat} (A : IntMat m n) (x : Fin n → Int) : Fin m → Int :=
  fun i => sumFin (fun j => A i j * x j)

def dotVecFin {n : Nat} (u v : Fin n → Int) : Int :=
  sumFin (fun i => u i * v i)

theorem matMulVec_id {n : Nat} (x : Fin n → Int) : matMulVec (matId n) x = x := by
  funext i
  unfold matMulVec matId
  have hc : sumFin (fun j => (if i = j then 1 else 0) * x j) =
      sumFin (fun j => if i = j then x i else 0) :=
    sumFin_congr (fun j => by
      by_cases h : i = j
      · subst h; simp
      · simp [h])
  rw [hc]
  exact sumFin_single_left i (x i)

theorem matMulVec_assoc {m k n : Nat} (A : IntMat m k) (B : IntMat k n) (x : Fin n → Int) :
    matMulVec (matMul A B) x = matMulVec A (matMulVec B x) := by
  funext i
  unfold matMulVec matMul
  calc sumFin (fun j => sumFin (fun r => A i r * B r j) * x j)
    _ = sumFin (fun j => sumFin (fun r => A i r * B r j * x j)) :=
        sumFin_congr (fun j => (sumFin_mul_right _ (x j)).symm)
    _ = sumFin (fun r => sumFin (fun j => A i r * B r j * x j)) := sumFin_comm _
    _ = sumFin (fun r => sumFin (fun j => A i r * (B r j * x j))) :=
        sumFin_congr (fun r => sumFin_congr (fun j => Int.mul_assoc _ _ _))
    _ = sumFin (fun r => A i r * sumFin (fun j => B r j * x j)) :=
        sumFin_congr (fun r => sumFin_mul_left (A i r) _)

theorem matMul_assoc {a b c d : Nat} (A : IntMat a b) (B : IntMat b c) (C : IntMat c d) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  calc sumFin (fun s => sumFin (fun r => A i r * B r s) * C s j)
    _ = sumFin (fun s => sumFin (fun r => A i r * B r s * C s j)) :=
        sumFin_congr (fun s => (sumFin_mul_right _ (C s j)).symm)
    _ = sumFin (fun r => sumFin (fun s => A i r * B r s * C s j)) := sumFin_comm _
    _ = sumFin (fun r => sumFin (fun s => A i r * (B r s * C s j))) :=
        sumFin_congr (fun r => sumFin_congr (fun s => Int.mul_assoc _ _ _))
    _ = sumFin (fun r => A i r * sumFin (fun s => B r s * C s j)) :=
        sumFin_congr (fun r => sumFin_mul_left (A i r) _)

theorem dotVecFin_matMulVec {m n : Nat} (q : Fin m → Int) (A : IntMat m n) (x : Fin n → Int) :
    dotVecFin q (matMulVec A x) = dotVecFin (matMulVec (matTranspose A) q) x := by
  unfold dotVecFin matMulVec matTranspose
  calc sumFin (fun i => q i * sumFin (fun j => A i j * x j))
    _ = sumFin (fun i => sumFin (fun j => q i * (A i j * x j))) :=
        sumFin_congr (fun i => (sumFin_mul_left (q i) _).symm)
    _ = sumFin (fun j => sumFin (fun i => q i * (A i j * x j))) := sumFin_comm _
    _ = sumFin (fun j => sumFin (fun i => A i j * q i * x j)) :=
        sumFin_congr (fun j => sumFin_congr (fun i => by
          rw [← Int.mul_assoc, Int.mul_comm (q i) (A i j)]))
    _ = sumFin (fun j => sumFin (fun i => A i j * q i) * x j) :=
        sumFin_congr (fun j => sumFin_mul_right _ (x j))

/-- Unimodular integer matrix pair `(U, V)` with `U * V = I` and `V * U = I`. -/
structure IsUnimodular {n : Nat} (U V : IntMat n n) : Prop where
  mul_right : matMul U V = matId n
  mul_left  : matMul V U = matId n

theorem IsUnimodular.id (n : Nat) : IsUnimodular (matId n) (matId n) where
  mul_right := by
    funext i j; unfold matMul matId
    have hc : sumFin (fun r => (if i = r then 1 else 0) * (if r = j then 1 else 0)) =
        sumFin (fun r => if i = r then (if i = j then 1 else 0) else 0) :=
      sumFin_congr (fun r => by
        by_cases h : i = r
        · subst h; simp
        · simp [h])
    rw [hc]
    exact sumFin_single_left i (if i = j then 1 else 0)
  mul_left := by
    funext i j; unfold matMul matId
    have hc : sumFin (fun r => (if i = r then 1 else 0) * (if r = j then 1 else 0)) =
        sumFin (fun r => if i = r then (if i = j then 1 else 0) else 0) :=
      sumFin_congr (fun r => by
        by_cases h : i = r
        · subst h; simp
        · simp [h])
    rw [hc]
    exact sumFin_single_left i (if i = j then 1 else 0)

theorem IsUnimodular.symm {n : Nat} {U V : IntMat n n} (h : IsUnimodular U V) :
    IsUnimodular V U :=
  ⟨h.mul_left, h.mul_right⟩

theorem IsUnimodular.trans {n : Nat} {U1 V1 U2 V2 : IntMat n n}
    (h1 : IsUnimodular U1 V1) (h2 : IsUnimodular U2 V2) :
    IsUnimodular (matMul U1 U2) (matMul V2 V1) where
  mul_right := by
    rw [matMul_assoc, ← matMul_assoc U2 V2 V1, h2.mul_right]
    have hid : matMul (matId n) V1 = V1 := by
      funext i j; unfold matMul matId
      have hc : sumFin (fun r => (if i = r then 1 else 0) * V1 r j) =
          sumFin (fun r => if i = r then V1 i j else 0) :=
        sumFin_congr (fun r => by
          by_cases h : i = r
          · subst h; simp
          · simp [h])
      rw [hc]
      exact sumFin_single_left i (V1 i j)
    rw [hid, h1.mul_right]
  mul_left := by
    rw [matMul_assoc, ← matMul_assoc V1 U1 U2, h1.mul_left]
    have hid : matMul (matId n) U2 = U2 := by
      funext i j; unfold matMul matId
      have hc : sumFin (fun r => (if i = r then 1 else 0) * U2 r j) =
          sumFin (fun r => if i = r then U2 i j else 0) :=
        sumFin_congr (fun r => by
          by_cases h : i = r
          · subst h; simp
          · simp [h])
      rw [hc]
      exact sumFin_single_left i (U2 i j)
    rw [hid, h2.mul_left]

/-- Elementary shear matrix `I + k E_{p, q}` (`p ≠ q`), the LLL size-reduction primitive. -/
def elemAdd {n : Nat} (p q : Fin n) (k : Int) : IntMat n n :=
  fun i j => (if i = j then 1 else 0) + (if i = p ∧ j = q then k else 0)

theorem elemAdd_unimodular {n : Nat} {p q : Fin n} (hne : p ≠ q) (k : Int) :
    IsUnimodular (elemAdd p q k) (elemAdd p q (-k)) := by
  have mul_cancel : ∀ c : Int, matMul (elemAdd p q c) (elemAdd p q (-c)) = matId n := by
    intro c
    funext i j
    unfold matMul elemAdd matId
    have hexp : sumFin (fun r =>
          ((if i = r then 1 else 0) + (if i = p ∧ r = q then c else 0)) *
          ((if r = j then 1 else 0) + (if r = p ∧ j = q then -c else 0))) =
        sumFin (fun r =>
          (if i = r then 1 else 0) * (if r = j then 1 else 0) +
          (if i = r then 1 else 0) * (if r = p ∧ j = q then -c else 0) +
          (if i = p ∧ r = q then c else 0) * (if r = j then 1 else 0)) :=
      sumFin_congr (fun r => by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have h3 : (if i = p ∧ r = q then c else 0) * (if r = p ∧ j = q then -c else 0) = 0 := by
          by_cases h1 : i = p ∧ r = q
          · have hqp : q ≠ p := fun heq => hne heq.symm
            simp [h1, hqp]
          · simp [h1]
        rw [h3, Int.add_zero])
    rw [hexp, sumFin_add, sumFin_add]
    have s1 : sumFin (fun r => (if i = r then 1 else 0) * (if r = j then 1 else 0)) =
        (if i = j then 1 else 0) := by
      have hc : sumFin (fun r => (if i = r then 1 else 0) * (if r = j then 1 else 0)) =
          sumFin (fun r => if i = r then (if i = j then 1 else 0) else 0) :=
        sumFin_congr (fun r => by
          by_cases h : i = r
          · subst h; simp
          · simp [h])
      rw [hc]
      exact sumFin_single_left i (if i = j then 1 else 0)
    have s2 : sumFin (fun r => (if i = r then 1 else 0) * (if r = p ∧ j = q then -c else 0)) =
        (if i = p ∧ j = q then -c else 0) := by
      have hc : sumFin (fun r => (if i = r then 1 else 0) * (if r = p ∧ j = q then -c else 0)) =
          sumFin (fun r => if i = r then (if i = p ∧ j = q then -c else 0) else 0) :=
        sumFin_congr (fun r => by
          by_cases h : i = r
          · subst h; simp
          · simp [h])
      rw [hc]
      exact sumFin_single_left i (if i = p ∧ j = q then -c else 0)
    have s3 : sumFin (fun r => (if i = p ∧ r = q then c else 0) * (if r = j then 1 else 0)) =
        (if i = p ∧ j = q then c else 0) := by
      have hc : sumFin (fun r => (if i = p ∧ r = q then c else 0) * (if r = j then 1 else 0)) =
          sumFin (fun r => if r = j then (if i = p ∧ j = q then c else 0) else 0) :=
        sumFin_congr (fun r => by
          by_cases h : r = j
          · subst h; simp
          · simp [h])
      rw [hc]
      exact sumFin_single_right j (if i = p ∧ j = q then c else 0)
    rw [s1, s2, s3]
    by_cases h : i = p ∧ j = q
    · simp [h, hne]; omega
    · simp [h]
  refine ⟨mul_cancel k, ?_⟩
  simpa using mul_cancel (-k)

/-- Elementary swap matrix (transposition of indices `p` and `q`), the LLL Lovász-swap primitive. -/
def swapIdx {n : Nat} (p q i : Fin n) : Fin n :=
  if i = p then q else if i = q then p else i

theorem swapIdx_invol {n : Nat} (p q i : Fin n) : swapIdx p q (swapIdx p q i) = i := by
  unfold swapIdx
  by_cases hp : i = p
  · rw [hp]; by_cases hpq : q = p <;> simp [hpq]
  · by_cases hq : i = q
    · rw [hq]; simp
    · simp [hp, hq]

def elemSwap {n : Nat} (p q : Fin n) : IntMat n n :=
  fun i j => if swapIdx p q i = j then 1 else 0

theorem elemSwap_unimodular {n : Nat} (p q : Fin n) :
    IsUnimodular (elemSwap p q) (elemSwap p q) := by
  have hsq : matMul (elemSwap p q) (elemSwap p q) = matId n := by
    funext i j
    unfold matMul elemSwap matId
    have hc : sumFin (fun r => (if swapIdx p q i = r then 1 else 0) * (if swapIdx p q r = j then 1 else 0)) =
        sumFin (fun r => if swapIdx p q i = r then (if i = j then 1 else 0) else 0) :=
      sumFin_congr (fun r => by
        by_cases h : swapIdx p q i = r
        · rw [← h, swapIdx_invol]; simp
        · simp [h])
    rw [hc]
    exact sumFin_single_left (swapIdx p q i) (if i = j then 1 else 0)
  exact ⟨hsq, hsq⟩

/-- Unimodular change of basis preserves integer feasibility of any predicate `P : (Fin n → Int) → Prop`. -/
theorem unimodular_preserves_sat {n : Nat} {U V : IntMat n n} (hU : IsUnimodular U V)
    (P : (Fin n → Int) → Prop) :
    (∃ x : Fin n → Int, P (matMulVec U x)) ↔ (∃ y : Fin n → Int, P y) := by
  constructor
  · rintro ⟨x, hx⟩; exact ⟨matMulVec U x, hx⟩
  · rintro ⟨y, hy⟩
    refine ⟨matMulVec V y, ?_⟩
    rw [← matMulVec_assoc, hU.mul_right, matMulVec_id]
    exact hy

/-- Lattice cut transfer under unimodular basis change:
a cut `q' · y + c ≤ 0` valid on reduced coordinates `y = V x` pulls back to
`(Vᵀ q') · x + c ≤ 0` on original coordinates `x`. -/
theorem unimodular_cut_pullback {n : Nat} {U V : IntMat n n} (_hU : IsUnimodular U V)
    {q' : Fin n → Int} {c : Int} {x : Fin n → Int}
    (hcut : dotVecFin q' (matMulVec V x) + c ≤ 0) :
    dotVecFin (matMulVec (matTranspose V) q') x + c ≤ 0 := by
  rwa [dotVecFin_matMulVec] at hcut

/-- Computable `decide +kernel`-friendly unimodular certificate checker for concrete matrices. -/
def checkMatEq {n : Nat} (A B : IntMat n n) : Bool :=
  (List.finRange n).all (fun i => (List.finRange n).all (fun j => decide (A i j = B i j)))

theorem checkMatEq_sound {n : Nat} {A B : IntMat n n} (h : checkMatEq A B = true) : A = B := by
  funext i j
  simp only [checkMatEq, List.all_eq_true, decide_eq_true_eq] at h
  exact h i (List.mem_finRange i) j (List.mem_finRange j)

def checkUnimodular {n : Nat} (U V : IntMat n n) : Bool :=
  checkMatEq (matMul U V) (matId n) && checkMatEq (matMul V U) (matId n)

theorem checkUnimodular_sound {n : Nat} {U V : IntMat n n}
    (h : checkUnimodular U V = true) : IsUnimodular U V := by
  simp only [checkUnimodular, Bool.and_eq_true] at h
  exact ⟨checkMatEq_sound h.1, checkMatEq_sound h.2⟩

/-! ## 4. Constructive Finite Pigeonhole & Siegel's Small-Kernel Lemma (Zero `MeasureTheory`) -/

/-- Constructive finite Pigeonhole Principle on `Fin`. -/
theorem fin_pigeonhole : ∀ {a b : Nat} (f : Fin a → Fin b), b < a →
    ∃ i j : Fin a, i ≠ j ∧ f i = f j
  | _, 0, f, h => Fin.elim0 (f ⟨0, h⟩)
  | a, b + 1, f, h => by
    by_cases hex : ∃ i : Fin a, f i = Fin.last b
    · obtain ⟨i0, hi0⟩ := hex
      by_cases hex2 : ∃ i1 : Fin a, i1 ≠ i0 ∧ f i1 = Fin.last b
      · obtain ⟨i1, hne, hi1⟩ := hex2
        exact ⟨i1, i0, hne, hi1.trans hi0.symm⟩
      · have hnot : ∀ i : Fin a, i ≠ i0 → f i ≠ Fin.last b := by
          intro i hne heq; exact hex2 ⟨i, hne, heq⟩
        -- Omit `i0` from `Fin a` to get `Fin (a - 1)` mapping into `Fin b`.
        let skip : Fin (a - 1) → Fin a := fun k =>
          if hlt : k.val < i0.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
        have skip_ne : ∀ k : Fin (a - 1), skip k ≠ i0 := by
          intro k heq
          unfold skip at heq
          split at heq
          · have := congrArg Fin.val heq; simp at this; omega
          · have := congrArg Fin.val heq; simp at this; omega
        have skip_inj : ∀ k1 k2 : Fin (a - 1), skip k1 = skip k2 → k1 = k2 := by
          intro k1 k2 heq
          unfold skip at heq
          split at heq <;> split at heq
          · exact Fin.ext (by have := congrArg Fin.val heq; simpa using this)
          · have := congrArg Fin.val heq; simp at this; omega
          · have := congrArg Fin.val heq; simp at this; omega
          · exact Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
        let f' : Fin (a - 1) → Fin b := fun k =>
          ⟨(f (skip k)).val, by
            have hlt := (f (skip k)).isLt
            have hne := hnot (skip k) (skip_ne k)
            have hv : (f (skip k)).val ≠ b := fun hv => hne (Fin.ext hv)
            omega⟩
        obtain ⟨k1, k2, hkne, hfeq⟩ := fin_pigeonhole f' (by omega)
        refine ⟨skip k1, skip k2, fun heq => hkne (skip_inj k1 k2 heq), ?_⟩
        have hv : (f' k1).val = (f' k2).val := congrArg Fin.val hfeq
        exact Fin.ext hv
    · have hnot : ∀ i : Fin a, f i ≠ Fin.last b := fun i heq => hex ⟨i, heq⟩
      let f' : Fin a → Fin b := fun i =>
        ⟨(f i).val, by
          have hlt := (f i).isLt
          have hv : (f i).val ≠ b := fun hv => hnot i (Fin.ext hv)
          omega⟩
      obtain ⟨i, j, hne, hfeq⟩ := fin_pigeonhole f' (by omega)
      have hv : (f' i).val = (f' j).val := congrArg Fin.val hfeq
      exact ⟨i, j, hne, Fin.ext hv⟩

/-- Mixed-radix bijection between `(Fin n → Fin B)` and `Fin (B ^ n)`. -/
def boxEncode : ∀ (n B : Nat), (Fin n → Fin B) → Fin (B ^ n)
  | 0, _, _ => ⟨0, by simp⟩
  | n + 1, B, x =>
    let rest := boxEncode n B (fun i => x i.castSucc)
    let last := x (Fin.last n)
    ⟨rest.val * B + last.val, by
      have h1 : rest.val + 1 ≤ B ^ n := rest.isLt
      have h2 : (rest.val + 1) * B ≤ B ^ n * B := Nat.mul_le_mul_right B h1
      have h3 : rest.val * B + B ≤ B ^ (n + 1) := by
        simpa [Nat.pow_succ, Nat.add_mul, Nat.one_mul] using h2
      have h4 : last.val < B := last.isLt
      omega⟩

theorem boxEncode_inj : ∀ {n B : Nat} {x y : Fin n → Fin B},
    boxEncode n B x = boxEncode n B y → x = y
  | 0, _, _, _, _ => funext (fun i => Fin.elim0 i)
  | n + 1, B, x, y, h => by
    simp only [boxEncode] at h
    have hv := congrArg Fin.val h
    dsimp only at hv
    let rx := boxEncode n B (fun i => x i.castSucc)
    let ry := boxEncode n B (fun i => y i.castSucc)
    let lx := x (Fin.last n)
    let ly := y (Fin.last n)
    change rx.val * B + lx.val = ry.val * B + ly.val at hv
    have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) lx.isLt
    have hr : rx.val = ry.val := by
      by_cases hlt : rx.val < ry.val
      · have : (rx.val + 1) * B ≤ ry.val * B := Nat.mul_le_mul_right B hlt
        have : rx.val * B + B ≤ ry.val * B := by simpa [Nat.add_mul, Nat.one_mul] using this
        have := lx.isLt
        omega
      · by_cases hgt : ry.val < rx.val
        · have : (ry.val + 1) * B ≤ rx.val * B := Nat.mul_le_mul_right B hgt
          have : ry.val * B + B ≤ rx.val * B := by simpa [Nat.add_mul, Nat.one_mul] using this
          have := ly.isLt
          omega
        · omega
    have hl : lx.val = ly.val := by rw [hr] at hv; omega
    have hrest : (fun i : Fin n => x i.castSucc) = (fun i : Fin n => y i.castSucc) :=
      boxEncode_inj (Fin.ext hr)
    funext i
    by_cases hi : i = Fin.last n
    · subst hi; exact Fin.ext hl
    · have hlt : i.val < n := by
        have := i.isLt
        have hne : i.val ≠ n := fun hv => hi (Fin.ext hv)
        omega
      have hcast : (⟨i.val, hlt⟩ : Fin n).castSucc = i := Fin.ext rfl
      rw [← hcast]
      exact congrFun hrest ⟨i.val, hlt⟩

def boxDecode : ∀ (n B : Nat), 0 < B → Fin (B ^ n) → (Fin n → Fin B)
  | 0, _, _, _ => fun i => Fin.elim0 i
  | n + 1, B, hB, k =>
    let rest : Fin (B ^ n) := ⟨k.val / B, by
      have hk : k.val < B ^ n * B := by simpa [Nat.pow_succ] using k.isLt
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hk)⟩
    let prev := boxDecode n B hB rest
    fun i =>
      if h : i.val < n then prev ⟨i.val, h⟩
      else ⟨k.val % B, Nat.mod_lt _ hB⟩

theorem boxEncode_boxDecode : ∀ (n B : Nat) (hB : 0 < B) (k : Fin (B ^ n)),
    boxEncode n B (boxDecode n B hB k) = k
  | 0, _, _, k => Fin.ext (by
      simp only [boxEncode]
      have hk := k.isLt
      simp only [Nat.pow_zero] at hk
      omega)
  | n + 1, B, hB, k => by
    apply Fin.ext
    dsimp only [boxEncode, boxDecode]
    have hprev : (fun i : Fin n => if h : i.castSucc.val < n then
        boxDecode n B hB ⟨k.val / B, by
          have hk : k.val < B ^ n * B := by simpa [Nat.pow_succ] using k.isLt
          exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hk)⟩ ⟨i.castSucc.val, h⟩
        else ⟨k.val % B, Nat.mod_lt _ hB⟩) =
      boxDecode n B hB ⟨k.val / B, by
        have hk : k.val < B ^ n * B := by simpa [Nat.pow_succ] using k.isLt
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hk)⟩ := by
      funext i
      have hi : i.castSucc.val < n := i.isLt
      simp only [hi, ↓reduceDIte]
      rfl
    rw [hprev, boxEncode_boxDecode n B hB]
    have hlast : ¬ (Fin.last n).val < n := by simp
    simp only [hlast, ↓reduceDIte]
    have hdm := Nat.div_add_mod k.val B
    rw [Nat.mul_comm] at hdm
    exact hdm

theorem boxDecode_inj {n B : Nat} (hB : 0 < B) {k1 k2 : Fin (B ^ n)}
    (h : boxDecode n B hB k1 = boxDecode n B hB k2) : k1 = k2 := by
  have h1 := congrArg (boxEncode n B) h
  rwa [boxEncode_boxDecode, boxEncode_boxDecode] at h1

/-- Positive and negative row-sum bounds for Siegel's small-kernel box encoding. -/
def posPart (z : Int) : Nat := if 0 ≤ z then z.natAbs else 0
def negPart (z : Int) : Nat := if 0 ≤ z then 0 else z.natAbs

theorem posPart_sub_negPart (z : Int) : (posPart z : Int) - (negPart z : Int) = z := by
  unfold posPart negPart
  split
  · rename_i h; simp [Int.natAbs_of_nonneg h]
  · rename_i h
    have hneg : 0 ≤ -z := by omega
    have habs : (z.natAbs : Int) = -z := by rw [← Int.natAbs_neg z]; exact Int.natAbs_of_nonneg hneg
    simp [habs]

theorem posPart_add_negPart (z : Int) : posPart z + negPart z = z.natAbs := by
  unfold posPart negPart
  split <;> omega

def rowNegSum {n : Nat} (row : Fin n → Int) : Int :=
  sumFin (fun j => (negPart (row j) : Int))

def rowPosSum {n : Nat} (row : Fin n → Int) : Int :=
  sumFin (fun j => (posPart (row j) : Int))

theorem row_bounds {n H M : Nat} (row : Fin n → Int) (hM : ∀ j, (row j).natAbs ≤ M)
    (x : Fin n → Fin (H + 1)) :
    -(rowNegSum row * (H : Int)) ≤ sumFin (fun j => row j * ((x j).val : Int)) ∧
    sumFin (fun j => row j * ((x j).val : Int)) ≤ rowPosSum row * (H : Int) ∧
    rowPosSum row + rowNegSum row ≤ (n * M : Int) := by
  have hlow : -(rowNegSum row * (H : Int)) ≤ sumFin (fun j => row j * ((x j).val : Int)) := by
    unfold rowNegSum
    rw [← sumFin_mul_right]
    have hneg : -(sumFin (fun j => (negPart (row j) : Int) * (H : Int))) =
        sumFin (fun j => -((negPart (row j) : Int) * (H : Int))) := by
      have aux : ∀ {k : Nat} (f : Fin k → Int), -sumFin f = sumFin (fun j => -f j) := by
        intro k
        induction k with
        | zero => intro _; simp [sumFin]
        | succ k ih =>
          intro f
          simp only [sumFin]
          have hsub := ih (fun i : Fin k => f i.castSucc)
          omega
      exact aux _
    rw [hneg]
    refine sumFin_le_sumFin (fun j => ?_)
    have hxj : (x j).val ≤ H := Nat.le_of_lt_succ (x j).isLt
    have hx0 : (0 : Int) ≤ ((x j).val : Int) := Int.natCast_nonneg _
    have hxH : ((x j).val : Int) ≤ (H : Int) := Int.ofNat_le.mpr hxj
    unfold negPart
    split
    · rename_i hpos
      simp only [Int.ofNat_zero, Int.zero_mul, Int.neg_zero]
      exact Int.mul_nonneg hpos hx0
    · rename_i hneg'
      have hpos_neg : 0 ≤ -row j := by omega
      have habs : ((row j).natAbs : Int) = -row j := by
        rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg hpos_neg
      rw [habs]
      have hmul : (-row j) * ((x j).val : Int) ≤ (-row j) * (H : Int) :=
        Int.mul_le_mul_of_nonneg_left hxH hpos_neg
      rw [Int.neg_mul] at hmul
      omega
  have hhigh : sumFin (fun j => row j * ((x j).val : Int)) ≤ rowPosSum row * (H : Int) := by
    unfold rowPosSum
    rw [← sumFin_mul_right]
    refine sumFin_le_sumFin (fun j => ?_)
    have hxj : (x j).val ≤ H := Nat.le_of_lt_succ (x j).isLt
    have hx0 : (0 : Int) ≤ ((x j).val : Int) := Int.natCast_nonneg _
    have hxH : ((x j).val : Int) ≤ (H : Int) := Int.ofNat_le.mpr hxj
    unfold posPart
    split
    · rename_i hpos
      rw [Int.natAbs_of_nonneg hpos]
      exact Int.mul_le_mul_of_nonneg_left hxH hpos
    · rename_i hneg'
      simp only [Int.ofNat_zero, Int.zero_mul]
      have hle : row j ≤ 0 := by omega
      have hmul := Int.mul_nonneg (show 0 ≤ -row j by omega) hx0
      rw [Int.neg_mul] at hmul
      omega
  have hsum : rowPosSum row + rowNegSum row ≤ (n * M : Int) := by
    unfold rowPosSum rowNegSum
    rw [← sumFin_add]
    have hle : sumFin (fun j => (posPart (row j) : Int) + (negPart (row j) : Int)) ≤
        sumFin (fun _ : Fin n => (M : Int)) := by
      refine sumFin_le_sumFin (fun j => ?_)
      have h1 : (posPart (row j) : Int) + (negPart (row j) : Int) = ((row j).natAbs : Int) := by
        rw [← Int.natCast_add, posPart_add_negPart]
      rw [h1]
      exact Int.ofNat_le.mpr (hM j)
    have hconst : ∀ k : Nat, sumFin (fun _ : Fin k => (M : Int)) = (k * M : Int) := by
      intro k
      induction k with
      | zero => simp [sumFin]
      | succ k ih =>
        simp only [sumFin, ih]
        rw [Int.natCast_add, Int.add_mul]
        simp
    rw [hconst n] at hle
    exact hle
  exact ⟨hlow, hhigh, hsum⟩

/-- **Siegel's Small-Kernel Lemma** (pure Lean 4, zero `MeasureTheory`, zero `Real`):
Given an `m × n` integer matrix `A` with entries bounded by `|A i j| ≤ M` and a box height `H`
satisfying `(n * M * H + 1) ^ m < (H + 1) ^ n`, there exists a nonzero integer vector
`z : Fin n → Int` in `ker(A)` (`A *ᵥ z = 0`) with `∀ j, (z j).natAbs ≤ H`.
Pure discrete counterpart to `gln/ForMathlib/GeometryOfNumbers/SmallKernel.lean`. -/
theorem siegel_small_kernel {m n M H : Nat} (A : IntMat m n)
    (hM : ∀ i j, (A i j).natAbs ≤ M)
    (hvol : (n * M * H + 1) ^ m < (H + 1) ^ n) :
    ∃ z : Fin n → Int, (∃ j, z j ≠ 0) ∧ (∀ i, matMulVec A z i = 0) ∧ (∀ j, (z j).natAbs ≤ H) := by
  let B := n * M * H + 1
  let mapBox : Fin ((H + 1) ^ n) → Fin (B ^ m) := fun k =>
    let x := boxDecode n (H + 1) (Nat.succ_pos H) k
    boxEncode m B (fun i =>
      let val := sumFin (fun j => A i j * ((x j).val : Int)) + rowNegSum (A i) * (H : Int)
      have hb := row_bounds (A i) (hM i) x
      ⟨val.toNat, by
        have hval0 : 0 ≤ val := by omega
        have hval_le : val ≤ (rowPosSum (A i) + rowNegSum (A i)) * (H : Int) := by
          rw [Int.add_mul]; omega
        have hnm : (rowPosSum (A i) + rowNegSum (A i)) * (H : Int) ≤ (n * M : Int) * (H : Int) :=
          Int.mul_le_mul_of_nonneg_right hb.2.2 (Int.natCast_nonneg H)
        have hcast : (val.toNat : Int) = val := Int.toNat_of_nonneg hval0
        have hB : ((n * M * H : Nat) : Int) = (n * M : Int) * (H : Int) := by
          rw [Int.natCast_mul, Int.natCast_mul]
        omega⟩)
  obtain ⟨k1, k2, hkne, hfeq⟩ := fin_pigeonhole mapBox hvol
  let x1 := boxDecode n (H + 1) (Nat.succ_pos H) k1
  let x2 := boxDecode n (H + 1) (Nat.succ_pos H) k2
  have hxne : x1 ≠ x2 := fun heq => hkne (boxDecode_inj (Nat.succ_pos H) heq)
  let z : Fin n → Int := fun j => ((x1 j).val : Int) - ((x2 j).val : Int)
  have hzne : ∃ j, z j ≠ 0 := by
    apply Classical.byContradiction
    intro hall
    apply hxne
    funext j
    have hz0 : z j = 0 := by
      apply Classical.byContradiction
      intro hne; exact hall ⟨j, hne⟩
    have hv : (x1 j).val = (x2 j).val := by simp [z] at hz0; omega
    exact Fin.ext hv
  have hker : ∀ i, matMulVec A z i = 0 := by
    intro i
    have hvec := boxEncode_inj hfeq
    have hi := congrArg Fin.val (congrFun hvec i)
    dsimp only at hi
    have hb1 := row_bounds (A i) (hM i) x1
    have hb2 := row_bounds (A i) (hM i) x2
    let s1 := sumFin (fun j => A i j * ((x1 j).val : Int))
    let s2 := sumFin (fun j => A i j * ((x2 j).val : Int))
    change (s1 + rowNegSum (A i) * (H : Int)).toNat = (s2 + rowNegSum (A i) * (H : Int)).toNat at hi
    have hc1 : ((s1 + rowNegSum (A i) * (H : Int)).toNat : Int) = s1 + rowNegSum (A i) * (H : Int) :=
      Int.toNat_of_nonneg (by omega)
    have hc2 : ((s2 + rowNegSum (A i) * (H : Int)).toNat : Int) = s2 + rowNegSum (A i) * (H : Int) :=
      Int.toNat_of_nonneg (by omega)
    have hsEq : s1 = s2 := by
      have hi' : (((s1 + rowNegSum (A i) * (H : Int)).toNat : Nat) : Int) =
                 (((s2 + rowNegSum (A i) * (H : Int)).toNat : Nat) : Int) := congrArg Int.ofNat hi
      omega
    unfold matMulVec
    have hsub : sumFin (fun j => A i j * z j) =
        sumFin (fun j => A i j * ((x1 j).val : Int) - A i j * ((x2 j).val : Int)) :=
      sumFin_congr (fun j => Int.mul_sub (A i j) ((x1 j).val : Int) ((x2 j).val : Int))
    rw [hsub, sumFin_sub]
    change s1 - s2 = 0
    omega
  have hbound : ∀ j, (z j).natAbs ≤ H := by
    intro j
    have h1 : (x1 j).val ≤ H := Nat.le_of_lt_succ (x1 j).isLt
    have h2 : (x2 j).val ≤ H := Nat.le_of_lt_succ (x2 j).isLt
    simp only [z]
    omega
  exact ⟨z, hzne, hker, hbound⟩

/-- Concrete `decide +kernel` unimodular certificate test for a 2×2 LLL basis change. -/
def sampleU : IntMat 2 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 0, 1 => 3
  | 1, 0 => 2 | 1, 1 => 7
  | _, _ => 0

def sampleV : IntMat 2 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 7  | 0, 1 => -3
  | 1, 0 => -2 | 1, 1 => 1
  | _, _ => 0

theorem sampleU_unimodular : IsUnimodular sampleU sampleV :=
  checkUnimodular_sound (by decide +kernel)

end GdpFoundations.LatticeBounds

#print axioms GdpFoundations.LatticeBounds.egcdInt_bezout
#print axioms GdpFoundations.LatticeBounds.egcdInt_dvd
#print axioms GdpFoundations.LatticeBounds.bezoutList_dot
#print axioms GdpFoundations.LatticeBounds.bezoutList_dvd
#print axioms GdpFoundations.LatticeBounds.exists_eq_smul_dot_eq_one
#print axioms GdpFoundations.LatticeBounds.cg_cut_sound
#print axioms GdpFoundations.LatticeBounds.diophantine_infeasible_of_gcd_not_dvd
#print axioms GdpFoundations.LatticeBounds.elemAdd_unimodular
#print axioms GdpFoundations.LatticeBounds.elemSwap_unimodular
#print axioms GdpFoundations.LatticeBounds.unimodular_preserves_sat
#print axioms GdpFoundations.LatticeBounds.unimodular_cut_pullback
#print axioms GdpFoundations.LatticeBounds.checkUnimodular_sound
#print axioms GdpFoundations.LatticeBounds.fin_pigeonhole
#print axioms GdpFoundations.LatticeBounds.siegel_small_kernel
#print axioms GdpFoundations.LatticeBounds.sampleU_unimodular
