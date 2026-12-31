/-!
# SortedArray: Pure Lean 4.37.1 Verified Sorted Arrays & Price-Time Priority Books

Self-contained Lean 4.37.1 foundation module (zero Mathlib dependency, standard axioms only).

Portions of the fixed-capacity padded slot-array characterization (`places`, `IsBefore`,
`exists_places_eq`, `forall_isBefore_iff`, and local-neighbour sufficiency) are adapted from
`gln/ForMathlib/Circuit/SortedArray.lean` and `gln/ForMathlib/Circuit/Code.lean`, licensed under
the Apache License, Version 2.0. Modified and re-implemented in pure Lean 4 Core (`Init` only)
for `gdp-wired`, extended with verified order-preserving insertion, cancellation, binary-search
priority lookup, and trading order-book price-time priority invariants.
-/

namespace GdpFoundations.SortedArray

/-! ## 1. Fixed-Capacity Padded Slot Arrays (adapted from `gln/ForMathlib/Circuit/SortedArray.lean`) -/

/-- Total list lookup returning `Option α`, independent of `GetElem?` simp lemmas. -/
def getOpt : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, n + 1 => getOpt l n

theorem getOpt_none_of_ge : ∀ (l : List α) (i : Nat), l.length ≤ i → getOpt l i = none
  | [], _, _ => rfl
  | _ :: l, 0, h => by simp at h
  | _ :: l, i + 1, h => getOpt_none_of_ge l i (by simp at h; omega)

theorem getOpt_isSome_iff : ∀ (l : List α) (i : Nat), (getOpt l i).isSome = true ↔ i < l.length
  | [], _ => by simp [getOpt]
  | _ :: _, 0 => by simp [getOpt]
  | _ :: l, i + 1 => by
    simp only [getOpt, List.length_cons]
    rw [getOpt_isSome_iff l i]
    omega

theorem getOpt_eq_some_lt : ∀ {l : List α} {i : Nat} {a : α}, getOpt l i = some a → i < l.length
  | [], _, _, h => by simp [getOpt] at h
  | _ :: _, 0, _, _ => by simp
  | _ :: l, i + 1, a, h => by
    have := getOpt_eq_some_lt (l := l) (i := i) (a := a) h
    simp; omega

theorem mem_of_getOpt_eq_some : ∀ {l : List α} {i : Nat} {a : α}, getOpt l i = some a → a ∈ l
  | [], _, _, h => by simp [getOpt] at h
  | b :: _, 0, a, h => by
    simp [getOpt] at h
    subst h
    exact List.Mem.head _
  | _ :: l, i + 1, a, h => List.Mem.tail _ (mem_of_getOpt_eq_some h)

theorem exists_getOpt_of_mem : ∀ {l : List α} {a : α}, a ∈ l → ∃ i, i < l.length ∧ getOpt l i = some a
  | [], _, h => by cases h
  | b :: l, a, h => by
    cases h with
    | head => exact ⟨0, by simp, rfl⟩
    | tail _ hm =>
      obtain ⟨i, hi, hget⟩ := exists_getOpt_of_mem hm
      exact ⟨i + 1, by simp; omega, hget⟩

theorem pairwise_iff_getOpt {R : α → α → Prop} :
    ∀ (l : List α), List.Pairwise R l ↔
      ∀ (i j : Nat) (a b : α), i < j → getOpt l i = some a → getOpt l j = some b → R a b
  | [] => by
    constructor
    · intro _ _ _ _ _ _ hi; simp [getOpt] at hi
    · intro _; exact List.Pairwise.nil
  | x :: xs => by
    rw [List.pairwise_cons, pairwise_iff_getOpt xs]
    constructor
    · rintro ⟨hhead, htail⟩ i j a b hij hi hj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          simp [getOpt] at hi
          subst hi
          exact hhead b (mem_of_getOpt_eq_some hj)
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact htail i' j' a b (by omega) hi hj
    · intro h
      refine ⟨?_, ?_⟩
      · intro b hb
        obtain ⟨j, _, hj⟩ := exists_getOpt_of_mem hb
        exact h 0 (j + 1) x b (Nat.zero_lt_succ j) rfl hj
      · intro i j a b hij hi hj
        exact h (i + 1) (j + 1) a b (by omega) hi hj

/-- Place a list `l` into the leading slots of a fixed-capacity `Fin n → Option α` array,
padding trailing slots with `none`. -/
def places (n : Nat) (l : List α) (i : Fin n) : Option α :=
  getOpt l i.val

/-- Slot ordering relation (adapted from `gln`'s `Circuit.IsBefore`):
every populated slot `v` must be preceded by a populated slot `u` with a strictly smaller element. -/
def IsBefore (lt : α → α → Prop) (u v : Option α) : Prop :=
  ∀ b, v = some b → ∃ a, u = some a ∧ lt a b

theorem IsBefore.trans {lt : α → α → Prop}
    (hlt : ∀ {a b c}, lt a b → lt b c → lt a c)
    {u v w : Option α} (huv : IsBefore lt u v) (hvw : IsBefore lt v w) :
    IsBefore lt u w := by
  intro c hc
  obtain ⟨b, hb, hbc⟩ := hvw c hc
  obtain ⟨a, ha, hab⟩ := huv b hb
  exact ⟨a, ha, hlt hab hbc⟩

/-- Any left-packed `Fin n → Option α` array arises as `places n l` for some `l` of length `≤ n`.
Pure Lean 4 adaptation of `gln`'s `Circuit.exists_places_eq`. -/
theorem exists_places_eq : ∀ {n : Nat} {y : Fin n → Option α},
    (∀ p q : Fin n, p.val < q.val → (y q).isSome = true → (y p).isSome = true) →
    ∃ l : List α, l.length ≤ n ∧ ∀ i : Fin n, places n l i = y i
  | 0, _, _ => ⟨[], Nat.le_refl 0, fun i => Fin.elim0 i⟩
  | n + 1, y, hpack => by
    let tail : Fin n → Option α := fun i => y ⟨i.val + 1, by omega⟩
    have htail : ∀ p q : Fin n, p.val < q.val → (tail q).isSome = true → (tail p).isSome = true := by
      intro p q hpq hq
      exact hpack ⟨p.val + 1, by omega⟩ ⟨q.val + 1, by omega⟩ (by simp; omega) hq
    obtain ⟨l, hlen, heq⟩ := exists_places_eq htail
    cases h0 : y ⟨0, Nat.zero_lt_succ n⟩ with
    | none =>
      refine ⟨[], Nat.zero_le _, fun i => ?_⟩
      cases hi : i.val with
      | zero =>
        have : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi
        subst this
        simpa [places, getOpt] using h0.symm
      | succ k =>
        cases hy : y i with
        | none => rfl
        | some b =>
          have hlt0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).val < i.val := by simp [hi]
          have hsome : (y ⟨0, Nat.zero_lt_succ n⟩).isSome = true :=
            hpack ⟨0, Nat.zero_lt_succ n⟩ i hlt0 (by simp [hy])
          rw [h0] at hsome
          simp at hsome
    | some a =>
      refine ⟨a :: l, by simp; omega, fun i => ?_⟩
      cases hi : i.val with
      | zero =>
        have : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi
        subst this
        simpa [places, getOpt] using h0.symm
      | succ k =>
        have hk : k < n := by omega
        have hi_eq : i = ⟨k + 1, by omega⟩ := Fin.ext hi
        rw [hi_eq]
        simpa [places, getOpt, tail] using heq ⟨k, hk⟩

/-- Global strict slot-array ordering is equivalent to `places n l` for a strictly sorted list
of length at most `n`. Pure Lean 4 adaptation of `gln`'s `Circuit.forall_isBefore_iff`. -/
theorem forall_isBefore_iff {lt : α → α → Prop} {n : Nat} {y : Fin n → Option α} :
    (∀ p q : Fin n, p.val < q.val → IsBefore lt (y p) (y q)) ↔
      ∃ l : List α, l.length ≤ n ∧ List.Pairwise lt l ∧ ∀ i : Fin n, places n l i = y i := by
  constructor
  · intro hinc
    have hpack : ∀ p q : Fin n, p.val < q.val → (y q).isSome = true → (y p).isSome = true := by
      intro p q hpq hq
      cases hqy : y q with
      | none => simp [hqy] at hq
      | some b =>
        obtain ⟨a, ha, _⟩ := hinc p q hpq b hqy
        simp [ha]
    obtain ⟨l, hlen, heq⟩ := exists_places_eq hpack
    refine ⟨l, hlen, (pairwise_iff_getOpt l).mpr ?_, heq⟩
    intro i j a b hij hi hj
    have hj_lt : j < l.length := getOpt_eq_some_lt hj
    have hi_lt : i < n := by omega
    have hj_n : j < n := by omega
    have hyp := hinc ⟨i, hi_lt⟩ ⟨j, hj_n⟩ hij b (by rw [← heq ⟨j, hj_n⟩]; exact hj)
    obtain ⟨a', ha', hlt⟩ := hyp
    rw [← heq ⟨i, hi_lt⟩] at ha'
    change getOpt l i = some a' at ha'
    rw [hi] at ha'
    cases ha'
    exact hlt
  · rintro ⟨l, _, hpair, heq⟩ p q hpq b hq
    rw [← heq q] at hq
    change getOpt l q.val = some b at hq
    have hq_lt : q.val < l.length := getOpt_eq_some_lt hq
    have hp_lt : p.val < l.length := Nat.lt_trans hpq hq_lt
    have hp_some : (getOpt l p.val).isSome = true := (getOpt_isSome_iff l p.val).mpr hp_lt
    cases hp : getOpt l p.val with
    | none => simp [hp] at hp_some
    | some a =>
      refine ⟨a, ?_, (pairwise_iff_getOpt l).mp hpair p.val q.val a b hpq hp hq⟩
      rw [← heq p]
      exact hp

/-- Local adjacent `IsBefore` checks suffice for global `IsBefore` (for transitive `lt`). -/
theorem forall_isBefore_of_adjacent {lt : α → α → Prop}
    (hlt : ∀ {a b c}, lt a b → lt b c → lt a c)
    {n : Nat} {y : Fin n → Option α}
    (hadj : ∀ (i : Nat) (hi : i + 1 < n),
      IsBefore lt (y ⟨i, by omega⟩) (y ⟨i + 1, hi⟩)) :
    ∀ p q : Fin n, p.val < q.val → IsBefore lt (y p) (y q) := by
  have step : ∀ (d p : Nat) (hp : p + d + 1 < n),
      IsBefore lt (y ⟨p, by omega⟩) (y ⟨p + d + 1, hp⟩) := by
    intro d
    induction d with
    | zero =>
      intro p hp
      exact hadj p hp
    | succ d ih =>
      intro p hp
      have h1 := ih p (by omega)
      have h2 := hadj (p + d + 1) hp
      exact IsBefore.trans (lt := lt) hlt h1 h2
  intro p q hpq
  have hdiff : p.val + (q.val - p.val - 1) + 1 = q.val := by omega
  have h := step (q.val - p.val - 1) p.val (by omega)
  have hq : (⟨p.val + (q.val - p.val - 1) + 1, by omega⟩ : Fin n) = q := Fin.ext hdiff
  rw [hq] at h
  exact h

/-! ## 2. Order-Preserving Insert, Priority Pop & Cancel on Sorted Lists -/

/-- Weakly sorted predicate (`List.Pairwise le`). -/
abbrev Sorted (le : α → α → Prop) (l : List α) : Prop :=
  List.Pairwise le l

/-- FIFO-stable order-preserving insertion: when `leB y x` holds (including ties `y == x`),
existing element `y` stays ahead of newly arriving `x`. -/
def insertSorted (leB : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if leB y x then y :: insertSorted leB x ys else x :: y :: ys

theorem insertSorted_length (leB : α → α → Bool) (x : α) :
    ∀ l : List α, (insertSorted leB x l).length = l.length + 1
  | [] => rfl
  | y :: ys => by
    simp only [insertSorted]
    split
    · simp [insertSorted_length leB x ys]
    · simp

theorem mem_insertSorted (leB : α → α → Bool) (x : α) :
    ∀ (l : List α) (z : α), z ∈ insertSorted leB x l ↔ z = x ∨ z ∈ l
  | [], z => by simp [insertSorted]
  | y :: ys, z => by
    simp only [insertSorted]
    split
    · simp only [List.mem_cons, mem_insertSorted leB x ys z]
      constructor
      · intro h
        rcases h with rfl | rfl | hm
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hm)
      · intro h
        rcases h with rfl | rfl | hm
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hm)
    · simp only [List.mem_cons]

theorem insertSorted_sorted {le : α → α → Prop} {leB : α → α → Bool}
    (hiff : ∀ a b, leB a b = true ↔ le a b)
    (htotal : ∀ a b, leB a b = false → le b a)
    (htrans : ∀ {a b c}, le a b → le b c → le a c)
    (x : α) :
    ∀ {l : List α}, Sorted le l → Sorted le (insertSorted leB x l)
  | [], _ => List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | y :: ys, hsorted => by
    unfold Sorted at hsorted ⊢
    rw [List.pairwise_cons] at hsorted
    simp only [insertSorted]
    cases hcmp : leB y x with
    | true =>
      simp only [↓reduceIte, List.pairwise_cons]
      refine ⟨?_, insertSorted_sorted hiff htotal htrans x hsorted.2⟩
      intro z hz
      rcases (mem_insertSorted leB x ys z).mp hz with hzx | hmem
      · rw [hzx]; exact (hiff y x).mp hcmp
      · exact hsorted.1 z hmem
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
      have hxy : le x y := htotal y x hcmp
      refine ⟨?_, hsorted.1, hsorted.2⟩
      intro z hz
      rcases List.mem_cons.mp hz with hzy | hmem
      · rw [hzy]; exact hxy
      · exact htrans hxy (hsorted.1 z hmem)

/-- Strict insertion preserves strict sortedness when `x` is strictly distinct from existing entries. -/
theorem insertSorted_strict {lt : α → α → Prop} {ltB : α → α → Bool}
    (hiff : ∀ a b, ltB a b = true ↔ lt a b)
    (htrich : ∀ a b, ltB a b = false → a ≠ b → lt b a)
    (htrans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (x : α) :
    ∀ {l : List α}, List.Pairwise lt l → (∀ y ∈ l, y ≠ x) → List.Pairwise lt (insertSorted ltB x l)
  | [], _, _ => List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | y :: ys, hsorted, hne => by
    rw [List.pairwise_cons] at hsorted
    simp only [insertSorted]
    cases hcmp : ltB y x with
    | true =>
      simp only [↓reduceIte, List.pairwise_cons]
      refine ⟨?_, insertSorted_strict hiff htrich htrans x hsorted.2 (fun z hz => hne z (List.Mem.tail _ hz))⟩
      intro z hz
      rcases (mem_insertSorted ltB x ys z).mp hz with hzx | hmem
      · rw [hzx]; exact (hiff y x).mp hcmp
      · exact hsorted.1 z hmem
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
      have hxy : lt x y := htrich y x hcmp (hne y (List.Mem.head _))
      refine ⟨?_, hsorted.1, hsorted.2⟩
      intro z hz
      rcases List.mem_cons.mp hz with hzy | hmem
      · rw [hzy]; exact hxy
      · exact htrans hxy (hsorted.1 z hmem)

/-- Priority head lookup: returns the highest-priority (minimum under `le`) element. -/
def best? (l : List α) : Option α :=
  l.head?

theorem best?_le_all {le : α → α → Prop} (hrefl : ∀ a, le a a)
    {l : List α} (hsorted : Sorted le l) {h : α} (hbest : best? l = some h) :
    ∀ y ∈ l, le h y := by
  cases l with
  | nil => simp [best?] at hbest
  | cons a t =>
    simp [best?] at hbest
    subst hbest
    unfold Sorted at hsorted
    rw [List.pairwise_cons] at hsorted
    intro y hy
    rcases List.mem_cons.mp hy with hya | hmem
    · rw [hya]; exact hrefl a
    · exact hsorted.1 y hmem

/-- Pop the top-priority element from a sorted list. -/
def popBest : List α → Option (α × List α)
  | [] => none
  | a :: t => some (a, t)

theorem popBest_preserves_sorted {le : α → α → Prop} {l t : List α} {a : α}
    (hsorted : Sorted le l) (hpop : popBest l = some (a, t)) :
    Sorted le t ∧ (∀ y ∈ t, le a y) := by
  cases l with
  | nil => simp [popBest] at hpop
  | cons x xs =>
    simp [popBest] at hpop
    rcases hpop with ⟨rfl, rfl⟩
    unfold Sorted at hsorted ⊢
    rw [List.pairwise_cons] at hsorted
    exact ⟨hsorted.2, hsorted.1⟩

/-- Cancel / remove the first element matching a predicate (e.g. matching an order ID). -/
def removeFirst (pred : α → Bool) : List α → List α
  | [] => []
  | y :: ys => if pred y then ys else y :: removeFirst pred ys

theorem mem_of_mem_removeFirst (pred : α → Bool) :
    ∀ {l : List α} {z : α}, z ∈ removeFirst pred l → z ∈ l
  | [], _, h => h
  | y :: ys, z, h => by
    simp only [removeFirst] at h
    split at h
    · exact List.Mem.tail _ h
    · rcases List.mem_cons.mp h with rfl | hm
      · exact List.Mem.head _
      · exact List.Mem.tail _ (mem_of_mem_removeFirst pred hm)

theorem removeFirst_sorted {le : α → α → Prop} (pred : α → Bool) :
    ∀ {l : List α}, Sorted le l → Sorted le (removeFirst pred l)
  | [], _ => List.Pairwise.nil
  | y :: ys, hsorted => by
    unfold Sorted at hsorted ⊢
    rw [List.pairwise_cons] at hsorted
    simp only [removeFirst]
    split
    · exact hsorted.2
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => hsorted.1 z (mem_of_mem_removeFirst pred hz),
              removeFirst_sorted pred hsorted.2⟩

theorem removeFirst_length_le (pred : α → Bool) :
    ∀ l : List α, (removeFirst pred l).length ≤ l.length
  | [] => Nat.le_refl 0
  | y :: ys => by
    simp only [removeFirst]
    split
    · simp
    · simp only [List.length_cons]
      have ih := removeFirst_length_le pred ys
      omega

/-! ## 3. Verified Binary Search (Lower Bound) on Sorted Arrays -/

/-- Fuel-bounded binary search lower bound on an array `a`:
returns the smallest index `idx ∈ [lo, hi]` with `¬ lt (a[idx]) key` (or `hi` if all are `< key`). -/
def lowerBoundLoop (a : Array α) (ltB : α → α → Bool) (key : α) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := lo + (hi - lo) / 2
      match a[mid]? with
      | some v =>
        if ltB v key then lowerBoundLoop a ltB key fuel (mid + 1) hi
        else lowerBoundLoop a ltB key fuel lo mid
      | none => lo
    else lo

/-- Binary search lower bound over the entire array `a`. -/
def lowerBound (a : Array α) (ltB : α → α → Bool) (key : α) : Nat :=
  lowerBoundLoop a ltB key a.size 0 a.size

theorem lowerBoundLoop_spec {lt : α → α → Prop} {ltB : α → α → Bool}
    (hiff : ∀ x y, ltB x y = true ↔ lt x y)
    (hmono : ∀ (i j : Nat), i < j → j < a.size →
      ∀ (x y : α), a[i]? = some x → a[j]? = some y → lt y key → lt x key)
    (hmonoR : ∀ (i j : Nat), i < j → j < a.size →
      ∀ (x y : α), a[i]? = some x → a[j]? = some y → ¬ lt x key → ¬ lt y key) :
    ∀ (fuel lo hi : Nat),
      lo ≤ hi → hi ≤ a.size → hi - lo ≤ fuel →
      (∀ i, i < lo → ∀ v, a[i]? = some v → lt v key) →
      (∀ i, hi ≤ i → i < a.size → ∀ v, a[i]? = some v → ¬ lt v key) →
      let idx := lowerBoundLoop a ltB key fuel lo hi
      lo ≤ idx ∧ idx ≤ hi ∧
      (∀ i, i < idx → ∀ v, a[i]? = some v → lt v key) ∧
      (∀ i, idx ≤ i → i < a.size → ∀ v, a[i]? = some v → ¬ lt v key)
  | 0, lo, hi, hle, _, hfuel, hL, hR => by
    have heq : lo = hi := by omega
    subst heq
    exact ⟨Nat.le_refl _, Nat.le_refl _, hL, hR⟩
  | fuel + 1, lo, hi, hle, hhi, hfuel, hL, hR => by
    simp only [lowerBoundLoop]
    split
    · rename_i hlt
      have hmid_lt : lo + (hi - lo) / 2 < a.size := by omega
      have hsome : a[lo + (hi - lo) / 2]? = some (a[lo + (hi - lo) / 2]'hmid_lt) :=
        Array.getElem?_eq_getElem hmid_lt
      rw [hsome]
      dsimp only
      cases hcmp : ltB (a[lo + (hi - lo) / 2]'hmid_lt) key with
      | true =>
        simp only [↓reduceIte]
        have hmid_lt_key : lt (a[lo + (hi - lo) / 2]'hmid_lt) key := (hiff _ _).mp hcmp
        have hL' : ∀ i, i < lo + (hi - lo) / 2 + 1 → ∀ v, a[i]? = some v → lt v key := by
          intro i hi_lt v hv
          by_cases he : i = lo + (hi - lo) / 2
          · subst he; rw [hsome] at hv; cases hv; exact hmid_lt_key
          · exact hmono i (lo + (hi - lo) / 2) (by omega) hmid_lt v _ hv hsome hmid_lt_key
        have ih := lowerBoundLoop_spec hiff hmono hmonoR fuel (lo + (hi - lo) / 2 + 1) hi
          (by omega) hhi (by omega) hL' hR
        exact ⟨by omega, ih.2.1, ih.2.2.1, ih.2.2.2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmid_nlt_key : ¬ lt (a[lo + (hi - lo) / 2]'hmid_lt) key := by
          intro h; exact absurd ((hiff _ _).mpr h) (by simp [hcmp])
        have hR' : ∀ i, lo + (hi - lo) / 2 ≤ i → i < a.size → ∀ v, a[i]? = some v → ¬ lt v key := by
          intro i hi_ge hi_sz v hv
          by_cases he : i = lo + (hi - lo) / 2
          · subst he; rw [hsome] at hv; cases hv; exact hmid_nlt_key
          · exact hmonoR (lo + (hi - lo) / 2) i (by omega) hi_sz _ v hsome hv hmid_nlt_key
        have ih := lowerBoundLoop_spec hiff hmono hmonoR fuel lo (lo + (hi - lo) / 2)
          (by omega) (by omega) (by omega) hL hR'
        exact ⟨ih.1, by omega, ih.2.2.1, ih.2.2.2⟩
    · rename_i hnlt
      have heq : lo = hi := by omega
      subst heq
      exact ⟨Nat.le_refl _, Nat.le_refl _, hL, hR⟩

theorem lowerBound_spec {a : Array α} {lt : α → α → Prop} {ltB : α → α → Bool} {key : α}
    (hiff : ∀ x y, ltB x y = true ↔ lt x y)
    (hmono : ∀ (i j : Nat), i < j → j < a.size →
      ∀ (x y : α), a[i]? = some x → a[j]? = some y → lt y key → lt x key)
    (hmonoR : ∀ (i j : Nat), i < j → j < a.size →
      ∀ (x y : α), a[i]? = some x → a[j]? = some y → ¬ lt x key → ¬ lt y key) :
    let idx := lowerBound a ltB key
    idx ≤ a.size ∧
    (∀ i, i < idx → ∀ v, a[i]? = some v → lt v key) ∧
    (∀ i, idx ≤ i → i < a.size → ∀ v, a[i]? = some v → ¬ lt v key) := by
  have h := lowerBoundLoop_spec hiff hmono hmonoR a.size 0 a.size
    (Nat.zero_le _) (Nat.le_refl _) (by omega)
    (fun i hi => by omega)
    (fun i hge hlt => by omega)
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-! ## 4. Order-Book Price-Time Priority Specialization (`gdp-wired` Trading Rules) -/

/-- Limit order entry with deterministic price-time priority fields. -/
structure Order where
  id    : Nat
  price : Nat
  seq   : Nat
  qty   : Nat
deriving DecidableEq, Repr

/-- Ask-side price-time priority: lower price first, then earlier sequence number. -/
def askLe (a b : Order) : Prop :=
  a.price < b.price ∨ (a.price = b.price ∧ a.seq ≤ b.seq)

def askLeB (a b : Order) : Bool :=
  decide (a.price < b.price) || (decide (a.price = b.price) && decide (a.seq ≤ b.seq))

/-- Bid-side price-time priority: higher price first, then earlier sequence number. -/
def bidLe (a b : Order) : Prop :=
  b.price < a.price ∨ (a.price = b.price ∧ a.seq ≤ b.seq)

def bidLeB (a b : Order) : Bool :=
  decide (b.price < a.price) || (decide (a.price = b.price) && decide (a.seq ≤ b.seq))

theorem askLeB_iff (a b : Order) : askLeB a b = true ↔ askLe a b := by
  simp [askLeB, askLe]

theorem bidLeB_iff (a b : Order) : bidLeB a b = true ↔ bidLe a b := by
  simp [bidLeB, bidLe]

theorem askLe_refl (a : Order) : askLe a a :=
  Or.inr ⟨rfl, Nat.le_refl _⟩

theorem bidLe_refl (a : Order) : bidLe a a :=
  Or.inr ⟨rfl, Nat.le_refl _⟩

theorem askLe_trans {a b c : Order} (hab : askLe a b) (hbc : askLe b c) : askLe a c := by
  unfold askLe at *; omega

theorem bidLe_trans {a b c : Order} (hab : bidLe a b) (hbc : bidLe b c) : bidLe a c := by
  unfold bidLe at *; omega

theorem askLe_total (a b : Order) (h : askLeB a b = false) : askLe b a := by
  have hnot : ¬ askLe a b := fun ha => by
    have := (askLeB_iff a b).mpr ha
    rw [h] at this; cases this
  unfold askLe at *; omega

theorem bidLe_total (a b : Order) (h : bidLeB a b = false) : bidLe b a := by
  have hnot : ¬ bidLe a b := fun ha => by
    have := (bidLeB_iff a b).mpr ha
    rw [h] at this; cases this
  unfold bidLe at *; omega

def insertAsk (o : Order) (asks : List Order) : List Order :=
  insertSorted askLeB o asks

def insertBid (o : Order) (bids : List Order) : List Order :=
  insertSorted bidLeB o bids

theorem insertAsk_preserves_priority (o : Order) {asks : List Order}
    (h : Sorted askLe asks) : Sorted askLe (insertAsk o asks) :=
  insertSorted_sorted askLeB_iff askLe_total askLe_trans o h

theorem insertBid_preserves_priority (o : Order) {bids : List Order}
    (h : Sorted bidLe bids) : Sorted bidLe (insertBid o bids) :=
  insertSorted_sorted bidLeB_iff bidLe_total bidLe_trans o h

theorem bestAsk_optimal {asks : List Order} (h : Sorted askLe asks) {a0 : Order}
    (hb : best? asks = some a0) : ∀ a ∈ asks, askLe a0 a :=
  best?_le_all askLe_refl h hb

theorem bestBid_optimal {bids : List Order} (h : Sorted bidLe bids) {b0 : Order}
    (hb : best? bids = some b0) : ∀ b ∈ bids, bidLe b0 b :=
  best?_le_all bidLe_refl h hb

/-- Exact matching-engine crossing theorem: a sorted bid book and sorted ask book contain
a crossing order pair (`a.price ≤ b.price`) if and only if the top-of-book best bid and
best ask cross (`a0.price ≤ b0.price`). -/
theorem crossing_iff_best_crosses {bids asks : List Order} {b0 a0 : Order}
    (hbids : Sorted bidLe bids) (hasks : Sorted askLe asks)
    (hb0 : best? bids = some b0) (ha0 : best? asks = some a0) :
    (∃ b ∈ bids, ∃ a ∈ asks, a.price ≤ b.price) ↔ a0.price ≤ b0.price := by
  constructor
  · rintro ⟨b, hb, a, ha, hcross⟩
    have h1 := bestBid_optimal hbids hb0 b hb
    have h2 := bestAsk_optimal hasks ha0 a ha
    unfold bidLe at h1
    unfold askLe at h2
    omega
  · intro htop
    cases bids with
    | nil => simp [best?] at hb0
    | cons b bs =>
      cases asks with
      | nil => simp [best?] at ha0
      | cons a as =>
        simp [best?] at hb0 ha0
        subst hb0; subst ha0
        exact ⟨b, List.Mem.head _, a, List.Mem.head _, htop⟩

/-- Computable adjacency checker (`decide +kernel` friendly) for sortedness of any transitive order. -/
def isSortedB (leB : α → α → Bool) : List α → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => leB x y && isSortedB leB (y :: rest)

theorem isSortedB_sound {le : α → α → Prop} {leB : α → α → Bool}
    (hiff : ∀ a b, leB a b = true ↔ le a b)
    (htrans : ∀ {a b c}, le a b → le b c → le a c) :
    ∀ {l : List α}, isSortedB leB l = true → Sorted le l
  | [], _ => List.Pairwise.nil
  | [_], _ => List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | x :: y :: rest, h => by
    simp only [isSortedB, Bool.and_eq_true] at h
    have hxy : le x y := (hiff x y).mp h.1
    have htail : Sorted le (y :: rest) := isSortedB_sound hiff htrans h.2
    unfold Sorted at htail ⊢
    rw [List.pairwise_cons] at htail ⊢
    refine ⟨?_, List.pairwise_cons.mpr ⟨htail.1, htail.2⟩⟩
    intro z hz
    rcases List.mem_cons.mp hz with hzy | hmem
    · rw [hzy]; exact hxy
    · exact htrans hxy (htail.1 z hmem)

/-- Concrete `decide +kernel` sanity check: price-time sorted ask book verification. -/
def sampleAskBook : List Order :=
  [⟨1, 100, 1, 50⟩, ⟨2, 100, 4, 25⟩, ⟨3, 101, 2, 10⟩]

theorem sampleAskBook_sorted : Sorted askLe sampleAskBook :=
  isSortedB_sound askLeB_iff askLe_trans (by decide +kernel)

end GdpFoundations.SortedArray

#print axioms GdpFoundations.SortedArray.exists_places_eq
#print axioms GdpFoundations.SortedArray.forall_isBefore_iff
#print axioms GdpFoundations.SortedArray.forall_isBefore_of_adjacent
#print axioms GdpFoundations.SortedArray.insertSorted_sorted
#print axioms GdpFoundations.SortedArray.insertSorted_strict
#print axioms GdpFoundations.SortedArray.removeFirst_sorted
#print axioms GdpFoundations.SortedArray.lowerBound_spec
#print axioms GdpFoundations.SortedArray.insertAsk_preserves_priority
#print axioms GdpFoundations.SortedArray.insertBid_preserves_priority
#print axioms GdpFoundations.SortedArray.crossing_iff_best_crosses
#print axioms GdpFoundations.SortedArray.isSortedB_sound
#print axioms GdpFoundations.SortedArray.sampleAskBook_sorted
