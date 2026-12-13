import Init

namespace Grid

-- A full row fits before the next row, even for variable row width.
private theorem mul_lt_step {a b : Nat} (n : Nat) (h : a < b) : a * n + n ≤ b * n := by
  have h0 : a + 1 ≤ b := by omega
  have h1 : (a + 1) * n ≤ b * n := Nat.mul_le_mul_right n h0
  have h2 : (a + 1) * n = a * n + n := Nat.succ_mul a n
  omega

theorem bound {n i j : Nat} (hi : i < n) (hj : j < n) : i*n+j < n*n := by
  have h1 : i * n + n ≤ n * n := mul_lt_step n hi
  omega

theorem split {n k : Nat} (h : k < n*n) : ∃ i j, i < n ∧ j < n ∧ k = i*n+j := by
  induction k with
  | zero =>
    have hn : 0 < n := by
      cases n with
      | zero =>
        have h0 : 0 * 0 = 0 := rfl
        omega
      | succ _ => exact Nat.zero_lt_succ _
    have h0 : 0 * n = 0 := Nat.zero_mul n
    exact ⟨0, 0, hn, hn, by omega⟩
  | succ k ih =>
    match ih (by omega) with
    | ⟨i, j, hi, hj, hk⟩ =>
      if hj1 : j + 1 < n then
        exact ⟨i, j + 1, hi, hj1, by omega⟩
      else
        have hs : (i + 1) * n = i * n + n := Nat.succ_mul i n
        have hi1 : i + 1 < n := by
          if hlt : i + 1 < n then
            exact hlt
          else
            have heq : i + 1 = n := by omega
            rw [heq] at hs
            omega
        exact ⟨i + 1, 0, hi1, by omega, by omega⟩

theorem lt {n i j a b : Nat} (hj : j < n) (hb : b < n) : (a*n+b < i*n+j) ↔ (a < i ∨ (a = i ∧ b < j)) := by
  constructor
  · intro h
    if h1 : a < i then
      exact Or.inl h1
    else if h2 : a = i then
      subst h2
      exact Or.inr ⟨rfl, by omega⟩
    else
      have hia : i < a := by omega
      have hmul : i * n + n ≤ a * n := mul_lt_step n hia
      omega
  · intro h
    cases h with
    | inl hai =>
      have hmul : a * n + n ≤ i * n := mul_lt_step n hai
      omega
    | inr heq =>
      cases heq with
      | intro ha hbj =>
        subst ha
        omega

theorem adj {n i j a b : Nat} (hj : j < n) (hb : b < n) : (a*n+b+1 = i*n+j) ↔ ((a = i ∧ b+1 = j) ∨ (a+1 = i ∧ b+1 = n ∧ j = 0)) := by
  constructor
  · intro h
    if h1 : a = i then
      subst h1
      exact Or.inl ⟨rfl, by omega⟩
    else if h2 : a + 1 = i then
      subst h2
      have hs : (a + 1) * n = a * n + n := Nat.succ_mul a n
      exact Or.inr ⟨rfl, by omega, by omega⟩
    else if h3 : a + 1 < i then
      have hmul : (a + 1) * n + n ≤ i * n := mul_lt_step n h3
      have hs : (a + 1) * n = a * n + n := Nat.succ_mul a n
      omega
    else
      have hia : i < a := by omega
      have hmul : i * n + n ≤ a * n := mul_lt_step n hia
      omega
  · intro h
    cases h with
    | inl h1 =>
      cases h1 with
      | intro ha hbj =>
        subst ha
        omega
    | inr h2 =>
      cases h2 with
      | intro ha hbnj =>
        cases hbnj with
        | intro hbn hj0 =>
          subst ha
          have hs : (a + 1) * n = a * n + n := Nat.succ_mul a n
          omega

theorem zero {n i j : Nat} (hj : j < n) : i*n+j = 0 ↔ i = 0 ∧ j = 0 := by
  constructor
  · intro h
    if hi : i = 0 then
      exact ⟨hi, by omega⟩
    else
      have h0 : 0 < i := by omega
      have hmul : 0 * n + n ≤ i * n := mul_lt_step n h0
      have hz : 0 * n = 0 := Nat.zero_mul n
      omega
  · intro h
    cases h with
    | intro hi hj0 =>
      subst hi
      have hz : 0 * n = 0 := Nat.zero_mul n
      omega

theorem inj {n i j a b : Nat} (hj : j < n) (hb : b < n) (e : a*n+b = i*n+j) : a = i ∧ b = j := by
  if h1 : a < i then
    have hmul : a * n + n ≤ i * n := mul_lt_step n h1
    omega
  else if h2 : i < a then
    have hmul : i * n + n ≤ a * n := mul_lt_step n h2
    omega
  else
    have ha : a = i := by omega
    subst ha
    exact ⟨rfl, by omega⟩

end Grid
