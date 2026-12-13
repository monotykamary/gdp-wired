import CertifiedSquare

namespace Bridge
open Words
noncomputable section

-- Relabel the output alphabet without changing the order or live slots.
variable (f : Bool → Bool) {d : Nat}

def mappedView (v : View Bool d) : View Bool d where
  word := v.word.map f
  rank := v.rank
  valid s k h := by simpa using v.valid s k h
  exact_pos k h := v.exact_pos k (by simpa using h)

def mappedAnswer (a : Answer Bool) : Answer Bool := (a.1, a.2.1.map f, a.2.2)

theorem mappedTest (v : View Bool d) (t : Test d) :
    mappedAnswer f (t.observe v) = t.observe (mappedView f v) := by
  cases t with
  | two s t => rfl
  | one s =>
    change (v.live s, (look v.word (v.pos s)).map f, False) =
      (v.live s, look (v.word.map f) (v.pos s), False)
    cases v.pos s <;> simp [look]

def mappedDFA (r : DFA Bool Bool) : DFA Bool Bool :=
  {r with finish := fun q => mappedAnswer f (r.finish q)}

theorem mappedRead (r : DFA Bool Bool) (w : List (List Bool)) (t : Test d) :
    (mappedDFA f r).read w t = mappedAnswer f (r.read w t) := by
  have chunkEq (i : Nat) (u : List Bool) (j q : Nat) :
      (mappedDFA f r).chunk t.coords i u j q = r.chunk t.coords i u j q := by
    induction u generalizing j q with
    | nil => rfl
    | cons a u ih => rw [DFA.chunk,DFA.chunk]; exact ih _ _
  have scanEq (i q : Nat) :
      (mappedDFA f r).scan t.coords w i q = r.scan t.coords w i q := by
    induction w generalizing i q with
    | nil => rfl
    | cons a w ih => rw [DFA.scan,DFA.scan,chunkEq,ih]
  rw [DFA.read, scanEq]
  rfl

def relabel (T : Interpretation Bool Bool d) : Interpretation Bool Bool d where
  run w := (T.run w).map f
  view w := mappedView f (T.view w)
  word w := congrArg (List.map f) (T.word w)
  reader := mappedDFA f T.reader
  marked w t := by rw [mappedRead,T.marked,mappedTest]

theorem relabelTags {T : Interpretation Bool Bool d} {k : Nat} (h : T.Tagged k) :
    (relabel f T).Tagged k := h

theorem broken : square [false] ≠ (relabel Bool.not cert).run [false] := by
  change [false] ≠ [true]
  decide

theorem boundedDisagreement :
    ¬ finiteCheck cert (relabel Bool.not cert) 2 := by
  intro agree
  exact broken ((cutoff (relabel Bool.not cert) 2 (Nat.le_refl _) (relabelTags _ tags)).mpr agree [false])

#print axioms relabel
#print axioms boundedDisagreement
end
end Bridge

namespace Bridge
-- An executable complete test for this restricted subfamily. No search over
-- the upstream horizon and no decoding of classical DFA state are needed.
def sameLabels (f g : Bool → Bool) : Bool := (f false == g false) && (f true == g true)

theorem sameLabels_spec (f g : Bool → Bool) :
    sameLabels f g = true ↔ ∀ w, (relabel f cert).run w = (relabel g cert).run w := by
  simp only [sameLabels,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨a,b⟩
    have e : f = g := funext fun x => by cases x; exact a; exact b
    subst g
    exact fun _ => rfl
  · intro h
    have one (x : Bool) : [f x] = [g x] := h [x]
    exact ⟨(List.cons.inj (one false)).1,(List.cons.inj (one true)).1⟩

#print axioms sameLabels_spec
end Bridge

example : Bridge.sameLabels id (fun x => !(!x)) = true := by decide
example : Bridge.sameLabels id Bool.not = false := by decide
