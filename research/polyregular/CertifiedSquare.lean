import SquareQueries
namespace Bridge
open Words
noncomputable section

def square (w : List Bool) := w.flatMap (fun _ => w)
def reversed (w : List Bool) := (w.flatMap (fun _ => w.reverse)).reverse

def present (w : List (List Bool)) : View Bool 2 :=
  Bridge.view (tape w 0) (tape_spec w 0).2.1

theorem spelling (w : List (List Bool)) : output (tape w 0) = square w.flatten :=
  let e := (tape_spec w 0).1
  let len := (data_len (tape w 0)).symm.trans (congrArg List.length e)
  (congrArg (fun v => Square.copies v (tape w 0).length) e).trans
    ((congrArg (Square.copies w.flatten) len).trans (Square.expand w.flatten w.flatten).symm)

def cert : Interpretation Bool Bool 2 :=
  ⟨square, present, spelling, machine, Bridge.marked⟩

theorem tags : cert.Tagged 2 := by
  intro w s h
  change rank (tape w 0) s ≠ none at h
  unfold rank at h
  split at h
  · rename_i o
    have := o.1
    omega
  · split at h
    · rename_i g
      have := g.1.1
      omega
    · exact False.elim (h rfl)

def alphabet : List Bool := [false,true]
theorem complete (a : Bool) : a ∈ alphabet := by cases a <;> simp [alphabet]

-- Keep the huge closed Nat out of concrete theorem statements.
def finiteCheck {d e : Nat} (T : Interpretation Bool Bool d) (U : Interpretation Bool Bool e)
    (t : Nat) : Prop :=
  ∀ w : List Bool, w.length ≤ horizon T.reader.count U.reader.count alphabet.length d e t →
    T.run w = U.run w

theorem generic {d e : Nat} (T : Interpretation Bool Bool d) (U : Interpretation Bool Bool e)
    (t : Nat) (ht : T.Tagged t) (hu : U.Tagged t) :
    (∀ w, T.run w = U.run w) ↔ finiteCheck T U t :=
  short_witness alphabet complete T U t ht hu

-- The competing interpretation may be unrelated and of any dimension.
theorem cutoff {e : Nat} (U : Interpretation Bool Bool e) (t : Nat)
    (ht : 2 ≤ t) (hu : U.Tagged t) :
    (∀ w, square w = U.run w) ↔
    finiteCheck cert U t :=
  generic cert U t
    (fun w s h => Nat.lt_of_lt_of_le (tags w s h) ht) hu

def decideAgainst {e : Nat} (U : Interpretation Bool Bool e) (t : Nat)
    (ht : 2 ≤ t) (hu : U.Tagged t) : Decidable (∀ w, square w = U.run w) :=
  polyregular_all alphabet complete cert U t
    (fun w s h => Nat.lt_of_lt_of_le (tags w s h) ht) hu

-- Transport along the separate list proof. This example checks the interface,
-- and does not independently derive equality by enumerating the horizon.
def reverseCert : Interpretation Bool Bool 2 :=
  { cert with run := reversed, word := fun w => (cert.word w).trans (Square.square _) }

theorem exampleCutoff :
    (∀ w, square w = reversed w) ↔
    finiteCheck cert reverseCert 2 :=
  cutoff reverseCert 2 (Nat.le_refl _) tags

#print axioms cert
#print axioms tags
#print axioms cutoff
#print axioms decideAgainst
#print axioms exampleCutoff
end
end Bridge
