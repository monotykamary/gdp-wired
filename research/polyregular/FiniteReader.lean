import General
import Grid

namespace Bridge
open Words
noncomputable section
open scoped Classical

-- Any bounded, injectively encoded state can drive the upstream Nat-based DFA.
class Packed (S : Type) where
  size : Nat
  enc : S → Nat
  small : ∀ s, enc s < size
  inj : ∀ {s t}, enc s = enc t → s = t

open Packed

instance : Packed Bool where
  size := 2
  enc := Bool.toNat
  small := by decide
  inj := by decide

instance : Packed Prop where
  size := 2
  enc p := if p then 1 else 0
  small p := by split <;> decide
  inj := by
    intro p q h
    by_cases a : p <;> by_cases b : q <;> simp_all

instance {S T : Type} [Packed S] [Packed T] : Packed (S × T) where
  size := size S * size T
  enc p := enc p.1 * size T + enc p.2
  small p := by
    have h := Nat.mul_le_mul_right (size T) (small p.1)
    rw [Nat.succ_mul] at h
    have := small p.2
    omega
  inj := by
    intro p q h
    obtain ⟨a,b⟩ := Grid.inj (small q.2) (small p.2) h
    exact Prod.ext (inj a) (inj b)

variable {S : Type} [Packed S]

def unpack (fallback : S) (n : Nat) : S :=
  if h : ∃ s : S, enc s = n then h.choose else fallback

@[simp] theorem unpack_enc (d s : S) : unpack d (enc s) = s := by
  unfold unpack
  split
  · rename_i h
    exact inj h.choose_spec
  · exact False.elim (by rename_i h; exact h ⟨s,rfl⟩)

abbrev Coord := Nat × Nat
abbrev Letter := Coord × Bool

def chunk (i : Nat) : List Bool → Nat → List Letter
  | [], _ => []
  | a::w,j => ((i,j),a) :: chunk i w (j+1)

def tape : List (List Bool) → Nat → List Letter
  | [], _ => []
  | a::w,i => chunk i a 0 ++ tape w (i+1)

variable (start : List Nat → S) (step : S → Bool → List Nat → S) (finish : S → Answer Bool)

def reader : DFA Bool Bool where
  count := size S
  start ts := enc (start ts)
  ready _ := small _
  step q a ms := enc (step (unpack (start []) q) a ms)
  legal _ _ _ _ := small _
  finish q := finish (unpack (start []) q)

def tick (cs : List Coord) (q : S) (x : Letter) :=
  step q x.2 (marks x.1.1 x.1.2 cs 0)

theorem chunk_fold (cs : List Coord) (i : Nat) (w : List Bool) (j : Nat) (q : S) :
    (reader start step finish).chunk cs i w j (enc q) =
    enc ((chunk i w j).foldl (tick step cs) q) := by
  induction w generalizing j q with
  | nil => rfl
  | cons a w ih =>
    rw [DFA.chunk, chunk, List.foldl_cons]
    simp only [reader, unpack_enc] at ih ⊢
    exact ih _ _

theorem scan_fold (cs : List Coord) (w : List (List Bool)) (i : Nat) (q : S) :
    (reader start step finish).scan cs w i (enc q) =
    enc ((tape w i).foldl (tick step cs) q) := by
  induction w generalizing i q with
  | nil => rfl
  | cons a w ih =>
    rw [DFA.scan, tape, List.foldl_append, chunk_fold, ih]

theorem read_fold (w : List (List Bool)) (t : Test 2) :
    (reader start step finish).read w t =
      finish ((tape w 0).foldl (tick step t.coords) (start t.tags)) := by
  unfold DFA.read
  change (reader start step finish).finish
    ((reader start step finish).scan t.coords w 0 (enc (start t.tags))) = _
  rw [scan_fold]
  simp [reader]

end
end Bridge
