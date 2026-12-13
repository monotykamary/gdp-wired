import FiniteReader
namespace Bridge
open Words
noncomputable section
open scoped Classical

def keys (l : List Letter) := l.map Prod.fst
def data (l : List Letter) := l.map Prod.snd
@[simp] theorem keys_len (l : List Letter) : (keys l).length = l.length := List.length_map _
@[simp] theorem data_len (l : List Letter) : (data l).length = l.length := List.length_map _

-- The index just past the prefix stands for an absent mark.
def loc (l : List Letter) : Option Coord → Nat
  | none => l.length
  | some c => (keys l).idxOf c

theorem loc_le (l : List Letter) (c : Option Coord) : loc l c ≤ l.length := by
  cases c with
  | none => exact Nat.le_refl _
  | some c => simpa only [keys_len, loc] using (List.idxOf_le_length (l := keys l) (a := c))

def advance (n i : Nat) (m : Prop) := if i < n ∨ m then i else n+1

theorem loc_next (l : List Letter) (x : Letter) (c : Option Coord) :
    loc (l ++ [x]) c = advance l.length (loc l c) (c = some x.1) := by
  cases c with
  | none => simp [loc, advance]
  | some c =>
    simp only [loc, show keys (l ++ [x]) = keys l ++ [x.1] by simp [keys]]
    rw [List.idxOf_append]
    have h : (keys l).idxOf c < l.length ↔ c ∈ keys l := by
      simpa only [keys_len] using (List.idxOf_lt_length_iff (l := keys l) (a := c))
    by_cases a : c ∈ keys l
    · simp [advance,h,a]
    have e : (keys l).idxOf c = l.length := Nat.le_antisymm
      (loc_le l (some c)) (Nat.le_of_not_lt (mt h.mp a))
    by_cases b : c = x.1
    · subst c; simp [advance,a,e]
    · simp [advance,a,e,List.idxOf_cons,b,Ne.symm b,Nat.add_comm]

theorem marked_at (cs : List Coord) (x : Coord) (k h : Nat) :
    h+k ∈ marks x.1 x.2 cs h ↔ cs[k]? = some x := by
  induction cs generalizing k h with
  | nil => simp [marks]
  | cons c cs ih =>
    have lower (j : Nat) (l : List Coord) (p : Nat) (hp : j < p) :
        j ∉ marks x.1 x.2 l p := by
      induction l generalizing p with
      | nil => simp [marks]
      | cons a l ih =>
        have := ih (p+1) (by omega)
        simp only [marks]
        split <;> simp [this, Nat.ne_of_lt hp]
    rcases c with ⟨b,j⟩
    rcases x with ⟨u,v⟩
    cases k with
    | zero =>
      have := lower h cs (h+1) (by omega)
      simp only [marks, Nat.add_zero, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq]
      split <;> simp_all
    | succ k =>
      rw [show h + k.succ = h+1+k by omega]
      simp only [marks, List.getElem?_cons_succ]
      split <;> simp [ih, show h+1+k ≠ h by omega]

-- One axis tracks the two row marks or the two column marks.
structure Axis where
  seen : Prop
  other : Prop
  first : Prop
  last : Prop
  earlier : Prop
  equal : Prop
  adjacent : Prop
  value : Bool

abbrev Bits := Prop × Prop × Prop × Prop × Prop × Prop × Prop × Bool
def Axis.bits (s : Axis) : Bits :=
  (s.seen,s.other,s.first,s.last,s.earlier,s.equal,s.adjacent,s.value)

instance : Packed Axis where
  size := Packed.size Bits
  enc s := Packed.enc s.bits
  small s := Packed.small _
  inj := by
    intro s t h
    have e : s.bits = t.bits := Packed.inj h
    cases s; cases t; simp [Axis.bits] at e; simp_all

def axis (n i a : Nat) (v : Bool) : Axis :=
  ⟨i<n, a<n, i=0, a+1=n, a<i, a=i, a+1=i, v⟩

def Axis.push (s : Axis) (m r : Prop) (b : Bool) : Axis :=
  let keep := s.seen ∨ m
  let next := s.other ∨ r
  ⟨keep, next, s.first ∧ keep, ¬s.other ∧ r,
   if keep then s.earlier else next,
   if keep then s.equal ∧ next else ¬next,
   if keep then s.adjacent else ¬s.other ∧ r,
   if s.seen then s.value else if m then b else false⟩

theorem push_axis (n i a : Nat) (hi : i ≤ n) (ha : a ≤ n)
    (m r : Prop) (v b : Bool) :
    (axis n i a v).push m r b = axis (n+1) (advance n i m) (advance n a r)
      (if i < n then v else if m then b else false) := by
  simp only [axis, Axis.push, advance, Axis.mk.injEq]
  by_cases hm : m <;> by_cases hr : r <;> by_cases h : i < n <;> by_cases g : a < n <;>
    simp [hm,hr,h,g] <;> omega

def snapshot (l : List Letter) (c d : Option Coord) : Axis :=
  axis l.length (loc l c) (loc l d) ((data l)[loc l c]?.getD false)

theorem snapshot_next (l : List Letter) (x : Letter) (c d : Option Coord) :
    snapshot (l ++ [x]) c d = (snapshot l c d).push (c = some x.1) (d = some x.1) x.2 := by
  unfold snapshot
  rw [push_axis _ _ _ (loc_le l c) (loc_le l d), loc_next, loc_next, List.length_append]
  simp only [show data (l ++ [x]) = data l ++ [x.2] by simp [data], List.length_singleton]
  by_cases h : loc l c < l.length
  · simp [advance,h,List.getElem?_append_left (show loc l c < (data l).length by simpa using h)]
  · have e := Nat.le_antisymm (loc_le l c) (Nat.le_of_not_lt h)
    simp only [advance,e,Nat.lt_irrefl,false_or,ite_false]
    by_cases m : c = some x.1
    · rw [ite_eq_left m, ite_eq_left m, List.getElem?_append_right (by simp)]
      simp
    · simp [m]

end
end Bridge
