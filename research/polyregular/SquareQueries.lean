import SquareView

namespace Bridge
open Words
noncomputable section
open scoped Classical

abbrev Flags := Bool × Prop × Prop × Prop × Prop
abbrev State := Flags × Axis × Axis

def flags : List Nat → Flags
  | [a,b] => (true, a=0 ∧ b=0, a=1 ∧ b=2, False, False)
  | [a,b,c,d] => (false, a=0 ∧ b=0, a=1 ∧ b=2, c=0 ∧ d=0, c=1 ∧ d=2)
  | _ => (false,False,False,False,False)

def state (f : Flags) (cs : List Coord) (l : List Letter) : State :=
  (f,snapshot l cs[0]? cs[2]?,snapshot l cs[1]? cs[3]?)

def start (ts : List Nat) : State := state (flags ts) [] []
def step (s : State) (b : Bool) (ms : List Nat) : State :=
  (s.1,s.2.1.push (0 ∈ ms) (2 ∈ ms) b,s.2.2.push (1 ∈ ms) (3 ∈ ms) b)

def labelIf (p : Prop) (b : Bool) : Option Bool := if p then some b else none

def finish (s : State) : Answer Bool :=
  let (⟨single,o,p,z,q⟩,x,y) := s
  let live := p ∧ x.seen ∧ y.seen
  let other := q ∧ x.other ∧ y.other
  if single then (o ∨ live, labelIf live y.value, False)
  else if z then (¬live ∨ (x.first ∧ y.first), none, live)
  else if live ∧ other then
    ((x.equal ∧ y.adjacent) ∨ (x.adjacent ∧ y.last ∧ y.first),
      none, x.earlier ∨ (x.equal ∧ y.earlier))
  else (False,none,False)

theorem state_next (f : Flags) (cs : List Coord) (l : List Letter) (x : Letter) :
    tick step cs (state f cs l) x = state f cs (l ++ [x]) := by
  have h (k : Nat) : (k ∈ marks x.1.1 x.1.2 cs 0) = (cs[k]? = some x.1) :=
    propext (by simpa using marked_at cs x.1 k 0)
  simp only [tick,step,state,snapshot_next,h]

theorem run_state (f : Flags) (cs : List Coord) (l r : List Letter) :
    r.foldl (tick step cs) (state f cs l) = state f cs (l ++ r) := by
  induction r generalizing l with
  | nil => simp
  | cons x r ih => rw [List.foldl_cons, state_next, ih]; simp

def machine := reader start step finish

theorem read_state (w : List (List Bool)) (t : Test 2) :
    machine.read w t = finish (state (flags t.tags) t.coords (tape w 0)) := by
  rw [machine,read_fold]
  have empty : start t.tags = state (flags t.tags) t.coords [] := by
    have h (c : Option Coord) : loc [] c = 0 := by cases c <;> rfl
    simp [start,state,snapshot,h]
  rw [empty,run_state,List.nil_append]

variable (l : List Letter) (nd : (keys l).Nodup)

theorem one (s : Slot 2) :
    finish (state (flags (Test.one s).tags) (Test.one s).coords l) =
    (Test.one s).observe (view l nd) := by
  change _ = (rank l s ≠ none,look (output l) ((rank l s).getD 0),False)
  simp only [Test.tags,Test.coords,flags,finish,state,snapshot,axis,ite_true]
  change (origin s ∨ good l s, labelIf (good l s) ((data l)[col l s]?.getD false), False) = _
  unfold labelIf
  by_cases h : good l s
  · have hi := h.2.1
    have hj : col l s < (data l).length := by simpa using h.2.2
    have e : (output l)[row l s*l.length+col l s]? = (data l)[col l s]? := by
      simpa [output] using copies_get (data l) hi hj
    simp [rank,h,exclusive h,look,e,List.getElem?_eq_getElem hj]
  · by_cases o : origin s <;> simp [rank,h,o,look]

def answer (l : List Letter) (s t : Slot 2) : Answer Bool :=
  if origin t then
    (¬good l s ∨ (row l s = 0 ∧ col l s = 0),none,good l s)
  else if good l s ∧ good l t then
    ((row l t = row l s ∧ col l t+1 = col l s) ∨
      (row l t+1 = row l s ∧ col l t+1 = l.length ∧ col l s = 0),none,
      row l t < row l s ∨ (row l t = row l s ∧ col l t < col l s))
  else (False,none,False)

theorem two_finish (s t : Slot 2) :
    finish (state (flags (Test.two s t).tags) (Test.two s t).coords l) = answer l s t := by
  by_cases hs : pair s
  · have len := hs.2
    have h0 := List.getElem?_append_left (l₂ := t.coords) (show 0 < s.coords.length by omega)
    have h1 := List.getElem?_append_left (l₂ := t.coords) (show 1 < s.coords.length by omega)
    have h2 := List.getElem?_append_right (l₂ := t.coords) (show s.coords.length ≤ 2 by omega)
    have h3 := List.getElem?_append_right (l₂ := t.coords) (show s.coords.length ≤ 3 by omega)
    simp only [Test.tags,Test.coords,flags,finish,state,snapshot,axis,Bool.false_eq_true,ite_false,h0,h1,h2,h3,
      answer,origin,good,pair,row,col,len]
    <;> rfl
  · simp [Test.tags,Test.coords,flags,finish,state,snapshot,axis,answer,origin,good,
      show ¬(s.tag = 1 ∧ s.coords.length = 2) from hs,hs]

theorem two_observe (s t : Slot 2) :
    answer l s t = (Test.two s t).observe (view l nd) := by
  change _ = (rank l t = some ((rank l s).getD 0 - 1), none,
    rank l t ≠ none ∧ (rank l t).getD 0 < (rank l s).getD 0)
  by_cases hs : good l s
  · by_cases ot : origin t
    · simp [answer,ot,rank,hs,exclusive hs]
      exact (Grid.zero hs.2.2).symm.trans eq_comm
    · by_cases ht : good l t
      · simp only [answer,rank,ot,hs,ht,exclusive hs,ite_false,ite_true,true_and,
          Option.getD_some,Nat.add_sub_cancel,Option.some.injEq,Prod.mk.injEq]
        simp [Grid.adj hs.2.2 ht.2.2,Grid.lt hs.2.2 ht.2.2]
      · simp [answer,rank,ot,ht,hs,exclusive hs]
  · have e : (rank l s).getD 0 = 0 := by unfold rank; split <;> simp
    rw [e]
    simp [answer,hs,rank_zero]
    split <;> simp_all

theorem marked (w : List (List Bool)) (t : Test 2) :
    machine.read w t = t.observe (view (tape w 0) (tape_spec w 0).2.1) := by
  rw [read_state]
  cases t with
  | one s => exact one _ _ s
  | two s t => exact (two_finish _ s t).trans (two_observe _ _ s t)
end
end Bridge
