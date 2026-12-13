import Axis
import Grid
import Square

namespace Bridge
open Words
noncomputable section
open scoped Classical

theorem chunk_spec (i : Nat) (w : List Bool) (j : Nat) :
    data (chunk i w j) = w ∧ (keys (chunk i w j)).Nodup ∧
    ∀ c ∈ keys (chunk i w j), c.1 = i ∧ j ≤ c.2 := by
  induction w generalizing j with
  | nil => simp [chunk, data, keys]
  | cons b w ih =>
    obtain ⟨e,nd,all⟩ := ih (j+1)
    have ne : (i,j) ∉ keys (chunk i w (j+1)) := fun h => Nat.not_succ_le_self j (all _ h).2
    simp only [chunk, show ∀ x : Letter, ∀ l, data (x::l) = x.2 :: data l from fun _ _ => rfl,
      show ∀ x : Letter, ∀ l, keys (x::l) = x.1 :: keys l from fun _ _ => rfl,
      List.nodup_cons, List.mem_cons, e]
    refine ⟨trivial, ⟨ne,nd⟩, ?_⟩
    rintro c (rfl|h)
    · exact ⟨rfl, Nat.le_refl _⟩
    · exact ⟨(all c h).1,Nat.le_of_lt (all c h).2⟩

theorem tape_spec (w : List (List Bool)) (i : Nat) :
    data (tape w i) = w.flatten ∧ (keys (tape w i)).Nodup ∧
    ∀ c ∈ keys (tape w i), i ≤ c.1 := by
  induction w generalizing i with
  | nil => simp [tape, keys, data]
  | cons b w ih =>
    obtain ⟨e,nd,all⟩ := ih (i+1)
    obtain ⟨f,nc,ac⟩ := chunk_spec i b 0
    simp only [tape, show ∀ x y, data (x++y) = data x ++ data y from
      fun x y => List.map_append, show ∀ x y, keys (x++y) = keys x ++ keys y from
      fun x y => List.map_append, List.nodup_append, List.mem_append, e,f,List.flatten_cons]
    refine ⟨trivial, ⟨nc,nd,?_⟩, ?_⟩
    · rintro c h _ k rfl
      have := all c k
      have := (ac c h).1
      omega
    · rintro c (h|k)
      · have := (ac c h).1; omega
      · exact Nat.le_of_lt (all c k)

theorem copies_len (w : List Bool) (k : Nat) : (Square.copies w k).length = k*w.length := by
  induction k with
  | zero => simp [Square.copies]
  | succ k ih => simp [Square.copies,ih,Nat.succ_mul,Nat.add_comm]

theorem copies_get (w : List Bool) {i j k : Nat} (hi : i < k) (hj : j < w.length) :
    (Square.copies w k)[i*w.length+j]? = w[j]? := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [Square.copies]
    cases i with
    | zero => simpa using (List.getElem?_append_left (l₂ := Square.copies w k) hj)
    | succ i =>
      rw [Nat.succ_mul, List.getElem?_append_right (by omega),
        show i*w.length+w.length+j-w.length = i*w.length+j by omega]
      exact ih (by omega)

def output (l : List Letter) := Square.copies (data l) l.length
theorem output_len (l : List Letter) : (output l).length = l.length*l.length := by
  simp [output, copies_len]

def origin (s : Slot 2) := s.tag = 0 ∧ s.coords.length = 0
def pair (s : Slot 2) := s.tag = 1 ∧ s.coords.length = 2
def row (l : List Letter) (s : Slot 2) := loc l s.coords[0]?
def col (l : List Letter) (s : Slot 2) := loc l s.coords[1]?
def good (l : List Letter) (s : Slot 2) :=
  pair s ∧ row l s < l.length ∧ col l s < l.length

def rank (l : List Letter) (s : Slot 2) : Option Nat :=
  if origin s then some 0 else if good l s then some (row l s*l.length + col l s + 1) else none

theorem exclusive {l : List Letter} {s : Slot 2} (h : good l s) : ¬origin s := by
  have := h.1.1
  unfold origin
  omega

theorem rank_zero (l : List Letter) (s : Slot 2) : rank l s = some 0 ↔ origin s := by
  unfold rank
  split <;> simp_all

theorem rank_succ (l : List Letter) (s : Slot 2) (k : Nat) :
    rank l s = some (k+1) ↔ good l s ∧ row l s*l.length+col l s = k := by
  by_cases h : good l s
  · simp [rank,exclusive h,h]
  · unfold rank; split <;> simp [h]

def slot (x y : Coord) : Slot 2 := ⟨1,[x,y],by simp⟩

theorem recover (l : List Letter) (s : Slot 2) (h : good l s) :
    s = slot ((keys l)[row l s]'(by simpa using h.2.1)) ((keys l)[col l s]'(by simpa using h.2.2)) := by
  rcases s with ⟨tag,cs,ar⟩
  have ht : tag = 1 := h.1.1
  have hl : cs.length = 2 := h.1.2
  subst tag
  have ex : ∃ x y, cs = [x,y] := by
    match cs with
    | [x,y] => exact ⟨x,y,rfl⟩
    | [] | [_] | _::_::_::_ => simp at hl
  obtain ⟨x,y,rfl⟩ := ex
  simp [slot,row,col,loc,List.getElem_idxOf]

def view (l : List Letter) (nd : (keys l).Nodup) : View Bool 2 where
  word := output l
  rank := rank l
  valid := by
    intro s k h
    rw [output_len]
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨hs,rfl⟩ := (rank_succ _ _ _).mp h
      exact Grid.bound hs.2.1 hs.2.2
  exact_pos := by
    intro k hk
    rw [output_len] at hk
    cases k with
    | zero =>
      refine ⟨⟨0,[],by decide⟩,(rank_zero _ _).mpr ⟨rfl,rfl⟩,?_⟩
      rintro ⟨tag,cs,ar⟩ h
      have e := (rank_zero _ _).mp h
      simp [origin] at e
      simp [e]
    | succ k =>
      obtain ⟨i,j,hi,hj,rfl⟩ := Grid.split (show k < l.length*l.length from hk)
      have u : i < (keys l).length := by simpa using hi
      have v : j < (keys l).length := by simpa using hj
      refine ⟨slot (keys l)[i] (keys l)[j],(rank_succ _ _ _).mpr ?_,?_⟩
      · simp [good,pair,row,col,slot,loc,nd.idxOf_getElem,hi,hj]
      · intro s h
        obtain ⟨hs,e⟩ := (rank_succ _ _ _).mp h
        obtain ⟨a,b⟩ := Grid.inj hj hs.2.2 e
        exact (recover l s hs).trans (by simp [a,b])
end
end Bridge
