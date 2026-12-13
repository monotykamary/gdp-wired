-- Direct specification check. This needs no finite horizon.
namespace Square

def copies {α : Type} (w : List α) : Nat → List α
  | 0 => []
  | n+1 => w ++ copies w n

theorem move {α : Type} (w : List α) (n : Nat) :
    copies w n ++ w = w ++ copies w n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp only [copies, List.append_assoc, ih]

theorem reverseCopies {α : Type} (w : List α) (n : Nat) :
    (copies w.reverse n).reverse = copies w n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [copies, List.reverse_append, ih, List.reverse_reverse, move]

theorem expand {α : Type} (xs w : List α) :
    xs.flatMap (fun _ => w) = copies w xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.length_cons, copies, ih]

theorem square {α : Type} (w : List α) :
    w.flatMap (fun _ => w) = (w.flatMap (fun _ => w.reverse)).reverse := by
  rw [expand, expand, reverseCopies]

#print axioms square
end Square
