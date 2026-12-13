import Pipeline

namespace Pipeline

def source (before : List Op) (base : Base) (after : List Op) (w : Word) : Word :=
  after.foldl step (initial base (before.foldl step w))

theorem map_copies {α β : Type} (f : α → β) (w : List α) (n : Nat) :
    (Square.copies w n).map f = Square.copies (w.map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Square.copies, List.map_append, ih]

theorem square_map {α β : Type} (f : α → β) (w : List α) :
    (w.map f).flatMap (fun _ => w.map f) = (w.flatMap (fun _ => w)).map f := by
  rw [Square.expand, Square.expand, List.length_map, map_copies]

theorem square_reverse {α : Type} (w : List α) :
    w.reverse.flatMap (fun _ => w.reverse) = (w.flatMap (fun _ => w)).reverse := by
  rw [Square.expand, Square.expand, List.length_reverse]
  rw [← Square.reverseCopies w.reverse w.length, List.reverse_reverse]

theorem initial_eq_square (base : Base) (w : Word) :
    initial base w = w.flatMap (fun _ => w) := by
  cases base with
  | square => rfl
  | reverseCopy => exact (Square.square w).symm

theorem initial_step (base : Base) (w : Word) (op : Op) :
    initial base (step w op) = step (initial base w) op := by
  rw [initial_eq_square, initial_eq_square]
  cases op with
  | id => rfl
  | not => exact square_map Bool.not w
  | zero => exact square_map (fun _ => false) w
  | one => exact square_map (fun _ => true) w
  | reverse => exact square_reverse w

theorem lower (before : List Op) (base : Base) (after : List Op) (w : Word) :
  source before base after w = run (base, before ++ after) w := by
  induction before generalizing w with
  | nil => rfl
  | cons op ops ih =>
    calc
      source (op :: ops) base after w
        = source ops base after (step w op) := rfl
      _ = run (base, ops ++ after) (step w op) := ih (step w op)
      _ = (ops ++ after).foldl step (initial base (step w op)) := rfl
      _ = (ops ++ after).foldl step (step (initial base w) op) := by rw [initial_step]
      _ = run (base, (op :: ops) ++ after) w := rfl

#print axioms lower
end Pipeline
