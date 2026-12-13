import Square

namespace Pipeline

inductive Base where
  | square
  | reverseCopy

inductive Op where
  | id
  | not
  | zero
  | one
  | reverse

abbrev Word := List Bool
abbrev Program := Base × List Op

def initial : Base → Word → Word
  | .square, w => w.flatMap (fun _ => w)
  | .reverseCopy, w => (w.flatMap (fun _ => w.reverse)).reverse

def step (w : Word) : Op → Word
  | .id => w
  | .not => w.map Bool.not
  | .zero => w.map (fun _ => false)
  | .one => w.map (fun _ => true)
  | .reverse => w.reverse

def run (p : Program) (w : Word) := p.2.foldl step (initial p.1 w)

-- Every pipeline is a pointwise map with one optional reversal.
def form (r : Bool) (f : Bool → Bool) (w : Word) :=
  let xs := initial .square w
  (if r then xs.reverse else xs).map f

theorem normal (p : Program) : ∃ r f, ∀ w, run p w = form r f w := by
  obtain ⟨b,ops⟩ := p
  have aux (ops : List Op) (r : Bool) (f : Bool → Bool) :
      ∃ s g, ∀ w, ops.foldl step (form r f w) = form s g w := by
    induction ops generalizing r f with
    | nil => exact ⟨r,f,fun _ => rfl⟩
    | cons a ops ih =>
      cases a with
      | id => exact ih r f
      | not => simpa [step,form,List.map_map] using ih r (Bool.not ∘ f)
      | zero => simpa [step,form,List.map_map,Function.comp_def] using ih r (fun _ => false)
      | one => simpa [step,form,List.map_map,Function.comp_def] using ih r (fun _ => true)
      | reverse =>
        cases r
        · simpa [step,form] using ih true f
        · simpa [step,form] using ih false f
  have e (w : Word) : initial b w = form false id w := by
    cases b <;> simp [initial,form,Square.square]
  simpa only [run,e] using aux ops false id

def Probes (p q : Program) : Prop :=
  run p [false] = run q [false] ∧ run p [true] = run q [true] ∧
  run p [false,true] = run q [false,true]

theorem constant_reverse (c : Bool) (xs : Word) :
    xs.reverse.map (fun _ => c) = xs.map (fun _ => c) := by
  have e (ys : Word) : ys.map (fun _ => c) = List.replicate ys.length c := by
    induction ys with
    | nil => rfl
    | cons a ys ih => simp [List.replicate_succ, ih]
  rw [e,e xs,List.length_reverse]

theorem complete (p q : Program) : Probes p q ↔ ∀ w, run p w = run q w := by
  refine ⟨?_, fun h => ⟨h _,h _,h _⟩⟩
  obtain ⟨r,f,hp⟩ := normal p
  obtain ⟨s,g,hq⟩ := normal q
  unfold Probes
  simp only [hp,hq]
  rintro ⟨a,b,c⟩
  have eq : f = g := by
    cases r <;> cases s <;>
      exact funext (fun x => by cases x; exact (List.cons.inj a).1; exact (List.cons.inj b).1)
  subst g
  intro w
  by_cases rs : r = s
  · rw [rs]
  have e : f false = f true := by
    cases r <;> cases s
    · contradiction
    · exact (List.cons.inj c).1
    · exact (List.cons.inj c).1.symm
    · contradiction
  have k : f = fun _ => f true := funext fun x => by cases x; exact e; rfl
  rw [k]
  cases r <;> cases s
  · rfl
  · exact (constant_reverse _ _).symm
  · exact constant_reverse _ _
  · rfl

#print axioms complete
end Pipeline
