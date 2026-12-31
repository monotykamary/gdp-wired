import Kernel

/-!
DagCert: DAG / lemma-indexed refutation certificates for `Kernel.lean`, with soundness proof.
Lean 4.37.1, core only; on top of `Kernel.lean` alone.

Instead of unfolding a CDCL resolution DAG into an exponentially large split `Tree`, a `DagCert`
stores a topologically ordered list of `DagNode`s checked in a single linear pass:
- a leaf (`leaf`, `leafAt`, or `leafSq`) specifies a nogood clause `lits : List (Row × Bool)`
  (a finite list of non-constant signed linear atoms) together with a `Kernel` leaf refutation
  valid at `root ++ lits`, proving `¬ PathHolds lits x` under any model of the goal and `root`;
- a resolution step (`res yes no pivot`) references strictly earlier nodes `yes < i` and `no < i`
  (making cycles and forward references structurally impossible) and a non-constant pivot `pivot`,
  checks `(pivot, true) ∈ C_yes` and `(pivot, false) ∈ C_no`, and derives the deduplicated resolvent
  `(C_yes \ {(pivot, true)}) ∪ (C_no \ {(pivot, false)})`.

`checkDagGoal` accepts when the table is well-formed (`wfTab`), every node replays cleanly, and the
final node derives the empty clause `[]`. `dag_sound` proves that an accepted goal has no satisfying
assignment over naturals and maps, relying only on Lean's standard axioms.
-/

namespace Kern
open Cert
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- A signed linear atom: `(l, true)` asserts `l ≤ 0`, `(l, false)` asserts `l ≥ 1` (`1 - l ≤ 0`). -/
abbrev DagLit := Row × Bool

/-- A nogood clause: literals that cannot all hold simultaneously under the goal and root path. -/
abbrev DagClause := List DagLit

/-- Equivalence of two signed linear atoms over the integers. -/
def sameLit (a b : DagLit) : Bool :=
  (same a.1 b.1 && a.2 == b.2) || (same a.1 (flip b.1) && a.2 == !b.2)

def hasLit (c : DagClause) (lit : DagLit) : Bool :=
  c.any (fun a => sameLit a lit)

def removeLit (c : DagClause) (lit : DagLit) : DagClause :=
  c.filter (fun a => !sameLit a lit)

def addUnique (acc : DagClause) : DagClause → DagClause
  | [] => acc
  | a :: as => if hasLit acc a then addUnique acc as else addUnique (a :: acc) as

def nonConstClause (c : DagClause) : Bool :=
  c.all (fun a => !allZero a.1.coefs)

/-- Strict resolution of two nogood clauses on a non-constant linear pivot `pivot`. -/
def resolveClause (cy cn : DagClause) (pivot : Row) : Option DagClause :=
  if allZero pivot.coefs then none
  else if hasLit cy (pivot, true) && hasLit cn (pivot, false) then
    some (addUnique (removeLit cy (pivot, true)) (removeLit cn (pivot, false)))
  else none

inductive DagNode where
  | leaf (lits : DagClause) (rows : List Row) (steps : List Step) (eqs : List (Nat × Nat)) (prods : List (Nat × Nat))
  | leafAt (lits : DagClause) (rows : List (Row × Src)) (steps : List Step) (eqs : List (Nat × Nat)) (prods : List (Nat × Nat))
  | leafSq (lits : DagClause) (rows : List (Row × Src)) (sqs : List Row) (steps : List Step) (eqs : List (Nat × Nat)) (prods : List (Nat × Nat))
  | res (yes no : Nat) (pivot : Row)

structure DagCert where
  nodes : List DagNode

/-- Single linear pass over `nodes`, keeping derived clauses newest-first (`node k` is at `n - 1 - k`). -/
def replayDag (tab : List VDef) (hyps : List C) (root : Path) :
    List DagNode → Nat → List DagClause → Option (List DagClause)
  | [], _, derived => some derived
  | .leaf lits rows steps eqs prods :: rest, n, derived =>
    if nonConstClause lits && leafOk tab (root ++ lits) hyps rows steps eqs prods then
      replayDag tab hyps root rest (n + 1) (lits :: derived)
    else none
  | .leafAt lits rows steps eqs prods :: rest, n, derived =>
    if nonConstClause lits && leafAtOk tab (root ++ lits) hyps rows steps eqs prods then
      replayDag tab hyps root rest (n + 1) (lits :: derived)
    else none
  | .leafSq lits rows sqs steps eqs prods :: rest, n, derived =>
    if nonConstClause lits && leafSqOk tab (root ++ lits) hyps rows sqs steps eqs prods then
      replayDag tab hyps root rest (n + 1) (lits :: derived)
    else none
  | .res yes no pivot :: rest, n, derived =>
    if yes < n ∧ no < n then
      match derived[n - 1 - yes]?, derived[n - 1 - no]? with
      | some cy, some cn =>
        match resolveClause cy cn pivot with
        | some cres => replayDag tab hyps root rest (n + 1) (cres :: derived)
        | none => none
      | _, _ => none
    else none

/-- Accepts when every node replays cleanly and the last node derives the empty clause `[]`. -/
def checkDag (tab : List VDef) (hyps : List C) (root : Path) (cert : DagCert) : Bool :=
  match replayDag tab hyps root cert.nodes 0 [] with
  | some (top :: _) => top.isEmpty
  | _ => false

/-- Top-level DAG certificate checker for a `Goal` from an empty root path. -/
def checkDagGoal (g : Goal) (cert : DagCert) : Bool :=
  wfTab 0 g.tab && checkDag g.tab g.hyps [] cert

/-! Soundness proofs -/

theorem addF_cancel : ∀ (a : List (Nat × Int)) (n : Nat), a.length ≤ n →
    addF n a (a.map (fun p => (p.1, (-1 : Int) * p.2))) = []
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | p :: as, n + 1, h => by
    simp only [List.map_cons, addF, Nat.lt_irrefl, ite_false]
    have hz : p.2 + (-1 : Int) * p.2 = 0 := by omega
    simp only [hz, ite_true]
    exact addF_cancel as n (by simp at h; omega)
  | _ :: _, 0, h => by simp at h

theorem same_refl (r : Row) : same r r = true := by
  simp only [same, lsub, ladd, lscale, scaleL]
  have hc : r.const + (-1 : Int) * r.const = 0 := by omega
  simp only [hc, beq_self_eq_true, Bool.and_true]
  have hne : (-1 : Int) ≠ 0 := by decide
  simp only [hne, ite_false, addL]
  rw [addF_cancel r.coefs (r.coefs.length + (r.coefs.map _).length) (by omega)]
  rfl

theorem sameLit_refl (a : DagLit) : sameLit a a = true := by
  simp only [sameLit, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact Or.inl ⟨same_refl a.1, trivial⟩

theorem sameLit_iff {a b : DagLit} (h : sameLit a b = true) (x : List Int) :
    (decide (eval a.1 x ≤ 0) = a.2) ↔ (decide (eval b.1 x ≤ 0) = b.2) := by
  simp only [sameLit, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hs, hv⟩ | ⟨hs, hv⟩
  · rw [same_eval hs x, hv]
  · rw [same_eval hs x, eval_flip, hv]
    cases hb : b.2 <;> by_cases hl : eval b.1 x ≤ 0 <;> simp [hl] <;> omega

theorem mem_addUnique_left : ∀ (bs acc : DagClause) {a : DagLit}, a ∈ acc → a ∈ addUnique acc bs
  | [], _, _, ha => ha
  | b :: bs, acc, a, ha => by
    simp only [addUnique]
    split
    · exact mem_addUnique_left bs acc ha
    · exact mem_addUnique_left bs (b :: acc) (List.mem_cons_of_mem _ ha)

theorem mem_addUnique_right : ∀ (bs acc : DagClause) {b : DagLit}, b ∈ bs →
    ∃ a ∈ addUnique acc bs, sameLit a b = true
  | [], _, _, hb => by simp at hb
  | c :: bs, acc, b, hb => by
    simp only [addUnique]
    rcases List.mem_cons.mp hb with hbc | hb'
    · subst hbc
      split
      · rename_i hhas
        simp only [hasLit, List.any_eq_true] at hhas
        obtain ⟨a, ha, hs⟩ := hhas
        exact ⟨a, mem_addUnique_left bs acc ha, hs⟩
      · exact ⟨b, mem_addUnique_left bs (b :: acc) List.mem_cons_self, sameLit_refl b⟩
    · split
      · exact mem_addUnique_right bs acc hb'
      · exact mem_addUnique_right bs (c :: acc) hb'

theorem pathHolds_append {p q : Path} {x : List Int} (hp : PathHolds p x) (hq : PathHolds q x) :
    PathHolds (p ++ q) x := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact hp a ha
  · exact hq a ha

theorem resolveClause_sound {cy cn cres : DagClause} {pivot : Row} {x : List Int}
    (hy : ¬ PathHolds cy x) (hn : ¬ PathHolds cn x)
    (hres : resolveClause cy cn pivot = some cres) : ¬ PathHolds cres x := by
  intro hC
  simp only [resolveClause] at hres
  split at hres
  · simp at hres
  · split at hres
    · simp only [Option.some.injEq] at hres
      subst hres
      by_cases hp : eval pivot x ≤ 0
      · apply hy
        intro a ha
        cases hs : sameLit a (pivot, true) with
        | true =>
          rw [sameLit_iff hs x]
          simp [hp]
        | false =>
          have hmem : a ∈ removeLit cy (pivot, true) := by
            simp only [removeLit, List.mem_filter, Bool.not_eq_true']
            exact ⟨ha, hs⟩
          exact hC a (mem_addUnique_left _ _ hmem)
      · apply hn
        intro b hb
        cases hs : sameLit b (pivot, false) with
        | true =>
          rw [sameLit_iff hs x]
          simp [hp]
        | false =>
          have hmem : b ∈ removeLit cn (pivot, false) := by
            simp only [removeLit, List.mem_filter, Bool.not_eq_true']
            exact ⟨hb, hs⟩
          obtain ⟨a, ha, hab⟩ := mem_addUnique_right _ _ hmem
          exact (sameLit_iff hab x).mp (hC a ha)
    · simp at hres

section
variable {tab : List VDef} {env : Nat → Nat} {maps : Nat → Nat → Nat} {x : List Int}

theorem replayDag_sound (hM : Model tab env maps x) {hyps : List C}
    (hH : ∀ c ∈ hyps, evalC env maps c = true) {root : Path} (hR : PathHolds root x) :
    ∀ (ns : List DagNode) (n : Nat) (derived out : List DagClause),
      (∀ cl ∈ derived, ¬ PathHolds cl x) →
      replayDag tab hyps root ns n derived = some out →
      ∀ cl ∈ out, ¬ PathHolds cl x
  | [], _, derived, out, hd, h => by
    simp only [replayDag, Option.some.injEq] at h
    exact h ▸ hd
  | .leaf lits rows steps eqs prods :: rest, n, derived, out, hd, h => by
    simp only [replayDag] at h
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true] at hok
      refine replayDag_sound hM hH hR rest (n + 1) (lits :: derived) out ?_ h
      intro cl hcl
      rcases List.mem_cons.mp hcl with rfl | hcl
      · intro hLits
        exact checkT_sound hM hH (.leaf rows steps eqs prods) (root ++ cl) (pathHolds_append hR hLits) hok.2
      · exact hd cl hcl
    · simp at h
  | .leafAt lits rows steps eqs prods :: rest, n, derived, out, hd, h => by
    simp only [replayDag] at h
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true] at hok
      refine replayDag_sound hM hH hR rest (n + 1) (lits :: derived) out ?_ h
      intro cl hcl
      rcases List.mem_cons.mp hcl with rfl | hcl
      · intro hLits
        exact checkT_sound hM hH (.leafAt rows steps eqs prods) (root ++ cl) (pathHolds_append hR hLits) hok.2
      · exact hd cl hcl
    · simp at h
  | .leafSq lits rows sqs steps eqs prods :: rest, n, derived, out, hd, h => by
    simp only [replayDag] at h
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true] at hok
      refine replayDag_sound hM hH hR rest (n + 1) (lits :: derived) out ?_ h
      intro cl hcl
      rcases List.mem_cons.mp hcl with rfl | hcl
      · intro hLits
        exact checkT_sound hM hH (.leafSq rows sqs steps eqs prods) (root ++ cl) (pathHolds_append hR hLits) hok.2
      · exact hd cl hcl
    · simp at h
  | .res yes no pivot :: rest, n, derived, out, hd, h => by
    simp only [replayDag] at h
    split at h
    · split at h
      · rename_i cy cn hcy hcn
        split at h
        · rename_i cres hcres
          refine replayDag_sound hM hH hR rest (n + 1) (cres :: derived) out ?_ h
          intro cl hcl
          rcases List.mem_cons.mp hcl with rfl | hcl
          · exact resolveClause_sound
              (hd cy (List.mem_of_getElem? hcy))
              (hd cn (List.mem_of_getElem? hcn))
              hcres
          · exact hd cl hcl
        · simp at h
      · simp at h
    · simp at h

theorem checkDag_sound (hM : Model tab env maps x) {hyps : List C}
    (hH : ∀ c ∈ hyps, evalC env maps c = true) {root : Path} (hR : PathHolds root x)
    (cert : DagCert) (h : checkDag tab hyps root cert = true) : False := by
  simp only [checkDag] at h
  split at h
  · rename_i top rest hrep
    have hall := replayDag_sound hM hH hR cert.nodes 0 [] (top :: rest) (by simp) hrep
    have htop := hall top List.mem_cons_self
    cases top with
    | nil => exact htop (by simp [PathHolds])
    | cons _ _ => simp at h
  · simp at h

end

/-- The DAG certificate checker is sound: an accepted goal's hypotheses hold for no naturals and no maps. -/
theorem dag_sound (g : Goal) (cert : DagCert) (h : checkDagGoal g cert = true)
    (env : Nat → Nat) (maps : Nat → Nat → Nat) :
    ¬ ∀ c ∈ g.hyps, evalC env maps c = true := by
  intro hH
  simp only [checkDagGoal, Bool.and_eq_true] at h
  have hv := build_valid env maps g.tab [] [] ⟨rfl, by simp, by simp⟩ (by simpa using h.1)
  simp only [List.nil_append] at hv
  exact checkDag_sound (model_of_valid hv) hH (by simp [PathHolds]) cert h.2

/-! Conformance & tamper tests verified by Lean's kernel (`decide +kernel`). -/

namespace DagCertTests

-- 2-stage shared-lemma diamond goal:
--   h0: a0 ≤ 0 ∨ b0 ≤ 0
--   h1: 1 ≤ a0 ∨ a1 ≤ 0 ∨ b1 ≤ 0
--   h2: 1 ≤ b0 ∨ a1 ≤ 0 ∨ b1 ≤ 0
--   h3: 1 ≤ a1 ∨ a2 ≤ 0 ∨ b2 ≤ 0
--   h4: 1 ≤ b1 ∨ a2 ≤ 0 ∨ b2 ≤ 0
--   h5: 1 ≤ a2
--   h6: 1 ≤ b2
private def a0 : E := .var 0
private def b0 : E := .var 1
private def a1 : E := .var 2
private def b1 : E := .var 3
private def a2 : E := .var 4
private def b2 : E := .var 5

private def pa0 : Row := sp [(0, 1)] 0
private def pb0 : Row := sp [(1, 1)] 0
private def pa1 : Row := sp [(2, 1)] 0
private def pb1 : Row := sp [(3, 1)] 0
private def pa2 : Row := sp [(4, 1)] 0
private def pb2 : Row := sp [(5, 1)] 0

private def diamondGoal : Goal := {
  tab := [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5]
  hyps := [
    .or (.le a0 (.const 0)) (.le b0 (.const 0)),
    .or (.le (.const 1) a0) (.or (.le a1 (.const 0)) (.le b1 (.const 0))),
    .or (.le (.const 1) b0) (.or (.le a1 (.const 0)) (.le b1 (.const 0))),
    .or (.le (.const 1) a1) (.or (.le a2 (.const 0)) (.le b2 (.const 0))),
    .or (.le (.const 1) b1) (.or (.le a2 (.const 0)) (.le b2 (.const 0))),
    .le (.const 1) a2,
    .le (.const 1) b2
  ]
}

private def directOne (lits : DagClause) : DagNode :=
  .leaf lits [lconst 1] [.input 0] [] []

private def diamondNodes : List DagNode := [
  -- 0: [a2 ≤ 0] refuted by a2 ≤ 0 and 1 - a2 ≤ 0
  .leaf [(pa2, true)] [pa2, sp [(4, -1)] 1] [.input 0, .input 1, .combine 0 1 1 1] [] [],
  -- 1: [b2 ≤ 0] refuted by b2 ≤ 0 and 1 - b2 ≤ 0
  .leaf [(pb2, true)] [pb2, sp [(5, -1)] 1] [.input 0, .input 1, .combine 0 1 1 1] [] [],
  -- 2: [a1 ≤ 0, a2 ≥ 1, b2 ≥ 1] falsifies h3 directly
  directOne [(pa1, true), (pa2, false), (pb2, false)],
  -- 3: [a1 ≤ 0, b2 ≥ 1]
  .res 0 2 pa2,
  -- 4: [a1 ≤ 0]  (shared lemma L_a1)
  .res 1 3 pb2,
  -- 5: [b1 ≤ 0, a2 ≥ 1, b2 ≥ 1] falsifies h4 directly
  directOne [(pb1, true), (pa2, false), (pb2, false)],
  -- 6: [b1 ≤ 0, b2 ≥ 1]  (reuses node 0)
  .res 0 5 pa2,
  -- 7: [b1 ≤ 0]  (shared lemma L_b1; reuses node 1)
  .res 1 6 pb2,
  -- 8: [a0 ≤ 0, a1 ≥ 1, b1 ≥ 1] falsifies h1 directly
  directOne [(pa0, true), (pa1, false), (pb1, false)],
  -- 9: [a0 ≤ 0, b1 ≥ 1]  (uses shared lemma 4)
  .res 4 8 pa1,
  -- 10: [a0 ≤ 0]  (uses shared lemma 7)
  .res 7 9 pb1,
  -- 11: [b0 ≤ 0, a1 ≥ 1, b1 ≥ 1] falsifies h2 directly
  directOne [(pb0, true), (pa1, false), (pb1, false)],
  -- 12: [b0 ≤ 0, b1 ≥ 1]  (reuses shared lemma 4)
  .res 4 11 pa1,
  -- 13: [b0 ≤ 0]  (reuses shared lemma 7)
  .res 7 12 pb1,
  -- 14: [a0 ≥ 1, b0 ≥ 1] falsifies h0 directly
  directOne [(pa0, false), (pb0, false)],
  -- 15: [b0 ≥ 1]
  .res 10 14 pa0,
  -- 16: []  (empty clause)
  .res 13 15 pb0
]

private def diamondCert : DagCert := ⟨diamondNodes⟩

-- 1. Valid shared-lemma diamond DAG accepts under Lean's kernel.
example : checkDagGoal diamondGoal diamondCert = true := by decide +kernel

-- 2. Valid single-leaf DAG (empty clause directly) accepts.
private def trivialGoal : Goal := {
  tab := [.var 0]
  hyps := [.le (.var 0) (.const 0), .le (.const 1) (.var 0)]
}
private def trivialCert : DagCert := ⟨[
  .leaf [] [sp [(0, 1)] 0, sp [(0, -1)] 1] [.input 0, .input 1, .combine 0 1 1 1] [] []
]⟩
example : checkDagGoal trivialGoal trivialCert = true := by decide +kernel

-- 3. Valid resolution where one parent uses `flip pivot` with opposite polarity (testing `sameLit`).
private def flippedPivotGoal : Goal := {
  tab := [.var 0]
  hyps := [.or (.le (.var 0) (.const 0)) (.le (.const 1) (.var 0)), .le (.const 2) (.const 1)]
}
private def flippedPivotCert : DagCert := ⟨[
  .leaf [(pa0, true)] [lconst 1] [.input 0] [] [],
  .leaf [(flip pa0, true)] [lconst 1] [.input 0] [] [],
  .res 0 1 pa0
]⟩
example : checkDagGoal flippedPivotGoal flippedPivotCert = true := by decide +kernel

-- Helper to replace node `idx` in `diamondNodes` for tamper tests.
private def replaceAt (idx : Nat) (nd : DagNode) (ns : List DagNode) : List DagNode :=
  ns.set idx nd

-- 4. Tamper: out-of-bounds parent index (`yes = 99`).
example : checkDagGoal diamondGoal ⟨replaceAt 16 (.res 99 15 pb0) diamondNodes⟩ = false := by decide +kernel

-- 5. Tamper: self-reference / cycle of length 1 (`yes = 16` at node 16).
example : checkDagGoal diamondGoal ⟨replaceAt 16 (.res 16 15 pb0) diamondNodes⟩ = false := by decide +kernel

-- 6. Tamper: forward reference (`no = 14` at node 9, referencing a later node).
example : checkDagGoal diamondGoal ⟨replaceAt 9 (.res 4 14 pa1) diamondNodes⟩ = false := by decide +kernel

-- 7. Tamper: wrong pivot atom (`pa0` instead of `pb0` at node 16).
example : checkDagGoal diamondGoal ⟨replaceAt 16 (.res 13 15 pa0) diamondNodes⟩ = false := by decide +kernel

-- 8. Tamper: negated/flipped pivot (`flip pb0` instead of `pb0` without swapping parents).
example : checkDagGoal diamondGoal ⟨replaceAt 16 (.res 13 15 (flip pb0)) diamondNodes⟩ = false := by decide +kernel

-- 9. Tamper: constant pivot (`lconst 0`).
example : checkDagGoal diamondGoal ⟨replaceAt 16 (.res 13 15 (lconst 0)) diamondNodes⟩ = false := by decide +kernel

-- 10. Tamper: swapped `yes` and `no` parents at node 16.
example : checkDagGoal diamondGoal ⟨replaceAt 16 (.res 15 13 pb0) diamondNodes⟩ = false := by decide +kernel

-- 11. Tamper: forged leaf (claiming row `1 ≤ 0` not implied by path/hyps at node 0).
example : checkDagGoal diamondGoal ⟨replaceAt 0 (directOne [(pa2, true)]) diamondNodes⟩ = false := by decide +kernel

-- 12. Tamper: forged leaf derivation (bad Cert step).
example : checkDagGoal diamondGoal ⟨replaceAt 0 (.leaf [(pa2, true)] [pa2, sp [(4, -1)] 1] [.input 0] [] []) diamondNodes⟩ = false := by decide +kernel

-- 13. Tamper: incomplete proof (truncated before empty clause; last node is non-empty `[b0 ≥ 1]`).
example : checkDagGoal diamondGoal ⟨diamondNodes.take 16⟩ = false := by decide +kernel

-- 14. Tamper: empty node list.
example : checkDagGoal diamondGoal ⟨[]⟩ = false := by decide +kernel

-- 15. Tamper: constant literal smuggled into leaf `lits`.
example : checkDagGoal trivialGoal ⟨[
  .leaf [(lconst 1, true)] [lconst 1] [.input 0] [] []
]⟩ = false := by decide +kernel

-- 16. Tamper: tautological resolvent (opposite polarities on non-pivot `b0`) cannot collapse to empty.
private def satGoal : Goal := {
  tab := [.var 0, .var 1]
  hyps := [.le (.var 0) (.const 5)]
}
private def tautAttemptCert : DagCert := ⟨[
  -- Node 0: [(pa0, true), (pb0, true), (pb0, false)] (tautological leaf)
  .leaf [(pa0, true), (pb0, true), (pb0, false)] [pb0, flip pb0] [.input 0, .input 1, .combine 0 1 1 1] [] [],
  -- Node 1: [(pa0, false), (pb0, false), (pb0, true)] (tautological leaf)
  .leaf [(pa0, false), (pb0, false), (pb0, true)] [pb0, flip pb0] [.input 0, .input 1, .combine 0 1 1 1] [] [],
  -- Resolving on pa0 leaves BOTH (pb0, true) and (pb0, false), never empty!
  .res 0 1 pa0
]⟩
example : checkDagGoal satGoal tautAttemptCert = false := by decide +kernel

end DagCertTests

end Kern

#print axioms Kern.resolveClause_sound
#print axioms Kern.checkDag_sound
#print axioms Kern.dag_sound
