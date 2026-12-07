import Lean

inductive Reach (E : Nat → Nat → Prop) : Nat → Nat → Prop
  | refl (v) : Reach E v v
  | step {u v w} : E u v → Reach E v w → Reach E u w

theorem reach_join {E : Nat → Nat → Prop} {u v w : Nat} :
    Reach E u v → Reach E v w → Reach E u w := by
  intro p q
  induction p with
  | refl => exact q
  | step h _ ih => exact Reach.step h (ih q)

theorem replacement_preserves {A B : Nat → Nat → Prop}
    (replace : ∀ u v, A u v → Reach B u v) {u v : Nat} :
    Reach A u v → Reach B u v := by
  intro p
  induction p with
  | refl => exact Reach.refl _
  | step h _ ih => exact reach_join (replace _ _ h) ih

-- When the active parent queries this target, a later child could not
-- already have thrown it away before being reused at that parent.
theorem alive_in_child {first parent child : Nat}
    (live : first ≤ parent) (edge : parent < child) : first < child :=
  Nat.lt_of_le_of_lt live edge

theorem projected_union (live a b : Bool) :
    (live && (a || b)) = ((live && a) || (live && b)) := by
  cases live <;> cases a <;> cases b <;> rfl

theorem reach_respects_order {E : Nat → Nat → Prop}
    (ordered : ∀ a b, E a b → a < b) {u v : Nat} :
    Reach E u v → u ≤ v := by
  intro p
  induction p with
  | refl => exact Nat.le_refl _
  | step e _ ih => exact Nat.le_trans (Nat.le_of_lt (ordered _ _ e)) ih

-- A later sibling cannot connect backward to a first neighbor.
theorem cannot_have_later_witness {E : Nat → Nat → Prop}
    (ordered : ∀ a b, E a b → a < b) {first other : Nat}
    (later : first < other) : ¬ Reach E other first := by
  intro p
  exact Nat.not_lt_of_ge (reach_respects_order ordered p) later

#print axioms replacement_preserves
#print axioms alive_in_child
#print axioms projected_union
#print axioms cannot_have_later_witness

-- Any path of at least two edges meets a first neighbor before
-- (or at the same vertex as) its final in-neighbor.
theorem endpoints_bound {lo start finish hi : Nat}
    (first : lo ≤ start) (middle : start ≤ finish) (last : finish ≤ hi) :
    lo ≤ hi := Nat.le_trans first (Nat.le_trans middle last)

theorem equal_endpoints_force_two_edge_witness {E : Nat → Nat → Prop}
    {u v lo hi : Nat} (out : E u lo) (inp : E hi v) (equal : lo = hi) :
    Reach E u v := by
  rw [← equal] at inp
  exact Reach.step out (Reach.step inp (Reach.refl v))

#print axioms endpoints_bound
#print axioms equal_endpoints_force_two_edge_witness

-- If no alternate path exists in the original graph, every reachability-
-- preserving subgraph must retain the direct edge.
theorem necessary_edge {E F : Nat → Nat → Prop}
    (subset : ∀ a b, F a b → E a b)
    {u v : Nat} (strict : u < v)
    (none_alternate : ∀ w, w ≠ v → E u w → ¬ Reach E w v)
    (path : Reach F u v) : F u v := by
  cases path with
  | refl => exact False.elim (Nat.lt_irrefl _ strict)
  | @step _ w _ first tail =>
    by_cases h : w = v
    · simpa [h] using first
    · have lifted : Reach E w v :=
        replacement_preserves (fun a b e => Reach.step (subset a b e) (Reach.refl b)) tail
      exact False.elim (none_alternate w h (subset u w first) lifted)

#print axioms necessary_edge
