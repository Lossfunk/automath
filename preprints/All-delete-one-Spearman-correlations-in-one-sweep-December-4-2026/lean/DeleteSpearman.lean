import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators
open Finset
set_option linter.unusedSectionVars false

namespace DeleteSpearman

variable {I : Type*} [DecidableEq I]

def cmp (u v : ℤ) : ℤ := if u < v then 1 else if v < u then -1 else 0

@[simp] theorem cmp_self (u : ℤ) : cmp u u = 0 := by simp [cmp]

def score (s : Finset I) (x : I → ℤ) (i : I) : ℤ :=
  ∑ k ∈ s, cmp (x k) (x i)

theorem midrank (s : Finset I) (x : I → ℤ) (i : I) :
    score s x i =
    2 * (∑ k ∈ s, if x k < x i then (1 : ℤ) else 0) +
    (∑ k ∈ s, if x k = x i then (1 : ℤ) else 0) -
    (∑ _k ∈ s, (1 : ℤ)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rcases lt_trichotomy (x k) (x i) with h | h | h
  · simp [cmp, h, ne_of_lt h]
  · simp [cmp, h]
  · simp [cmp, h, not_lt_of_ge h.le, ne_of_gt h]

theorem deletion (s : Finset I) (x : I → ℤ) (j i : I) (hj : j ∈ s) :
    score (s.erase j) x i = score s x i - cmp (x j) (x i) := by
  unfold score
  have h := Finset.sum_erase_add s (fun k => cmp (x k) (x i)) hj
  change (∑ k ∈ s.erase j, cmp (x k) (x i)) + cmp (x j) (x i) = (∑ k ∈ s, cmp (x k) (x i)) at h
  omega

def moment (s : Finset I) (a b : I → ℤ) : ℤ := ∑ i ∈ s, a i * b i

theorem signed_prefix (s : Finset I) (w x : I → ℤ) (j : I) :
    moment s w (fun i => cmp (x j) (x i)) =
    (∑ i ∈ s, if x j < x i then w i else 0) -
    (∑ i ∈ s, if x i < x j then w i else 0) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy (x j) (x i) with h | h | h
  · simp [cmp, h, not_lt_of_ge h.le]
  · simp [cmp, h]
  · simp [cmp, h, not_lt_of_ge h.le]

def quadrant (s : Finset I) (p q : I → Prop) [DecidablePred p] [DecidablePred q] : ℤ :=
  ∑ i ∈ s, if p i ∧ q i then 1 else 0

theorem signed_quadrants (s : Finset I) (x y : I → ℤ) (j : I) :
    moment s (fun i => cmp (x j) (x i)) (fun i => cmp (y j) (y i)) =
      (quadrant s (fun i => x i < x j) (fun i => y i < y j) -
       quadrant s (fun i => x i < x j) (fun i => y j < y i)) +
      (quadrant s (fun i => x j < x i) (fun i => y j < y i) -
       quadrant s (fun i => x j < x i) (fun i => y i < y j)) := by
  unfold quadrant
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold cmp
  dsimp only
  split_ifs <;> omega

theorem strict_block (s old : Finset I) (x y : I → ℤ) (z u : ℤ)
    (h : ∀ i ∈ s, i ∈ old ↔ x i < z) :
    quadrant s (fun i => x i < z) (fun i => y i < u) =
    quadrant s (fun i => i ∈ old) (fun i => y i < u) := by
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hx : x i < z
  · simp [hx, (h i hi).2 hx]
  · have ho : i ∉ old := fun ho => hx ((h i hi).1 ho)
    simp [hx, ho]

theorem all_moments (s : Finset I) (x y : I → ℤ) (j : I) (hj : j ∈ s) :
    moment (s.erase j) (score (s.erase j) x) (score (s.erase j) y) =
      moment s (score s x) (score s y) - score s x j * score s y j -
      moment s (score s x) (fun i => cmp (y j) (y i)) -
      moment s (score s y) (fun i => cmp (x j) (x i)) +
      moment s (fun i => cmp (x j) (x i)) (fun i => cmp (y j) (y i)) := by
  simp only [moment, deletion s x j _ hj, deletion s y j _ hj]
  have e := Finset.sum_erase_add s
    (fun i => (score s x i - cmp (x j) (x i)) * (score s y i - cmp (y j) (y i))) hj
  have h : (∑ i ∈ s, (score s x i - cmp (x j) (x i)) * (score s y i - cmp (y j) (y i))) =
    (∑ i ∈ s, (score s x i * score s y i - score s x i * cmp (y j) (y i) -
        score s y i * cmp (x j) (x i) + cmp (x j) (x i) * cmp (y j) (y i))) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  dsimp only at e
  rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at e
  simp only [cmp_self, sub_zero] at e
  linarith

theorem unequal_count (s : Finset I) (x : I → ℤ) (j : I) :
    moment s (fun i => cmp (x j) (x i)) (fun i => cmp (x j) (x i)) =
      (∑ _i ∈ s, (1 : ℤ)) - (∑ i ∈ s, if x j = x i then (1 : ℤ) else 0) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold cmp
  dsimp only
  split_ifs <;> first | decide | omega

theorem square_moment (s : Finset I) (x : I → ℤ) (j : I) (hj : j ∈ s) :
    moment (s.erase j) (score (s.erase j) x) (score (s.erase j) x) =
      moment s (score s x) (score s x) - score s x j ^ 2 -
      2 * moment s (score s x) (fun i => cmp (x j) (x i)) +
      (∑ _i ∈ s, (1 : ℤ)) - (∑ i ∈ s, if x j = x i then (1 : ℤ) else 0) := by
  rw [all_moments _ _ _ _ hj, unequal_count]
  ring

theorem one_sweep (s : Finset I) (x y : I → ℤ) (j : I) :
    moment s (fun i => cmp (x j) (x i)) (fun i => cmp (y j) (y i)) =
      (∑ i ∈ s, cmp (y j) (y i)) -
      (∑ i ∈ s, if x i = x j then cmp (y j) (y i) else 0) -
      2 * (∑ i ∈ s, if x i < x j then cmp (y j) (y i) else 0) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  unfold cmp
  split_ifs <;> omega

#print axioms midrank
#print axioms all_moments
#print axioms signed_prefix
#print axioms signed_quadrants
#print axioms strict_block
#print axioms square_moment
#print axioms one_sweep
end DeleteSpearman

