import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace FractionalSplits.Randomized
open scoped BigOperators

lemma prefix_split_le (a : ℕ → ℝ) (hm : Monotone a) (n k : ℕ) :
    (∑ r ∈ Finset.range n, a r) + (∑ r ∈ Finset.range k, a r) ≤
        ∑ r ∈ Finset.range (n+k), a r := by
  rw [Finset.sum_range_add]
  gcongr with r _
  exact hm (Nat.le_add_left _ _)

/-- Grouping suffix-rank increments into different labels cannot increase the
sum of an increasing rank weight, compared with one label of the whole mass. -/
theorem prefix_label_budget {I : Type*} [DecidableEq I]
    (K : Finset I) (f : I → ℕ) (a : ℕ → ℝ) (hm : Monotone a) :
    (∑ i ∈ K, ∑ r ∈ Finset.range (f i), a r) ≤
        ∑ r ∈ Finset.range (∑ i ∈ K, f i), a r := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert i K h hi =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (add_le_add_left hi _).trans (prefix_split_le a hm _ _)

noncomputable def rankWeight (m r : ℕ) : ℝ := 1/((max 1 (m-r) : ℕ):ℝ)

theorem rankWeight_monotone (m : ℕ) : Monotone (rankWeight m) := by
  intro a b h
  unfold rankWeight
  apply one_div_le_one_div_of_le
  · exact_mod_cast (show 0 < max 1 (m-b) by omega)
  · exact_mod_cast (max_le_max_left 1 (Nat.sub_le_sub_left h m))

theorem rankWeight_full_budget (m : ℕ) :
    (∑ r ∈ Finset.range m, rankWeight m r) ≤ 1 + Real.log m := by
  have hh := harmonic_le_one_add_log m
  rw [harmonic, Rat.cast_sum] at hh
  refine le_of_eq_of_le ?_ hh
  rw [← Finset.sum_range_reflect (fun i => (↑((↑(i + 1) : ℚ)⁻¹) : ℝ)) m]
  apply Finset.sum_congr rfl
  intro i hi
  have hlt := Finset.mem_range.mp hi
  have he : max 1 (m-i) = m-1-i+1 := by omega
  simp only [rankWeight, he, Rat.cast_inv, Rat.cast_natCast, one_div]

#print axioms prefix_label_budget
#print axioms rankWeight_full_budget
end FractionalSplits.Randomized
