import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace Scale

variable {E T : Type*}

/-- All k-edge trees pick up the same scalar factor. -/
theorem tree_mass_scaled (edges : Finset E) (weights : E → ℚ) (s : ℚ) :
    (∏ e ∈ edges, s * weights e) = s ^ edges.card * ∏ e ∈ edges, weights e := by
  rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- Arbitrary event probabilities are invariant, including edge marginals. -/
theorem event_scaled (tree : T → Finset E) (weight : E → ℚ) (s : ℚ)
    (hs : s ≠ 0) (trials event : Finset T) (k : ℕ)
    (hk₁ : ∀ t ∈ trials, (tree t).card = k)
    (hk₂ : ∀ t ∈ event, (tree t).card = k) :
    (∑ t ∈ event, ∏ e ∈ tree t, s * weight e) /
      (∑ t ∈ trials, ∏ e ∈ tree t, s * weight e) =
        (∑ t ∈ event, ∏ e ∈ tree t, weight e) /
          (∑ t ∈ trials, ∏ e ∈ tree t, weight e) := by
  have h (a : Finset T) (ha : ∀ t ∈ a, (tree t).card = k) :
      (∑ t ∈ a, ∏ e ∈ tree t, s * weight e) =
        s ^ k * (∑ t ∈ a, ∏ e ∈ tree t, weight e) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [tree_mass_scaled, ha t ht]
  rw [h event hk₂, h trials hk₁, mul_div_mul_left _ _ (pow_ne_zero _ hs)]

/-- An exact uniform integer in [0,total) takes the accepting branch in
exactly "included" of its equally likely states. -/
theorem integer_threshold_card (total included : ℕ) (h : included < total) :
    (Finset.Iio (⟨included, h⟩ : Fin total)).card = included := by
  simp

theorem triangle_unit_edge_and_rejection :
    (1 + 2 : ℚ) / (1 + 2 + 2) = 3/5 ∧ (3/5 : ℚ) < 9/10 := by norm_num

/-- In the stress triangle (1,8,8), making the first edge mandatory and
using the correct conditional law thereafter biases the full mixture. -/
theorem forced_first_triangle :
    (8 + 8 : ℚ) / (8 + 8 + 64) = 1/5 ∧
      (1 - 2 * (1/3 : ℚ) * (8/9)) = 11/27 := by norm_num

end Scale
#print axioms Scale.event_scaled
#print axioms Scale.integer_threshold_card
#print axioms Scale.triangle_unit_edge_and_rejection
#print axioms Scale.forced_first_triangle
