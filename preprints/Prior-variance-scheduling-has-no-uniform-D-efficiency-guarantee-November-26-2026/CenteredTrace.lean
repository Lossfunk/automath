import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace CenteredTrace
variable {ι : Type*} [Fintype ι]

/-- Summing ordered-pair quadratic forms of a row-centered matrix gives twice
the number of vertices times its trace. No symmetry is needed for this identity. -/
theorem pair_sum_eq_trace
    (M : Matrix ι ι ℝ) (hc : ∀ i, ∑ j, M i j = 0) :
    (∑ i, ∑ j, (M i i + M j j - M i j - M j i)) =
      2 * (Fintype.card ι : ℝ) * Matrix.trace M := by
  classical
  have hs : (∑ i, ∑ j, M i j) = 0 := by simp [hc]
  have hs' : (∑ i, ∑ j, M j i) = 0 := by
    rw [Finset.sum_comm]
    exact hs
  have h₁ : (∑ i, ∑ _j : ι, M i i) =
      (Fintype.card ι : ℝ) * ∑ i, M i i := by
    simp [Finset.mul_sum]
  have h₂ : (∑ _i : ι, ∑ j, M j j) =
      (Fintype.card ι : ℝ) * ∑ j, M j j := by simp
  rw [show (∑ i, ∑ j, (M i i + M j j - M i j - M j i)) =
      (∑ i, ∑ _j : ι, M i i) + (∑ _i : ι, ∑ j, M j j) -
      (∑ i, ∑ j, M i j) - (∑ i, ∑ j, M j i) by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]]
  rw [h₁,h₂,hs,hs',Matrix.trace]
  change (Fintype.card ι : ℝ) * (∑ i, M i i) + (Fintype.card ι : ℝ) * (∑ i, M i i) - 0 - 0 = _
  simp only [Matrix.diag_apply]
  ring

/-- Exact average over all ordered pairs, where a zero diagonal contributes no resistance. -/
theorem trace_eq_pair_average [Nonempty ι] (M : Matrix ι ι ℝ)
    (hc : ∀ i, ∑ j, M i j = 0) :
    Matrix.trace M =
      (∑ i, ∑ j, (M i i + M j j - M i j - M j i)) /
        (2 * (Fintype.card ι : ℝ)) := by
  rw [pair_sum_eq_trace M hc]
  have h : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (eq_div_iff (mul_ne_zero (by norm_num) h)).mpr
  ring

#print axioms pair_sum_eq_trace
#print axioms trace_eq_pair_average
end CenteredTrace
