import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
open Polynomial
open scoped Polynomial BigOperators

namespace Leaderboard

def pattern (n j : ℕ) : ℝ[X] := X ^ j * (1 - X) ^ (n - j)

def patternWeight (μ : ℝ[X] →ₗ[ℝ] ℝ) (n j : ℕ) : ℝ :=
  μ (pattern n j)

def rankWeight (μ : ℝ[X] →ₗ[ℝ] ℝ) (n j : ℕ) : ℝ :=
  μ (bernsteinPolynomial ℝ n j)

theorem pattern_deletion {n j : ℕ} (hj : j ≤ n) :
    pattern n j = pattern (n + 1) j + pattern (n + 1) (j + 1) := by
  have h1 : n + 1 - j = (n - j) + 1 := by omega
  have h2 : n + 1 - (j + 1) = n - j := by omega
  simp only [pattern, h1, h2, pow_succ]
  ring

theorem patternWeight_deletion (μ : ℝ[X] →ₗ[ℝ] ℝ) {n j : ℕ} (hj : j ≤ n) :
    patternWeight μ n j =
      patternWeight μ (n + 1) j + patternWeight μ (n + 1) (j + 1) := by
  simp only [patternWeight, ← map_add]
  rw [← pattern_deletion hj]

theorem rankWeight_eq_choose_mul (μ : ℝ[X] →ₗ[ℝ] ℝ) (n j : ℕ) :
    rankWeight μ n j = (n.choose j : ℝ) * patternWeight μ n j := by
  unfold rankWeight patternWeight bernsteinPolynomial pattern
  rw [mul_assoc, ← C_eq_natCast, ← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem rankWeight_deletion (μ : ℝ[X] →ₗ[ℝ] ℝ) {n j : ℕ} (hj : j ≤ n) :
    ((n + 1 : ℕ) : ℝ) * rankWeight μ n j =
      ((n + 1 - j : ℕ) : ℝ) * rankWeight μ (n + 1) j +
      ((j + 1 : ℕ) : ℝ) * rankWeight μ (n + 1) (j + 1) := by
  have h1 : ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) =
      ((n + 1 - j : ℕ) : ℝ) * ((n + 1).choose j : ℝ) := by
    exact_mod_cast (by simpa only [Nat.mul_comm] using Nat.choose_mul_succ_eq n j)
  have h2 : ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) =
      ((j + 1 : ℕ) : ℝ) * ((n + 1).choose (j + 1) : ℝ) := by
    exact_mod_cast (by simpa only [Nat.succ_eq_add_one, Nat.mul_comm] using
      Nat.succ_mul_choose_eq n j)
  simp only [rankWeight_eq_choose_mul]
  rw [patternWeight_deletion μ hj]
  calc
    _ = ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) * patternWeight μ (n + 1) j +
        ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) * patternWeight μ (n + 1) (j + 1) := by ring
    _ = _ := by
      rw [← mul_assoc _ _ (patternWeight μ (n + 1) j),
        ← mul_assoc _ _ (patternWeight μ (n + 1) (j + 1)), ← h1, ← h2]

theorem rankWeight_agree (μ ν : ℝ[X] →ₗ[ℝ] ℝ) {s n : ℕ}
    (h : ∀ p : ℝ[X], p.natDegree ≤ s → μ p = ν p) (hn : n ≤ s) (j : ℕ) :
    rankWeight μ n j = rankWeight ν n j := by
  apply h
  refine le_trans ?_ hn
  by_cases hj : j ≤ n
  swap
  · rw [bernsteinPolynomial.eq_zero_of_lt ℝ (by omega)]
    simp
  unfold bernsteinPolynomial
  have h1 : (1 - X : ℝ[X]).natDegree ≤ 1 := by
    simpa using (natDegree_sub_le (1 : ℝ[X]) X)
  calc
    _ ≤ ((n.choose j : ℝ[X]) * X ^ j).natDegree + ((1 - X : ℝ[X]) ^ (n - j)).natDegree :=
      natDegree_mul_le
    _ ≤ j + (n - j) := by
      rw [natDegree_pow]
      apply Nat.add_le_add
      · exact le_trans natDegree_mul_le (by simp)
      · simpa using Nat.mul_le_mul_left (n - j) h1
    _ ≤ n := by omega

theorem rankWeight_sum (μ : ℝ[X] →ₗ[ℝ] ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), rankWeight μ n j) = μ 1 := by
  simp only [rankWeight, ← map_sum, bernsteinPolynomial.sum]

theorem rankWeight_nonneg (μ : ℝ[X] →ₗ[ℝ] ℝ)
    (hμ : ∀ p : ℝ[X], (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x) → 0 ≤ μ p)
    (n j : ℕ) : 0 ≤ rankWeight μ n j := by
  apply hμ
  intro x hx
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _))
    (pow_nonneg (sub_nonneg.mpr hx.2) _)

theorem rankWeight_top (μ ρ ev : ℝ[X] →ₗ[ℝ] ℝ) (c : ℝ)
    (hm : ∀ p : ℝ[X], μ p = ρ p + c * ev p)
    (hρ : ∀ p : ℝ[X], (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x) → 0 ≤ ρ p)
    (he : ∀ p : ℝ[X], ev p = p.eval 1)
    (n : ℕ) : c ≤ rankWeight μ n n := by
  unfold rankWeight
  rw [hm, he, bernsteinPolynomial.eval_at_1, if_pos rfl, mul_one]
  exact le_add_of_nonneg_left (rankWeight_nonneg ρ hρ n n)

end Leaderboard

#print axioms Leaderboard.patternWeight_deletion
#print axioms Leaderboard.rankWeight_top
#print axioms Leaderboard.rankWeight_deletion
#print axioms Leaderboard.rankWeight_agree
