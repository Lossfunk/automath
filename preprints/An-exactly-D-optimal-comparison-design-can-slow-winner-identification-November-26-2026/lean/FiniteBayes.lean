import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace FinalistSeparation

/-- With equal prior label odds, every decision rule (even a randomized one)
loses half the mass of any transcript event having identical likelihoods. -/
theorem common_transcript_error {X : Type*} [Fintype X] [DecidableEq X]
    (a b g : X → ℝ) (S : Finset X)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (common : ∀ x ∈ S, a x = b x) :
    (∑ x ∈ S, a x)/2 ≤ (∑ x, (a x * (1-g x) + b x * g x))/2 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ = ∑ x ∈ S, (a x * (1-g x) + b x * g x) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← common x hx]
      ring
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun x _ _ =>
        add_nonneg (mul_nonneg (ha x) (sub_nonneg.mpr (hg x).2)) (mul_nonneg (hb x) (hg x).1))

/-- Full formula on a finite IID trace: recursively put off all finalist
edges at each step of a prefix with no finalist seen. -/
def noHitMass (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | N+1 => noHitMass s N * (1-s)

theorem noHitMass_formula (s : ℝ) (N : ℕ) : noHitMass s N = (1-s)^N := by
  induction N with
  | zero => simp [noHitMass]
  | succ n ih => simp [noHitMass,ih,pow_succ]

#print axioms common_transcript_error
#print axioms noHitMass_formula
end FinalistSeparation
