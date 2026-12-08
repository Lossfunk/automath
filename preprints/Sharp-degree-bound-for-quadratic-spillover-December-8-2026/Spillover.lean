import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace Spillover

theorem finite_support_square {I : Type*} [Fintype I]
    (S : Finset I) (c : I → ℝ) (hc : ∀ i, i ∉ S → c i = 0) (k : ℕ)
    (hk : S.card ≤ k) :
    (∑ i, c i)^2 ≤ (k : ℝ) * ∑ i, (c i)^2 := by
  classical
  have he : ∑ i ∈ S, c i = ∑ i, c i :=
    sum_subset (subset_univ _) (fun i _ hi => hc i hi)
  have hes : ∑ i ∈ S, (c i)^2 = ∑ i, (c i)^2 :=
    sum_subset (subset_univ _) (fun i _ hi => by rw [hc i hi]; simp)
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (s := S) (f := fun _ => (1:ℝ)) (g := c)
  simp at hh
  rw [← he, ← hes]
  exact hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk)
    (sum_nonneg fun i _ => sq_nonneg (c i)))

theorem coefficient_read_bound {I A : Type*} [Fintype I] [Fintype A]
    (c : I → A → ℝ) (readers : A → Finset I)
    (hzero : ∀ a i, i ∉ readers a → c i a = 0)
    (k : ℕ) (hread : ∀ a, (readers a).card ≤ k) :
    (∑ a, (∑ i, c i a)^2) ≤ (k : ℝ) * ∑ i, ∑ a, (c i a)^2 := by
  rw [Finset.sum_comm (f := fun i a => (c i a)^2), Finset.mul_sum]
  exact sum_le_sum fun a _ => finite_support_square (readers a) (fun i => c i a)
      (hzero a) k (hread a)

theorem readers_of_nonempty_support {I V : Type*} [Fintype I] [DecidableEq V]
    (star : I → Finset V) (A : Finset V) (hA : A.Nonempty)
    (k : ℕ) (hread : ∀ v, ((univ : Finset I).filter fun i => v ∈ star i).card ≤ k) :
    ((univ : Finset I).filter fun i => A ⊆ star i).card ≤ k := by
  classical
  obtain ⟨v, hv⟩ := hA
  apply le_trans (card_le_card ?_) (hread v)
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact hi hv

-- Pair-product representation: the weight variance retains cancellation of both
-- linear-in-exposure terms. E[(Σ pairs Xi Xj)²] is the number of pairs.
theorem pair_weight_second_moment (d : ℝ) (hd : 2 ≤ d) :
    (4*d/(d-1))^2 * (d*(d-1)/2) = 8*d^3/(d-1) ∧
    8*d^3/(d-1) ≤ 16*d^2 := by
  have hp : 0 < d-1 := by linarith
  constructor
  · field_simp; ring
  · rw [div_le_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg d) (show 0 ≤ d-2 by linarith)]

theorem centered_weight_identity (d s : ℝ) (hd : 2 ≤ d) :
    8*d^2/(1-1/d) * (((1+s/d)/2)^2 - (1/4 + 1/(4*d)) - ((1+s/d)/2-1/2)) =
    2*d/(d-1) * (s^2-d) := by
  have h0 : d ≠ 0 := by linarith
  have h1 : d - 1 ≠ 0 := by linarith
  have h2 : 1 - 1 / d ≠ 0 := by
    intro h
    field_simp at h
    linarith
  field_simp
  ring

#print axioms finite_support_square
#print axioms coefficient_read_bound
#print axioms readers_of_nonempty_support
#print axioms pair_weight_second_moment
#print axioms centered_weight_identity

end Spillover
