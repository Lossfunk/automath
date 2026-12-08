import Exact
import Noisy
import SortedError
import Mathlib.Algebra.BigOperators.Fin

open Finset MeasureTheory
open scoped Interval BigOperators
noncomputable section
namespace RankTransfer

variable {α : Type} [LinearOrder α]

def benchmarkFull (s : Finset α) (x : α → ℝ) :=
  singletonTotal s x+(1/2)*orderedTotal s (fun i j => min (x i) (x j))

theorem uniform_averaging {ι : Type} (S : Finset ι) (raw exact err : ι → ℝ)
    (bound L : ℝ) (hS : 0 < S.card)
    (hperfect : (∑ i ∈ S, exact i)/(S.card:ℝ) ≤ bound)
    (hpoint : ∀ i ∈ S, raw i ≤ exact i+L*err i) :
    (∑ i ∈ S, raw i)/(S.card:ℝ) ≤ bound+L*(∑ i ∈ S, err i)/(S.card:ℝ) := by
  have h := sum_le_sum hpoint
  rw [sum_add_distrib,← mul_sum] at h
  have hS' : 0 ≤ (S.card:ℝ) := by positivity
  have hh := div_le_div_of_nonneg_right h hS'
  rw [add_div] at hh
  linarith

theorem pointwise_expected_delta {B U : ℕ} (a y v t b : ℕ → ℝ)
    (hy : ∀ i, 0 ≤ y i) (ht : ∀ i, 0 ≤ t i) (hb : ∀ i, 0 ≤ b i)
    (hyAnti : Antitone y) (htAnti : Antitone t)
    (h₁ : ∀ i : Fin B, 0 ≤ y (i.val+1) ∧ y (i.val+1) ≤ v 0)
    (h₂ : ∀ i : Fin B, 0 ≤ t (i.val+1) ∧ t (i.val+1) ≤ v 0)
    (h₃ : ∀ i : Fin B, 0 ≤ a (i.val+1) ∧ a (i.val+1) ≤ v 0)
    (hM : 0 ≤ v 0)
    (hperm : ∀ q, surv (fun i : Fin B => t (i.val+1)) q =
      surv (fun i : Fin B => a (i.val+1)) q) :
    blockCost B U a y b ≤ blockCost B U t t b + 20500*((B:ℝ)+U)*absRank B a y := by
  have hyA : Antitone (fun i : Fin B => y (i.val+1)) := by
    intro i j h; exact hyAnti (Nat.add_le_add_right h 1)
  have htA : Antitone (fun i : Fin B => t (i.val+1)) := by
    intro i j h; exact htAnti (Nat.add_le_add_right h 1)
  have hs := sorted_l1 (fun i : Fin B => y (i.val+1)) (fun i : Fin B => t (i.val+1))
    (fun i : Fin B => y (i.val+1)) (fun i : Fin B => a (i.val+1))
      hM hyA htA h₁ h₂ h₁ h₃ (fun _ => rfl) hperm
  rw [Fin.sum_univ_eq_sum_range (fun i => |y (i+1)-t (i+1)|) B,
      Fin.sum_univ_eq_sum_range (fun i => |y (i+1)-a (i+1)|) B] at hs
  exact robust_in_error a y t b hy ht hb (by
    unfold absRank
    simpa only [abs_sub_comm (y _) (a _)] using hs)

#print axioms uniform_averaging
#print axioms pointwise_expected_delta
end RankTransfer
