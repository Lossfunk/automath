import PagingLower
import Mathlib.Data.Real.Archimedean

open Finset
open scoped BigOperators
noncomputable section
namespace AutoMath.PassivePaging

theorem sum_epochs_lower {n : ℕ} {e : ℕ → ℝ} {j : ℕ} (h : ∀ i<n,(j:ℝ)/4≤e i) :
    (n:ℝ)*(j/4:ℝ) ≤ ∑ i ∈ range n, e i := by
  calc
    _ = ∑ _ ∈ range n, ((j:ℝ)/4) := by simp [nsmul_eq_mul]
    _ ≤ _ := sum_le_sum (fun i hi=>h i (mem_range.mp hi))

-- A lower bound on a distribution of oblivious traces is a witness for
-- at least one actual (fixed) trace, with any startup constant amortized.
theorem lower_ratio_of_epochs {α : Type} [DecidableEq α] (k j : ℕ) (R add : ℝ) (hR : 0≤R)
    (h : ∀ n : ℕ, ∃ S : Finset α, ∃ weight cost opt : α→ℝ,
      (∀ a∈S,0≤weight a) ∧ (∑ a ∈ S, weight a)=1 ∧
      (∀ a∈S,opt a≤(k:ℝ)+3*n) ∧
      (∑ a ∈ S, weight a*cost a)≥(n:ℝ)*(j/4:ℝ) ∧
      (∀ a∈S,cost a≤R*opt a+add)) :
    (j:ℝ)/12≤R := by
  by_contra! hn
  have ht : 0<(j:ℝ)/4-3*R := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((R*k+add)/((j:ℝ)/4-3*R))
  have hbig := (div_lt_iff₀ ht).mp hn
  obtain ⟨S,w,c,o,hw,hS,ho,hc,hco⟩ := h n
  have hsum : (∑ a ∈ S,w a*c a) ≤ ∑ a ∈ S,w a*(R*((k:ℝ)+3*n)+add) := by
    apply sum_le_sum
    intro a ha
    apply mul_le_mul_of_nonneg_left _ (hw a ha)
    exact (hco a ha).trans (add_le_add_right (mul_le_mul_of_nonneg_left (ho a ha) hR) _)
  rw [←sum_mul,hS,one_mul] at hsum
  linarith
#print axioms lower_ratio_of_epochs
end AutoMath.PassivePaging
