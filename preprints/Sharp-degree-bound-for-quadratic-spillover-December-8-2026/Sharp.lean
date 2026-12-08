import Network

open scoped BigOperators
open Finset
set_option linter.unusedSectionVars false

noncomputable section

namespace Spillover
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]

theorem pairWeight_coeff (N : Finset V) (A : Finset V) :
    coeff (pairWeight N) A =
       if A ∈ N.powersetCard 2 then 4*(N.card:ℝ)/((N.card:ℝ)-1) else 0 :=
  coeff_rep _ (pairWeight_rep N) A

theorem pairWeight_centered (N : Finset V) : avg (pairWeight N) = 0 := by
  rw [← coeff_empty, pairWeight_coeff]
  simp [mem_powersetCard]

theorem cov_disjoint (S T : Finset V) (h : Disjoint S T) :
    avg (fun x => pairWeight S x * pairWeight T x) = 0 := by
  classical
  rw [avg_mul_eq]
  apply sum_eq_zero
  intro A _
  rw [pairWeight_coeff, pairWeight_coeff]
  by_cases hS : A ∈ S.powersetCard 2
  · have hT : A ∉ T.powersetCard 2 := by
      intro ha
      obtain ⟨v,hv⟩ : A.Nonempty := by
        apply card_pos.mp
        rw [(mem_powersetCard.mp hS).2]
        decide
      exact disjoint_left.mp h ((mem_powersetCard.mp hS).1 hv) ((mem_powersetCard.mp ha).1 hv)
    simp [hT]
  · simp [hS]

theorem avg_sum {I : Type*} [Fintype I] (f : I → Cube V → ℝ) :
    avg (fun x => ∑ i, f i x) = ∑ i, avg (f i) := by
  simpa only [coeff_empty] using coeff_sum f (∅ : Finset V)

theorem disjoint_sum_variance (N : J → Finset V)
    (h : ∀ i j, i ≠ j → Disjoint (N i) (N j)) (d : ℕ)
    (hd : 2 ≤ d) (hcard : ∀ j, (N j).card = d) :
    variance (fun x => ∑ j, pairWeight (N j) x) =
      (Fintype.card J:ℝ) * (8*(d:ℝ)^3/((d:ℝ)-1)) := by
  classical
  unfold variance
  rw [avg_sum (fun j => pairWeight (N j))]
  simp only [pairWeight_centered, sum_const_zero, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero]
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [avg_sum]
  have hm (i : J) : avg (fun x => ∑ j, pairWeight (N i) x * pairWeight (N j) x) =
      8*(d:ℝ)^3/((d:ℝ)-1) := by
    rw [avg_sum, sum_eq_single i]
    · simp_rw [← pow_two]
      rw [moment_pairWeight (N i) (by rw [hcard]; exact hd), hcard]
    · intro j _ hj; exact cov_disjoint (N i) (N j) (h _ _ (Ne.symm hj))
    · simp
  simp_rw [hm]
  simp [nsmul_eq_mul]

theorem replicated_variance (N : J → Finset V)
    (h : ∀ i j, i ≠ j → Disjoint (N i) (N j)) (d : ℕ)
    (hd : 2 ≤ d) (hcard : ∀ j, (N j).card = d) :
    variance (fun x => ((d:ℝ) / ((Fintype.card J : ℝ) * (d:ℝ))) *
      ∑ j, pairWeight (N j) x) =
      8*(d:ℝ)^4 / (((Fintype.card J : ℝ) * (d:ℝ))*((d:ℝ)-1)) := by
  rw [variance_scale, disjoint_sum_variance N h d hd hcard]
  have hd' : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have d0 : (d:ℝ) ≠ 0 := by linarith
  have d1 : (d:ℝ)-1 ≠ 0 := by linarith
  by_cases hz : (Fintype.card J:ℝ) = 0
  · simp [hz]
  · field_simp
    ring

#print axioms Spillover.disjoint_sum_variance
#print axioms Spillover.replicated_variance
end Spillover
