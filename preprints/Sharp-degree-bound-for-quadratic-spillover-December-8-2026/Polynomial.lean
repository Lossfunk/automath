import Bound

open scoped BigOperators
open Finset
set_option linter.unusedSectionVars false

noncomputable section

namespace Spillover

theorem star_square {V : Type*} [DecidableEq V] (N : Finset V) (w : V → ℝ) :
    (∑ i ∈ N, w i)^2 =
      (∑ i ∈ N, (w i)^2) + 2 * ∑ A ∈ N.powersetCard 2, ∏ i ∈ A, w i := by
  classical
  induction N using Finset.induction_on with
  | empty =>
      have he : (∅ : Finset V).powersetCard 2 = ∅ := by
        ext A
        by_cases h : A = ∅ <;> simp [mem_powersetCard, subset_empty, h]
      rw [he]
      simp
  | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      have hh := powersetCard_succ_insert ha 1
      change (insert a s).powersetCard 2 = s.powersetCard 2 ∪ (s.powersetCard 1).image (insert a) at hh
      rw [hh, sum_union]
      · rw [sum_image]
        · rw [powersetCard_one, sum_map]
          simp only [Function.Embedding.coeFn_mk]
          have hnew : (∑ j ∈ s, ∏ i ∈ insert a {j}, w i) = w a * ∑ j ∈ s, w j := by
            rw [mul_sum]
            apply sum_congr rfl
            intro j hj
            have hj' : a ≠ j := fun e => ha (e.symm ▸ hj)
            simp [prod_insert, hj']
          rw [hnew]
          nlinarith only [ih]
        · intro t ht u hu htu
          have hta : a ∉ t := fun h => ha ((mem_powersetCard.mp ht).1 h)
          have hua : a ∉ u := fun h => ha ((mem_powersetCard.mp hu).1 h)
          have htu' := congrArg (fun S : Finset V => S.erase a) htu
          simpa [hta,hua] using htu'
      · apply disjoint_left.mpr
        intro t ht hu
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hu
        exact ha ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem fairWeight_eq (N : Finset V) (hN : 2 ≤ N.card) (x : Cube V) :
    pairWeight N x =
      let d := (N.card : ℝ)
      let t := (1 + (∑ i ∈ N, sign (x i))/d)/2
      8*d^2/(1-1/d) * (t^2 - (1/4+1/(4*d)) - (t-1/2)) := by
  dsimp
  rw [centered_weight_identity _ _ (by exact_mod_cast hN)]
  have h := star_square N (fun i => sign (x i))
  simp only [sign_sq, sum_const, nsmul_eq_mul, mul_one] at h
  unfold pairWeight chi
  rw [h]
  ring

#print axioms Spillover.star_square
#print axioms Spillover.fairWeight_eq
end Spillover
