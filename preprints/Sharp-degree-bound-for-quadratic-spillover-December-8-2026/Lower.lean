import Sharp

open scoped BigOperators
open Finset
noncomputable section

namespace Spillover
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

theorem const_null_variance_by_pairs (N : V → Finset V) (hdeg : ∀ i, 2 ≤ (N i).card) :
    variance (publishedStatistic N (fun _ _ => 1)) =
      (1 / (Fintype.card V : ℝ))^2 * ∑ A : Finset V,
        (∑ i : V, if A ∈ (N i).powersetCard 2 then
          4 * ((N i).card : ℝ) / (((N i).card : ℝ) - 1) else 0)^2 := by
  classical
  have he : publishedStatistic N (fun _ _ => 1) =
      fun x => (1/(Fintype.card V : ℝ)) * ∑ i, pairWeight (N i) x := by
    funext x
    unfold publishedStatistic
    simp only [one_pow, one_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    exact (fairWeight_eq _ (hdeg i) _).symm
  rw [he, variance_scale, variance_eq_full]
  congr 1
  apply sum_congr rfl
  intro A _
  by_cases hA : A = ∅
  · simp [c0,hA,mem_powersetCard]
  · rw [c0,if_neg hA,coeff_sum]
    simp_rw [pairWeight_coeff]

theorem block_null_from_fibers (B : J → Finset V) (group : V → J) (d : ℕ)
    (hd : 2 ≤ d) (hcard : ∀ j, (B j).card = d)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hfib : ∀ j, ((univ : Finset V).filter (fun i => group i = j)).card = d) :
    variance (publishedStatistic (fun i => B (group i)) (fun _ _ => 1)) =
      8 * (d:ℝ)^4 / ((Fintype.card V:ℝ)*((d:ℝ)-1)) := by
  classical
  have hn : Fintype.card V = Fintype.card J * d := by
    have hh := (sum_fiberwise (univ : Finset V) group (fun _ => (1:ℕ))).symm
    simpa [sum_const, nsmul_eq_mul,hfib] using hh
  have he : publishedStatistic (fun i => B (group i)) (fun _ _ => 1) =
      fun x => ((d:ℝ) / ((Fintype.card J:ℝ)*(d:ℝ))) * ∑ j, pairWeight (B j) x := by
    funext x
    unfold publishedStatistic
    simp only [one_pow,one_mul]
    have hs : (∑ i : V, publishedWeight (B (group i)) x) =
        (d : ℝ) * ∑ j, pairWeight (B j) x := by
      rw [← sum_fiberwise (univ : Finset V) group (fun i => publishedWeight (B (group i)) x),mul_sum]
      apply sum_congr rfl
      intro j _
      calc
        _ = ∑ _ ∈ (univ : Finset V).filter (fun i => group i = j), pairWeight (B j) x := by
          apply sum_congr rfl
          intro i hi
          rw [(mem_filter.mp hi).2]
          exact (fairWeight_eq _ (by rw [hcard]; exact hd) _).symm
        _ = _ := by rw [sum_const,hfib,nsmul_eq_mul]
    rw [hs,hn,Nat.cast_mul]
    ring
  rw [he, replicated_variance B hdisj d hd hcard,hn,Nat.cast_mul]

#print axioms Spillover.const_null_variance_by_pairs
#print axioms Spillover.block_null_from_fibers
end Spillover
