import SparseKernel
import ModularMoments

open Polynomial Finset ToeplitzResidues
open scoped BigOperators Polynomial Matrix
namespace ModularToeplitz
variable {F : Type*} [Field F]

theorem outside_dvd_iff_toeplitz {D : ℕ} (hD : 0<D) (L R C c : ℕ)
    (hR : R≤c+C) (v : ℕ → F) :
    (geom D)^L ∣ outsidePoly D L R C c v ↔
    ∃! u : Fin C → F, toeplitz (R:=R) ((geom D)^L) c *ᵥ u=0 ∧
      outsidePoly D L R C c v = (geom D)^L * reversedInput u := by
  have hp : ((geom D : F[X])^L) ≠ 0 :=
    pow_ne_zero _ (monic_geom_sum_X hD.ne').ne_zero
  constructor
  · rintro ⟨U,hU⟩
    have hdeg : ∀ t≥C, U.coeff t=0 := by
      intro t ht
      by_cases hz : U=0
      · simp [hz]
      · have hb : U.natDegree<C := by
          by_contra! hf
          have hh := coeff_outsidePoly D L R C c v ((geom D : F[X])^L*U).natDegree
          rw [hU] at hh
          have hnot : ((geom D : F[X])^L*U).natDegree ∉ positions D L R C c := by
            simp only [positions,mem_filter,mem_range,natDegree_mul hp hz,geom_power_deg hD]
            omega
          rw [if_neg hnot] at hh
          exact (leadingCoeff_ne_zero.mpr (mul_ne_zero hp hz)) hh
        exact coeff_eq_zero_of_natDegree_lt (hb.trans_le ht)
    let u : Fin C → F := fun j => U.coeff (C-1-j.val)
    have hrev : reversedInput u = U := reversedInput_of_coeff U hdeg
    have hcoeff : outsidePoly D L R C c v = (geom D)^L * reversedInput u := by rwa [hrev]
    have hz : toeplitz (R:=R) ((geom D)^L) c *ᵥ u=0 := by
      apply (toeplitz_ker_iff_window _ c hR u).mpr
      intro t ht ht'
      rw [← hcoeff,coeff_outsidePoly, if_neg]
      simp only [positions,mem_filter,mem_range]
      omega
    refine ⟨u,⟨hz,hcoeff⟩,?_⟩
    intro w hw
    apply reversedInput_injective
    exact mul_left_cancel₀ hp (hw.2.symm.trans hcoeff)
  · rintro ⟨u,hu,_⟩
    exact ⟨reversedInput u,hu.2⟩


theorem toeplitz_kernel_iff_modular_moments {p : ℕ}
    [Fact p.Prime] [CharP F p] (e a L R C c : ℕ) (he : 0<e) (hn : (e : F) ≠ 0)
    (hR : R≤c+C) (v : ℕ → F) :
    (∀ j < L*p^a, ∃ g : F, (∀ r < e, residueSum (positions (e*p^a) L R C c) id
      (fun t => (Nat.choose t j : F)*v t) e r = g) ∧ (j < L*(p^a-1) → g=0)) ↔
    ∃! u : Fin C → F, toeplitz (R:=R) ((geom (e*p^a))^L) c *ᵥ u=0 ∧
      outsidePoly (e*p^a) L R C c v = (geom (e*p^a))^L * reversedInput u := by
  have hD : 0<e*p^a := Nat.mul_pos he (pow_pos (Fact.out : p.Prime).pos _)
  exact (geometric_power_dvd_iff_modular_moments _ id v e a L he hn).symm.trans
    (outside_dvd_iff_toeplitz hD L R C c hR v)

#print axioms toeplitz_kernel_iff_modular_moments
end ModularToeplitz
