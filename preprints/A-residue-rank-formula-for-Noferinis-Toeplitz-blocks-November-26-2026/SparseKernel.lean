import ToeplitzKernel

open Polynomial Finset
open scoped BigOperators Polynomial Matrix
namespace ToeplitzResidues
variable {F : Type*} [Field F]

def positions (D L R C c : ℕ) : Finset ℕ :=
  (Finset.range (L*(D-1)+C)).filter (fun t => t < c+C-R ∨ c+C ≤ t)

noncomputable def outsidePoly (D L R C c : ℕ) (v : ℕ → F) : F[X] :=
  unfolded (positions D L R C c) id v

lemma coeff_outsidePoly (D L R C c : ℕ) (v : ℕ → F) (t : ℕ) :
    (outsidePoly D L R C c v).coeff t = if t∈positions D L R C c then v t else 0 := by
  simp [outsidePoly,unfolded,finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq']

lemma reversedInput_of_coeff {C : ℕ} (U : F[X]) (hu : ∀ t≥C, U.coeff t=0) :
    reversedInput (fun j : Fin C => U.coeff (C-1-j.val)) = U := by
  ext t
  by_cases ht : t<C
  · rw [coefficient_reversedInput _ t ht]
    have h : C-1-(C-1-t)=t := by omega
    simp [h]
  · rw [coefficient_reversedInput_high _ _ (by omega),hu t (by omega)]

lemma reversedInput_injective {C : ℕ} :
    Function.Injective (reversedInput : (Fin C → F) → F[X]) := by
  intro u v h
  funext j
  have hj := j.isLt
  have ht : C-1-j.val<C := by omega
  have hu := coefficient_reversedInput u _ ht
  have hv := coefficient_reversedInput v _ ht
  rw [←h,hu] at hv
  have e : (⟨C-1-(C-1-j.val),by omega⟩ : Fin C) = j :=
    Fin.ext (show C-1-(C-1-j.val)=j.val from by omega)
  rwa [e] at hv

lemma geom_power_deg {D : ℕ} (hD : 0 < D) (L : ℕ) :
    ((geom D : F[X])^L).natDegree = L*(D-1) := by
  rw [natDegree_pow,geom_deg hD]

lemma coeff_geom_mul_reversed_high {D : ℕ} (hD : 0<D) (L C : ℕ) (u : Fin C → F)
    (t : ℕ) (ht : L*(D-1)+C ≤ t) : ((geom D)^L * reversedInput u).coeff t=0 := by
  by_cases hu : reversedInput u=0
  · simp [hu]
  · have hd : (reversedInput u).natDegree < C := by
      by_contra h
      exact ((leadingCoeff_ne_zero.mpr hu) (coefficient_reversedInput_high _ _ (by omega))).elim
    have hp : ((geom D : F[X])^L) ≠ 0 :=
      pow_ne_zero _ (monic_geom_sum_X hD.ne').ne_zero
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_mul hp hu,geom_power_deg hD]
    omega

lemma reconstructed_support {D : ℕ} (hD : 0<D) (L R C c : ℕ)
    (hR : R≤c+C) (u : Fin C → F) (hu : toeplitz (R:=R) ((geom D)^L) c *ᵥ u=0) :
    outsidePoly D L R C c (fun t => ((geom D)^L * reversedInput u).coeff t) =
      (geom D)^L * reversedInput u := by
  ext t
  rw [coeff_outsidePoly]
  by_cases ht : t ∈ positions D L R C c
  · rw [if_pos ht]
  · rw [if_neg ht]
    by_cases ht' : t < L*(D-1)+C
    · have hwin : c+C-R ≤ t ∧ t<c+C := by
        simpa [positions,ht',not_or, not_lt, not_le] using ht
      exact ((toeplitz_ker_iff_window _ c hR u).mp hu t hwin.1 hwin.2).symm
    · exact (coeff_geom_mul_reversed_high hD _ _ _ _ (by omega)).symm

variable [CharZero F]

/-- Exactly the sparse coefficient vectors satisfying the residue moments
arise from the Toeplitz null space, each from a unique input vector. -/
theorem sparse_kernel_characterization {D : ℕ} (hD : 0<D) (L R C c : ℕ)
    (hR : R≤c+C) (v : ℕ → F) :
    (∀ j<L, ∃ a : F, ∀ r<D,
      residueSum (positions D L R C c) id (fun t => (t.descFactorial j:F)*v t) D r=a) ↔
    ∃! u : Fin C → F, toeplitz (R:=R) ((geom D)^L) c *ᵥ u=0 ∧
      outsidePoly D L R C c v = (geom D)^L * reversedInput u := by
  have hp : ((geom D : F[X])^L) ≠ 0 :=
    pow_ne_zero _ (monic_geom_sum_X hD.ne').ne_zero
  have he := geometric_power_dvd_iff_residue_moments (positions D L R C c) id v D hD L
  change ((geom D)^L ∣ outsidePoly D L R C c v ↔ _) at he
  dsimp only [id_eq] at he
  rw [← he]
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

#print axioms sparse_kernel_characterization
end ToeplitzResidues
