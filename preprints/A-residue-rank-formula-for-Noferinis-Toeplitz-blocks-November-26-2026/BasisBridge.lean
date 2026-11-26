import PolynomialRows

open Polynomial Finset
open scoped BigOperators Polynomial Matrix
namespace ToeplitzResidues
variable {F : Type*} [Field F] [CharZero F]

noncomputable def fallingLin (L : ℕ) : (Fin L → F) →ₗ[F] degreeLT F L where
  toFun a := ⟨fallingPoly a, by
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    apply mem_degreeLT.mpr
    rw [degree_eq_natDegree (monic_descPochhammer F j.val).ne_zero,descPochhammer_natDegree]
    exact_mod_cast j.isLt⟩
  map_add' a b := by
    apply Subtype.ext
    simp [fallingPoly,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c a := by
    apply Subtype.ext
    simp [fallingPoly,Pi.smul_apply,mul_smul,Finset.smul_sum]

lemma fallingLin_inj (L : ℕ) : Function.Injective (fallingLin (F:=F) L) := by
  let A : Matrix (Fin L) (Fin L) F :=
    Matrix.of (fun i j => (descPochhammer F j.val).coeff i.val)
  have hd : A.det = 1 := Matrix.det_matrixOfPolynomials _
    (fun i => descPochhammer_natDegree F i.val) (fun i => monic_descPochhammer F i.val)
  have hunit : IsUnit A :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (hd.symm ▸ isUnit_one)
  intro a b e
  apply (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
  funext i
  have h := congrArg (fun p : degreeLT F L => p.val.coeff i.val) e
  change (fallingPoly a).coeff i.val = (fallingPoly b).coeff i.val at h
  simpa [A,fallingPoly,finset_sum_coeff,coeff_smul, Matrix.mulVec,dotProduct,mul_comm] using h

noncomputable def fallingEquiv (L : ℕ) : (Fin L → F) ≃ₗ[F] degreeLT F L := by
  let e := Polynomial.degreeLTEquiv F L
  letI : FiniteDimensional F (degreeLT F L) :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  exact LinearEquiv.ofBijective (fallingLin L) ⟨fallingLin_inj L,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=fallingLin L)
      e.finrank_eq.symm).mp (fallingLin_inj L)⟩

noncomputable def weightDualLin (L : ℕ) : (Fin L → F) →ₗ[F] Module.Dual F (Fin L → F) where
  toFun := weightDual
  map_add' a b := by simp [weightDual,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c a := by simp [weightDual,Pi.smul_apply,mul_smul,Finset.smul_sum]

lemma weightDualLin_inj (L : ℕ) : Function.Injective (weightDualLin (F:=F) L) := by
  intro a b h
  funext i
  classical
  have h' := congrArg (fun u : Module.Dual F (Fin L → F) =>
    u (fun j => if j = i then 1 else 0)) h
  simpa [weightDualLin,weightDual,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.proj_apply,mul_ite] using h'

noncomputable def weightDualEquiv (L : ℕ) : (Fin L → F) ≃ₗ[F] Module.Dual F (Fin L → F) :=
  LinearEquiv.ofBijective (weightDualLin L) ⟨weightDualLin_inj L,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=weightDualLin L)
      (Subspace.dual_finrank_eq (K:=F) (V:=Fin L → F)).symm).mp (weightDualLin_inj L)⟩

noncomputable def dualPolynomial (L : ℕ) : Module.Dual F (Fin L → F) ≃ₗ[F] degreeLT F L :=
  (weightDualEquiv L).symm.trans (fallingEquiv L)

theorem dualPolynomial_divisibility (S : Finset ℕ) (D L : ℕ) (r : Fin D)
    (φ : Module.Dual F (Fin L → F)) :
    φ ∈ (LinearMap.range (momentLin S D L r)).dualAnnihilator ↔
      polyProduct (fiber S D r) (fun t => (t:F)) ∣ (dualPolynomial L φ).val := by
  obtain ⟨a,rfl⟩ := (weightDualEquiv L).surjective φ
  have h : (dualPolynomial L (weightDualEquiv L a)).val = fallingPoly a := by
    simp [dualPolynomial,fallingEquiv,fallingLin]
  rw [h]
  change weightDual a ∈ _ ↔ _
  exact weightDual_mem_annihilator_iff S D L r a

#print axioms dualPolynomial_divisibility
end ToeplitzResidues
