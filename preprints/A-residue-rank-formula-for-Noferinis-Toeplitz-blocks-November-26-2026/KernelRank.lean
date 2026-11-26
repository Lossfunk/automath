import PackedMoments

open Polynomial Finset
open scoped BigOperators Polynomial Matrix
namespace ToeplitzResidues
variable {F : Type*} [Field F] [CharZero F]

noncomputable def packLinear (D L R C c : ℕ) :
    (Fin C → F) →ₗ[F] ((r : Fin D) → fiber (positions D L R C c) D r → F) where
  toFun u _ t := ((geom D)^L * reversedInput u).coeff t.val
  map_add' u v := by
    have eq : reversedInput (u+v) = reversedInput u+reversedInput v := by
      simp only [reversedInput, Pi.add_apply, monomial_add, Finset.sum_add_distrib]
    funext r t
    simp [eq,mul_add,coeff_add]
  map_smul' a u := by
    have eq : reversedInput (a • u) = a • reversedInput u := by
      rw [reversedInput,reversedInput,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.smul_apply,smul_eq_mul]
      ext j
      simp [coeff_monomial,coeff_smul,mul_ite]
    funext r t
    simp [eq,mul_smul_comm,coeff_smul]

lemma unpack_pack_supported (D L R C c : ℕ) (hD : 0<D) (u : Fin C → F)
    (t : ℕ) (ht : t∈positions D L R C c) :
    unpack (positions D L R C c) hD (packLinear D L R C c u) t =
      ((geom D)^L * reversedInput u).coeff t := by
  rw [unpack,dif_pos ht]
  rfl

lemma pack_reconstruct (D L R C c : ℕ) (hD : 0<D) (hR : R ≤ c+C)
    (u : Fin C → F) (hu : toeplitz (R:=R) ((geom D)^L) c *ᵥ u=0) :
    outsidePoly D L R C c (unpack (positions D L R C c) hD (packLinear D L R C c u)) =
      (geom D)^L * reversedInput u := by
  rw [← (reconstructed_support hD L R C c hR u hu)]
  simp only [outsidePoly,unfolded]
  exact Finset.sum_congr rfl (fun t ht => by rw [unpack_pack_supported D L R C c hD u t ht])

noncomputable def toMoments (D L R C c : ℕ) (hD : 0<D) (hR : R ≤ c+C) (r₀ : Fin D) :
    LinearMap.ker (Matrix.mulVecLin (toeplitz (R:=R) (C:=C) ((geom D : F[X])^L) c)) →ₗ[F]
      LinearMap.ker (equalMap (momentLin (F:=F) (positions D L R C c) D L) r₀) where
  toFun x := ⟨packLinear D L R C c x.val, by
    have hx := LinearMap.mem_ker.mp x.property
    change toeplitz _ c *ᵥ x.val = 0 at hx
    have same := pack_reconstruct D L R C c hD hR x.val hx
    apply (matching_moments D L R C c hD r₀ _).mp
    have hd : (geom D)^L ∣ outsidePoly D L R C c
        (unpack (positions D L R C c) hD (packLinear D L R C c x.val)) :=
      ⟨reversedInput x.val,same⟩
    exact (geometric_power_dvd_iff_residue_moments _ _ _ _ hD L).mp hd⟩
  map_add' x y := by apply Subtype.ext; exact map_add (packLinear D L R C c) _ _
  map_smul' a x := by apply Subtype.ext; exact map_smul (packLinear D L R C c) _ _

lemma toMoments_bijective (D L R C c : ℕ) (hD : 0<D) (hR : R ≤ c+C) (r₀ : Fin D) :
    Function.Bijective (toMoments (F:=F) D L R C c hD hR r₀) := by
  constructor
  · intro u v e
    have hu := LinearMap.mem_ker.mp u.property
    have hv := LinearMap.mem_ker.mp v.property
    change toeplitz _ c *ᵥ u.val = 0 at hu
    change toeplitz _ c *ᵥ v.val = 0 at hv
    have hU := pack_reconstruct D L R C c hD hR _ hu
    have hV := pack_reconstruct D L R C c hD hR _ hv
    have eq : packLinear D L R C c u.val = packLinear D L R C c v.val :=
      congrArg Subtype.val e
    rw [eq,hV] at hU
    apply Subtype.ext
    apply reversedInput_injective
    exact mul_left_cancel₀ (pow_ne_zero _ (monic_geom_sum_X hD.ne').ne_zero) hU.symm
  · intro v
    have hm := (matching_moments D L R C c hD r₀ v.val).mpr v.property
    obtain ⟨u,⟨hu,hV⟩,_⟩ := (sparse_kernel_characterization hD L R C c hR _).mp hm
    refine ⟨⟨u,LinearMap.mem_ker.mpr hu⟩,?_⟩
    apply Subtype.ext
    funext r t
    have h := coeff_sparse_unpack D L R C c hD v.val r t
    rw [hV] at h
    exact h

theorem nullity_common_image (D L R C c : ℕ) (hD : 0<D) (hR : R ≤ c+C) :
    Module.finrank F (LinearMap.ker (Matrix.mulVecLin
      (toeplitz (R:=R) (C:=C) ((geom D : F[X])^L) c))) =
    (∑ r : Fin D, Module.finrank F (LinearMap.ker (momentLin (F:=F) (positions D L R C c) D L r))) +
      Module.finrank F (commonImage (momentLin (F:=F) (positions D L R C c) D L)) := by
  let r₀ : Fin D := ⟨0,hD⟩
  let e := LinearEquiv.ofBijective _ (toMoments_bijective (F:=F) D L R C c hD hR r₀)
  exact e.finrank_eq.trans (equal_map_nullity _ _)

#print axioms nullity_common_image
end ToeplitzResidues
