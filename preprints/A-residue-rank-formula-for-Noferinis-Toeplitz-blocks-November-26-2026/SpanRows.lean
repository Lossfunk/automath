import BasisBridge
import NoferiniBlock

open Polynomial Finset
open scoped BigOperators Polynomial Matrix
namespace ToeplitzResidues
variable {F : Type*} [Field F] [CharZero F]

noncomputable def resProduct (S : Finset ℕ) (D : ℕ) (r : Fin D) : F[X] :=
  polyProduct (fiber S D r) (fun t => (t:F))

lemma resProduct_monic (S : Finset ℕ) (D : ℕ) (r : Fin D) :
    (resProduct (F:=F) S D r).Monic := monic_prod_X_sub_C _ _

lemma resProduct_deg (S : Finset ℕ) (D : ℕ) (r : Fin D) :
    (resProduct (F:=F) S D r).natDegree = (fiber S D r).card := by
  unfold resProduct polyProduct
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

noncomputable def multiplyBy (P : F[X]) : F[X] →ₗ[F] F[X] where
  toFun q := P*q
  map_add' a b := mul_add _ _ _
  map_smul' a b := mul_smul_comm _ _ _

noncomputable def dualToPoly (L : ℕ) : Module.Dual F (Fin L → F) →ₗ[F] F[X] :=
  (degreeLT F L).subtype.comp (dualPolynomial L).toLinearMap

theorem residue_annihilator_polynomials (S : Finset ℕ) (D L : ℕ) (r : Fin D) :
    Submodule.map (dualToPoly (F:=F) L) (LinearMap.range (momentLin (F:=F) S D L r)).dualAnnihilator =
      Submodule.map (multiplyBy (resProduct (F:=F) S D r)) (degreeLT F (L-(fiber S D r).card)) := by
  let P := resProduct (F:=F) S D r
  have hp : P ≠ 0 := (resProduct_monic S D r).ne_zero
  have hdeg : P.natDegree = (fiber S D r).card := resProduct_deg S D r
  ext v
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    have hv : P ∣ (dualPolynomial L φ).val :=
      (dualPolynomial_divisibility _ _ _ _ _).mp hφ
    obtain ⟨q,hq⟩ := hv
    refine ⟨q,?_,hq.symm⟩
    by_cases h0 : q=0
    · rw [h0]
      exact Submodule.zero_mem _
    · apply mem_degreeLT.mpr
      rw [degree_eq_natDegree h0]
      have h := mem_degreeLT.mp (dualPolynomial L φ).property
      rw [hq,degree_eq_natDegree (mul_ne_zero hp h0),natDegree_mul hp h0,hdeg] at h
      have h' : (fiber S D r).card+q.natDegree<L := by exact_mod_cast h
      exact_mod_cast (show q.natDegree<L-(fiber S D r).card by omega)
  · rintro ⟨q,hq,rfl⟩
    have hPq : P*q∈degreeLT F L := by
      by_cases h0 : q=0
      · simpa [h0] using (Submodule.zero_mem (degreeLT F L))
      · apply mem_degreeLT.mpr
        rw [degree_eq_natDegree (mul_ne_zero hp h0),natDegree_mul hp h0,hdeg]
        have h := mem_degreeLT.mp hq
        rw [degree_eq_natDegree h0] at h
        have h' : q.natDegree < L-(fiber S D r).card := by exact_mod_cast h
        exact_mod_cast (show (fiber S D r).card+q.natDegree<L by omega)
    let z : degreeLT F L := ⟨P*q,hPq⟩
    let φ := (dualPolynomial L).symm z
    have hz : dualPolynomial L φ=z := (dualPolynomial L).apply_symm_apply z
    refine ⟨φ,?_,?_⟩
    · apply (dualPolynomial_divisibility _ _ _ _ _).mpr
      rw [hz]
      exact dvd_mul_right _ _
    · change (dualPolynomial L φ).val = P*q
      rw [hz]

noncomputable def rowSpace (S : Finset ℕ) (D L : ℕ) : Submodule F F[X] :=
  ⨆ r : Fin D, Submodule.span F (Set.range
    (fun j : Fin (L-(fiber S D r).card) => resProduct S D r * X^j.val))

lemma mapped_powers_eq_span {P : F[X]} (N : ℕ) :
    Submodule.map (multiplyBy P) (degreeLT F N) =
      Submodule.span F (Set.range (fun j : Fin N => P*X^j.val)) := by
  classical
  rw [degreeLT_eq_span_X_pow,Submodule.map_span]
  congr 1
  ext p
  simp only [Finset.coe_image,Finset.mem_coe,Finset.mem_range,Set.mem_image,Set.mem_range]
  constructor
  · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩
    exact ⟨⟨j,hj⟩,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,⟨j.val,j.isLt,rfl⟩,rfl⟩

theorem jointAnnihilator_row_dim (S : Finset ℕ) (D L : ℕ) :
    Module.finrank F (jointAnnihilator (F:=F) S D L) =
      Module.finrank F (rowSpace (F:=F) S D L) := by
  let f := dualToPoly (F:=F) L
  have hmap : Submodule.map f (jointAnnihilator (F:=F) S D L) = rowSpace S D L := by
    unfold jointAnnihilator rowSpace f
    rw [Submodule.map_iSup]
    simp only [residue_annihilator_polynomials,mapped_powers_eq_span]
  have hinj : Function.Injective f :=
    Subtype.val_injective.comp (dualPolynomial L).injective
  rw [←hmap]
  exact (Submodule.equivMapOfInjective f hinj _).finrank_eq

theorem toeplitz_nullity_polynomial_rows (D L R C c : ℕ) (hD : 0<D) (hR : R ≤ c+C) :
    Module.finrank F (LinearMap.ker (Matrix.mulVecLin
      (toeplitz (R:=R) (C:=C) ((geom D : F[X])^L) c))) =
    (∑ r : Fin D, ((fiber (positions D L R C c) D r).card-L)) +
      (L - Module.finrank F (rowSpace (F:=F) (positions D L R C c) D L)) := by
  rw [toeplitz_nullity_residue_rank D L R C c hD hR,jointAnnihilator_row_dim]

theorem noferini_block_nullity_polynomial_rows
    (m n d L k : ℕ) (hmn : m≤n) (hlo : L*d<k) (hhi : k<m+n) :
    let R := uSize m n (k-L*d)
    let C := uSize m n k
    let c := offset n (L*d) k
    Module.finrank F (LinearMap.ker (Matrix.mulVecLin (rkBlock (F:=F) m n d L k))) =
      (∑ r : Fin (d+1), ((fiber (positions (d+1) L R C c) (d+1) r).card-L)) +
        (L - Module.finrank F (rowSpace (F:=F) (positions (d+1) L R C c) (d+1) L)) := by
  exact toeplitz_nullity_polynomial_rows _ _ _ _ _ (by omega) (paper_window_fits hmn hlo hhi)

#print axioms toeplitz_nullity_polynomial_rows
#print axioms noferini_block_nullity_polynomial_rows
end ToeplitzResidues
