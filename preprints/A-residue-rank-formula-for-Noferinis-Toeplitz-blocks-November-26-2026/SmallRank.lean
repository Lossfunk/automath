import SpanRows

open Polynomial Finset
open scoped BigOperators Polynomial Matrix
namespace ToeplitzResidues
variable {F : Type*} [Field F] [CharZero F]

noncomputable def residueMatrix (S : Finset ℕ) (D L : ℕ) :
    Matrix ((r : Fin D) × Fin (L-(fiber S D r).card)) (Fin L) F :=
  fun i j => (resProduct S D i.1 * X^i.2.val).coeff j.val

lemma rowPoly_mem (S : Finset ℕ) (D L : ℕ) (r : Fin D) (j : Fin (L-(fiber S D r).card)) :
    (resProduct (F:=F) S D r * X^j.val) ∈ degreeLT F L := by
  have hp : (resProduct (F:=F) S D r).Monic := resProduct_monic S D r
  apply mem_degreeLT.mpr
  rw [degree_mul,degree_eq_natDegree hp.ne_zero,resProduct_deg,degree_X_pow,← Nat.cast_add]
  have hj := j.isLt
  exact_mod_cast (show (fiber S D r).card+j.val<L by omega)

lemma rowSpace_le_degreeLT (S : Finset ℕ) (D L : ℕ) :
    rowSpace (F:=F) S D L ≤ degreeLT F L := by
  apply iSup_le
  intro r
  apply Submodule.span_le.mpr
  rintro a ⟨j,rfl⟩
  exact rowPoly_mem S D L r j

lemma residueMatrix_rank (S : Finset ℕ) (D L : ℕ) :
    (residueMatrix (F:=F) S D L).rank = Module.finrank F (rowSpace (F:=F) S D L) := by
  classical
  let Row := (r : Fin D) × Fin (L-(fiber S D r).card)
  let g (i : Row) : degreeLT F L := ⟨resProduct S D i.1 * X^i.2.val, rowPoly_mem S D L i.1 i.2⟩
  let w := Submodule.span F (Set.range g)
  let e := degreeLTEquiv F L
  have hm : Submodule.map e.toLinearMap w =
      Submodule.span F (Set.range (residueMatrix (F:=F) S D L).row) := by
    dsimp only [w]
    rw [Submodule.map_span,← Set.range_comp]
    rfl
  have hp : Submodule.map (degreeLT F L).subtype w = rowSpace (F:=F) S D L := by
    dsimp only [w]
    rw [Submodule.map_span,← Set.range_comp,rowSpace,← Submodule.span_iUnion]
    congr 1
    ext v
    simp only [Set.mem_range,Set.mem_iUnion,Function.comp_apply,Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨r,j⟩,rfl⟩
      exact ⟨r,j,rfl⟩
    · rintro ⟨r,j,rfl⟩
      exact ⟨⟨r,j⟩,rfl⟩
  rw [Matrix.rank_eq_finrank_span_row,←hm,←hp]
  exact (e.finrank_map_eq w).trans
    (Submodule.equivMapOfInjective (degreeLT F L).subtype Subtype.val_injective w).finrank_eq

/-- The rank left to compute has just L columns. -/
theorem noferini_block_nullity_residue_matrix
    (m n d L k : ℕ) (hmn : m≤n) (hlo : L*d<k) (hhi : k<m+n) :
    let R := uSize m n (k-L*d)
    let C := uSize m n k
    let c := offset n (L*d) k
    let S := positions (d+1) L R C c
    Module.finrank F (LinearMap.ker (Matrix.mulVecLin (rkBlock (F:=F) m n d L k))) =
      (∑ r : Fin (d+1), ((fiber S (d+1) r).card-L)) +
        (L - (residueMatrix (F:=F) S (d+1) L).rank) := by
  simp only [residueMatrix_rank]
  exact noferini_block_nullity_polynomial_rows _ _ _ _ _ hmn hlo hhi

#print axioms noferini_block_nullity_residue_matrix
end ToeplitzResidues
