import KernelRank
import ResidueRank
import Mathlib.LinearAlgebra.Dual.Lemmas

open Polynomial Finset
open scoped BigOperators Polynomial Matrix
namespace ToeplitzResidues
variable {F : Type*} [Field F] [CharZero F]

noncomputable def jointAnnihilator (S : Finset ℕ) (D L : ℕ) :=
  ⨆ r : Fin D, (LinearMap.range (momentLin (F:=F) S D L r)).dualAnnihilator

lemma common_image_dim (S : Finset ℕ) (D L : ℕ) :
    Module.finrank F (commonImage (momentLin (F:=F) S D L)) =
      L - Module.finrank F (jointAnnihilator (F:=F) S D L) := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (commonImage (momentLin (F:=F) S D L))
  rw [Module.finrank_pi,Fintype.card_fin] at h
  unfold commonImage at h
  rw [Subspace.dualAnnihilator_iInf_eq] at h
  unfold jointAnnihilator commonImage
  omega

/-- Exact nullity via elementary fiber sizes and one rank in the dual of
an L-dimensional moment space. This is the actual rectangular Toeplitz
matrix, not an approximation or just a sufficient condition for rank drop. -/
theorem toeplitz_nullity_residue_rank (D L R C c : ℕ) (hD : 0<D) (hR : R ≤ c+C) :
    Module.finrank F (LinearMap.ker (Matrix.mulVecLin
      (toeplitz (R:=R) (C:=C) ((geom D : F[X])^L) c))) =
    (∑ r : Fin D, ((fiber (positions D L R C c) D r).card-L)) +
      (L - Module.finrank F (jointAnnihilator (F:=F) (positions D L R C c) D L)) := by
  rw [nullity_common_image D L R C c hD hR,common_image_dim]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  exact residueLin_nullity _ _ _ _

#print axioms toeplitz_nullity_residue_rank
end ToeplitzResidues
