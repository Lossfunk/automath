import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer

open Polynomial Matrix
open scoped Matrix Polynomial
namespace ToeplitzResidues
variable {F : Type*} [Field F]

noncomputable def fallEval {n : ℕ} (a : Fin n → F) (L : ℕ) : Matrix (Fin n) (Fin L) F :=
  Matrix.of (fun i j => (descPochhammer F j.val).eval (a i))

lemma rank_select_rows_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (f : Fin k → Fin m) :
    (A.submatrix f (Equiv.refl (Fin n))).rank ≤ A.rank := by
  rw [Matrix.rank,Matrix.rank,Matrix.mulVecLin_submatrix,LinearMap.range_comp,LinearMap.range_comp]
  have H : LinearMap.funLeft F F (Equiv.refl (Fin n)).symm = LinearMap.id := by ext; rfl
  rw [H,LinearMap.range_id,Submodule.map_top]
  exact Submodule.finrank_map_le _ _

lemma rank_select_cols_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (g : Fin k → Fin n) :
    (A.submatrix (Equiv.refl (Fin m)) g).rank ≤ A.rank := by
  have h := rank_select_rows_le Aᵀ g
  rw [Matrix.rank_transpose] at h
  exact (Matrix.rank_transpose (A.submatrix (Equiv.refl (Fin m)) g)) ▸ h

theorem fallEval_square_rank {n : ℕ} (a : Fin n → F) (ha : Function.Injective a) :
    (fallEval a n).rank = n := by
  have hdet : (Matrix.vandermonde a).det = (fallEval a n).det :=
    Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde a _
      (fun i => descPochhammer_natDegree F i.val) (fun i => monic_descPochhammer F i.val)
  have hunit : IsUnit (fallEval a n) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (hdet ▸ Matrix.det_vandermonde_ne_zero_iff.mpr ha))
  simpa using Matrix.rank_of_isUnit _ hunit

/-- Evaluation on distinct points of the first L falling factorials has
exact rectangular Vandermonde rank. -/
theorem fallEval_rectangular_rank {n L : ℕ} (a : Fin n → F) (ha : Function.Injective a) :
    (fallEval a L).rank = min n L := by
  apply le_antisymm
  · exact le_min (Matrix.rank_le_height _) (Matrix.rank_le_width _)
  · by_cases h : n ≤ L
    · rw [min_eq_left h]
      have mono := rank_select_cols_le (fallEval a L) (Fin.castLE h)
      have he : (fallEval a L).submatrix (Equiv.refl (Fin n)) (Fin.castLE h) = fallEval a n := rfl
      exact (fallEval_square_rank a ha).symm.le.trans (he ▸ mono)
    · have h' : L ≤ n := by omega
      rw [min_eq_right h']
      have mono := rank_select_rows_le (fallEval a L) (Fin.castLE h')
      have he : (fallEval a L).submatrix (Fin.castLE h') (Equiv.refl (Fin L)) =
          fallEval (a ∘ Fin.castLE h') L := rfl
      exact (fallEval_square_rank _ (ha.comp (Fin.castLE_injective h'))).symm.le.trans (he ▸ mono)

#print axioms fallEval_rectangular_rank
end ToeplitzResidues
