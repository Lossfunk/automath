import PackedMoments

open Polynomial Finset
open scoped BigOperators Polynomial Matrix
namespace ToeplitzResidues
variable {F : Type*} [Field F] [CharZero F]

theorem residueLin_nullity (S : Finset ℕ) (D L : ℕ) (r : Fin D) :
    Module.finrank F (LinearMap.ker (momentLin (F:=F) S D L r)) =
      (fiber S D r).card-L := by
  let T := fiber S D r
  let m := Fintype.card T
  let en : Fin m ≃ T := (Fintype.equivFin T).symm
  let a : Fin m → F := fun i => ((en i).val:F)
  have ha : Function.Injective a := by
    intro i j hij
    apply en.injective
    apply Subtype.ext
    exact Nat.cast_inj.mp hij
  let A : Matrix (Fin L) T F := Matrix.of (fun j t => (t.val.descFactorial j.val:F))
  have hA : A.submatrix (Equiv.refl (Fin L)) en = (fallEval a L)ᵀ := by
    ext i j
    simp [A,fallEval,a,descPochhammer_eval_eq_descFactorial]
  have hr : A.rank = min m L := by
    rw [← Matrix.rank_submatrix A (Equiv.refl (Fin L)) en,hA,Matrix.rank_transpose]
    exact fallEval_rectangular_rank a ha
  have hh := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  change A.rank + Module.finrank F (LinearMap.ker (momentLin (F:=F) S D L r)) =
    Module.finrank F (T → F) at hh
  rw [Module.finrank_pi,hr] at hh
  change _ = m at hh
  have hm : m = (fiber S D r).card := Fintype.card_coe _
  omega

#print axioms residueLin_nullity
end ToeplitzResidues
