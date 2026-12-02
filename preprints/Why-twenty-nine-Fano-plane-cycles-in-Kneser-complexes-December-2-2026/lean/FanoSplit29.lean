import FanoAmbientRows
import HeightHomology
import Mathlib.LinearAlgebra.Matrix.Block

namespace KneserIntegral.Fano
open Finset SignedFaces SquareZero HeightHomology
open KneserColumn (Triple)
open scoped BigOperators
variable {I : Type*} [DecidableEq I] [Fintype I] [LinearOrder (Triple I)]
local instance (priority := 2000) : DecidableEq (Triple I) := LinearOrder.toDecidableEq
local instance (priority := 2000) : DecidableEq (CubeCycle.Alphabet 7) := LinearOrder.toDecidableEq
set_option linter.unusedSectionVars false

abbrev edgeHeight (a : Ambient (I:=I)) := a.val.card
noncomputable abbrev H6 := grade (edgeHeight (I:=I)) (ambientComplex (I:=I)) 7

theorem marker_card (f : Points ↪ I) (b : Choice) : edgeHeight (marker f b)=7 := by
  unfold edgeHeight marker
  rw [card_image_of_injective _ (lift_inj f)]
  unfold CubeCycle.facet
  rw [card_image_of_injective _ (CubeCycle.tag_inj _ _)]
  simp

theorem same_grade (f : Points ↪ I) :
    On (edgeHeight (I:=I)) 7 (pairedCycle f) := by
  intro a h
  rw [pairedCycle_formula]
  apply sum_eq_zero
  intro b _
  exact if_neg (fun e : marker f b = a => h (e ▸ marker_card f b))

noncomputable def cl (f : Points ↪ I) (i : Fin 29) : H6 (I:=I) :=
  ⟨Complex.q _ ⟨pairedCycle (relabelled f i),pairedCycle_closed (relabelled f i)⟩,
    ⟨⟨pairedCycle (relabelled f i),pairedCycle_closed (relabelled f i)⟩,same_grade _,rfl⟩⟩

def evalCycle (f : Points ↪ I) :
    (ambientComplex (I:=I)).cycles →ₗ[ℤ] (Fin 29→ℤ) where
  toFun x i := x.val (markRow f (child i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem boundaries_in_ker (f : Points ↪ I) :
    (ambientComplex (I:=I)).boundaries ≤ LinearMap.ker (evalCycle f) := by
  rintro a ⟨x,rfl⟩
  funext i
  change (∑ b : Ambient (I:=I), coeff (markRow f (child i)).val b.val * x b)=0
  simp [row_maximal]

noncomputable def read (f : Points ↪ I) : H6 (I:=I) →ₗ[ℤ] (Fin 29→ℤ) :=
  ((ambientComplex (I:=I)).boundaries.liftQ (evalCycle f) (boundaries_in_ker f)).comp
    (H6 (I:=I)).subtype

theorem read_cl (f : Points ↪ I) (i j : Fin 29) :
    read f (cl f j) i = pairedCycle (relabelled f j) (markRow f (child i)) := rfl

noncomputable def write (f : Points ↪ I) : (Fin 29→ℤ) →ₗ[ℤ] H6 (I:=I) where
  toFun x := ∑ i, x i • cl f i
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' r x := by simp [mul_smul,smul_sum]

noncomputable def frame (f : Points ↪ I) : Matrix (Fin 29) (Fin 29) ℤ :=
  fun i j => pairedCycle (relabelled f j) (markRow f (child i))

theorem eval_frame (f : Points ↪ I) (x : Fin 29→ℤ) :
    read f (write f x)= (frame f).mulVecLin x := by
  funext i
  change (read f) (∑ j, x j • cl f j) i=∑ j, frame f i j*x j
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,read_cl,frame]
  apply sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem frame_det_unit (f : Points ↪ I) : IsUnit (frame f).det := by
  have ht : (frame f).BlockTriangular id := by
    intro i j hij
    change j < i at hij
    have sc : child j < child i := by
      change j.val < i.val at hij
      change j.val+1 < i.val+1
      omega
    apply cycle_rows f j (child i)
    · exact (lt_trans (parent_earlier j) sc).ne'
    · exact sc.ne'
  rw [Matrix.det_of_upperTriangular ht]
  apply Finset.prod_induction _ IsUnit (fun _ _ a b => a.mul b) isUnit_one
  intro i _
  exact cycle_diagonal f i

noncomputable def splitWrite (f : Points ↪ I) : (Fin 29→ℤ) →ₗ[ℤ] H6 (I:=I) :=
  (write f).comp (matrixEquiv (frame f) (frame_det_unit f)).symm.toLinearMap

/-- Actual integral degree-six homology contains a split rank-29 piece on
each embedded seven-point support. The map back consists of maximal-face
evaluations; it is a left inverse to the explicit combinations of cycles. -/
theorem split_rank29 (f : Points ↪ I) : Function.LeftInverse (read f) (splitWrite f) := by
  intro x
  change read f (write f ((matrixEquiv (frame f) (frame_det_unit f)).symm x))=x
  rw [eval_frame,←matrixEquiv_apply (frame f) (frame_det_unit f),LinearEquiv.apply_symm_apply]

#print axioms marker_card
#print axioms frame_det_unit
#print axioms split_rank29
end KneserIntegral.Fano
