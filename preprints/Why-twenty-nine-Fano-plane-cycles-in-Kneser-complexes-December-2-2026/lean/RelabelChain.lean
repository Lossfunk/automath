import RelabelBoundary
import ConeExactSequence

namespace KneserIntegral.Relabel
open Finset SignedFaces SquareZero
open scoped BigOperators
variable {A B : Type*} [LinearOrder A] [LinearOrder B] [Fintype A] [Fintype B]
variable (F : Finset A → Prop) (G : Finset B → Prop) (f : A→B)
variable (fd : ∀ s, F s → ∀ i, F (s.erase i))
variable (gd : ∀ s, G s → ∀ i, G (s.erase i))
variable (mapFace : ∀ s, F s → G (s.image f))
noncomputable local instance (f : A→B) (s : Finset A) : Decidable (Set.InjOn f ↑s) := Classical.propDecidable _

noncomputable def mat : Matrix (Face G) (Face F) ℤ :=
  fun a b => entry f a.val b.val

include fd in
theorem mat_mul_source (a : Face G) (s : Face F) :
    (mat F G f * diffMatrix F) a s =
      ∑ i∈s.val, sign s.val i * entry f a.val (s.val.erase i) := by
  classical
  simp only [Matrix.mul_apply,mat,diffMatrix, coeff,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  let t : Face F := ⟨s.val.erase i,fd s.val s.property i⟩
  rw [sum_eq_single t]
  · change entry f a.val (s.val.erase i) *
      (if s.val.erase i=s.val.erase i then sign s.val i else 0)=_
    simp [mul_comm]
  · intro u _ hu
    have ne : u.val≠s.val.erase i := fun p => hu (Subtype.ext p)
    simp [ne]
  · simp

include mapFace in
theorem mat_mul_target (a : Face G) (s : Face F) :
    (diffMatrix G * mat F G f) a s =
      if Set.InjOn f ↑s.val then orientation f s.val * coeff a.val (s.val.image f) else 0 := by
  classical
  simp only [Matrix.mul_apply,mat,diffMatrix]
  by_cases inj : Set.InjOn f ↑s.val
  · rw [if_pos inj]
    let t : Face G := ⟨s.val.image f,mapFace s.val s.property⟩
    rw [sum_eq_single t]
    · rw [entry_eq _ _ _ inj]
      change coeff a.val (s.val.image f) *
        (if s.val.image f=s.val.image f then orientation f s.val else 0)=_
      simp [mul_comm]
    · intro u _ hu
      rw [entry_eq _ _ _ inj]
      have ne : s.val.image f≠u.val := fun h => hu (Subtype.ext h.symm)
      simp [ne]
    · simp
  · rw [if_neg inj]
    apply sum_eq_zero
    intro u _
    unfold entry
    rw [if_neg (fun h => inj h.1),mul_zero]

include fd mapFace in
theorem matrices_commute (a : Face G) (s : Face F) :
    (diffMatrix G * mat F G f) a s = (mat F G f * diffMatrix F) a s := by
  rw [mat_mul_target F G f mapFace,mat_mul_source F G f fd]
  exact entry_chain _ _ _

noncomputable def chain : (Face F → ℤ) →ₗ[ℤ] (Face G → ℤ) :=
  (mat F G f).mulVecLin

include mapFace in
theorem commutes (x : Face F → ℤ) :
    (complex G gd).d (chain F G f x)=chain F G f ((complex F fd).d x) := by
  change (diffMatrix G).mulVecLin ((mat F G f).mulVecLin x) =
    (mat F G f).mulVecLin ((diffMatrix F).mulVecLin x)
  have h : diffMatrix G * mat F G f = mat F G f * diffMatrix F := by
    ext a s
    exact matrices_commute F G f fd mapFace a s
  rw [←LinearMap.comp_apply,←LinearMap.comp_apply,←Matrix.mulVecLin_mul,←Matrix.mulVecLin_mul,h]

noncomputable def homology : (complex F fd).Homology →ₗ[ℤ] (complex G gd).Homology :=
  Complex.homologyMap (chain F G f) (commutes F G f fd gd mapFace)

theorem entry_grade (a : Face G) (s : Face F) (h : mat F G f a s ≠0) :
    a.val.card=s.val.card := by
  classical
  change entry f a.val s.val≠0 at h
  unfold entry at h
  split at h
  · rename_i he
    rw [←he.2]
    exact card_image_of_injOn he.1
  · exact False.elim (h rfl)

#print axioms commutes
#print axioms homology
#print axioms entry_grade
end KneserIntegral.Relabel
