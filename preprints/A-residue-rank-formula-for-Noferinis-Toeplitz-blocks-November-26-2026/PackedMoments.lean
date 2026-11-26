import SparseKernel
import CommonImage
import FallingVandermonde

open Polynomial Finset
open scoped BigOperators Polynomial Matrix
namespace ToeplitzResidues
variable {F : Type*} [Field F] [CharZero F]

def fiber (S : Finset ℕ) (D : ℕ) (r : Fin D) := S.filter (fun t => t % D = r.val)

noncomputable def momentLin (S : Finset ℕ) (D L : ℕ) (r : Fin D) :
    (fiber S D r → F) →ₗ[F] (Fin L → F) :=
  (Matrix.of (fun (j : Fin L) (t : fiber S D r) => (t.val.descFactorial j.val : F))).mulVecLin

def unpack (S : Finset ℕ) {D : ℕ} (hD : 0<D) (v : (r : Fin D) → fiber S D r → F)
    (t : ℕ) : F :=
  if ht : t∈S then
    v ⟨t%D,Nat.mod_lt _ hD⟩ ⟨t,mem_filter.mpr ⟨ht,rfl⟩⟩
  else 0

lemma unpack_at_fiber (S : Finset ℕ) {D : ℕ} (hD : 0<D)
    (v : (r : Fin D) → fiber S D r → F) (r : Fin D) (t : fiber S D r) :
    unpack S hD v t.val = v r t := by
  obtain ⟨r,hr⟩ := r
  obtain ⟨t,ht⟩ := t
  obtain ⟨hm,he⟩ := mem_filter.mp ht
  change t%D=r at he
  subst r
  rw [unpack,dif_pos hm]

lemma residueSum_unpack (S : Finset ℕ) {D : ℕ} (hD : 0<D) {L : ℕ}
    (v : (r : Fin D) → fiber S D r → F) (r : Fin D) (j : Fin L) :
    residueSum S id (fun t => (t.descFactorial j.val:F)*unpack S hD v t) D r.val =
      momentLin S D L r (v r) j := by
  rw [residueSum,← Finset.sum_filter]
  change (∑ t ∈ fiber S D r, (t.descFactorial j.val:F)*unpack S hD v t) = _
  simp only [momentLin,Matrix.mulVecLin_apply, Matrix.mulVec,dotProduct, Matrix.of_apply]
  rw [← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl (fun t _ => by rw [unpack_at_fiber])

lemma coeff_sparse_unpack (D L R C c : ℕ) (hD : 0<D)
    (v : (r : Fin D) → fiber (positions D L R C c) D r → F)
    (r : Fin D) (t : fiber (positions D L R C c) D r) :
    (outsidePoly D L R C c (unpack (positions D L R C c) hD v)).coeff t.val = v r t := by
  rw [coeff_outsidePoly,if_pos (mem_filter.mp t.property).1,unpack_at_fiber]

lemma matching_moments (D L R C c : ℕ) (hD : 0<D) (r₀ : Fin D)
    (v : (r : Fin D) → fiber (positions D L R C c) D r → F) :
    (∀ j<L, ∃ a : F, ∀ r<D,
      residueSum (positions D L R C c) id
       (fun t => (t.descFactorial j:F)*unpack (positions D L R C c) hD v t) D r=a) ↔
      v ∈ LinearMap.ker (equalMap (momentLin (positions D L R C c) D L) r₀) := by
  rw [equalMap_ker_iff]
  constructor
  · intro H r
    funext j
    obtain ⟨a,ha⟩ := H j.val j.isLt
    rw [← residueSum_unpack _ hD v r j, ← residueSum_unpack _ hD v r₀ j,
      ha _ r.isLt,ha _ r₀.isLt]
  · intro H j hj
    let j' : Fin L := ⟨j,hj⟩
    refine ⟨momentLin (positions D L R C c) D L r₀ (v r₀) j',?_⟩
    intro r hr
    let r' : Fin D := ⟨r,hr⟩
    exact (residueSum_unpack _ hD v r' j').trans (congrFun (H r') j')

#print axioms matching_moments
end ToeplitzResidues
