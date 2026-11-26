import OffsetSpan
import CodeConverse
import Mathlib.LinearAlgebra.Dual.Lemmas

open Finset Submodule
open scoped BigOperators
namespace Unshardable
variable {F G M : Type*} [Field F] [Fintype M] [DecidableEq M] [DecidableEq G]
variable (g : M → G)

lemma offset_eval {i : M} (w : G⊕M) (h : w≠Sum.inr i) : offsets (F:=F) w i=0 := by
  cases w with
  | inl j => rfl
  | inr j =>
    have hn : i≠j := by intro he; subst j; exact h rfl
    simp [offsets,Pi.single_eq_of_ne hn]

def groupSum (z : G) : (M → F) →ₗ[F] F :=
  ∑ i ∈ Finset.univ.filter (fun i => g i=z), LinearMap.proj i

lemma groupSum_basis (i : M) (z : G) :
    groupSum (F:=F) g z (basisAt i) = if g i=z then 1 else 0 := by
  classical
  simp only [groupSum,LinearMap.sum_apply,LinearMap.proj_apply,basisAt]
  by_cases hi : i∈Finset.univ.filter (fun i => g i=z)
  · rw [Finset.sum_eq_single_of_mem i hi]
    · rw [if_pos (Finset.mem_filter.mp hi).2, Pi.single_eq_same]
    · intro d _ hd
      simp [Pi.single_eq_of_ne hd]
  · rw [if_neg (by simpa using hi)]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : j≠i := fun he => hi (he ▸ hj)
    simp [Pi.single_eq_of_ne hne]

lemma basis_mem_differences_iff (T : Finset (G⊕M)) (i : M) :
    basisAt (F:=F) i ∈ differenceSpace g T ↔ Sum.inr i∈T ∧ Sum.inl (g i)∈T := by
  classical
  constructor
  · intro hb
    have hl : Sum.inr i∈T := by
      by_contra h
      have HS : differenceSpace (F:=F) g T ≤ LinearMap.ker (LinearMap.proj i) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨w,rfl⟩
        apply LinearMap.mem_ker.mpr
        change diff (F:=F) g T w.val i = 0
        have hw : w.val≠Sum.inr i := fun he => h (he ▸ (Finset.mem_filter.mp w.property).1)
        have hwp : pivot g T (group g w.val) ≠ Sum.inr i := fun he =>
          h (he ▸ pivot_mem g T (Finset.mem_image_of_mem _ (Finset.mem_filter.mp w.property).1))
        simp [diff,offset_eval (F:=F) w.val hw,offset_eval (F:=F) _ hwp]
      have hc := LinearMap.mem_ker.mp (HS hb)
      change basisAt (F:=F) i i = 0 at hc
      simp [basisAt] at hc
    refine ⟨hl,?_⟩
    by_contra hh
    let s := groupSum (F:=F) g (g i)
    have HS : differenceSpace (F:=F) g T ≤ LinearMap.ker s := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,rfl⟩
      apply LinearMap.mem_ker.mpr
      obtain ⟨j,hj⟩ := nonpivot_is_leaf g T w.property
      have ht : pivot g T (g j)∈T := pivot_mem g T
        (Finset.mem_image.mpr ⟨w.val,(Finset.mem_filter.mp w.property).1,by simp [hj,group]⟩)
      have he := pivot_group g T (g j)
      simp only [diff,hj,group,Sum.elim_inr,map_sub]
      change s (basisAt j) - s (offsets (pivot g T (g j))) = 0
      cases hp : pivot g T (g j) with
      | inl k =>
        have hk : k=g j := by simpa [hp,group] using he
        have hne : g j ≠ g i := fun h => hh (by rw [hp,hk,h] at ht; exact ht)
        simp [s,groupSum_basis,hne,offsets]
      | inr k =>
        have hk : g k=g j := by simpa [hp,group] using he
        change s (basisAt j) - s (basisAt k) = 0
        simp [s,groupSum_basis,hk]
    have hc := LinearMap.mem_ker.mp (HS hb)
    simpa [s,groupSum_basis] using hc
  · rintro ⟨hl,hh⟩
    have hv := diff_mem (F:=F) g T hl
    simpa [diff,group,pivot,hh,offsets,basisAt] using hv

def column (a : G → M → F) (w : G⊕M) : M → F :=
  a (group g w) + offsets w

def survivalSpan (a : G → M → F) (T : Finset (G⊕M)) : Submodule F (M → F) :=
  Submodule.span F (column g a '' (T : Set (G⊕M)))

noncomputable def anchorsOffset (T : Finset (G⊕M)) (j : G) : M → F := offsets (pivot g T j)

lemma difference_le_survival (a : G → M → F) (T : Finset (G⊕M)) :
    differenceSpace (F:=F) g T ≤ survivalSpan g a T := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  have hw : w.val∈T := (Finset.mem_filter.mp w.property).1
  have hp := pivot_mem g T (Finset.mem_image_of_mem (group g) hw)
  have hcol (w' : G⊕M) (h' : w'∈T) : column g a w' ∈ survivalSpan g a T :=
    Submodule.subset_span ⟨w',h',rfl⟩
  have h := Submodule.sub_mem _ (hcol w.val hw) (hcol _ hp)
  simpa [column,pivot_group,add_sub_add_left_eq_sub,diff] using h

theorem survivalSpan_decompose (a : G → M → F) (T : Finset (G⊕M)) :
    survivalSpan g a T = differenceSpace (F:=F) g T ⊔
      Submodule.span F ((fun j => a j + anchorsOffset (F:=F) g T j) '' ((groups g T : Finset G) : Set G)) := by
  let P := differenceSpace (F:=F) g T
  let Q := Submodule.span F ((fun j => a j + anchorsOffset (F:=F) g T j) '' (↑(groups g T) : Set G))
  change survivalSpan g a T=P⊔Q
  have hr (j : G) (hj : j∈groups g T) :
      a j + anchorsOffset (F:=F) g T j ∈ survivalSpan g a T := by
    have h : column g a (pivot g T j) ∈ survivalSpan g a T :=
      Submodule.subset_span ⟨_,pivot_mem g T hj,rfl⟩
    simpa [column,pivot_group,anchorsOffset] using h
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    have hp : diff (F:=F) g T w∈P := diff_mem g T hw
    have hq : a (group g w) + anchorsOffset g T (group g w) ∈ Q :=
      Submodule.subset_span ⟨group g w,Finset.mem_image_of_mem _ hw,rfl⟩
    apply Submodule.mem_sup.mpr
    exact ⟨_,hp,_,hq,by simp [diff,anchorsOffset,column]; abel⟩
  · apply sup_le (difference_le_survival g a T)
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact hr j hj

#print axioms basis_mem_differences_iff
#print axioms survivalSpan_decompose
end Unshardable
