import GreedyAnchors
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

open Finset Submodule
open scoped BigOperators
namespace Unshardable
variable {F G M : Type*} [Field F] [Fintype M] [DecidableEq M] [DecidableEq G]
variable (g : M → G)

def group : G⊕M → G := Sum.elim id g

def offsets : G⊕M → M → F := Sum.elim (fun _ => 0) (fun i => Pi.single i 1)

def basisAt (i : M) : M → F := Pi.single i 1

def groups (T : Finset (G⊕M)) : Finset G := T.image (group g)

noncomputable def pivot (T : Finset (G⊕M)) (j : G) : G⊕M :=
  if Sum.inl j∈T then Sum.inl j else
    if h : j∈groups g T then Classical.choose (Finset.mem_image.mp h) else Sum.inl j

lemma pivot_mem (T : Finset (G⊕M)) {j : G} (hj : j∈groups g T) : pivot g T j∈T := by
  classical
  by_cases h : Sum.inl j∈T
  · simp [pivot,h]
  · simp only [pivot,if_neg h,dif_pos hj]
    exact (Classical.choose_spec (Finset.mem_image.mp hj)).1

lemma pivot_group (T : Finset (G⊕M)) (j : G) : group g (pivot g T j)=j := by
  classical
  by_cases h : Sum.inl j∈T
  · simp [pivot,h,group]
  · by_cases hj : j∈groups g T
    · simp only [pivot,if_neg h,dif_pos hj]
      exact (Classical.choose_spec (Finset.mem_image.mp hj)).2
    · simp [pivot,h,hj,group]

noncomputable def nonpivotFilter (T : Finset (G⊕M)) : Finset (G⊕M) :=
  T.filter (fun w => w≠pivot g T (group g w))

lemma nonpivot_is_leaf (T : Finset (G⊕M)) {w : G⊕M} (hw : w ∈ nonpivotFilter g T) :
    ∃ i : M, w=Sum.inr i := by
  cases w with
  | inl j =>
    have ht : Sum.inl j∈T := (Finset.mem_filter.mp hw).1
    exact ((Finset.mem_filter.mp hw).2 (by simp [group,pivot,ht])).elim
  | inr i => exact ⟨i,rfl⟩

lemma card_nonpivot (T : Finset (G⊕M)) :
    (nonpivotFilter g T).card + (groups g T).card=T.card := by
  classical
  let P := (groups g T).image (pivot g T)
  have he : nonpivotFilter g T = T\P := by
    ext w
    simp only [nonpivotFilter,Finset.mem_filter,Finset.mem_sdiff]
    constructor
    · intro h
      refine ⟨h.1,?_⟩
      intro hw
      obtain ⟨j,_,hw⟩ := Finset.mem_image.mp hw
      exact h.2 (by rw [← hw,pivot_group])
    · intro h
      refine ⟨h.1,?_⟩
      intro hs
      exact h.2 (Finset.mem_image.mpr ⟨group g w,Finset.mem_image_of_mem _ h.1,hs.symm⟩)
  have hc : P.card=(groups g T).card := Finset.card_image_of_injective _ (fun j k hh => by
    have hh' := congrArg (group g) hh
    simpa only [pivot_group] using hh')
  have hsub : P ⊆ T := by
    intro w hw
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
    exact pivot_mem g T hj
  rw [he,← hc,Finset.card_sdiff_add_card_eq_card hsub]

noncomputable def diff (T : Finset (G⊕M)) (w : G⊕M) : M → F :=
  offsets w - offsets (pivot g T (group g w))

noncomputable def differenceSpace (T : Finset (G⊕M)) : Submodule F (M → F) :=
  Submodule.span F (Set.range (fun w : nonpivotFilter g T => diff g T w.val))

lemma diff_mem (T : Finset (G⊕M)) {w : G⊕M} (hw : w∈T) :
    diff (F:=F) g T w ∈ differenceSpace g T := by
  classical
  by_cases h : w=pivot g T (group g w)
  · have he : diff (F:=F) g T w=0 := sub_eq_zero.mpr (congrArg offsets h)
    rw [he]; exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨w,Finset.mem_filter.mpr ⟨hw,h⟩⟩,rfl⟩

lemma pivot_not_nonpivot (T : Finset (G⊕M)) (z : G) : pivot g T z∉nonpivotFilter g T := by
  intro hz
  exact (Finset.mem_filter.mp hz).2 (by rw [pivot_group])

lemma diff_pivot_eval (T : Finset (G⊕M)) {w : G⊕M} (hw : w∈nonpivotFilter g T)
    {i : M} (hi : Sum.inr i∈nonpivotFilter g T) :
    diff (F:=F) g T w i = if w=Sum.inr i then 1 else 0 := by
  classical
  obtain ⟨k,rfl⟩ := nonpivot_is_leaf g T hw
  have hneq : pivot g T (g k) ≠ Sum.inr i := by
    intro he
    exact pivot_not_nonpivot g T (g k) (he.symm ▸ hi)
  have hp : offsets (F:=F) (pivot g T (g k)) i=0 := by
    cases hx : pivot g T (g k) with
    | inl j => rfl
    | inr j =>
      have hn : i≠j := by intro e; subst i; exact hneq hx
      simp [offsets,Pi.single_eq_of_ne hn]
  change basisAt (F:=F) k i - offsets (F:=F) (pivot g T (g k)) i = _
  unfold basisAt
  rw [hp,sub_zero]
  simp only [Sum.inr.injEq]
  by_cases hk : k=i
  · subst k
    simp
  · simp [Pi.single_eq_of_ne (Ne.symm hk),hk]

lemma differences_independent (T : Finset (G⊕M)) :
    LinearIndependent F (fun w : nonpivotFilter g T => diff g T (F:=F) w.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro coeff hz w
  obtain ⟨i,hi⟩ := nonpivot_is_leaf g T w.property
  have he := congrFun hz i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
  have H (x : nonpivotFilter g T) :
      diff (F:=F) g T x.val i = if x=w then 1 else 0 := by
    rw [diff_pivot_eval g T x.property (hi ▸ w.property)]
    congr 1
    apply propext
    exact ⟨fun h => Subtype.ext (h.trans hi.symm),fun h => h ▸ hi⟩
  simpa [H, mul_ite, Finset.sum_ite_eq'] using he

lemma difference_rank (T : Finset (G⊕M)) :
    Module.finrank F (differenceSpace (F:=F) g T) + (groups g T).card = T.card := by
  rw [differenceSpace, finrank_span_eq_card (differences_independent (F:=F) g T), Fintype.card_coe]
  exact card_nonpivot g T

#print axioms difference_rank
end Unshardable
