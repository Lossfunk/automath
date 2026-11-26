import AllLocalities

open Finset
namespace Unshardable
variable {A : Type*} [Fintype A] [DecidableEq A]

def cyclicWindow {k l : ℕ} [NeZero k] (h : l≤k) (i : Fin k) : Finset (Fin k) :=
  (Finset.univ : Finset (Fin l)).image (fun j => i+Fin.castLE h j)

lemma cyclicWindow_card {k l : ℕ} [NeZero k] (h : l≤k) (i : Fin k) :
    (cyclicWindow h i).card=l := by
  unfold cyclicWindow
  have hinj : Function.Injective (fun j : Fin l => i+Fin.castLE h j) := by
    intro j q H
    exact Fin.ext (congrArg (fun z : Fin k => z.val) (show Fin.castLE h j=Fin.castLE h q from add_left_cancel H))
  rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]

lemma cyclicWindow_mem_self {k l : ℕ} [NeZero k] (hl : 0<l) (h : l≤k) (i : Fin k) :
    i∈cyclicWindow h i := by
  refine Finset.mem_image.mpr ⟨⟨0,hl⟩,Finset.mem_univ _,?_⟩
  have hzero : Fin.castLE h (⟨0,hl⟩ : Fin l) = (0 : Fin k) := Fin.ext rfl
  rw [hzero,add_zero]

def starts {k l : ℕ} [NeZero k] (h : l≤k) (v : Fin k) : Finset (Fin k) :=
  (Finset.univ : Finset (Fin l)).image (fun j => v-Fin.castLE h j)

lemma starts_card {k l : ℕ} [NeZero k] (h : l≤k) (v : Fin k) :
    (starts h v).card=l := by
  unfold starts
  have hinj : Function.Injective (fun j : Fin l => v-Fin.castLE h j) := by
    intro j q H
    exact Fin.ext (congrArg (fun z : Fin k => z.val) (show Fin.castLE h j=Fin.castLE h q from sub_right_injective H))
  rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]

lemma starts_mem {k l : ℕ} [NeZero k] (h : l≤k) {i v : Fin k} (hi : i∈starts h v) :
    v∈cyclicWindow h i := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,sub_add_cancel _ _⟩

/-- Every alphabet of size at least three attains the maximum possible
unit-rate unshardability exactly equal to the locality allowance. -/
theorem unit_all_localities (k l : ℕ) (hl : 1≤l) (hk : l≤k) (hA : 3≤Fintype.card A) :
    ∃ C : (Fin k→A) → Fin k→A, Function.Involutive C ∧ LocalityAt C l ∧
      (∀ s, GapAt C s ↔ s≤l) := by
  classical
  letI : NeZero k := ⟨by omega⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin 3) (β:=A) (by simpa using hA)
  let z := e 0
  let o := e 1
  let m := e 2
  have hzo : z≠o := fun h => (by decide : (0:Fin 3)≠1) (e.injective h)
  have hz : m≠z := fun h => (by decide : (2:Fin 3)≠0) (e.injective h)
  have ho : m≠o := fun h => (by decide : (2:Fin 3)≠1) (e.injective h)
  let W := cyclicWindow hk
  let C := windowCode z o m W
  have hv : Function.Involutive C := window_involutive z o m hz ho W
  have hdet (i : Fin k) (T : Finset (Fin k)) : Determines C T i ↔ W i ⊆ T :=
    window_det z o m hzo hz ho W i (cyclicWindow_mem_self hl hk i) T
  have hloc : LocalityAt C l := fun i =>
    ⟨W i,(cyclicWindow_card hk i).le,(hdet i _).mpr (Finset.Subset.refl _)⟩
  refine ⟨C,hv,hloc,fun s => ?_⟩
  constructor
  · exact unit_general_upper C (by omega) (by simp; omega) l s hloc
  · intro hle T hT
    obtain ⟨v,hv⟩ : ∃ v : Fin k, v∉T := by
      by_contra! h
      have hU : determined C T=Finset.univ := by
        ext i
        simp only [Finset.mem_univ,mem_determined,iff_true]
        exact (hdet i T).mpr (fun w _ => h w)
      simp [hU] at hT
    have hsub : starts hk v ⊆ Finset.univ \ determined C T := by
      intro i hi
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hd => ?_⟩
      have H := (hdet i T).mp ((mem_determined C T i).mp hd)
      exact hv (H (starts_mem hk hi))
    have H := Finset.card_le_card hsub
    rw [starts_card,Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ] at H
    exact hle.trans H

#print axioms unit_all_localities
end Unshardable
