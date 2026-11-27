import Core
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
namespace StanleyGraph
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable def indic (S : Set Band) (v : Band) : ℝ := by
  classical
  exact if v∈S then 1 else 0
/-- Exactly the pairs exposed by one real linear functional on the indicator hull. -/
def exposed (valid : Set Band→Prop) (S T : Set Band) : Prop :=
  S≠T ∧ valid S ∧ valid T ∧ ∃ f : (Band→ℝ) →ₗ[ℝ] ℝ,
    f (indic S)=f (indic T) ∧
    ∀ R, valid R → R≠S → R≠T → f (indic R)<f (indic S)
theorem exposes_symm {valid} {S T} (e : exposed valid S T) : exposed valid T S := by
  obtain ⟨h,hs,ht,f,he,hf⟩ := e
  exact ⟨h.symm,ht,hs,f,he.symm,fun R hR hRT hRS => he ▸ hf R hR hRS hRT⟩
theorem midpoint_block (valid : Set Band→Prop) {S T R U : Set Band}
    (e : exposed valid S T) (hR : valid R) (hU : valid U)
    (hRS : R≠S) (hRT : R≠T) (hm : indic S+indic T=indic R+indic U) : False := by
  obtain ⟨_,_,_,f,he,hf⟩ := e
  have hs := hf R hR hRS hRT
  have hu : f (indic U)≤f (indic S) := by
    by_cases e : U=S
    · simp [e]
    by_cases e' : U=T
    · simpa [e'] using he.ge
    exact (hf U hU e e').le
  have hh := congrArg f hm
  simp only [map_add] at hh
  linarith
theorem necessary_nested {S T : Set Band} (e : exposed ideal S T) : S⊆T ∨ T⊆S := by
  classical
  by_contra! hn
  have hI : ideal (S∩T) := fun _ _ hxy ⟨h1,h2⟩ =>
    ⟨e.2.1 hxy h1,e.2.2.1 hxy h2⟩
  have hU : ideal (S∪T) := fun _ _ hxy h =>
    h.elim (fun h => Or.inl (e.2.1 hxy h)) (fun h => Or.inr (e.2.2.1 hxy h))
  have hS : S∩T≠S := fun h => hn.1 (fun _ hx => (show _∈S∩T from h.symm ▸ hx).2)
  have hT : S∩T≠T := fun h => hn.2 (fun _ hx => (show _∈S∩T from h.symm ▸ hx).1)
  have hm : indic S+indic T=indic (S∩T)+indic (S∪T) := by
    funext x
    by_cases hs : x∈S <;> by_cases ht : x∈T <;> simp [indic,Pi.add_apply,hs,ht]
  exact midpoint_block ideal e hI hU hS hT hm
theorem necessary_cut {I J : Set Band} (e : exposed ideal I J) (hs : I⊆J) (L : Set Band)
    (hL : ∃ v, v∈J ∧ v∉I ∧ v∈L) (hR : ∃ v, v∈J ∧ v∉I ∧ v∉L) :
    ∃ x y, x∈J ∧ x∉I ∧ x∈L ∧ y∈J ∧ y∉I ∧ y∉L ∧ adj x y := by
  classical
  by_contra! hcut
  let P := I∪((J\I)∩L)
  let Q := I∪((J\I)\L)
  have hip : ideal P := by
    intro u v huv h
    rcases h with h | ⟨⟨hj,hn⟩,hl⟩
    · exact Or.inl (e.2.1 huv h)
    · by_cases hu : u∈I
      · exact Or.inl hu
      have uj := e.2.2.1 huv hj
      by_cases hen : u∈L
      · exact Or.inr ⟨⟨uj,hu⟩,hen⟩
      · have hne : u≠v := fun he => hen (he.symm ▸ hl)
        exact False.elim (hcut v u hj hn hl uj hu hen (Or.inr (lt_of_le_of_ne huv hne)))
  have hiq : ideal Q := by
    intro u v huv h
    rcases h with h | ⟨⟨hj,hn⟩,hl⟩
    · exact Or.inl (e.2.1 huv h)
    · by_cases hu : u∈I
      · exact Or.inl hu
      have uj := e.2.2.1 huv hj
      by_cases hen : u∈L
      · have hne : u≠v := fun he => hl (he ▸ hen)
        exact False.elim (hcut u v uj hu hen hj hn hl (Or.inl (lt_of_le_of_ne huv hne)))
      · exact Or.inr ⟨⟨uj,hu⟩,hen⟩
  have hnP : P≠I := by
    obtain ⟨x,hx,hn,hl⟩ := hL
    intro he
    have hh : x∈P := Or.inr ⟨⟨hx,hn⟩,hl⟩
    exact hn (he ▸ hh)
  have hnJ : P≠J := by
    obtain ⟨x,hx,hn,hl⟩ := hR
    intro he
    have hh : x∈P := he.symm ▸ hx
    exact hh.elim hn (fun h => hl h.2)
  have hh : indic I+indic J=indic P+indic Q := by
    funext x
    by_cases hi : x∈I
    · have hj := hs hi
      simp [P,Q,indic,Pi.add_apply,hi,hj]
    · by_cases hj : x∈J <;> by_cases hl : x∈L <;>
        simp [P,Q,indic,Pi.add_apply,hi,hj,hl]
  exact midpoint_block ideal e hip hiq hnP hnJ hh
theorem connected_nested {S T : Set Band} (e : exposed ideal S T) (hs : S⊆T) :
    connected (difference S T) := by
  classical
  have he : difference S T=T\S := by
    ext p
    exact ⟨fun h => h.elim (fun ha => False.elim (ha.2 (hs ha.1))) id,Or.inr⟩
  rw [he]
  constructor
  · by_contra hn
    exact e.1 (Set.Subset.antisymm hs (fun x hx => by
      by_contra h
      exact hn ⟨x,hx,h⟩))
  · intro x hx y hy
    by_contra hn
    let L : Set Band := {z | Relation.ReflTransGen (localAdj (T\S)) x z}
    obtain ⟨p,q,hp1,hp2,hp3,hq1,hq2,hq3,he⟩ :=
      necessary_cut e hs L ⟨x,hx.1,hx.2,Relation.ReflTransGen.refl⟩ ⟨y,hy.1,hy.2,hn⟩
    exact hq3 ((show Relation.ReflTransGen (localAdj (T\S)) x p from hp3).tail
      ⟨⟨hp1,hp2⟩,⟨hq1,hq2⟩,he⟩)
theorem exposed_is_order {S T} (e : exposed ideal S T) : orderEdge S T := by
  have h := necessary_nested e
  refine ⟨e.2.1,e.2.2.1,h,?_⟩
  rcases h with h|h
  · exact connected_nested e h
  · rw [diff_symm]
    exact connected_nested (exposes_symm e) h
#print axioms exposed_is_order
end StanleyGraph
