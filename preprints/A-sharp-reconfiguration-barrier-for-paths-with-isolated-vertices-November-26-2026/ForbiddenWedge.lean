import EditGraphProduct
import SharpThreshold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

namespace EditGraphProduct
open MatchingComponent

variable {V : Type*}

private def pathEdge (a b : Fin 3) : Prop := (a = 1 ∧ b ≠ 1) ∨ (b = 1 ∧ a ≠ 1)

/-- Standard forbidden graph (P_3 \sqcup tK_1), on Fin 3 ⊕ Fin t. -/
def ForbiddenWedge (t : ℕ) : Graph (Fin 3 ⊕ Fin t) where
  adj
  | .inl a, .inl b => pathEdge a b
  | _, _ => False
  symm := by
    intro a b h
    cases a <;> cases b <;>
      first | exact Or.comm.mp h | exact h
  loopless := by
    intro x h
    cases x with
    | inl a => exact h.elim (fun h => h.2 h.1) (fun h => h.2 h.1)
    | inr a => exact h

private def labelGadget (a b c : V) (i : Fin 3) : V :=
  if i = 0 then a else if i = 1 then b else c

theorem contains_wedge_iff (t : ℕ) (G : Graph V) :
    Contains (ForbiddenWedge t) G ↔ G.HasWedgeIsolates t := by
  classical
  constructor
  · rintro ⟨f,hf,ha⟩
    let a : V := f (Sum.inl 0)
    let b : V := f (Sum.inl 1)
    let c : V := f (Sum.inl 2)
    let e : Fin t → V := f ∘ Sum.inr
    have he : Function.Injective e := hf.comp Sum.inr_injective
    let s : Finset V := Finset.univ.image e
    have hab : G.adj b a := (ha (.inl 1) (.inl 0)).mp (by change pathEdge 1 0; simp [pathEdge])
    have hbc : G.adj b c := (ha (.inl 1) (.inl 2)).mp (by change pathEdge 1 2; simp [pathEdge])
    have hac : ¬ G.adj a c := fun h => (by simp [pathEdge] : ¬ pathEdge 0 2) ((ha (.inl 0) (.inl 2)).mpr h)
    refine ⟨a,b,c,hf.ne (fun he => (by decide : (0:Fin 3) ≠ 2) (Sum.inl.inj he)),hab,hbc,hac,s,?_,?_,?_⟩
    · simp [s,Finset.card_image_of_injective _ he]
    · intro x y hx hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      intro hadj
      exact (ha (.inr i) (.inr j)).mpr hadj
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      refine ⟨hf.ne Sum.inr_ne_inl,hf.ne Sum.inr_ne_inl,hf.ne Sum.inr_ne_inl,
        fun h => (ha (.inl 0) (.inr i)).mpr h,
        fun h => (ha (.inl 1) (.inr i)).mpr h,
        fun h => (ha (.inl 2) (.inr i)).mpr h⟩
  · rintro ⟨a,b,c,hac,hba,hbc,hno,s,hs,hI,hOut⟩
    have hab : a ≠ b := fun h => G.loopless b (h ▸ hba)
    have hbc' : b ≠ c := fun h => G.loopless b (h.symm ▸ hbc)
    let w := labelGadget a b c
    let g : Fin t → V := fun i => ((Finset.equivFinOfCardEq hs).symm i : V)
    have hg (i : Fin t) : g i ∈ s := ((Finset.equivFinOfCardEq hs).symm i).property
    have ginj : Function.Injective g := fun _ _ h =>
      (Finset.equivFinOfCardEq hs).symm.injective (Subtype.ext h)
    have winj : Function.Injective w := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [w,labelGadget]
    have no (i : Fin 3) (j : Fin t) : g j ≠ w i := by
      obtain ⟨ha,hb,hc,_,_,_⟩ := hOut (g j) (hg j)
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
    refine ⟨Sum.elim w g, ?_,?_⟩
    · rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (winj h)
      · exact False.elim (no i j h.symm)
      · exact False.elim (no j i h)
      · exact congrArg Sum.inr (ginj h)
    · rintro (i|i) (j|j)
      · have h00 : ¬G.adj a a := G.loopless a
        have h11 : ¬G.adj b b := G.loopless b
        have h22 : ¬G.adj c c := G.loopless c
        have h01 : G.adj a b := G.symm hba
        have h21 : G.adj c b := G.symm hbc
        have h20 : ¬G.adj c a := fun h => hno (G.symm h)
        fin_cases i <;> fin_cases j <;>
          simp_all [ForbiddenWedge,pathEdge, w, labelGadget]
      · obtain ⟨_,_,_,ha,hb,hc⟩ := hOut (g j) (hg j)
        fin_cases i
        · exact ⟨False.elim,ha⟩
        · exact ⟨False.elim,hb⟩
        · exact ⟨False.elim,hc⟩
      · obtain ⟨_,_,_,ha,hb,hc⟩ := hOut (g i) (hg i)
        fin_cases j
        · exact ⟨False.elim,fun h => ha (G.symm h)⟩
        · exact ⟨False.elim,fun h => hb (G.symm h)⟩
        · exact ⟨False.elim,fun h => hc (G.symm h)⟩
      · exact ⟨False.elim,hI (hg i) (hg j)⟩

private theorem reach_reverse (t : ℕ) (G K : Graph V) (h : Graph.Reach t G K) :
    Graph.Reach t K G := by
  induction h with
  | refl => exact .refl
  | tail _ hm hi =>
    have rev : Graph.FreeEdit t _ _ := ⟨hm.2.1,hm.1,hm.2.2.elim (fun h=>.inl h.symm)
      (fun ⟨p,q,hn,hh⟩=>.inr ⟨p,q,hn,fun a b h=>(hh a b h).symm⟩)⟩
    exact (Relation.ReflTransGen.single rev).trans hi

theorem related_to_wedge_reach {t : ℕ} {G K : Space (ForbiddenWedge t) V}
    (h : related G K) : Graph.Reach t G.val K.val := by
  induction h with
  | rel x y h =>
    exact .single ⟨fun a=>x.property ((contains_wedge_iff t x.val).mpr a),
      fun a=>y.property ((contains_wedge_iff t y.val).mpr a),h⟩
  | refl _ => exact .refl
  | symm _ _ _ hi => exact reach_reverse t _ _ hi
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

/-- In the exact generic forbidden-induced-copy edit graph, there are at
least two components at the obstruction order and every larger order. -/
theorem wedge_has_multiple_components (t n : ℕ) (hn : 2*t+3 ≤ n) :
    2 ≤ componentCount (ForbiddenWedge t) (Fin n) := by
  classical
  let E : Space (ForbiddenWedge t) (Fin n) := ⟨Graph.empty (Fin n),
    fun h => Graph.matching_free Graph.empty_matching t ((contains_wedge_iff t _).mp h)⟩
  let K : Space (ForbiddenWedge t) (Fin n) := ⟨Graph.complete (Fin n),
    fun h => Graph.complete_free t ((contains_wedge_iff t _).mp h)⟩
  letI : Fintype (Components (ForbiddenWedge t) (Fin n)) := Fintype.ofFinite _
  change 2 ≤ Fintype.card (Components (ForbiddenWedge t) (Fin n))
  let S := componentsSetoid (ForbiddenWedge t) (Fin n)
  have hnq : Quotient.mk S E ≠ Quotient.mk S K := by
    intro h
    exact Graph.empty_complete_separated t n hn (related_to_wedge_reach (Quotient.exact h))
  let f (b : Bool) : Components (ForbiddenWedge t) (Fin n) :=
    if b then Quotient.mk _ E else Quotient.mk _ K
  have hi : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;> simp_all [f]
    exact hnq ((componentsSetoid _ _).symm h)
  simpa using Fintype.card_le_of_injective f hi

#print axioms contains_wedge_iff
#print axioms wedge_has_multiple_components
end EditGraphProduct
