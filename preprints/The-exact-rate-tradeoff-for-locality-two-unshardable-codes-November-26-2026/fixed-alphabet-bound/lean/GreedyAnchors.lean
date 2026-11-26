import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset Submodule
open scoped BigOperators
namespace Unshardable
variable {F X : Type*} [Field F] [Fintype F] [Fintype X] [AddCommGroup X] [Module F X]
  [FiniteDimensional F X]

lemma avoid_translates {J : Type*} (J₀ : Finset J) (W : J → Submodule F X) (v : J → X)
    (hK : 0<Module.finrank F X) (hJ : J₀.card<Fintype.card F)
    (hW : ∀ j∈J₀, Module.finrank F (W j) < Module.finrank F X) :
    ∃ a : X, ∀ j∈J₀, a+v j ∉ W j := by
  classical
  let K := Module.finrank F X
  let q := Fintype.card F
  let bad (j : J) : Finset X := Finset.univ.filter (fun a => a+v j∈W j)
  have hb (j : J) (hj : j∈J₀) : (bad j).card ≤ q^(K-1) := by
    have e : bad j ≃ W j :=
      { toFun := fun a => ⟨a.val+v j, (Finset.mem_filter.mp a.property).2⟩
        invFun := fun b => ⟨b.val-v j, by simp [bad,b.property]⟩
        left_inv := fun a => Subtype.ext (add_sub_cancel_right _ _)
        right_inv := fun b => Subtype.ext (sub_add_cancel _ _) }
    rw [← Fintype.card_coe, Fintype.card_congr e, Module.card_eq_pow_finrank (K:=F)]
    exact Nat.pow_le_pow_right (Fintype.card_pos_iff.mpr inferInstance) (by
      have H := hW j hj
      change Module.finrank F (W j) < K at H
      omega)
  have htotal : (J₀.biUnion bad).card ≤ J₀.card*q^(K-1) := by
    calc
      _ ≤ ∑ j∈J₀,(bad j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j∈J₀,q^(K-1) := Finset.sum_le_sum hb
      _ = _ := by simp
  have hq : 0<q := Fintype.card_pos_iff.mpr inferInstance
  have hk : K-1+1=K := by dsimp [K]; omega
  have ht : (J₀.biUnion bad).card < (Finset.univ : Finset X).card := by
    rw [Finset.card_univ,Module.card_eq_pow_finrank (K:=F)]
    change _ < q^K
    rw [← hk]
    rw [pow_succ]
    exact htotal.trans_lt (by
      rw [Nat.mul_comm (q^(K-1))]
      exact Nat.mul_lt_mul_of_pos_right hJ (pow_pos hq _))
  obtain ⟨a,_,hn⟩ := Finset.exists_mem_not_mem_of_card_lt_card ht
  refine ⟨a,?_⟩
  intro j hj ha
  exact hn (Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩)

lemma increase_rank {P : Submodule F X} {v : X} (hv : v∉P) :
    Module.finrank F (↥(P ⊔ F ∙ v) : Type _) = Module.finrank F P + 1 := by
  have hh := Submodule.finrank_sup_add_finrank_inf_eq P (F ∙ v)
  rw [(disjoint_span_singleton_of_not_mem hv).eq_bot,finrank_bot,add_zero,
    finrank_span_singleton (show v≠0 by rintro rfl; exact hv P.zero_mem)] at hh
  exact hh

variable {J G : Type*} [Fintype J] [Fintype G] [DecidableEq G]
variable (W : J → Submodule F X) (active : J → Finset G) (offset : J → G → X)

noncomputable def anchored (x : G → X) (T : Finset G) (j : J) : Submodule F X :=
  W j ⊔ Submodule.span F ((fun g => x g + offset j g) '' (↑(T∩active j) : Set G))

lemma anchored_insert (x : G → X) (T : Finset G) (j : J) (g : G) (a : X)
    (hg : g∉T) :
    anchored W active offset (Function.update x g a) (insert g T) j =
      if g∈active j then anchored W active offset x T j ⊔ F ∙ (a+offset j g)
      else anchored W active offset x T j := by
  classical
  rw [anchored,anchored]
  have he : (fun z => Function.update x g a z + offset j z) '' (↑(T∩active j) : Set G) =
    (fun z => x z + offset j z) '' (↑(T∩active j) : Set G) := by
    apply Set.image_congr
    intro z hz
    have hz' : z≠g := by
      rintro rfl
      exact hg (Finset.mem_inter.mp hz).1
    rw [Function.update_of_ne hz']
  by_cases hga : g∈active j
  · rw [if_pos hga]
    have hh : insert g T ∩ active j = insert g (T∩active j) := by
      ext z; by_cases hz : z=g <;> simp [hz,hga]
    rw [hh,Finset.coe_insert,Set.image_insert_eq,Function.update_self,he,Submodule.span_insert]
    ac_rfl
  · rw [if_neg hga]
    have hh : insert g T ∩ active j = T∩active j := by
      ext z; by_cases hz : z=g <;> simp [hz,hga]
    rw [hh,he]

/-- Greedy affine avoidance, with no determinant or factor of the dimension
in the sufficient field size. -/
theorem generic_anchors (hK : 0<Module.finrank F X) (hq : Fintype.card J < Fintype.card F)
    (hW : ∀ j, Module.finrank F (W j)+(active j).card ≤ Module.finrank F X) :
    ∃ x : G → X, ∀ j,
      Module.finrank F (anchored W active offset x Finset.univ j) =
        Module.finrank F (W j)+(active j).card := by
  classical
  have H (T : Finset G) : ∃ x : G → X, ∀ j,
      Module.finrank F (anchored W active offset x T j) =
        Module.finrank F (W j)+(T∩active j).card := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 0, ?_⟩
      intro j
      have h₀ : anchored W active offset (fun _ => 0) ∅ j = W j := by
        rw [anchored,Finset.empty_inter,Finset.coe_empty,Set.image_empty,Submodule.span_empty,sup_bot_eq]
      calc
        _ = Module.finrank F (W j) := congrArg (fun P : Submodule F X => Module.finrank F P) h₀
        _ = _ := by simp
    | @insert g T hnot ih =>
      obtain ⟨x,hx⟩ := ih
      let J₀ : Finset J := Finset.univ.filter (fun j => g∈active j)
      have hJ : J₀.card < Fintype.card F := (Finset.card_le_univ J₀).trans_lt hq
      have hlt (j) (hj : j∈J₀) :
          Module.finrank F (anchored W active offset x T j) < Module.finrank F X := by
        rw [hx]
        have hi : T∩active j ⊂ active j := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_right,fun eq => hnot (Finset.mem_inter.mp (eq.symm ▸ (Finset.mem_filter.mp hj).2)).1⟩
        exact (Nat.add_lt_add_left (Finset.card_lt_card hi) _).trans_le (hW j)
      obtain ⟨a,ha⟩ := avoid_translates J₀ (anchored W active offset x T)
        (fun j => offset j g) hK hJ hlt
      refine ⟨Function.update x g a,?_⟩
      intro j
      rw [anchored_insert W active offset x T j g a hnot]
      by_cases hgj : g∈active j
      · rw [if_pos hgj,increase_rank (ha j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgj⟩)),hx]
        have hh : insert g T ∩ active j = insert g (T∩active j) := by
          ext z; by_cases hz : z=g <;> simp [hz,hgj]
        rw [hh,Finset.card_insert_of_not_mem (fun h => hnot (Finset.mem_inter.mp h).1),Nat.add_assoc]
      · rw [if_neg hgj,hx]
        have hh : insert g T ∩ active j = T∩active j := by
          ext z; by_cases hz : z=g <;> simp [hz,hgj]
        rw [hh]
  obtain ⟨x,hx⟩ := H Finset.univ
  exact ⟨x,fun j => by simpa using hx j⟩

#print axioms generic_anchors
end Unshardable
