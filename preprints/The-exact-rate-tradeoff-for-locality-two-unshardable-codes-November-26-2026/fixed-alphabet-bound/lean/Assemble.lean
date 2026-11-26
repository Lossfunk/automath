import RecoveryGraph

open Finset
open scoped BigOperators
namespace Unshardable
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
variable (D : I → Finset V)

noncomputable def pool (Q : Finset (Component D)) : Finset V := Q.biUnion (vtx D)

lemma pool_insert [DecidableEq (Component D)] (c : Component D) (Q : Finset (Component D)) :
    pool D (insert c Q) = vtx D c ∪ pool D Q := by classical simp [pool]

lemma component_disjoint (c : Component D) (Q : Finset (Component D)) (hc : c∉Q) :
    Disjoint (vtx D c) (pool D Q) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨b,hb,hx'⟩ := Finset.mem_biUnion.mp hy
  exact hc (((mem_vtx D).mp hx).symm.trans ((mem_vtx D).mp hx') ▸ hb)

lemma pool_card (Q : Finset (Component D)) :
    (pool D Q).card = ∑ c ∈ Q, (vtx D c).card := by
  classical
  unfold pool
  apply Finset.card_biUnion
  intro c _ d _ h
  change Disjoint (vtx D c) (vtx D d)
  rw [Finset.disjoint_left]
  intro x hx hy
  exact h (((mem_vtx D).mp hx).symm.trans ((mem_vtx D).mp hy))

lemma inside_union_gain (hD : ∀ i, (D i).Nonempty)
    (S T : Finset V) (hst : Disjoint S T) :
    (inside D S).card+(inside D T).card ≤ (inside D (S∪T)).card := by
  classical
  have hd : Disjoint (inside D S) (inside D T) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨v,hv⟩ := hD i
    exact (Finset.disjoint_left.mp hst) ((mem_inside D).mp hi hv) ((mem_inside D).mp hj hv)
  rw [← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_card
  intro i hi
  rcases Finset.mem_union.mp hi with hi|hi
  · exact (mem_inside D).mpr ((mem_inside D).mp hi |>.trans Finset.subset_union_left)
  · exact (mem_inside D).mpr ((mem_inside D).mp hi |>.trans Finset.subset_union_right)

/-- Take a prescribed number of symbols from a collection of components.
Each fully used component costs its stated loss and there is at most one
partial component. -/
lemma assemble (hD : ∀ i, (D i).card≤2) (hNE : ∀ i, (D i).Nonempty)
    (cost : Component D → ℕ) (extra : ℕ) (Q : Finset (Component D)) (t : ℕ)
    (ht : t≤(pool D Q).card)
    (hfull : ∀ c∈Q, (vtx D c).card ≤ (inside D (vtx D c)).card+cost c)
    (hpartial : ∀ c∈Q, 1≤cost c+extra) :
    ∃ S : Finset V, S ⊆ pool D Q ∧ S.card=t ∧
      t≤(inside D S).card+(∑ c∈Q, cost c)+extra := by
  classical
  induction Q using Finset.induction_on generalizing t with
  | empty =>
    have he : pool D ∅=∅ := by simp [pool]
    rw [he,Finset.card_empty] at ht
    have hz : t=0 := by omega
    exact ⟨∅,Finset.empty_subset _,by simp [hz],by omega⟩
  | @insert c Q hc ih =>
    have hq : pool D (insert c Q) = vtx D c ∪ pool D Q := pool_insert D c Q
    have hsum := Finset.sum_insert hc (f:=cost)
    have hd := component_disjoint D c Q hc
    have hf := hfull c (mem_insert_self _ _)
    have hp := hpartial c (mem_insert_self _ _)
    by_cases hloc : t≤(vtx D c).card
    · obtain ⟨S,hS,hs,hv⟩ := component_piece D hD c t hloc
      refine ⟨S,hS.trans (hq ▸ Finset.subset_union_left),hs,?_⟩
      rw [hsum]
      omega
    · have hrest : t-(vtx D c).card ≤ (pool D Q).card := by
        rw [hq,Finset.card_union_of_disjoint hd] at ht
        omega
      obtain ⟨T,hT,htc,htv⟩ := ih (t-(vtx D c).card) hrest
        (fun b hb => hfull b (mem_insert_of_mem hb)) (fun b hb => hpartial b (mem_insert_of_mem hb))
      have hdi := hd.mono_right hT
      have hg := inside_union_gain D hNE (vtx D c) T hdi
      refine ⟨vtx D c∪T,?_,?_,?_⟩
      · rw [hq]
        exact Finset.union_subset_union (fun _ hx => hx) hT
      · rw [Finset.card_union_of_disjoint hdi,htc]
        omega
      · rw [hsum]; omega

#print axioms assemble
end Unshardable
