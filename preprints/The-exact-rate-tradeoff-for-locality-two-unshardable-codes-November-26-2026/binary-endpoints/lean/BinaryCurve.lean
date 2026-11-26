import BinaryLocal

open Finset
namespace Unshardable
variable {M : Type*} [Fintype M] [DecidableEq M]

lemma binary_roots (C : (M→Bool) ≃ (M→Bool)) (D : M → Finset M)
    (hNE : ∀ i, (D i).Nonempty) (hs : ∀ i, (D i).card≤2)
    (hloc : ∀ i, codeInv C (D i) i)
    (hflip : ∀ i, (D i).card=2 → ∀ x : M→Bool, C.symm (fun j => !(x j)) i=C.symm x i)
    (c : Component D) :
    ∃ i v, v ∈ vtx D c ∧ D i = {v} := by
  classical
  by_contra! H
  let x : M→Bool := fun _ => false
  let y : M→Bool := fun v => if v∈vtx D c then true else false
  have he : C.symm y=C.symm x := by
    funext i
    by_cases hc : edgeComp D hNE i=c
    · have hh : (D i).card=2 := by
        have hp := Finset.card_pos.mpr (hNE i)
        have hu := hs i
        by_cases ht : (D i).card=1
        · obtain ⟨v,hv⟩ := Finset.card_eq_one.mp ht
          have he : v∈D i := by simp [hv]
          exact (H i v ((mem_vtx D).mpr ((edge_end_eq D hNE i v he).trans hc)) hv).elim
        · omega
      calc
        C.symm y i = C.symm (fun j => !(x j)) i := by
          apply hloc i
          intro j hj
          have hm := (mem_vtx D).mpr ((edge_end_eq D hNE i j hj).trans hc)
          simp [y,x,hm]
        _ = C.symm x i := hflip i hh x
    · apply hloc i
      intro j hj
      have hu : j∉vtx D c := fun h =>
        hc ((edge_end_eq D hNE i j hj).symm.trans ((mem_vtx D).mp h))
      simp [y,x,hu]
  obtain ⟨v,hv⟩ := vtx_nonempty D c
  have ht := congrFun (C.symm.injective he) v
  simp [y,x,hv] at ht

lemma singleton_gain {D : M → Finset M} {S : Finset M} {v i : M}
    (hv : v∉S) (hD : D i={v}) :
    (inside D S).card+1≤(inside D (insert v S)).card := by
  classical
  have hn : i∉inside D S := by
    intro hi
    exact hv ((mem_inside D).mp hi (by simp [hD]))
  have hsub : insert i (inside D S) ⊆ inside D (insert v S) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hh
    · exact (mem_inside D).mpr (by simp [hD])
    · exact (mem_inside D).mpr ((mem_inside D).mp hh |>.trans (Finset.subset_insert _ _))
  simpa only [Finset.card_insert_of_not_mem hn] using Finset.card_le_card hsub

lemma rooted_selection (D : M → Finset M) (hs : ∀ i, (D i).card≤2)
    (hroots : ∀ c : Component D, ∃ i v, v∈vtx D c ∧ D i={v})
    (t : ℕ) (ht : t≤Fintype.card M) :
    ∃ T : Finset M, T.card=t ∧ t≤(inside D T).card := by
  classical
  induction t with
  | zero => exact ⟨∅,rfl,Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨T,hT,hN⟩ := ih (by omega)
    have hlt : T.card < (Finset.univ : Finset M).card := by rw [Finset.card_univ]; omega
    obtain ⟨b,_,hb⟩ := Finset.exists_mem_not_mem_of_card_lt_card hlt
    let c := (graph D).connectedComponentMk b
    have hV : ∃ v∉T, (inside D T).card+1≤(inside D (insert v T)).card := by
      by_cases h : ∃ z∈T, z∈vtx D c
      · obtain ⟨z,hz,hzc⟩ := h
        have he : (graph D).connectedComponentMk z=(graph D).connectedComponentMk b :=
          (mem_vtx D).mp hzc
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact he
        obtain ⟨u,v,hu,hv,huv⟩ := walk_cross D w T hz hb
        exact ⟨v,hv,covering_insert D hu hv huv hs⟩
      · obtain ⟨i,v,hv,hi⟩ := hroots c
        have hn : v∉T := fun hz => h ⟨v,hz,hv⟩
        exact ⟨v,hn,singleton_gain hn hi⟩
    obtain ⟨v,hv,hgain⟩ := hV
    exact ⟨insert v T,by rw [Finset.card_insert_of_not_mem hv,hT],by omega⟩

/-- For any binary unit-rate locality-two code, some t surviving symbols
determine exactly t message symbols, for every t. -/
theorem unit_binary_curve (C : (M→Bool) → M→Bool) (hl : LocalityTwo C)
    (t : ℕ) (ht : t≤Fintype.card M) :
    ∃ T : Finset M, T.card=t ∧ (determined C T).card=t := by
  classical
  have hI : Function.Injective C := by
    intro x y he
    funext i
    obtain ⟨S,_,hS⟩ := hl i
    exact hS x y (fun v _ => congrFun he v)
  have hB : Function.Bijective C := ⟨hI,Finite.surjective_of_injective hI⟩
  let E := Equiv.ofBijective C hB
  obtain ⟨D,hNE,hs,hloc,hflip⟩ := choose_binary_supports E hl
  have roots := binary_roots E D hNE hs hloc hflip
  obtain ⟨T,hT,hD⟩ := rooted_selection D hs roots t ht
  have H : inside D T ⊆ determined C T := by
    intro i hi
    rw [mem_determined]
    exact determines_mono C ((mem_inside D).mp hi) i ((codeInv_iff E _ _).mp (hloc i))
  have hHi := Finset.card_le_card H
  have hb := determined_card_le C T (by simp [Fintype.card_bool])
  exact ⟨T,hT,by omega⟩

theorem unit_binary_gap_le_one (C : (M→Bool) → M→Bool) (hl : LocalityTwo C)
    (hk : 0<Fintype.card M) (s : ℕ) (hg : GapAt C s) : s≤1 := by
  obtain ⟨T,_,he⟩ := unit_binary_curve C hl (Fintype.card M-1) (by omega)
  have h := hg T (by omega)
  omega

#print axioms unit_binary_curve
#print axioms unit_binary_gap_le_one
end Unshardable
