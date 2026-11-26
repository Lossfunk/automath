import Balance

open Finset
open scoped BigOperators
namespace Unshardable
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
variable (D : I → Finset V)

noncomputable def edgeComp (hNE : ∀ i, (D i).Nonempty) (i : I) : Component D :=
  (graph D).connectedComponentMk (Classical.choose (hNE i))

lemma edge_end_eq (hNE : ∀ i, (D i).Nonempty) (i : I) (v : V) (hv : v∈D i) :
    (graph D).connectedComponentMk v = edgeComp D hNE i := by
  classical
  let w := Classical.choose (hNE i)
  have hw : w∈D i := Classical.choose_spec (hNE i)
  by_cases h : v=w
  · rw [h]; rfl
  · exact SimpleGraph.ConnectedComponent.sound
      (show (graph D).Adj v w from ⟨h,i,hv,hw⟩).reachable

lemma inside_component_eq_fiber [DecidableEq (Component D)]
    (hNE : ∀ i, (D i).Nonempty) (c : Component D) :
    inside D (vtx D c) = Finset.univ.filter (fun i => edgeComp D hNE i=c) := by
  classical
  ext i
  rw [mem_inside,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  constructor
  · intro a
    obtain ⟨v,hv⟩ := hNE i
    exact (edge_end_eq D hNE i v hv).symm.trans ((mem_vtx D).mp (a hv))
  · intro a v hv
    exact (mem_vtx D).mpr ((edge_end_eq D hNE i v hv).trans a)

variable [Fintype (Component D)]

noncomputable abbrev vc (c : Component D) := (vtx D c).card
noncomputable abbrev ec (c : Component D) := (inside D (vtx D c)).card

lemma pool_univ : pool D Finset.univ = Finset.univ := by
  classical
  ext v
  simp only [pool,Finset.mem_biUnion,Finset.mem_univ,true_and,iff_true]
  exact ⟨(graph D).connectedComponentMk v,(mem_vtx D).mpr rfl⟩

lemma sum_vc : (∑ c, vc D c) = Fintype.card V := by
  rw [← pool_card,pool_univ,Finset.card_univ]

lemma sum_ec (hNE : ∀ i, (D i).Nonempty) : (∑ c, ec D c) = Fintype.card I := by
  classical
  simp_rw [ec,inside_component_eq_fiber D hNE]
  calc
    _ = ∑ c : Component D, ∑ i ∈ Finset.univ.filter (fun i => edgeComp D hNE i=c), (1 : ℕ) := by simp
    _ = _ := by
      rw [Finset.sum_fiberwise_of_maps_to (g:=edgeComp D hNE)
        (fun i _ => Finset.mem_univ (edgeComp D hNE i))]
      simp

lemma vc_le_ec_succ (hD : ∀ i, (D i).card≤2) (c : Component D) :
    vc D c ≤ ec D c + 1 := by
  obtain ⟨S,hS,hc,he⟩ := component_piece D hD c (vc D c) le_rfl
  have hq := Finset.eq_of_subset_of_card_le hS (by change vc D c ≤ S.card; omega : (vtx D c).card≤S.card)
  rwa [hq] at he

/-- Any equal-alphabet locality-two code has a bad survival pattern
with at most a+1 undetermined message symbols. -/
theorem graph_budget_witness (hD : ∀ i, (D i).card≤2) (hNE : ∀ i, (D i).Nonempty)
    (hCap : ∀ S, (inside D S).card≤S.card)
    (t a : ℕ) (ha : 1≤a) (har : a≤Fintype.card V-Fintype.card I)
    (hBound : t ≤ balancedTop (Fintype.card V)
      (Fintype.card V-Fintype.card I) a) :
    ∃ S : Finset V, S.card=t ∧
      t≤(inside D S).card+a := by
  classical
  let n := Fintype.card V
  let k := Fintype.card I
  let r := n-k
  let T : Finset (Component D) := Finset.univ.filter (fun c => ec D c<vc D c)
  let U : Finset (Component D) := Finset.univ\T
  let u := (pool D U).card
  change t ≤ balancedTop n r a at hBound
  have huv : ∀ c, ec D c ≤ vc D c := fun c => hCap (vtx D c)
  have hEqU (c) (hc : c∈U) : ec D c=vc D c := by
    have hx : ¬ ec D c < vc D c := by
      intro hx
      exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
    exact le_antisymm (huv c) (Nat.le_of_not_gt hx)
  have hr : T.card=r := by
    have H : ∑ c, (vc D c-ec D c)=r := by
      rw [Finset.sum_tsub_distrib Finset.univ (fun c _ => huv c),sum_vc,sum_ec D hNE]
    have H' : ∑ c : Component D, (vc D c-ec D c) = (∑ c∈T, (1:ℕ)) := by
      dsimp [T]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro c _
      have hh := vc_le_ec_succ D hD c
      have he := huv c
      by_cases hx : ec D c<vc D c
      · simp only [if_pos hx]; omega
      · simp only [if_neg hx]; omega
    rw [H',Finset.sum_const,smul_eq_mul,mul_one] at H
    exact H
  have htu : u+(∑ c∈T,vc D c)=n := by
    rw [show u=(∑ c∈U,vc D c) from pool_card D U, Finset.sum_sdiff (Finset.subset_univ T),sum_vc]
  by_cases hu : t≤u
  · obtain ⟨S,_,hs,hg⟩ := assemble D hD hNE (fun _ => 0) 1 U (t) hu
      (fun c hc => by change vc D c ≤ ec D c + 0; rw [hEqU c hc,add_zero]) (by simp)
    simp only [Finset.sum_const_zero,add_zero] at hg
    exact ⟨S,hs,by omega⟩
  · obtain ⟨Q,hqt,hqa,hqs⟩ := exists_large_components T (vc D) n r a u hr har htu
    have hQu : Disjoint (pool D U) (pool D Q) := by
      rw [Finset.disjoint_left]
      intro v hv hw
      obtain ⟨j,hj,hvj⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨l,hl,hvl⟩ := Finset.mem_biUnion.mp hw
      have he := ((mem_vtx D).mp hvj).symm.trans ((mem_vtx D).mp hvl)
      exact (Finset.mem_sdiff.mp hj).2 (he.symm ▸ hqt hl)
    have htq : t-u ≤ (pool D Q).card := by
      rw [pool_card]
      change t-u ≤ ∑ i∈Q,vc D i
      omega
    obtain ⟨W,hW,hw,hgw⟩ := assemble D hD hNE (fun _ => 1) 0 Q (t-u) htq
      (fun c _ => vc_le_ec_succ D hD c) (by simp)
    have hugain : u≤(inside D (pool D U)).card := by
      have DU : Set.Pairwise (↑U : Set (Component D)) (fun c d =>
          Disjoint (inside D (vtx D c)) (inside D (vtx D d))) := by
        intro c hc d hd h
        rw [Finset.disjoint_left]
        intro i hi hj
        obtain ⟨x,hx⟩ := hNE i
        exact h (((mem_vtx D).mp ((mem_inside D).mp hi hx)).symm.trans
          ((mem_vtx D).mp ((mem_inside D).mp hj hx)))
      have hsub : U.biUnion (fun c => inside D (vtx D c)) ⊆ inside D (pool D U) := by
        intro i hi
        obtain ⟨c,hc,hci⟩ := Finset.mem_biUnion.mp hi
        apply (mem_inside D).mpr
        intro z hz
        exact Finset.mem_biUnion.mpr ⟨c,hc,(mem_inside D).mp hci hz⟩
      have hh := Finset.card_le_card hsub
      rw [Finset.card_biUnion DU] at hh
      rw [show u=(∑ c∈U,vc D c) from pool_card D U]
      rw [← Finset.sum_congr rfl (fun c hc => hEqU c hc)] 
      exact hh
    have hd := hQu.mono_right hW
    have hh := inside_union_gain D hNE (pool D U) W hd
    refine ⟨pool D U∪W,?_,?_⟩
    · rw [Finset.card_union_of_disjoint hd,hw]; change u + (t-u) = _; omega
    · simp only [Finset.sum_const,smul_eq_mul,mul_one,add_zero,hqa] at hgw
      omega

theorem graph_witness (hD : ∀ i, (D i).card≤2) (hNE : ∀ i, (D i).Nonempty)
    (hCap : ∀ S, (inside D S).card≤S.card)
    (a : ℕ) (ha : 1≤a) (har : a≤Fintype.card V-Fintype.card I)
    (hBound : Fintype.card I-1 ≤ balancedTop (Fintype.card V)
      (Fintype.card V-Fintype.card I) a) :
    ∃ S : Finset V, S.card=Fintype.card I-1 ∧
      Fintype.card I-1≤(inside D S).card+a :=
  graph_budget_witness D hD hNE hCap _ a ha har hBound

#print axioms graph_witness
end Unshardable
