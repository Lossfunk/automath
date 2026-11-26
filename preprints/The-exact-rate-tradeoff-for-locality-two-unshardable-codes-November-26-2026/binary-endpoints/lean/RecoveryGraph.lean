import Code
import Mathlib.Combinatorics.SimpleGraph.Path

open Finset
open scoped BigOperators
namespace Unshardable
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
variable (D : I → Finset V)

def graph : SimpleGraph V where
  Adj x y := x≠y ∧ ∃ i, x∈D i ∧ y∈D i
  symm := fun _ _ ⟨h,i,hx,hy⟩ => ⟨Ne.symm h,i,hy,hx⟩
  loopless := fun _ h => h.1 rfl

abbrev Component := (graph D).ConnectedComponent

noncomputable def vtx (c : Component D) : Finset V :=
  @Finset.filter V (fun v => (graph D).connectedComponentMk v = c)
    (Classical.decPred _) Finset.univ

lemma mem_vtx {c : Component D} {v : V} :
    v∈vtx D c ↔ (graph D).connectedComponentMk v = c := by
  classical
  simp [vtx]

noncomputable def inside (S : Finset V) : Finset I :=
  @Finset.filter I (fun i => D i ⊆ S) (Classical.decPred _) Finset.univ

lemma mem_inside {S : Finset V} {i : I} : i∈inside D S ↔ D i ⊆ S := by
  classical
  simp [inside]

lemma covering_insert {S : Finset V} {x y : V} (hx : x∈S) (hy : y∉S)
    (hxy : (graph D).Adj x y) (hD : ∀ i, (D i).card≤2) :
    (inside D S).card+1 ≤ (inside D (insert y S)).card := by
  classical
  obtain ⟨hne,i,hi,hj⟩ := hxy
  have he : D i={x,y} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp at hz
      rcases hz with rfl|rfl <;> assumption
    · simpa [Finset.card_pair hne] using hD i
  have hins : i∉inside D S := by
    intro hh
    exact hy ((mem_inside D).mp hh hj)
  have hsub : insert i (inside D S) ⊆ inside D (insert y S) := by
    intro j hj'
    rw [mem_inside]
    rcases Finset.mem_insert.mp hj' with rfl|hh
    · intro z hz
      rw [he] at hz
      rcases Finset.mem_insert.mp hz with rfl|hh
      · exact Finset.mem_insert_of_mem hx
      · have hh' := Finset.mem_singleton.mp hh
        subst z
        exact Finset.mem_insert_self _ _
    · exact (mem_inside D).mp hh |>.trans (Finset.subset_insert _ _)
  simpa only [Finset.card_insert_of_not_mem hins] using Finset.card_le_card hsub

lemma walk_cross {x y : V} (w : (graph D).Walk x y) (S : Finset V) (hx : x∈S) (hy : y∉S) :
    ∃ u v, u∈S ∧ v∉S ∧ (graph D).Adj u v := by
  induction w with
  | nil => contradiction
  | @cons u v t h w ih =>
    by_cases hm : v∈S
    · exact ih hm hy
    · exact ⟨u,v,hx,hm,h⟩

lemma vtx_nonempty (c : Component D) : (vtx D c).Nonempty := by
  obtain ⟨v,rfl⟩ := Quot.exists_rep c
  exact ⟨v,(mem_vtx D).mpr rfl⟩

lemma crossing {S : Finset V} {c : Component D} (hsub : S ⊆ vtx D c)
    (hne : S.Nonempty) (hcard : S.card < (vtx D c).card) :
    ∃ y, y∈vtx D c ∧ y∉S ∧ ∃ x∈S, (graph D).Adj x y := by
  obtain ⟨a,ha⟩ := hne
  obtain ⟨b,hbc,hb⟩ := Finset.exists_mem_not_mem_of_card_lt_card hcard
  have he : (graph D).connectedComponentMk a=(graph D).connectedComponentMk b :=
    ((mem_vtx D).mp (hsub ha)).trans ((mem_vtx D).mp hbc).symm
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact he
  obtain ⟨x,y,hx,hy,hxy⟩ := walk_cross D w S ha hb
  have hyc : y∈vtx D c := (mem_vtx D).mpr
    ((SimpleGraph.ConnectedComponent.sound hxy.reachable).symm.trans ((mem_vtx D).mp (hsub hx)))
  exact ⟨y,hyc,hy,x,hx,hxy⟩

/-- Any prescribed number of vertices can be taken from a component with a
deficit of at most one edge, allowing loops and parallel indexed edges. -/
lemma component_piece (hD : ∀ i, (D i).card≤2) (c : Component D)
    (t : ℕ) (ht : t≤(vtx D c).card) :
    ∃ S : Finset V, S ⊆ vtx D c ∧ S.card=t ∧ t≤(inside D S).card+1 := by
  induction t with
  | zero => exact ⟨∅,Finset.empty_subset _,rfl,by omega⟩
  | succ t ih =>
    cases t with
    | zero =>
      obtain ⟨v,hv⟩ := vtx_nonempty D c
      exact ⟨{v},Finset.singleton_subset_iff.mpr hv,Finset.card_singleton _,by omega⟩
    | succ t =>
      obtain ⟨S,hsub,hs,he⟩ := ih (by omega)
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y,hyc,hy,x,hx,hxy⟩ := crossing D hsub hne (by omega)
      have H := covering_insert D hx hy hxy hD
      exact ⟨insert y S,Finset.insert_subset_iff.mpr ⟨hyc,hsub⟩,
        by rw [Finset.card_insert_of_not_mem hy,hs],by omega⟩

#print axioms component_piece
end Unshardable
