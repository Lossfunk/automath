import CodeConverse
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin

open Finset
open scoped BigOperators
namespace Unshardable
variable {A M V : Type*} [Fintype A] [Fintype M] [Fintype V]
variable [DecidableEq A] [DecidableEq M] [DecidableEq V]

def incidence (D : M→Finset V) (v : V) : Finset M :=
  Finset.univ.filter (fun i => v∈D i)

def degrees (D : M→Finset V) (v : V) : ℕ := (incidence D v).card

def diffSet (x y : V → A) : Finset V :=
  Finset.univ.filter (fun v => x v≠y v)

def wdist (w : V → ℕ) (x y : V → A) : ℕ := ∑ v∈diffSet x y,w v

lemma wdist_comm (w : V→ℕ) (x y : V→A) : wdist w x y=wdist w y x := by
  unfold wdist diffSet
  simp only [ne_comm]

lemma wdist_triangle (w : V→ℕ) (x y z : V→A) :
    wdist w x z ≤ wdist w x y+wdist w y z := by
  simp only [wdist,diffSet,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  by_cases hxy : x v=y v <;> by_cases hyz : y v=z v
  · have hxz := hxy.trans hyz
    simp [hxy,hyz,hxz]
  · simp [hxy,hyz]
  · simp [hxy,hyz]
  · by_cases hxz : x v=z v <;> simp [hxy,hyz,hxz]

lemma gap_gives_coverage_distance (C : (M→A) → V→A) (D : M→Finset V)
    (hD : ∀ i, Determines C (D i) i) (s : ℕ) (hs : GapAt C s)
    (x y : M→A) (hxy : x≠y) : s≤((diffSet (C x) (C y)).biUnion (incidence D)).card := by
  classical
  let E := diffSet (C x) (C y)
  let T := (Finset.univ : Finset V)\E
  have he : ∀ v∈T, C x v=C y v := by
    intro v hv
    simpa [E,diffSet] using (Finset.mem_sdiff.mp hv).2
  have hfull : (determined C T).card<Fintype.card M := by
    have hcap := Finset.card_le_univ (determined C T)
    by_contra! hn
    have hAll := (Finset.card_eq_iff_eq_univ _).mp (le_antisymm hcap hn)
    apply hxy
    funext i
    have hi : i∈determined C T := hAll.symm ▸ Finset.mem_univ i
    exact (mem_determined C T i).mp hi x y he
  have hsub : (Finset.univ : Finset M)\determined C T ⊆ E.biUnion (incidence D) := by
    intro i hi
    have hnd := (Finset.mem_sdiff.mp hi).2
    by_contra hn
    have HD : D i ⊆ T := by
      intro v hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
      intro hVE
      exact hn (Finset.mem_biUnion.mpr ⟨v,hVE,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩)
    exact hnd ((mem_determined C T i).mpr (determines_mono C HD i (hD i)))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ] at hc
  exact (hs T hfull).trans hc

lemma gap_gives_weighted_distance (C : (M→A) → V→A) (D : M→Finset V)
    (hD : ∀ i, Determines C (D i) i) (s : ℕ) (hs : GapAt C s)
    (x y : M→A) (hxy : x≠y) : s≤wdist (degrees D) (C x) (C y) := by
  exact (gap_gives_coverage_distance C D hD s hs x y hxy).trans Finset.card_biUnion_le

lemma local_injective (C : (M→A) → V→A) (D : M→Finset V)
    (hD : ∀ i, Determines C (D i) i) : Function.Injective C := by
  intro x y he
  funext i
  exact hD i x y (fun j _ => congrFun he j)

#print axioms gap_gives_weighted_distance
end Unshardable
