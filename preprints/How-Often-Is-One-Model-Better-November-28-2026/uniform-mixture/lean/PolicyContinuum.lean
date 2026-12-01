import PolicyCap
import Mathlib.Data.Finset.Sort

noncomputable section
open scoped BigOperators
namespace UniformPolicy
attribute [local instance] Classical.propDecidable

theorem finite_outcomes_whole_interval {X : Type*} [Fintype X]
    (p : X→ℝ) (bad : X→ℝ→Prop) (C : ℝ)
    (h : ∀ M (g : Fin (M+1)→ℝ), Monotone g → (∀ j,0≤g j ∧ g j≤1) →
      (∑ x,p x*(if ∃ j,bad x (g j) then 1 else 0))≤C) :
    (∑ x,p x*(if ∃ t : ℝ, (0≤t ∧ t≤1) ∧ bad x t then 1 else 0))≤C := by
  let witness (x : X) : ℝ :=
    if hx : ∃ t : ℝ, (0≤t ∧ t≤1) ∧ bad x t then Classical.choose hx else 0
  let grid : Finset ℝ := insert 0 (Finset.univ.image witness)
  have hne : grid.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  have hc := Finset.card_pos.mpr hne
  let M := grid.card-1
  have he : grid.card=M+1 := by dsimp [M]; omega
  let g := grid.orderEmbOfFin he
  have hr : Set.range g = ↑grid := Finset.range_orderEmbOfFin grid he
  have hg (j : Fin (M+1)) : (0:ℝ)≤g j ∧ g j≤1 := by
    have hm : g j∈grid := Finset.orderEmbOfFin_mem grid he j
    rw [Finset.mem_insert,Finset.mem_image] at hm
    rcases hm with e | ⟨x,_,e⟩
    · rw [e]; exact ⟨le_rfl,zero_le_one⟩
    · rw [← e]
      unfold witness
      split
      · rename_i hx
        exact (Classical.choose_spec hx).1
      · exact ⟨le_rfl,zero_le_one⟩
  have hi (x : X) : (∃ j,bad x (g j)) ↔ ∃ t : ℝ, (0≤t ∧ t≤1) ∧ bad x t := by
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨g j,hg j,hj⟩
    · intro hx
      have hw : witness x ∈ grid := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
      have hh : witness x∈Set.range g := by rw [hr]; exact hw
      obtain ⟨j,hj⟩ := hh
      refine ⟨j,?_⟩
      rw [hj]
      simpa only [witness,dif_pos hx] using (Classical.choose_spec hx).2
  have H := h M g g.monotone hg
  simpa only [hi] using H

end UniformPolicy
#print axioms UniformPolicy.finite_outcomes_whole_interval
