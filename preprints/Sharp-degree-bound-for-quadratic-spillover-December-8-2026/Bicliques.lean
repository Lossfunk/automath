import Mean
import Mathlib.Data.Fintype.Prod

open scoped BigOperators
open Finset
set_option linter.unusedSectionVars false

noncomputable section

namespace Spillover

variable {C : Type*} [Fintype C] [DecidableEq C]

abbrev Vert (C : Type*) (d : ℕ) := (C × Bool) × Fin d

def block (d : ℕ) (j : C × Bool) : Finset (Vert C d) :=
    (univ : Finset (Fin d)).map ⟨fun k => (j,k), fun _ _ h => congrArg Prod.snd h⟩

@[simp] theorem mem_block {d : ℕ} (j : C × Bool) (v : Vert C d) :
    v ∈ block d j ↔ v.1 = j := by
  rcases v with ⟨g,i⟩
  simp [block, Prod.ext_iff, eq_comm]

theorem block_card (d : ℕ) (j : C × Bool) : (block d j).card = d := by
  simp [block]

def opposite (j : C × Bool) : C × Bool := (j.1, !j.2)

@[simp] theorem opposite_opposite (j : C × Bool) : opposite (opposite j) = j := by simp [opposite]

def neighborhood {d : ℕ} (i : Vert C d) := block d (opposite i.1)

theorem neighborhood_symm {d : ℕ} (i j : Vert C d) :
    i ∈ neighborhood j ↔ j ∈ neighborhood i := by
  simp only [neighborhood, mem_block]
  constructor
  · intro h
    rw [h, opposite_opposite]
  · intro h
    rw [h, opposite_opposite]

theorem neighborhood_no_loops {d : ℕ} (i : Vert C d) : i ∉ neighborhood i := by
  simp only [neighborhood, mem_block]
  intro he
  have h := congrArg Prod.snd he
  change i.1.2 = !i.1.2 at h
  cases hb : i.1.2 <;> simp [hb] at h

theorem complete_bipartite_null (d : ℕ) (hd : 2 ≤ d) :
    variance (publishedStatistic (neighborhood (C := C) (d := d)) (fun _ _ => 1)) =
      8 * (d:ℝ)^4 / ((Fintype.card (Vert C d):ℝ)*((d:ℝ)-1)) := by
  apply block_null_from_fibers (block d) (fun i => opposite i.1) d hd (block_card d)
  · intro i j h
    apply disjoint_left.mpr
    intro v hi hj
    exact h ((mem_block _ _).mp hi |>.symm.trans ((mem_block _ _).mp hj))
  · intro j
    have he : (univ : Finset (Vert C d)).filter (fun i => opposite i.1 = j) =
        block d (opposite j) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_block]
      constructor
      · intro h
        rw [← h, opposite_opposite]
      · intro h
        rw [h, opposite_opposite]
    rw [he,block_card]

#print axioms Spillover.neighborhood_symm
#print axioms Spillover.neighborhood_no_loops
#print axioms Spillover.complete_bipartite_null
end Spillover
