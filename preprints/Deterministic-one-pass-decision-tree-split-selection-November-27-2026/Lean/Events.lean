import MainSplit
namespace MergeableSplit
open Finset
open scoped BigOperators
variable {h : ℕ}

def eventMass (c : Sparse h) (j : ℕ) : ℕ :=
  c.sum (fun v w=>if hi v=j then w else 0)

theorem sparseEst_step (c : Sparse h) {a b : ℕ} (hab : a≤b) :
    sparseEst c b = sparseEst c a +
      c.sum (fun v w=>if a<hi v ∧ hi v≤b then w else 0) := by
  unfold sparseEst Finsupp.sum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h₁ : hi v≤a
  · have h₂ := h₁.trans hab
    simp [h₁,h₂,not_lt_of_ge h₁]
  · simp [h₁,lt_of_not_ge h₁]

theorem successive_event {N a b : ℕ} (c d : Sparse h) (hab : a<b) (hb : b≤N)
    (hgap : ∀ j∈cuts c d N, a<j → b≤j) :
    sparseEst c b = sparseEst c a + eventMass c b ∧
      sparseEst d b = sparseEst d a + eventMass d b := by
  have step (e : Sparse h) (hs : e.support⊆c.support∪d.support) :
      sparseEst e b=sparseEst e a+eventMass e b := by
    rw [sparseEst_step e hab.le]
    congr 1
    unfold eventMass Finsupp.sum
    apply Finset.sum_congr rfl
    intro v hv
    have he : (a<hi v ∧ hi v≤b) ↔ hi v=b := by
      constructor
      · intro hh
        have hm : hi v∈cuts c d N := by
          unfold cuts
          exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
            ⟨mem_image_of_mem _ (hs hv),hh.2.trans hb⟩))
        exact le_antisymm hh.2 (hgap _ hm hh.1)
      · rintro rfl
        exact ⟨hab,le_rfl⟩
    simp [he]
  exact ⟨step c subset_union_left,step d subset_union_right⟩

theorem sparseEst_zero (c : Sparse h) : sparseEst c 0 = eventMass c 0 := by
  unfold sparseEst eventMass Finsupp.sum
  apply Finset.sum_congr rfl
  intro v _
  simp [Nat.le_zero]

#print axioms successive_event
end MergeableSplit
