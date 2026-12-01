import BasisSignal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Field

namespace Stratified
variable {I X : Type*} [DecidableEq I] [DecidableEq X] [Fintype I]
open scoped BigOperators

def inside (s pop : State I X) : Prop := ∀ i,s i ⊆ pop i

theorem inside_rfl (s : State I X) : inside s s := fun _ => Finset.Subset.rfl
theorem inside_trans {s t u : State I X} (h : inside s t) (h' : inside t u) :
    inside s u := fun i => (h i).trans (h' i)

def samples (pop : State I X) (r : I→ℕ) : Finset (State I X) :=
  Fintype.piFinset (fun i => (pop i).powersetCard (r i))

theorem mem_samples (s pop : State I X) (r : I→ℕ) :
    s∈samples pop r ↔ inside s pop ∧ sizes s=r := by
  rw [samples,Fintype.mem_piFinset]
  simp only [Finset.mem_powersetCard]
  constructor
  · intro h
    exact ⟨fun i=>(h i).1,funext (fun i=>(h i).2)⟩
  · rintro ⟨h,he⟩ i
    exact ⟨h i,congrFun he i⟩

theorem samples_count (pop : State I X) (r : I→ℕ) :
    (samples pop r).card = ∏ i, (pop i).card.choose (r i) := by
  simp [samples,Finset.card_powersetCard]

theorem supported_samples (pop : State I X) (r : I→ℕ) :
    supportedAt (samples pop r) r := fun s hs => ((mem_samples _ _ _).mp hs).2

theorem insert_inside {s pop : State I X} {i : I} {x : X}
    (h : inside s pop) (hx : x∈pop i) : inside (insertAt s i x) pop := by
  intro j
  by_cases e : j=i
  · subst j
    simpa [insertAt] using Finset.insert_subset hx (h i)
  · simpa [insertAt,Function.update_of_ne e] using h j

theorem deleted_inside (S : State I X) (i : I) (x : X) : inside (delete S i x) S := by
  intro j
  by_cases e : j=i
  · subst j
    simpa [delete] using Finset.erase_subset x (S i)
  · simp [delete,Function.update_of_ne e]

end Stratified
