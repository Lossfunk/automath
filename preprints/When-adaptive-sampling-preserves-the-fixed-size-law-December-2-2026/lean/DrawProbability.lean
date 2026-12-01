import PopulationSlices
import Mathlib.Tactic.Ring

namespace Stratified
variable {I X K : Type*} [DecidableEq I] [DecidableEq X] [Fintype I] [DecidableEq K]
open scoped BigOperators

def seedMass (pop : State I X) (r : I→ℕ) : ℚ :=
  1 / ((samples pop r).card : ℚ)

def stepCapacity (pop S : State I X) (i : I) : ℕ := ((pop i) \ (S i)).card

def pathMass (pop : State I X) : List (Step I K) → (I→ℕ) → ℚ
  | [], r => seedMass pop r
  | (i,_)::p,r =>
      pathMass pop p (shrink r i) / (((pop i).card - shrink r i i : ℕ) : ℚ)

/-- This realizes the seed uniform on its unordered sampling slice, followed by
an independent uniform available draw at each chosen stratum. The final
argument is the probability of the exact concrete path, not the trace. -/
inductive WeightedRun (g : Sensor I X K) (pop init : State I X) :
    List (Step I K) → List X → State I X → ℚ → Prop
  | initial (h : inside init pop) : WeightedRun g pop init [] [] init (seedMass pop (sizes init))
  | draw {p xs S a} (h : WeightedRun g pop init p xs S a) (i : I) (x : X)
      (hnew : x ∉ S i) (hpop : x∈pop i) :
      WeightedRun g pop init ((i,g (insertAt S i x) i x)::p) (x::xs)
        (insertAt S i x) (a / (stepCapacity pop S i : ℚ))

theorem WeightedRun.inside_ (g : Sensor I X K) {pop init S : State I X} {p xs a}
    (r : WeightedRun g pop init p xs S a) : inside S pop := by
  induction r with
  | initial h => exact h
  | draw h i x hnew hpop ih => exact insert_inside ih hpop

theorem WeightedRun.path (g : Sensor I X K) {pop init S : State I X} {p xs a}
    (r : WeightedRun g pop init p xs S a) : a=pathMass pop p (sizes S) := by
  induction r with
  | initial h => rfl
  | @draw p xs S a h i x hnew hpop ih =>
    have hm : x∈insertAt S i x i := by simp [insertAt]
    have hl := sizes_delete _ hm
    rw [delete_insertAt _ hnew] at hl
    have hc : stepCapacity pop S i=(pop i).card - sizes S i :=
      Finset.card_sdiff (h.inside_ g i)
    simp only [pathMass,← hl,← ih,hc]

theorem run_weight (g : Sensor I X K) {pop init S : State I X} {p xs}
    (r : Run g init p xs S) (h : inside S pop) :
    WeightedRun g pop init p xs S (pathMass pop p (sizes S)) := by
  induction r with
  | initial => exact WeightedRun.initial h
  | @draw p xs S hR i x hnew ih =>
    have hi : x ∈ insertAt S i x i := by simp [insertAt]
    have hpre : inside S pop := by
      apply inside_trans ?_ h
      have hsub := deleted_inside (insertAt S i x) i x
      rwa [delete_insertAt S hnew] at hsub
    have he := WeightedRun.draw (ih hpre) i x hnew (h i hi)
    rw [he.path g] at he
    exact he

def massOf (pop : State I X) (p : List (Step I K))
    (W : Finset (Σ _ : State I X,List X)) : ℚ :=
  ∑ z ∈ W, pathMass pop p (sizes z.1)

theorem mass_count (pop : State I X) (p : List (Step I K))
    (W : Finset (Σ _ : State I X,List X)) (r : I→ℕ) (hr : ∀ z∈W,sizes z.1=r) :
    massOf pop p W=(W.card : ℚ) * pathMass pop p r := by
  unfold massOf
  rw [Finset.sum_congr rfl (fun z hz => congrArg (pathMass pop p) (hr z hz))]
  simp

/-- This is the actual joint probability comparison, without division by a
possibly zero probability of the requested stopping trace. -/
theorem probability_ancillary (g : Sensor I X K) (w : (I→ℕ) → I → K → ℕ)
    (hw : histogram g w) (pop : State I X) (p : List (Step I K)) (r : I→ℕ)
    (event : State I X → Prop) [DecidablePred event] :
    massOf pop p ((worlds g p (samples pop r)).filter (fun z => event z.1)) *
        ((samples pop r).card : ℚ) =
      (((samples pop r).filter event).card : ℚ) * massOf pop p (worlds g p (samples pop r)) := by
  have hr (z : Σ _ : State I X,List X) (hz : z∈worlds g p (samples pop r)) :=
    supported_samples pop r z.1 (Finset.mem_sigma.mp hz).1
  rw [mass_count _ _ _ r (fun z hz=>hr z (Finset.mem_filter.mp hz).1),
    mass_count _ _ _ r hr]
  have he := congrArg (fun x : ℕ => (x:ℚ))
    (stopped_event_ratio g w hw p _ r (supported_samples pop r) event)
  push_cast at he
  calc
    _ = (((worlds g p (samples pop r)).filter (fun z=>event z.1)).card : ℚ) *
        ((samples pop r).card : ℚ) * pathMass pop p r := by ring
    _ = _ := by rw [he]; ring

end Stratified
#print axioms Stratified.WeightedRun.path
#print axioms Stratified.run_weight
#print axioms Stratified.probability_ancillary
