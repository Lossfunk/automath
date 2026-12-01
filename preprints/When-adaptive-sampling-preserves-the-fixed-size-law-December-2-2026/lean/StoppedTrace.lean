import ForwardHistory
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

namespace Stratified
variable {I X K : Type*} [DecidableEq I] [DecidableEq X] [DecidableEq K]
open scoped BigOperators

def worlds (g : Sensor I X K) (p : List (Step I K)) (ss : Finset (State I X)) :
    Finset (Σ _ : State I X, List X) :=
  ss.sigma (histories g p)

def supportedAt (ss : Finset (State I X)) (r : I→ℕ) : Prop :=
  ∀ S∈ss,sizes S=r

theorem worlds_count (g : Sensor I X K) (w : (I→ℕ) → I → K → ℕ)
    (hw : histogram g w) (p : List (Step I K)) (ss : Finset (State I X)) (r : I→ℕ)
    (hr : supportedAt ss r) :
    (worlds g p ss).card = ss.card * traceWeight w p r := by
  rw [worlds,Finset.card_sigma]
  calc
    _ = ∑ S ∈ ss, traceWeight w p r := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [card_histories g w hw,hr _ hS]
    _ = _ := by simp

variable [DecidableEq (State I X)]

theorem worlds_filter (g : Sensor I X K) (p : List (Step I K)) (ss : Finset (State I X))
    (event : State I X → Prop) [DecidablePred event] :
    ((worlds g p ss).filter (fun sd => event sd.1)) =
      worlds g p (ss.filter event) := by
  ext z
  rcases z with ⟨S,xs⟩
  simp only [Finset.mem_filter,worlds,Finset.mem_sigma]
  tauto

theorem worlds_exact (g : Sensor I X K) (p : List (Step I K)) (ss : Finset (State I X))
    (policy : Policy I K) (hp : stops policy p) (start : I→ℕ)
    (hstart : ∀ S∈ss, startingSizes p (sizes S)=start) (z : Σ _ : State I X,List X) :
    z∈worlds g p ss ↔
      z.1∈ss ∧ stops policy p ∧
        ∃ init, sizes init=start ∧ Run g init p z.2 z.1 := by
  rw [worlds,Finset.mem_sigma,history_iff_run]
  constructor
  · rintro ⟨hS,⟨o,ho⟩⟩
    exact ⟨hS,hp,o,(run_start g ho).symm.trans (hstart _ hS),ho⟩
  · rintro ⟨hS,_,o,_,ho⟩
    exact ⟨hS,o,ho⟩

/-- Conditional probabilities are equal by cross multiplication. Given any feasible
stopped sensor trace with a slice of endpoints of a fixed size vector, the endpoint
is uniform on that slice. No probability is assigned to a zero-mass trace. -/
theorem stopped_event_ratio (g : Sensor I X K) (w : (I→ℕ) → I → K → ℕ)
    (hw : histogram g w) (p : List (Step I K)) (ss : Finset (State I X)) (r : I→ℕ)
    (hr : supportedAt ss r) (event : State I X → Prop) [DecidablePred event] :
    ((worlds g p ss).filter (fun z => event z.1)).card * ss.card =
      (ss.filter event).card * (worlds g p ss).card := by
  rw [worlds_filter,worlds_count g w hw p _ r
    (fun S h => hr S (Finset.mem_filter.mp h).1),worlds_count g w hw p _ r hr]
  ring

end Stratified
#print axioms Stratified.worlds_exact
#print axioms Stratified.stopped_event_ratio
