import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Logic.Function.Basic

namespace Stratified
open scoped BigOperators
variable {I X K : Type*} [DecidableEq I] [DecidableEq X] [DecidableEq K]

abbrev State (I X : Type*) := I → Finset X
abbrev Step (I K : Type*) := I × K

def sizes (S : State I X) : I → ℕ := fun i => (S i).card

def delete (S : State I X) (i : I) (x : X) : State I X :=
  Function.update S i ((S i).erase x)

def shrink (r : I → ℕ) (i : I) : I → ℕ :=
  Function.update r i (r i-1)

theorem sizes_delete (S : State I X) {i : I} {x : X} (h : x∈S i) :
    sizes (delete S i x)=shrink (sizes S) i := by
  funext j
  by_cases e : j=i
  · subst j
    simp [delete,shrink,sizes,Finset.card_erase_of_mem h]
  · simp [delete,shrink,sizes,Function.update_of_ne e]

abbrev Sensor (I X K : Type*) [DecidableEq X] := State I X → I → X → K

def lastChoices (g : Sensor I X K) (S : State I X) (i : I) (k : K) : Finset X :=
  (S i).filter (fun x => g S i x=k)

/-- A trace is stored last-to-first. The bodies are actual sequences of distinct
draws within each stratum, constrained by the observed sensor signals. -/
def histories (g : Sensor I X K) : List (Step I K) → State I X → Finset (List X)
  | [], _ => {[]}
  | (i,k)::p,S => (lastChoices g S i k).biUnion (fun x =>
      (histories g p (delete S i x)).image (List.cons x))

def histogram (g : Sensor I X K) (w : (I→ℕ) → I → K → ℕ) : Prop :=
  ∀ S i k,(lastChoices g S i k).card = w (sizes S) i k

def traceWeight (w : (I→ℕ) → I → K → ℕ) :
    List (Step I K) → (I→ℕ) → ℕ
  | [], _ => 1
  | (i,k)::p,r => w r i k * traceWeight w p (shrink r i)

theorem histories_disjoint (g : Sensor I X K) (p : List (Step I K))
    (S : State I X) (i : I) (x y : X) (h : x≠y) :
    Disjoint ((histories g p (delete S i x)).image (List.cons x))
      ((histories g p (delete S i y)).image (List.cons y)) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨xs,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨ys,_,e⟩ := Finset.mem_image.mp hb
  exact h (List.cons.inj e).1.symm

theorem card_histories (g : Sensor I X K) (w : (I→ℕ) → I → K → ℕ)
    (hw : histogram g w) (p : List (Step I K)) (S : State I X) :
    (histories g p S).card = traceWeight w p (sizes S) := by
  induction p generalizing S with
  | nil => simp [histories,traceWeight]
  | cons q p ih =>
    obtain ⟨i,k⟩ := q
    rw [histories,traceWeight,Finset.card_biUnion]
    · calc
        _ = ∑ x ∈ lastChoices g S i k, traceWeight w p (shrink (sizes S) i) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),ih]
          rw [sizes_delete _ (Finset.mem_filter.mp hx).1]
        _ = _ := by simp [hw S i k]
    · intro x hx y hy h
      exact histories_disjoint g p S i x y h

theorem fixed_trace_uniform (g : Sensor I X K) (w : (I→ℕ) → I → K → ℕ)
    (hw : histogram g w) (p : List (Step I K)) (S T : State I X) (h : sizes S=sizes T) :
    (histories g p S).card=(histories g p T).card := by
  rw [card_histories g w hw,card_histories g w hw,h]

end Stratified
#print axioms Stratified.card_histories
#print axioms Stratified.fixed_trace_uniform
