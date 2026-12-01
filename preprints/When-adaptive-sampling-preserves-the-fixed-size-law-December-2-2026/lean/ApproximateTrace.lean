import ExactBound

namespace Stratified
variable {I X K : Type*} [DecidableEq I] [DecidableEq X] [DecidableEq K]
open scoped BigOperators

def histogramBracket (g : Sensor I X K) (lo hi : (I→ℕ)→I→K→ℕ) : Prop :=
  ∀ S i k, lo (sizes S) i k ≤ (lastChoices g S i k).card ∧
    (lastChoices g S i k).card ≤ hi (sizes S) i k

theorem history_bracket (g : Sensor I X K) (lo hi : (I→ℕ)→I→K→ℕ)
    (h : histogramBracket g lo hi) (p : List (Step I K)) (S : State I X) :
    traceWeight lo p (sizes S) ≤ (histories g p S).card ∧
      (histories g p S).card ≤ traceWeight hi p (sizes S) := by
  induction p generalizing S with
  | nil => simp [traceWeight,histories]
  | cons t p ih =>
    obtain ⟨i,k⟩ := t
    have hd : (histories g ((i,k)::p) S).card =
        ∑ x ∈ lastChoices g S i k,(histories g p (delete S i x)).card := by
      rw [histories,Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro x _
        exact Finset.card_image_of_injective _ (fun _ _ he => (List.cons.inj he).2)
      · intro x _ y _ he
        exact histories_disjoint g p S i x y he
    have hb (x : X) (hx : x∈lastChoices g S i k) :=
      ih (delete S i x)
    rw [hd]
    constructor
    · calc
        _ ≤ (lastChoices g S i k).card * traceWeight lo p (shrink (sizes S) i) :=
          Nat.mul_le_mul_right _ (h S i k).1
        _ = ∑ x ∈ lastChoices g S i k, traceWeight lo p (shrink (sizes S) i) := by simp
        _ ≤ _ := Finset.sum_le_sum fun x hx => by
          rw [← sizes_delete _ (Finset.mem_filter.mp hx).1]; exact (hb x hx).1
    · calc
        _ ≤ ∑ x ∈ lastChoices g S i k, traceWeight hi p (shrink (sizes S) i) :=
          Finset.sum_le_sum fun x hx => by
            rw [← sizes_delete _ (Finset.mem_filter.mp hx).1]; exact (hb x hx).2
        _ = (lastChoices g S i k).card * traceWeight hi p (shrink (sizes S) i) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (h S i k).2

theorem worlds_bracket (g : Sensor I X K) (lo hi : (I→ℕ)→I→K→ℕ)
    (h : histogramBracket g lo hi) (p : List (Step I K)) (ss : Finset (State I X))
    (r : I→ℕ) (hr : supportedAt ss r) :
    ss.card * traceWeight lo p r ≤ (worlds g p ss).card ∧
    (worlds g p ss).card ≤ ss.card * traceWeight hi p r := by
  rw [worlds,Finset.card_sigma]
  constructor
  · calc
      _ = ∑ S ∈ ss,traceWeight lo p r := by simp
      _ ≤ _ := Finset.sum_le_sum (fun S hS => by
        rw [← hr S hS]; exact (history_bracket g lo hi h p S).1)
  · calc
      _ ≤ ∑ S ∈ ss,traceWeight hi p r := Finset.sum_le_sum (fun S hS => by
        rw [← hr S hS]; exact (history_bracket g lo hi h p S).2)
      _ = _ := by simp

/-- An interval for each reverse label count bounds the change in selection odds.
If both denominators are positive, the conditional odds after the trace are
at most the fixed-size odds multiplied by the product upper/lower ratio. -/
theorem selection_odds (g : Sensor I X K) (lo hi : (I→ℕ)→I→K→ℕ)
    (h : histogramBracket g lo hi) (p : List (Step I K)) (ss : Finset (State I X))
    (r : I→ℕ) (hr : supportedAt ss r) (event : State I X→Prop) [DecidablePred event] :
    ((ss.filter (fun S => ¬event S)).card * traceWeight lo p r) *
      ((worlds g p ss).filter (fun z=>event z.1)).card ≤
      (((ss.filter event).card) * traceWeight hi p r) *
      ((worlds g p ss).filter (fun z=>¬event z.1)).card := by
  classical
  have h₁ := worlds_bracket g lo hi h p (ss.filter event) r
    (fun S hS => hr S (Finset.mem_filter.mp hS).1)
  have h₂ := worlds_bracket g lo hi h p (ss.filter (fun S=>¬event S)) r
    (fun S hS => hr S (Finset.mem_filter.mp hS).1)
  rw [worlds_filter g p ss event,worlds_filter g p ss (fun S=>¬event S)]
  calc
    _ ≤ (worlds g p (ss.filter (fun S=>¬event S))).card *
         (worlds g p (ss.filter event)).card := Nat.mul_le_mul_right _ h₂.1
    _ ≤ (worlds g p (ss.filter (fun S=>¬event S))).card *
         ((ss.filter event).card * traceWeight hi p r) := Nat.mul_le_mul_left _ h₁.2
    _ = _ := Nat.mul_comm _ _

end Stratified
#print axioms Stratified.selection_odds
