import SelectiveLaw

namespace Stratified
variable {I X K : Type*} [DecidableEq I] [DecidableEq X] [Fintype I] [DecidableEq K]
open scoped BigOperators

theorem pathMass_nonneg (pop : State I X) (p : List (Step I K)) (r : I→ℕ) :
    0 ≤ pathMass pop p r := by
  induction p generalizing r with
  | nil =>
    change 0 ≤ 1 / ((samples pop r).card : ℚ)
    exact div_nonneg (by simp) (Nat.cast_nonneg _)
  | cons t p ih =>
    obtain ⟨i,k⟩ := t
    exact div_nonneg (ih _) (Nat.cast_nonneg _)

theorem massOf_nonneg (pop : State I X) (p : List (Step I K))
    (W : Finset (Σ _ : State I X,List X)) : 0 ≤ massOf pop p W :=
  Finset.sum_nonneg (fun z _=>pathMass_nonneg pop p (sizes z.1))

/-- A fixed-slice failure bound continues to hold after conditioning on any positive-mass
admissible trace, without a union bound over the number of possible stopping times. -/
theorem exact_selective_bound (g : Sensor I X K) (w : (I→ℕ)→I→K→ℕ)
    (hw : histogram g w) (pop : State I X) (p : List (Step I K)) (r : I→ℕ)
    (event : State I X→Prop) [DecidablePred event] (δ : ℚ)
    (hne : (samples pop r).card ≠ 0)
    (hf : (((samples pop r).filter event).card : ℚ) ≤ δ * ((samples pop r).card : ℚ)) :
    massOf pop p ((worlds g p (samples pop r)).filter (fun z=>event z.1)) ≤
      δ * massOf pop p (worlds g p (samples pop r)) := by
  have hc : 0 < ((samples pop r).card : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero hne
  apply (mul_le_mul_right hc).mp
  calc
    _ = (((samples pop r).filter event).card : ℚ) *
          massOf pop p (worlds g p (samples pop r)) :=
       probability_ancillary g w hw pop p r event
    _ ≤ (δ * ((samples pop r).card : ℚ)) *
          massOf pop p (worlds g p (samples pop r)) :=
       mul_le_mul_of_nonneg_right hf (massOf_nonneg ..)
    _ = _ := by ring

end Stratified
#print axioms Stratified.exact_selective_bound
