import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace RiverReset

/-- The actual stored bit is one on a correct prediction. -/
def successes : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + successes bs

def failures : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 0 else 1) + failures bs

theorem count_partition (bs : List Bool) :
    successes bs + failures bs = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [successes, failures] <;> omega

/-- Nonempty detection windows, exact mean of error bits versus correct bits. -/
theorem window_error_eq (bs : List Bool) (hne : bs ≠ []) :
    (failures bs : ℝ) / bs.length = 1 - (successes bs : ℝ) / bs.length := by
  have hp : (successes bs : ℝ) + (failures bs : ℝ) = (bs.length : ℝ) := by
    exact_mod_cast count_partition bs
  have hz : (bs.length : ℝ) ≠ 0 := by
    cases bs with
    | nil => exact False.elim (hne rfl)
    | cons b bs => exact_mod_cast (show (b :: bs).length ≠ 0 by simp)
  have q : (successes bs : ℝ) / bs.length + (failures bs : ℝ) / bs.length = 1 := by
    rw [← add_div, hp, div_self hz]
  linarith

theorem worsening_iff_falling_accuracy (before after : ℝ) :
    1 - before < 1 - after ↔ after < before := by
  constructor <;> intro h <;> linarith

theorem reset_gate (flag : Bool) (before after : ℝ) :
    (flag && decide (1 - before < 1 - after)) =
      (flag && decide (after < before)) := by
  simp only [worsening_iff_falling_accuracy]

noncomputable def keepMinAccuracy (a : ι → ℝ) (best next : ι) : ι :=
  if a next < a best then next else best

noncomputable def keepMaxError (a : ι → ℝ) (best next : ι) : ι :=
  if 1 - a best < 1 - a next then next else best

theorem step_same (a : ι → ℝ) (best next : ι) :
    keepMaxError a best next = keepMinAccuracy a best next := by
  simp only [keepMaxError, keepMinAccuracy, worsening_iff_falling_accuracy]

/-- Same index, not merely the same score, even when ties occur. -/
theorem first_extremum_same (a : ι → ℝ) (first : ι) (remaining : List ι) :
    remaining.foldl (keepMaxError a) first =
      remaining.foldl (keepMinAccuracy a) first := by
  induction remaining generalizing first with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, step_same, ih]

theorem strict_step_tie_keeps_first (a : ι → ℝ) (first next : ι)
    (h : a first = a next) : keepMinAccuracy a first next = first := by
  simp [keepMinAccuracy, h]

end RiverReset

#print axioms RiverReset.count_partition
#print axioms RiverReset.window_error_eq
#print axioms RiverReset.reset_gate
#print axioms RiverReset.first_extremum_same
#print axioms RiverReset.strict_step_tie_keeps_first
