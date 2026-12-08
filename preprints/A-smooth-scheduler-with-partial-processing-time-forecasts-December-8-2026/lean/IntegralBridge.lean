import Completion

open Finset MeasureTheory Set
open scoped Interval BigOperators
noncomputable section
namespace RankTransfer

lemma indicator_integrable (b z : ℝ) :
    IntervalIntegrable (fun t : ℝ => if t*z<b then (1:ℝ) else 0) volume 1 J := by
  have h : MeasurableSet {t : ℝ | t*z<b} :=
    measurableSet_lt (measurable_id.mul measurable_const) measurable_const
  apply intervalIntegrable_iff.mpr
  exact (intervalIntegrable_iff.mp intervalIntegrable_const).indicator h

lemma min_integrable (b z : ℝ) :
    IntervalIntegrable (fun t : ℝ => min (t*z) b) volume 1 J :=
  ((continuous_id.mul continuous_const).min continuous_const).intervalIntegrable _ _

lemma mixed_function_eq (a b z : ℝ) :
    (fun X : ℝ => mixed a b (X*z)) =
      fun X => a*(if X*z<b then (1:ℝ) else 0)+min (X*z) b := by
  funext X
  unfold mixed
  split_ifs <;> simp

lemma mixed_integrable (a b z : ℝ) :
    IntervalIntegrable (fun X => mixed a b (X*z)) volume 1 J := by
  rw [mixed_function_eq]
  exact ((indicator_integrable b z).const_mul a).add (min_integrable b z)

theorem mixed_expectation_eq (a b z : ℝ) :
    50*(∫ X in (1:ℝ)..J, mixed a b (X*z)) = mixedExpected a b z := by
  rw [mixed_function_eq, intervalIntegral.integral_add ((indicator_integrable b z).const_mul a)
      (min_integrable b z), intervalIntegral.integral_const_mul]
  unfold mixedExpected probability minJitter
  ring

theorem uniform_integral_upper {f : ℝ→ℝ} (h : IntervalIntegrable f volume 1 J) {L : ℝ}
    (hL : ∀ X, 1≤X → X≤J → f X≤L) : 50*(∫ X in (1:ℝ)..J, f X)≤L := by
  have hh := intervalIntegral.integral_mono_on one_le_J h (intervalIntegrable_const (c := L))
    (fun X hx => hL X hx.1 hx.2)
  rw [intervalIntegral.integral_const,J_sub_one,smul_eq_mul] at hh
  linarith

#print axioms mixed_expectation_eq
#print axioms uniform_integral_upper
end RankTransfer
