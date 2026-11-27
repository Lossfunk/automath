import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
namespace MergeableSplit
open scoped BigOperators

def affineScore (n s a : ℝ) : ℝ := 2*a*s-a^2*n
noncomputable def prediction (M n s : ℝ) : ℝ := if n=0 then M else min M (s/n)
noncomputable def score (M n s : ℝ) : ℝ := affineScore n s (prediction M n s)

theorem prediction_bounds {M n s : ℝ} (hM : 0≤M) (hn : 0≤n) (hs : 0≤s) :
    0≤prediction M n s ∧ prediction M n s≤M := by
  unfold prediction
  by_cases h : n=0
  · simp [h,hM]
  · rw [if_neg h]
    exact ⟨le_min hM (div_nonneg hs hn),min_le_left _ _⟩

theorem score_is_max {M n s a : ℝ} (hM : 0≤M) (hn : 0≤n) (hs : 0≤s)
    (ha : 0≤a) (haM : a≤M) : affineScore n s a≤score M n s := by
  by_cases hz : n=0
  · subst n
    unfold score prediction affineScore
    simp only [if_pos (show (0:ℝ)=0 from rfl),if_true,mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_right (by linarith) hs
  have hnp : 0<n := lt_of_le_of_ne hn (Ne.symm hz)
  let g := s/n
  have hg : g*n=s := div_mul_cancel₀ s hz
  unfold score prediction
  rw [if_neg hz]
  change affineScore n s a≤affineScore n s (min M g)
  by_cases h : g≤M
  · rw [min_eq_right h]
    have he : affineScore n s g-affineScore n s a = n*(g-a)^2 := by
      unfold affineScore
      linear_combination 2*(g-a)*hg.symm
    have hh := mul_nonneg hn (sq_nonneg (g-a))
    linarith
  · rw [min_eq_left (le_of_not_ge h)]
    have hh : 0≤2*s-(M+a)*n := by
      have hgm := mul_le_mul_of_nonneg_right (le_of_not_ge h) hn
      have ham := mul_le_mul_of_nonneg_right haM hn
      rw [hg] at hgm
      linarith
    have he : affineScore n s M-affineScore n s a = (M-a)*(2*s-(M+a)*n) := by unfold affineScore; ring
    apply sub_nonneg.mp
    rw [he]
    exact mul_nonneg (sub_nonneg.mpr haM) hh

theorem affine_delta_bound {M n n' s s' a : ℝ} (ha : 0≤a) (haM : a≤M) (hM : 0≤M) :
    |affineScore n s a-affineScore n' s' a| ≤ 2*M*|s-s'|+M^2*|n-n'| := by
  have h : affineScore n s a-affineScore n' s' a =
      2*a*(s-s') + (-(a^2))*(n-n') := by unfold affineScore; ring
  rw [h]
  calc
    _ ≤ |2*a*(s-s')|+|(-(a^2))*(n-n')| := abs_add_le _ _
    _ = 2*a*|s-s'|+a^2*|n-n'| := by
      simp only [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg a),abs_of_nonneg ha]
      norm_num
    _ ≤ _ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr haM) (add_nonneg ha hM)]) (abs_nonneg _)

theorem score_delta_bound {M n n' s s' : ℝ} (hM : 0≤M)
    (hn : 0≤n) (hn' : 0≤n') (hs : 0≤s) (hs' : 0≤s') :
    |score M n s-score M n' s'| ≤ 2*M*|s-s'|+M^2*|n-n'| := by
  have d {b c u v : ℝ} (hb : 0≤b) (hc : 0≤c) (hu : 0≤u) (hv : 0≤v) :
      score M b u-score M c v ≤ 2*M*|u-v|+M^2*|b-c| := by
    obtain ⟨hlo,hhi⟩ := prediction_bounds hM hb hu
    calc
      _ ≤ affineScore b u (prediction M b u)-affineScore c v (prediction M b u) :=
        sub_le_sub_left (score_is_max hM hc hv hlo hhi) _
      _ ≤ |affineScore b u (prediction M b u)-affineScore c v (prediction M b u)| := le_abs_self _
      _ ≤ _ := affine_delta_bound hlo hhi hM
  apply abs_le.mpr
  constructor
  · have hh := d hn' hn hs' hs
    rw [abs_sub_comm s' s,abs_sub_comm n' n] at hh
    linarith
  · exact d hn hn' hs hs'

theorem feasible_score {M n s : ℝ} (hM : 0≤M) (hn : 0≤n) (hs : 0≤s)
    (hrel : s≤M*n) : score M n s=s^2/n := by
  by_cases hz : n=0
  · have he : s=0 := by rw [hz,mul_zero] at hrel; linarith
    subst n
    subst s
    simp [score,affineScore]
  have hp : 0<n := lt_of_le_of_ne hn (Ne.symm hz)
  unfold score prediction affineScore
  rw [if_neg hz,min_eq_right ((div_le_iff₀ hp).mpr hrel)]
  field_simp
  <;> ring

#print axioms score_delta_bound
#print axioms feasible_score
end MergeableSplit
