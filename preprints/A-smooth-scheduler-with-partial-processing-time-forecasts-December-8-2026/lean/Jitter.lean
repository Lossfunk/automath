import Floor
import Smooth
import Mathlib.Algebra.Order.Group.MinMax

open Set MeasureTheory
open scoped Interval
noncomputable section
namespace RankTransfer

def J : ℝ := 51/50

lemma one_le_J : 1 ≤ J := by norm_num [J]
lemma J_sub_one : J-1=1/50 := by norm_num [J]

def probability (b z : ℝ) : ℝ :=
  50 * (∫ x in (1:ℝ)..J, if x*z < b then (1:ℝ) else 0)

def minJitter (b z : ℝ) : ℝ :=
  50 * (∫ x in (1:ℝ)..J, min (x*z) b)

lemma area_Iio (c : ℝ) :
    (∫ x in (1:ℝ)..J, (Iio c).indicator (fun _ => (1:ℝ)) x) = max 0 (min J c-1) := by
  rw [intervalIntegral.integral_of_le one_le_J, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio]
  by_cases hc : c ≤ 1
  · have hs : Iio c ∩ Ioc 1 J = ∅ := by
      ext x
      constructor
      · intro hx
        change x<c ∧ (1<x ∧ x≤J) at hx
        exact False.elim (by linarith [hx.1,hx.2.1])
      · exact False.elim
    rw [hs,max_eq_left (by linarith [min_le_right J c])]
    simp
  by_cases hJ : J < c
  · have hs : Iio c ∩ Ioc 1 J = Ioc 1 J := by
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Ioc]
      constructor
      · exact And.right
      · intro hh
        exact ⟨hh.2.trans_lt hJ,hh⟩
    rw [hs, min_eq_left hJ.le, max_eq_right (sub_nonneg.mpr one_le_J)]
    simp [measureReal_def, Measure.restrict_apply, Real.volume_Ioc, sub_nonneg.mpr one_le_J]
  · have hs : Iio c ∩ Ioc 1 J = Ioo 1 c := by
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Ioc,mem_Ioo]
      constructor
      · exact fun hh => ⟨hh.2.1,hh.1⟩
      · exact fun hh => ⟨hh.2,hh.1,hh.2.le.trans (not_lt.mp hJ)⟩
    have h1 : 0 ≤ c-1 := by linarith
    rw [hs, min_eq_right (not_lt.mp hJ), max_eq_right h1]
    simp [measureReal_def, Measure.restrict_apply, Real.volume_Ioo, h1]

theorem probability_eq {b z : ℝ} (hz : 0 ≤ z) : probability b z = jitterCDF b z := by
  unfold probability jitterCDF
  by_cases hz' : z=0
  · subst z
    by_cases hb : 0 < b
    · simp [hb,intervalIntegral.integral_const,smul_eq_mul,J_sub_one]
    · simp [hb]
  rw [if_neg hz']
  have hzp : 0 < z := lt_of_le_of_ne hz (Ne.symm hz')
  have he : (fun x : ℝ => if x*z<b then (1:ℝ) else 0) =
      (Iio (b/z)).indicator (fun _ => (1:ℝ)) := by
    funext x
    simp [Set.indicator, (lt_div_iff₀ hzp)]
  rw [he, area_Iio]
  unfold clip
  rcases le_total (b/z) 1 with h₁|h₁
  · have hneg : 50*(b/z-1) ≤ 0 := by linarith
    rw [max_eq_left (min_le_right _ _ |>.trans hneg),
        max_eq_left (by linarith [min_le_right J (b/z)])]
    ring
  · rcases le_total (b/z) J with h₂|h₂
    · have hr : 0 ≤ 50*(b/z-1) := by linarith
      have hhi : 50*(b/z-1) ≤ 1 := by linarith [J_sub_one]
      rw [min_eq_right h₂, max_eq_right (sub_nonneg.mpr h₁),
        min_eq_right hhi, max_eq_right hr]
    · have hhi : 1 ≤ 50*(b/z-1) := by linarith [J_sub_one]
      rw [min_eq_left h₂, max_eq_right (sub_nonneg.mpr one_le_J),
        min_eq_left hhi, max_eq_right (by norm_num), J_sub_one]
      norm_num

theorem min_jitter_lip (b z z' : ℝ) :
    |minJitter b z-minJitter b z'| ≤ (51/50)*|z-z'| := by
  have hi (v : ℝ) : IntervalIntegrable (fun x : ℝ => min (x*v) b) volume 1 J :=
    ((continuous_id.mul continuous_const).min continuous_const).intervalIntegrable _ _
  unfold minJitter
  rw [← mul_sub, ← intervalIntegral.integral_sub (hi z) (hi z'), abs_mul, abs_of_nonneg (by norm_num : 0≤(50:ℝ))]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (1:ℝ)) (b := J) (f := fun x => min (x*z) b - min (x*z') b)
    (C := J*|z-z'|) (by
      intro x hx
      rw [uIoc_of_le one_le_J] at hx
      rw [Real.norm_eq_abs]
      have hloc := abs_min_sub_min_le_max (x*z) b (x*z') b
      rw [sub_self,abs_zero,max_eq_left (abs_nonneg _)] at hloc
      apply hloc.trans
      rw [← mul_sub,abs_mul,abs_of_nonneg (by linarith [hx.1] : 0≤x)]
      exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr one_le_J), J_sub_one] at hh
  change |∫ x in (1:ℝ)..J, min (x*z) b - min (x*z') b| ≤ J * |z-z'| * (1/50) at hh
  unfold J at hh ⊢
  linarith

theorem pair_jitter_lip {b a a' z z' : ℝ}
    (hb : 0 ≤ b) (ha : 0 ≤ a) (ha' : 0 ≤ a') (hz : a/400 ≤ z) (hz' : a'/400 ≤ z') :
    |(a*probability b z+minJitter b z)-(a'*probability b z'+minJitter b z')| ≤
      |a-a'|+(20400+51/50)*|z-z'| := by
  have hp : 0 ≤ z := (by linarith : 0≤a/400).trans hz
  have hp' : 0 ≤ z' := (by linarith : 0≤a'/400).trans hz'
  rw [probability_eq hp,probability_eq hp']
  have h₁ := expected_penalty_lipschitz hb ha ha' hz hz'
  have h₂ := min_jitter_lip b z z'
  rw [show a*jitterCDF b z+minJitter b z-(a'*jitterCDF b z'+minJitter b z') =
    (a*jitterCDF b z-a'*jitterCDF b z')+(minJitter b z-minJitter b z') by ring]
  exact (abs_add_le _ _).trans (by linarith)

#print axioms probability_eq
#print axioms pair_jitter_lip
end RankTransfer
