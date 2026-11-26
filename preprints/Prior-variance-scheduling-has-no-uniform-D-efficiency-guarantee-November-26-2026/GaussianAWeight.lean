import GaussianWeightTangent
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Moments.MGFAnalytic

namespace GaussianWeightTangent
open Real MeasureTheory ProbabilityTheory
open scoped NNReal

theorem gaussian_exp_moment (m t : ℝ) (v : ℝ≥0) :
    (∫ x : ℝ, exp (t*x) ∂gaussianReal m v) = exp (m*t+(v:ℝ)*t^2/2) := by
  exact mgf_gaussianReal (X:=id) (Measure.map_id) t

lemma gaussian_exp_integrable (m t : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => exp (t*x)) (gaussianReal m v) := by
  by_contra hn
  exact (exp_pos (m*t+(v:ℝ)*t^2/2)).ne'
    ((gaussian_exp_moment m t v).symm.trans (integral_undef hn))

theorem gaussian_reciprocal_weight_expectation (m : ℝ) (v : ℝ≥0) :
    (∫ x, invWeight x ∂gaussianReal m v) =
      2 + exp ((v:ℝ)/2) * (exp m + exp (-m)) := by
  have hplus : Integrable (fun x : ℝ => exp x) (gaussianReal m v) := by
    simpa using gaussian_exp_integrable m 1 v
  have hminus : Integrable (fun x : ℝ => exp (-x)) (gaussianReal m v) := by
    simpa using gaussian_exp_integrable m (-1) v
  have pplus := gaussian_exp_moment m 1 v
  have pminus := gaussian_exp_moment m (-1) v
  norm_num at pplus pminus
  unfold invWeight
  change (∫ x, (((fun _ : ℝ => (2:ℝ)) + (fun x => exp x)) x) + exp (-x) ∂gaussianReal m v) = _
  rw [integral_add ((integrable_const (2:ℝ) (μ:=gaussianReal m v)).add hplus) hminus]
  change (∫ x : ℝ, 2 + exp x ∂gaussianReal m v) + _ = _
  rw [integral_add (integrable_const (2:ℝ) (μ:=gaussianReal m v)) hplus,pplus,pminus]
  simp only [exp_add,integral_const,Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  ring

theorem gaussian_exp_centered (m t : ℝ) (v : ℝ≥0) :
    (∫ x, exp (t*(x-m)) ∂gaussianReal m v) = exp ((v:ℝ)*t^2/2) := by
  simp_rw [mul_sub, exp_sub, div_eq_mul_inv]
  rw [integral_mul_const, gaussian_exp_moment]
  have hv : m*t + (v:ℝ)*t^2/2 = t*m + (v:ℝ)*t^2*(2:ℝ)⁻¹ := by ring
  rw [hv,exp_add]
  field_simp [ne_of_gt (exp_pos (t*m))]

theorem gaussian_weight_mean_product (m : ℝ) (v : ℝ≥0) :
    (∫ x, (invWeight x)⁻¹ ∂gaussianReal m v) *
      (∫ x, invWeight x ∂gaussianReal m v) ≤ exp (v:ℝ) := by
  let t := -logSlope m
  have hv : 0 ≤ (v:ℝ) := v.coe_nonneg
  have ht : t^2 ≤ 1 := by
    have H := abs_le.mp (slope_abs_le m)
    dsimp [t]
    nlinarith [mul_nonneg (show 0 ≤ 1 + logSlope m by linarith [H.1])
      (show 0 ≤ 1-logSlope m by linarith [H.2])]
  have I : Integrable (fun x : ℝ => (invWeight x)⁻¹) (gaussianReal m v) := by
    have hc : Continuous invWeight := by unfold invWeight; fun_prop
    apply (integrable_const (1/2:ℝ)).mono' (hc.inv₀ (fun x => (invWeight_pos x).ne')).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (invWeight_pos x).le)]
    rw [one_div]
    exact (inv_le_inv₀ (invWeight_pos x) (by norm_num : (0:ℝ)<2)).mpr
      (by unfold invWeight; linarith [exp_pos x,exp_pos (-x)])
  have IE : Integrable (fun x : ℝ => exp (t*(x-m))) (gaussianReal m v) := by
    simp_rw [mul_sub,exp_sub,div_eq_mul_inv]
    exact (gaussian_exp_integrable m t v).mul_const _
  have A : (∫ x, (invWeight x)⁻¹ ∂gaussianReal m v) ≤
      (invWeight m)⁻¹ * exp ((v:ℝ)/2) := by
    calc
      _ ≤ ∫ x, (invWeight m)⁻¹*exp (t*(x-m)) ∂gaussianReal m v :=
        integral_mono I (IE.const_mul _) (fun x => by
          simpa [t,neg_mul] using weight_upper m x)
      _ = (invWeight m)⁻¹ * exp ((v:ℝ)*t^2/2) := by
        rw [integral_const_mul, gaussian_exp_centered]
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        simpa using mul_le_mul_of_nonneg_left ht hv)) (inv_nonneg.mpr (invWeight_pos m).le)
  rw [gaussian_reciprocal_weight_expectation]
  have B : 0 ≤ 2 + exp ((v:ℝ)/2) * (exp m + exp (-m)) := by positivity
  have BB : 2 + exp ((v:ℝ)/2) * (exp m + exp (-m)) ≤
      invWeight m * exp ((v:ℝ)/2) := by
    have H : 1 ≤ exp ((v:ℝ)/2) := one_le_exp (by positivity)
    unfold invWeight
    linarith only [show (2:ℝ) ≤ 2 * exp ((v:ℝ)/2) by linarith]
  calc
    _ ≤ ((invWeight m)⁻¹ * exp ((v:ℝ)/2)) *
        (2 + exp ((v:ℝ)/2) * (exp m + exp (-m))) := mul_le_mul_of_nonneg_right A B
    _ ≤ ((invWeight m)⁻¹ * exp ((v:ℝ)/2)) * (invWeight m * exp ((v:ℝ)/2)) :=
      mul_le_mul_of_nonneg_left BB (mul_nonneg (inv_nonneg.mpr (invWeight_pos m).le) (exp_pos _).le)
    _ = _ := by
      rw [show ((invWeight m)⁻¹ * exp ((v:ℝ)/2)) * (invWeight m * exp ((v:ℝ)/2)) =
        ((invWeight m)⁻¹ * invWeight m) * (exp ((v:ℝ)/2) * exp ((v:ℝ)/2)) by ring]
      rw [inv_mul_cancel₀ (invWeight_pos m).ne',one_mul,← exp_add]
      congr 1
      ring

#print axioms gaussian_weight_mean_product
end GaussianWeightTangent
