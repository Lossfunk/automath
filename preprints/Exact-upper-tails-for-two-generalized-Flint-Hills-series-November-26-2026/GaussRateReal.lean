import GaussRateAssemble
import GaussRateUniform

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace FlintHills

noncomputable def gaussTailProbability (s t u : ℝ) : ℝ :=
  (gaussMeasure {x | u < (sigmaFull s t x).toReal}).toReal

theorem gauss_real_tail_power_saving {s t : ℝ} (ht : 1<t) (hst : t<s) :
    ∃ A : ℝ, 0≤A ∧ ∀ᶠ u : ℝ in atTop,
      |u^(1/t)*gaussTailProbability s t u-gaussLimitValue s t| ≤
        A*u^(-sineRateExponent s t) := by
  obtain ⟨c,hc,C,hC,hprefix⟩ := gauss_sigma_prefix_uniform_rate ht hst
  obtain ⟨A,hA,h⟩ := gauss_rate_from_uniform_prefix ht hst hc hC hprefix
  refine ⟨A,hA,?_⟩
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with u hu huu
  have hmeasure :
      gaussMeasure {x | u < (sigmaFull s t x).toReal} =
      gaussMeasure {x | ENNReal.ofReal u < sigmaFull s t x} := by
    apply measure_congr
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (sigmaFull_ae_ne_top ht hst)] with x hx
    exact (propext (ENNReal.ofReal_lt_iff_lt_toReal huu hx)).symm
  simpa only [gaussTailProbability,hmeasure,scaledDensitySigmaTail] using hu

/-- Unnormalized upper-tail probability with a power-saving error. -/
theorem gauss_real_tail_absolute_error {s t : ℝ} (ht : 1<t) (hst : t<s) :
    ∃ A : ℝ, 0≤A ∧ ∀ᶠ u : ℝ in atTop,
      |gaussTailProbability s t u-gaussLimitValue s t*u^(-(1/t))| ≤
        A*u^(-(1/t+sineRateExponent s t)) := by
  obtain ⟨A,hA,h⟩ := gauss_real_tail_power_saving ht hst
  refine ⟨A,hA,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with u hU hu
  have hpow : u^(-(1/t))*u^(1/t)=1 := by
    rw [← Real.rpow_add hu,neg_add_cancel,Real.rpow_zero]
  have heq :
      gaussTailProbability s t u - gaussLimitValue s t*u^(-(1/t)) =
      u^(-(1/t))*(u^(1/t)*gaussTailProbability s t u-gaussLimitValue s t) := by
    rw [mul_sub,← mul_assoc,hpow,one_mul,mul_comm (u^(-(1/t))) (gaussLimitValue s t)]
  calc
    _ = u^(-(1/t))*|u^(1/t)*gaussTailProbability s t u-gaussLimitValue s t| := by
      rw [heq,abs_mul,abs_of_nonneg (Real.rpow_nonneg hu.le _)]
    _ ≤ u^(-(1/t))*(A*u^(-sineRateExponent s t)) :=
      mul_le_mul_of_nonneg_left hU (Real.rpow_nonneg hu.le _)
    _ = _ := by
      rw [mul_left_comm,← Real.rpow_add hu]
      congr 2
      ring

#print axioms gauss_real_tail_power_saving
#print axioms gauss_real_tail_absolute_error
end FlintHills
