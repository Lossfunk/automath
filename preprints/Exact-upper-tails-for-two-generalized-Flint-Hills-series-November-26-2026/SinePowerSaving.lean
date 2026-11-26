import RateAssemble
import RateUniform

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace FlintHills

noncomputable def sineTailProbability (s t u : ℝ) : ℝ :=
  (sineIntervalMeasure {x | u < (sineFull s t x).toReal}).toReal

theorem sine_real_tail_power_saving {s t : ℝ} (ht : 1<t) (hst : t<s) :
    ∃ A : ℝ, 0≤A ∧ ∀ᶠ u : ℝ in atTop,
      |u^(1/t)*sineTailProbability s t u-sineLimitValue s t| ≤
        A*u^(-sineRateExponent s t) := by
  obtain ⟨c,hc,C,hC,hprefix⟩ := sine_prefix_uniform_rate ht hst
  obtain ⟨A,hA,h⟩ := sine_rate_from_uniform_prefix ht hst hc hC hprefix
  refine ⟨A,hA,?_⟩
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with u hu huu
  have hmeasure :
      sineIntervalMeasure {x | u < (sineFull s t x).toReal} =
      sineIntervalMeasure {x | ENNReal.ofReal u < sineFull s t x} := by
    apply measure_congr
    filter_upwards [sineFull_ae_ne_top ht hst] with x hx
    exact (propext (ENNReal.ofReal_lt_iff_lt_toReal huu hx)).symm
  simpa only [sineTailProbability,hmeasure,scaledFullTail] using hu

/-- Unnormalized upper-tail probability with a power-saving error. -/
theorem sine_real_tail_absolute_error {s t : ℝ} (ht : 1<t) (hst : t<s) :
    ∃ A : ℝ, 0≤A ∧ ∀ᶠ u : ℝ in atTop,
      |sineTailProbability s t u-sineLimitValue s t*u^(-(1/t))| ≤
        A*u^(-(1/t+sineRateExponent s t)) := by
  obtain ⟨A,hA,h⟩ := sine_real_tail_power_saving ht hst
  refine ⟨A,hA,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with u hU hu
  have hpow : u^(-(1/t))*u^(1/t)=1 := by
    rw [← Real.rpow_add hu,neg_add_cancel,Real.rpow_zero]
  have heq :
      sineTailProbability s t u - sineLimitValue s t*u^(-(1/t)) =
      u^(-(1/t))*(u^(1/t)*sineTailProbability s t u-sineLimitValue s t) := by
    rw [mul_sub,← mul_assoc,hpow,one_mul,mul_comm (u^(-(1/t))) (sineLimitValue s t)]
  calc
    _ = u^(-(1/t))*|u^(1/t)*sineTailProbability s t u-sineLimitValue s t| := by
      rw [heq,abs_mul,abs_of_nonneg (Real.rpow_nonneg hu.le _)]
    _ ≤ u^(-(1/t))*(A*u^(-sineRateExponent s t)) :=
      mul_le_mul_of_nonneg_left hU (Real.rpow_nonneg hu.le _)
    _ = _ := by
      rw [mul_left_comm,← Real.rpow_add hu]
      congr 2
      ring

theorem sine_rate_exponent_classical : sineRateExponent 3 2 = 1/12 := by
  norm_num [sineRateExponent,min_def]

#print axioms sine_real_tail_power_saving
#print axioms sine_real_tail_absolute_error
#print axioms sine_rate_exponent_classical
end FlintHills
