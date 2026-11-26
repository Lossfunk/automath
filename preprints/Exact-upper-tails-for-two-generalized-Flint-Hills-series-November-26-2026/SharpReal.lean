import SharpAssemble
import RateSigmaReal

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace FlintHills

theorem sigma_sharp_real_tail_power_saving {s t : ℝ} (ht : 1<t) (hst : t<s) :
    ∃ A : ℝ, 0≤A ∧ ∀ᶠ u : ℝ in atTop,
      |u^(1/t)*sigmaTailProbability s t u-sigmaLimitValue s t| ≤
        A*u^(-sharpSigmaExponent s t) := by
  obtain ⟨A,hA,h⟩ := sigma_sharp_rate ht hst
  refine ⟨A,hA,?_⟩
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with u hu huu
  have hmeasure :
      sineIntervalMeasure {x | u < (sigmaFull s t x).toReal} =
      sineIntervalMeasure {x | ENNReal.ofReal u < sigmaFull s t x} := by
    apply measure_congr
    filter_upwards [sigmaFull_ae_ne_top ht hst] with x hx
    exact (propext (ENNReal.ofReal_lt_iff_lt_toReal huu hx)).symm
  simpa only [sigmaTailProbability,hmeasure,scaledSigmaTail] using hu

/-- Unnormalized upper-tail probability with a power-saving error. -/
theorem sigma_sharp_real_tail_absolute_error {s t : ℝ} (ht : 1<t) (hst : t<s) :
    ∃ A : ℝ, 0≤A ∧ ∀ᶠ u : ℝ in atTop,
      |sigmaTailProbability s t u-sigmaLimitValue s t*u^(-(1/t))| ≤
        A*u^(-(1/t+sharpSigmaExponent s t)) := by
  obtain ⟨A,hA,h⟩ := sigma_sharp_real_tail_power_saving ht hst
  refine ⟨A,hA,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with u hU hu
  have hpow : u^(-(1/t))*u^(1/t)=1 := by
    rw [← Real.rpow_add hu,neg_add_cancel,Real.rpow_zero]
  have heq :
      sigmaTailProbability s t u - sigmaLimitValue s t*u^(-(1/t)) =
      u^(-(1/t))*(u^(1/t)*sigmaTailProbability s t u-sigmaLimitValue s t) := by
    rw [mul_sub,← mul_assoc,hpow,one_mul,mul_comm (u^(-(1/t))) (sigmaLimitValue s t)]
  calc
    _ = u^(-(1/t))*|u^(1/t)*sigmaTailProbability s t u-sigmaLimitValue s t| := by
      rw [heq,abs_mul,abs_of_nonneg (Real.rpow_nonneg hu.le _)]
    _ ≤ u^(-(1/t))*(A*u^(-sharpSigmaExponent s t)) :=
      mul_le_mul_of_nonneg_left hU (Real.rpow_nonneg hu.le _)
    _ = _ := by
      rw [mul_left_comm,← Real.rpow_add hu]
      congr 2
      ring

#print axioms sigma_sharp_real_tail_power_saving
#print axioms sigma_sharp_real_tail_absolute_error

theorem classical_sigma_sharp_exponent : sharpSigmaExponent 3 2 = 1/6 := by
  norm_num [sharpSigmaExponent]

/-- At the Flint Hills exponents (3,2) the absolute error is O(u^{-2/3}). -/
theorem classical_sigma_sharp_absolute_error :
    ∃ A : ℝ, 0≤A ∧ ∀ᶠ u : ℝ in atTop,
      |sigmaTailProbability 3 2 u-sigmaLimitValue 3 2*u^(-(1/2:ℝ))| ≤
        A*u^(-(2/3:ℝ)) := by
  have h := sigma_sharp_real_tail_absolute_error (s := 3) (t := 2) (by norm_num) (by norm_num)
  have he : (1/(2:ℝ))+sharpSigmaExponent 3 2=2/3 := by
    rw [classical_sigma_sharp_exponent]
    norm_num
  simpa only [he] using h

#print axioms classical_sigma_sharp_absolute_error
end FlintHills
