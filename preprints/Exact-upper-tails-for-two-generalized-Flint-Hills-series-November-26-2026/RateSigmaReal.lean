import RateSigmaAssemble

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace FlintHills

noncomputable def sigmaTailProbability (s t u : ℝ) : ℝ :=
  (sineIntervalMeasure {x | u < (sigmaFull s t x).toReal}).toReal

theorem sigma_real_tail_power_saving_of_prefix {s t : ℝ} (ht : 1<t) (hst : t<s) (hprefix : ∃ c>0, ∃ C≥0, ∀ᶠ u : ℝ in atTop,
      ∀ (N : ℕ), 0 < N → (N:ℝ) ≤ c*u^(1/(2*t)) →
      ∀ v ∈ Icc (u/2) u,
        |scaledSigmaPrefixTail s t N v-proxyConstant s t N| ≤
          C*((N:ℝ)^(-2:ℝ)+(N:ℝ)^t/u)) :
    ∃ A : ℝ, 0≤A ∧ ∀ᶠ u : ℝ in atTop,
      |u^(1/t)*sigmaTailProbability s t u-sigmaLimitValue s t| ≤
        A*u^(-sineRateExponent s t) := by
  obtain ⟨c,hc,C,hC,hprefix⟩ := hprefix
  obtain ⟨A,hA,h⟩ := sigma_rate_from_uniform_prefix ht hst hc hC hprefix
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
theorem sigma_real_tail_absolute_error_of_prefix {s t : ℝ} (ht : 1<t) (hst : t<s) (hprefix : ∃ c>0, ∃ C≥0, ∀ᶠ u : ℝ in atTop,
      ∀ (N : ℕ), 0 < N → (N:ℝ) ≤ c*u^(1/(2*t)) →
      ∀ v ∈ Icc (u/2) u,
        |scaledSigmaPrefixTail s t N v-proxyConstant s t N| ≤
          C*((N:ℝ)^(-2:ℝ)+(N:ℝ)^t/u)) :
    ∃ A : ℝ, 0≤A ∧ ∀ᶠ u : ℝ in atTop,
      |sigmaTailProbability s t u-sigmaLimitValue s t*u^(-(1/t))| ≤
        A*u^(-(1/t+sineRateExponent s t)) := by
  obtain ⟨A,hA,h⟩ := sigma_real_tail_power_saving_of_prefix ht hst hprefix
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
    _ ≤ u^(-(1/t))*(A*u^(-sineRateExponent s t)) :=
      mul_le_mul_of_nonneg_left hU (Real.rpow_nonneg hu.le _)
    _ = _ := by
      rw [mul_left_comm,← Real.rpow_add hu]
      congr 2
      ring

#print axioms sigma_real_tail_power_saving_of_prefix
#print axioms sigma_real_tail_absolute_error_of_prefix
end FlintHills
