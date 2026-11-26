import DensitySigma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Interval

namespace FlintHills

/-- A continuous extension of the Gauss probability density on [0,1]. -/
noncomputable def gaussDensity (x : ℝ) : ℝ :=
  (Real.log 2 * (1 + max x 0))⁻¹

noncomputable def gaussMeasure : Measure ℝ := densityMeasure gaussDensity

theorem gaussDensity_eq {x : ℝ} (hx : 0≤x) :
    gaussDensity x = (Real.log 2 * (1+x))⁻¹ := by
  simp [gaussDensity,max_eq_left hx]

private theorem logTwo_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem gaussDensity_nonneg (x : ℝ) : 0 ≤ gaussDensity x := by
  unfold gaussDensity
  apply inv_nonneg.mpr
  exact mul_nonneg logTwo_pos.le (add_nonneg zero_le_one (le_max_right _ _))

theorem gaussDensity_bdd (x : ℝ) : gaussDensity x ≤ (Real.log 2)⁻¹ := by
  unfold gaussDensity
  simp only [← one_div]
  apply one_div_le_one_div_of_le logTwo_pos
  have h := mul_le_mul_of_nonneg_left (le_max_right x 0) logTwo_pos.le
  nlinarith

theorem gaussDensity_continuous : Continuous gaussDensity := by
  unfold gaussDensity
  apply Continuous.inv₀
  · fun_prop
  · intro x
    exact (mul_pos logTwo_pos (add_pos_of_pos_of_nonneg zero_lt_one (le_max_right _ _))).ne'

theorem gaussMeasure_univ : gaussMeasure Set.univ = 1 := by
  have hpos : 0 ≤ᶠ[ae sineIntervalMeasure] gaussDensity :=
    Filter.Eventually.of_forall gaussDensity_nonneg
  have hint : Integrable gaussDensity sineIntervalMeasure := by
    exact gaussDensity_continuous.continuousOn.integrableOn_compact isCompact_Icc
  rw [gaussMeasure,densityMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hpos]
  have hf : (∫ x, gaussDensity x ∂sineIntervalMeasure) = 1 := by
    rw [sineIntervalMeasure,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    let H (x : ℝ) : ℝ := Real.log (1+x)/(Real.log 2)
    have hder (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) :
        HasDerivAt H (gaussDensity x) x := by
      rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hx
      have he : (1:ℝ)+x ≠ 0 := by linarith [hx.1]
      have hinner : HasDerivAt (fun x : ℝ => 1+x) 1 x := by simpa using (hasDerivAt_id x).const_add 1
      have hh := ((Real.hasDerivAt_log he).comp x hinner).div_const (Real.log 2)
      rw [gaussDensity_eq hx.1, mul_inv_rev]
      simpa [H,Function.comp_def,div_eq_mul_inv] using hh
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      gaussDensity_continuous.continuousOn.intervalIntegrable
    rw [h]
    norm_num [H, logTwo_pos.ne']
  rw [hf,ENNReal.ofReal_one]

instance : IsProbabilityMeasure gaussMeasure := ⟨gaussMeasure_univ⟩

/-- Exact tail law for Dan's actual continued-fraction series under the
normalized Gauss invariant density, with the rational-weighted constant. -/
theorem gauss_sigma_infinite_real_tail {s t : ℝ} (ht : 1<t) (hst : t<s) :
    Tendsto (fun u : ℝ => u^(1/t) *
      (gaussMeasure {x | u < (sigmaFull s t x).toReal}).toReal) atTop
      (𝓝 (densityPoleSeries gaussDensity (s/t))) :=
  density_sigma_infinite_real_tail gaussDensity ht hst gaussDensity_continuous
    (fun x _ => gaussDensity_nonneg x) (fun x _ => gaussDensity_bdd x)

#print axioms gaussMeasure_univ
#print axioms gauss_sigma_infinite_real_tail
end FlintHills
