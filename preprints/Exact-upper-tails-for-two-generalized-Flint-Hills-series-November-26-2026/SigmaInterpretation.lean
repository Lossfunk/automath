import SigmaInfinite
import Mathlib.MeasureTheory.Function.Floor

open GenContFract
open GenContFract (of)
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills
open HarmonicSine

theorem convergent_measurable (n : ℕ) : Measurable (fun x : ℝ => x.convergent n) := by
  have hfloor : Measurable (fun x : ℝ => (⌊x⌋:ℚ)) :=
    (measurable_of_countable (fun z : ℤ => (z:ℚ))).comp Int.measurable_floor
  induction n with
  | zero => simpa only [Real.convergent_zero] using hfloor
  | succ n ih =>
    have hpair : Measurable (fun x : ℝ => ((⌊x⌋:ℚ), ((Int.fract x)⁻¹).convergent n)) :=
      hfloor.prodMk (ih.comp measurable_fract.inv)
    simpa only [Real.convergent_succ] using
      (measurable_of_countable (fun a : ℚ × ℚ => a.1 + a.2⁻¹)).comp hpair

theorem sigmaTerm_measurable (s t : ℝ) (n : ℕ) :
    Measurable (fun x : ℝ => sigmaTerm s t x n) := by
  let f (x : ℝ) := (((x.convergent n).den):ℝ)^(-s) * (((x.convergent (n+1)).den):ℝ)^t
  have hf : Measurable f :=
    ((measurable_of_countable (fun r : ℚ => (r.den:ℝ)^(-s))).comp (convergent_measurable n)).mul
    ((measurable_of_countable (fun r : ℚ => (r.den:ℝ)^t)).comp (convergent_measurable (n+1)))
  apply hf.measurable_of_countable_ne
  refine (Set.countable_range ((↑) : ℚ → ℝ)).mono ?_
  intro x hx
  by_contra h
  have hI : Irrational x := h
  apply hx
  unfold f sigmaTerm
  rw [(conts_eq_reduced_convergent x hI n).2, (conts_eq_reduced_convergent x hI (n+1)).2]

theorem sigmaFull_measurable (s t : ℝ) : Measurable (sigmaFull s t) :=
  Measurable.ennreal_tsum (fun n => (sigmaTerm_measurable s t n).ennreal_ofReal)

theorem sigmaFull_ae_irrational :
    ∀ᵐ x ∂sineIntervalMeasure, Irrational x := by
  rw [ae_iff, sineIntervalMeasure, Measure.restrict_apply' measurableSet_Icc]
  apply le_antisymm _ (zero_le _)
  rw [← rational_range_volume_zero]
  apply measure_mono
  intro x hx
  exact not_not.mp hx.1

theorem sigmaFull_ae_ne_top {s t : ℝ} (ht : 1<t) (hst : t<s) :
    ∀ᵐ x ∂sineIntervalMeasure, sigmaFull s t x ≠ ⊤ := by
  have ht0 := zero_lt_one.trans ht
  have hp : 0 < (1:ℝ)/t := one_div_pos.mpr ht0
  let C : ℝ≥0∞ := ENNReal.ofReal (1/(1-1/t))*ENNReal.ofReal (proxyMassReal (s/t) 0)
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hlim : Tendsto (fun u : ℝ => C * ENNReal.ofReal (u^(-(1/t)))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,mul_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (tendsto_rpow_neg_atTop hp)) (Or.inr hC)
  rw [ae_iff]
  apply le_antisymm _ (zero_le _)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  apply le_trans _ (proxy_rest_tail_le ht hst 0 hu)
  apply interval_measure_mono_irr
  intro x hx hI h
  have h₀ : sigmaPrefix s t 0 x = 0 := by
    have hP : prefixRationalPoles 0 = ∅ := by
      unfold prefixRationalPoles; simp
    simp [sigmaPrefix,hP]
  have hh := sigmaFull_le_prefix_add_proxyRest (s := s) ht0 0 x hx hI
  rw [h₀,ENNReal.ofReal_zero,zero_add] at hh
  have he : sigmaFull s t x = ⊤ := not_not.mp h
  exact ENNReal.ofReal_lt_top.trans_le (he ▸ hh)

/-- Dan's exact high-threshold law, with the ordinary real value of the almost
surely finite continued-fraction denominator series on the unit interval. -/
theorem sigma_infinite_real_tail_totient {s t : ℝ} (ht : 1<t) (hst : t<s) :
    Tendsto (fun u : ℝ => u^(1/t) *
      (sineIntervalMeasure {x | u < (sigmaFull s t x).toReal}).toReal) atTop
      (𝓝 (2*totientPoleSeries (s/t))) := by
  apply (sigma_infinite_tail_totient ht hst).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  unfold scaledSigmaTail
  congr 2
  apply measure_congr
  filter_upwards [sigmaFull_ae_ne_top ht hst] with x hx
  exact propext (ENNReal.ofReal_lt_iff_lt_toReal hu hx)

#print axioms sigmaFull_measurable
#print axioms sigmaFull_ae_ne_top
#print axioms sigma_infinite_real_tail_totient
end FlintHills
