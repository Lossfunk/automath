import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal

namespace FlintHills

/-- Integrating a truncated variable over a threshold only requires its
upper-tail probabilities below that threshold. -/
theorem truncated_lintegral_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) {u : ℝ} (hu : 0 < u) :
    (∫⁻ x, ENNReal.ofReal (min (f x) u) ∂μ) =
      ∫⁻ y in Ioo 0 u, μ {x | y < f x} := by
  rw [lintegral_eq_lintegral_meas_lt μ
    (Eventually.of_forall fun x => le_min (hn x) hu.le)
    (hf.min measurable_const).aemeasurable]
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro y
  by_cases h₀ : 0 < y
  · by_cases h₁ : y < u
    · simp only [indicator_of_mem (show y ∈ Ioi (0:ℝ) from h₀),
        indicator_of_mem (show y ∈ Ioo 0 u from ⟨h₀,h₁⟩)]
      congr 1
      ext x
      simp [lt_min_iff, h₁]
    · have he : {x | y < min (f x) u} = ∅ := by
        ext x
        simp [lt_min_iff, h₁]
      simp [he, h₀, h₁]
  · simp [h₀]

/-- A normalized weak power bound for a truncated variable, valid when the
exponent is strictly less than one. -/
theorem truncated_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) {p : ℝ} (hp : p < 1)
    (c : ℝ≥0∞) (hc : ∀ y : ℝ, 0 < y → μ {x | y < f x} ≤ c * ENNReal.ofReal (y ^ (-p))) :
    (∫⁻ x, ENNReal.ofReal (min (f x) 1) ∂μ) ≤ c * ENNReal.ofReal (1 / (1-p)) := by
  rw [truncated_lintegral_eq μ hf hn zero_lt_one]
  calc
    _ ≤ ∫⁻ y in Ioo (0:ℝ) 1, c * ENNReal.ofReal (y ^ (-p)) :=
      setLIntegral_mono' measurableSet_Ioo (fun y hy => hc y hy.1)
    _ = _ := by
      have hi : IntegrableOn (fun y : ℝ => y ^ (-p)) (Ioo 0 1) := by
        exact ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
          (r := -p) (by linarith)).1).mono_set Ioo_subset_Ioc_self
      rw [lintegral_const_mul'' _ hi.aemeasurable.ennreal_ofReal]
      congr 1
      rw [← ofReal_integral_eq_lintegral_ofReal hi]
      · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          integral_rpow (Or.inl (by linarith : -1 < -p))]
        have hexp : 0 < -p+1 := by linarith
        rw [Real.one_rpow, Real.zero_rpow hexp.ne', sub_zero]
        congr 2
        ring
      · exact ae_restrict_of_forall_mem measurableSet_Ioo fun y hy =>
          Real.rpow_nonneg hy.1.le _

/-- Pointwise clipping at one suffices to detect that the sum exceeds one. -/
theorem one_le_tsum_clip_of_one_lt {ι : Type*} (x : ι → ℝ)
    (hx : 1 < ∑' i, ENNReal.ofReal (x i)) :
    1 ≤ ∑' i, ENNReal.ofReal (min (x i) 1) := by
  by_cases h : ∃ i, 1 ≤ x i
  · obtain ⟨i, hi⟩ := h
    simpa only [min_eq_right hi, ENNReal.ofReal_one] using
      (ENNReal.le_tsum (f := fun j => ENNReal.ofReal (min (x j) 1)) i)
  · have he (i : ι) : min (x i) 1 = x i :=
      min_eq_left ((lt_of_not_ge (fun hi => h ⟨i, hi⟩)).le)
    simpa only [he] using hx.le

/-- A sum of possibly dependent nonnegative random variables has a weak
tail at level one controlled by a sum of the individual weak-tail constants. -/
theorem sum_tail_le {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] (μ : Measure Ω)
    (X : ι → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hn : ∀ i x, 0 ≤ X i x)
    (p : ℝ) (hp : p < 1) (c : ι → ℝ≥0∞)
    (hc : ∀ i y, 0 < y → μ {x | y < X i x} ≤ c i * ENNReal.ofReal (y ^ (-p))) :
    μ {x | 1 < ∑' i, ENNReal.ofReal (X i x)} ≤
      ENNReal.ofReal (1 / (1-p)) * ∑' i, c i := by
  let Y (i : ι) (x : Ω) := ENNReal.ofReal (min (X i x) 1)
  have hy (i : ι) : Measurable (Y i) := ((hm i).min measurable_const).ennreal_ofReal
  calc
    _ ≤ ∫⁻ x, ∑' i, Y i x ∂μ :=
      meas_le_lintegral₀ (Measurable.aemeasurable (Measurable.ennreal_tsum hy)) (fun x hx =>
        one_le_tsum_clip_of_one_lt (fun i => X i x) hx)
    _ = ∑' i, ∫⁻ x, Y i x ∂μ := lintegral_tsum (fun i => (hy i).aemeasurable)
    _ ≤ ∑' i, c i * ENNReal.ofReal (1 / (1-p)) :=
      ENNReal.tsum_le_tsum (fun i => truncated_lintegral_le μ (hm i) (hn i) hp (c i) (hc i))
    _ = _ := by simp_rw [mul_comm (c _)]; exact ENNReal.tsum_mul_left

#print axioms sum_tail_le

/-- Scaled weak-tail estimate for arbitrary positive thresholds. No
independence is required for the variables. -/
theorem sum_tail_le_at {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] (μ : Measure Ω)
    (X : ι → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hn : ∀ i x, 0 ≤ X i x)
    (p : ℝ) (hp : p < 1) (c : ι → ℝ≥0∞)
    (hc : ∀ i y, 0 < y → μ {x | y < X i x} ≤ c i * ENNReal.ofReal (y ^ (-p)))
    (u : ℝ) (hu : 0 < u) :
    μ {x | ENNReal.ofReal u < ∑' i, ENNReal.ofReal (X i x)} ≤
      ENNReal.ofReal (1 / (1-p)) * (∑' i, c i) * ENNReal.ofReal (u ^ (-p)) := by
  let Y (i : ι) (x : Ω) : ℝ := X i x / u
  let C (i : ι) : ℝ≥0∞ := c i * ENNReal.ofReal (u ^ (-p))
  have hC (i : ι) (y : ℝ) (hy : 0 < y) :
      μ {x | y < Y i x} ≤ C i * ENNReal.ofReal (y ^ (-p)) := by
    have he : {x | y < Y i x} = {x | u*y < X i x} := by
      ext x
      simp [Y, lt_div_iff₀ hu, mul_comm u y]
    rw [he]
    have hh := hc i (u*y) (mul_pos hu hy)
    rwa [Real.mul_rpow hu.le hy.le, ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _),
      ← mul_assoc] at hh
  have h := sum_tail_le μ Y (fun i => (hm i).div_const _) (fun i x =>
    div_nonneg (hn i x) hu.le) p hp C hC
  have he : {x | ENNReal.ofReal u < ∑' i, ENNReal.ofReal (X i x)} =
      {x | 1 < ∑' i, ENNReal.ofReal (Y i x)} := by
    ext x
    have hY (i : ι) : ENNReal.ofReal (Y i x) =
        ENNReal.ofReal (X i x) * (ENNReal.ofReal u)⁻¹ :=
      (ENNReal.ofReal_div_of_pos hu).trans (div_eq_mul_inv _ _)
    simp only [mem_setOf_eq, hY, ENNReal.tsum_mul_right]
    rw [← div_eq_mul_inv]
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by simpa using hu))
      (Or.inl ENNReal.ofReal_ne_top), one_mul]
  rw [he]
  simpa only [C, ENNReal.tsum_mul_right, mul_assoc] using h

#print axioms sum_tail_le_at
end FlintHills
