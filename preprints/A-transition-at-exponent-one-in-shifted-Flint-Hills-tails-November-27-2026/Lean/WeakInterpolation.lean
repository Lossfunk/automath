import TailSumBound
open MeasureTheory Set Filter
open scoped ENNReal
namespace FlintHills

theorem min_le_interpolated {x y q : ℝ} (hx : 0<x) (hy : 0<y)
    (hq : 0≤q) (hq1 : q≤1) : min x y ≤ x^(1-q)*y^q := by
  have h : 0≤1-q := sub_nonneg.mpr hq1
  by_cases hxy : x≤y
  · rw [min_eq_left hxy]
    calc
      x = x^(1-q)*x^q := by rw [← Real.rpow_add hx]; ring_nf; rw [Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hxy hq) (by positivity)
  · have hyx := le_of_not_ge hxy
    rw [min_eq_right hyx]
    calc
      y = y^(1-q)*y^q := by rw [← Real.rpow_add hy]; ring_nf; rw [Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy.le hyx h) (by positivity)

/-- Dependence-free weak tail bound by interpolation on the exceedance event. -/
theorem weak_tail_sum_interpolated {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (μ : Measure Ω) (hμ : μ univ≠⊤)
    (X : ι→Ω→ℝ) (hm : ∀ i, Measurable (X i)) (hn : ∀ i x, 0≤X i x)
    {α q : ℝ} (hα : 0<α) (hq0 : 0<q) (hq1 : q≤1) (hαq : α*q<1)
    (a : ι→ℝ) (ha : ∀ i, 0<a i) (hs : Summable (fun i => (a i)^q))
    (hc : ∀ i v, 0<v → μ {x | v<X i x} ≤ ENNReal.ofReal (a i*v^(-α)))
    (u : ℝ) (hu : 0<u) :
    u^α * (μ {x | ENNReal.ofReal u < ∑' i, ENNReal.ofReal (X i x)}).toReal ≤
      ((1/(1-α*q))*(∑' i, (a i)^q))^(1/q) := by
  let E := {x | ENNReal.ofReal u < ∑' i, ENNReal.ofReal (X i x)}
  let b := (μ E).toReal
  have hb0 : 0≤b := ENNReal.toReal_nonneg
  have hsumN : 0≤∑' i,(a i)^q := tsum_nonneg (fun i => Real.rpow_nonneg (ha i).le _)
  have hnon : 0≤(1:ℝ)/(1-α*q) := one_div_nonneg.mpr (sub_nonneg.mpr hαq.le)
  by_cases hb : b=0
  · change u^α*b≤_
    rw [hb,mul_zero]
    exact Real.rpow_nonneg (mul_nonneg hnon hsumN) _
  have hbpos : 0<b := lt_of_le_of_ne hb0 (Ne.symm hb)
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (Measurable.ennreal_tsum (fun i => (hm i).ennreal_ofReal))
  have hfin : μ E≠⊤ := ne_top_of_le_ne_top hμ (measure_mono (subset_univ _))
  have hEb : ENNReal.ofReal b = μ E := ENNReal.ofReal_toReal hfin
  let ν := μ.restrict E
  let c := fun i => ENNReal.ofReal (b^(1-q)*(a i)^q)
  have cpos (i : ι) : 0<b^(1-q)*(a i)^q :=
    mul_pos (Real.rpow_pos_of_pos hbpos _) (Real.rpow_pos_of_pos (ha i) _)
  have hcond (i : ι) (v : ℝ) (hv : 0<v) :
      ν {x | v<X i x} ≤ c i*ENNReal.ofReal (v^(-(α*q))) := by
    have haV : 0<a i*v^(-α) := mul_pos (ha i) (Real.rpow_pos_of_pos hv _)
    unfold ν
    rw [Measure.restrict_apply' hE]
    have h1 : μ ({x | v<X i x}∩E)≤ENNReal.ofReal b := hEb.symm ▸ measure_mono inter_subset_right
    have h2 : μ ({x | v<X i x}∩E)≤ENNReal.ofReal (a i*v^(-α)) :=
      (measure_mono inter_subset_left).trans (hc i v hv)
    calc
      _ ≤ min (ENNReal.ofReal b) (ENNReal.ofReal (a i*v^(-α))) := le_min h1 h2
      _ = ENNReal.ofReal (min b (a i*v^(-α))) := by
        by_cases hh : b≤a i*v^(-α)
        · rw [min_eq_left hh,min_eq_left (ENNReal.ofReal_le_ofReal hh)]
        · have hh' := le_of_not_ge hh
          rw [min_eq_right hh',min_eq_right (ENNReal.ofReal_le_ofReal hh')]
      _ ≤ ENNReal.ofReal (b^(1-q)*(a i*v^(-α))^q) :=
        ENNReal.ofReal_le_ofReal (min_le_interpolated hbpos haV hq0.le hq1)
      _ = _ := by
        rw [Real.mul_rpow (ha i).le (Real.rpow_nonneg hv.le _),← Real.rpow_mul hv.le,
          show -α*q=-(α*q) by ring,← mul_assoc,ENNReal.ofReal_mul (cpos i).le]
  have hbound := sum_tail_le_at ν X hm hn (α*q) hαq c hcond u hu
  change ν E≤_ at hbound
  have hν : ν E=μ E := by simp [ν,Measure.restrict_apply' hE]
  rw [hν,← hEb] at hbound
  have hS : (∑' i,c i)=ENNReal.ofReal (b^(1-q)*(∑' i,(a i)^q)) := by
    unfold c
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (cpos i).le) (hs.mul_left _),tsum_mul_left]
  rw [hS] at hbound
  have hnorm := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
    hbound
  rw [ENNReal.toReal_ofReal hb0,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hnon,ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hb0 _) hsumN),
    ENNReal.toReal_ofReal (by positivity : 0≤u^(-(α*q)))] at hnorm
  let U := (1/(1-α*q))*(∑' i,(a i)^q)
  have hU : 0≤U := mul_nonneg hnon hsumN
  have hB : b^q * u^(α*q) ≤ U := by
    have hh : b ≤ U*b^(1-q)/(u^(α*q)) := by
      unfold U
      rw [Real.rpow_neg hu.le,← div_eq_mul_inv] at hnorm
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hnorm
    have hmul := (le_div_iff₀ (Real.rpow_pos_of_pos hu _)).mp hh
    apply (le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hbpos (1-q)))
    calc
      b^q*u^(α*q)*b^(1-q) = b*u^(α*q) := by
        rw [mul_right_comm,← Real.rpow_add hbpos,show q+(1-q)=1 by ring,Real.rpow_one]
      _ ≤ U*b^(1-q) := hmul
  change u^α*b≤U^(1/q)
  apply (Real.rpow_le_rpow_iff (mul_nonneg (Real.rpow_nonneg hu.le _) hb0)
    (Real.rpow_nonneg hU _) hq0).mp
  rw [Real.mul_rpow (Real.rpow_nonneg hu.le _) hb0,← Real.rpow_mul hu.le,
    ← Real.rpow_mul hU,one_div_mul_cancel hq0.ne',Real.rpow_one,mul_comm]
  exact hB
#print axioms weak_tail_sum_interpolated
end FlintHills
