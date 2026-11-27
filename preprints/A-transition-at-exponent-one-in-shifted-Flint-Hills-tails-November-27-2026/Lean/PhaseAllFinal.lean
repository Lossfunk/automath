import PhaseConvexZero
open Filter Set MeasureTheory
open scoped Topology BigOperators ENNReal
namespace FlintHills
set_option maxHeartbeats 1200000

theorem rational_strictly_larger {s t β : ℝ} (ht : 0<t) (hlt : t<1)
    (hs : 1<s) (hβ : ¬Irrational β) :
    separatedConstant s t < phaseConstant β s t := by
  classical
  unfold phaseConstant
  dsimp only
  by_cases heq : Int.fract β=0
  · rw [if_pos heq]
    exact zero_convex_gap ht hlt hs
  · rw [if_neg heq]
    have hR : ¬Irrational (Int.fract β) := by
      intro h
      have hr := h.add_intCast (Int.floor β)
      apply hβ
      change Irrational (β-((Int.floor β:ℤ):ℝ)+((Int.floor β:ℤ):ℝ)) at hr
      simpa only [sub_add_cancel] using hr
    exact rational_convex_gap (phase_fract_mem heq) ht hlt hs hR

private theorem all_first_prefix {β : ℝ} (hb : β∈Ico (0:ℝ) 1)
    (s : ℝ) {t : ℝ} (ht : 0<t) : phaseRawPrefixConstant β s t 1 = 2/Real.pi := by
  classical
  unfold phaseRawPrefixConstant
  by_cases h : β=0
  · rw [if_pos h]
    have hl := zero_isolated_prefix s ht 1
    simp only [Finset.range_one,Finset.sum_singleton,Nat.zero_add,Nat.cast_one,
      Real.one_rpow,mul_one] at hl
    rw [← hl]
    apply Finset.sum_congr rfl
    intro a _
    simp only [prefixPoleCoefficient,Finset.range_one,Finset.sum_singleton,poleContribution,poleAmplitude,sub_zero]
  · rw [if_neg h]
    have hb' : β∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hb.1 (Ne.symm h),hb.2⟩
    have hl := total_isolated_prefix hb' s ht 1
    simp only [Finset.range_one,Finset.sum_singleton,Nat.zero_add,Nat.cast_one,
      Real.one_rpow,mul_one] at hl
    rw [← hl]
    apply Finset.sum_congr rfl
    intro a ha
    rw [phase_side_two (phasePoles_subset hb' 1 ha)]
    simp only [phasePrefixCoefficient,Finset.range_one,Finset.sum_singleton,poleContribution,poleAmplitude]

theorem phase_all_positive {s t : ℝ} (ht : 0<t) (hs : 1<s) (hst : t<s) (β : ℝ) :
    0<phaseConstant β s t := by
  obtain ⟨q,hq,hq1,haq,hqs⟩ := choose_phase_exponent ht hs hst
  have hb : Int.fract β∈Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  have hp : (0:ℝ)<2/Real.pi := div_pos (by norm_num) Real.pi_pos
  rw [phaseConstant_raw]
  exact hp.trans_le ((all_first_prefix hb s ht).symm ▸
    le_ciSup (phaseRawPrefix_bdd hb ht hq hq1 haq hqs) 1)

private theorem interval_measure_bound (A : Set ℝ) : sineIntervalMeasure A≠⊤ := by
  unfold sineIntervalMeasure
  rw [Measure.restrict_apply' measurableSet_Icc]
  refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

theorem phase_all_finite {s t : ℝ} (ht : 0<t) (hs : 1<s) (hst : t<s) (β : ℝ) :
    ∀ᵐ x ∂sineIntervalMeasure, phaseFull β s t x≠⊤ := by
  obtain ⟨q,hq,hq1,haq,hqs⟩ := choose_phase_exponent ht hs hst
  let B := Int.fract β
  have hb : B∈Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have e (x : ℝ) : phaseFull B s t x = phaseFull β s t x := by
    change phaseFull (β-((Int.floor β:ℤ):ℝ)) s t x = _
    simp only [phaseFull,term_mod_phase]
  simp only [← e]
  let D := {x | ¬phaseFull B s t x≠⊤}
  let L := phaseAltRestConstant s t q 0
  have hu0 := tendsto_rpow_neg_atTop (one_div_pos.mpr ht)
  have htend : Tendsto (fun u : ℝ => L*u^(-(1/t))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hu0.const_mul L
  have hh : (sineIntervalMeasure D).toReal ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds htend
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    let E := {x | ENNReal.ofReal u<phaseFull B s t x}
    have hE : D⊆E := by
      intro x hx
      change ENNReal.ofReal u<phaseFull B s t x
      rw [not_not.mp hx]
      exact ENNReal.ofReal_lt_top
    have hμ : (sineIntervalMeasure D).toReal ≤ (sineIntervalMeasure E).toReal :=
      ENNReal.toReal_mono (interval_measure_bound E) (measure_mono hE)
    have hs := (mul_le_mul_of_nonneg_left hμ (Real.rpow_nonneg hu.le (1/t))).trans
      (all_scaled_le hb ht hq hq1 haq hqs hu)
    have hs' : (sineIntervalMeasure D).toReal ≤ L/(u^(1/t)) := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hu _)).mpr
      simpa only [mul_comm] using hs
    simpa only [Real.rpow_neg hu.le,div_eq_mul_inv] using hs'
  rw [ae_iff]
  change sineIntervalMeasure D=0
  have hzero : (sineIntervalMeasure D).toReal=0 := le_antisymm hh ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right (interval_measure_bound D)

/-- Exact real probability tail over the full summable range of positive exponents.
At the transition t=1 the phase dependence vanishes; it reverses on the other side. -/
theorem phase_all_exponent_law {s t : ℝ} (ht : 0<t) (hs : 1<s) (hst : t<s) (β : ℝ) :
    (∀ᵐ x ∂sineIntervalMeasure, phaseFull β s t x≠⊤) ∧
    0<phaseConstant β s t ∧
    Tendsto (fun u : ℝ => u^(1/t) *
      (sineIntervalMeasure {x | u < (phaseFull β s t x).toReal}).toReal)
      atTop (𝓝 (phaseConstant β s t)) ∧
    (Irrational β → phaseConstant β s t=separatedConstant s t) ∧
    (t=1 → phaseConstant β s t=separatedConstant s t) ∧
    (¬Irrational β → 1<t → phaseConstant β s t<separatedConstant s t) ∧
    (¬Irrational β → t<1 → separatedConstant s t<phaseConstant β s t) := by
  have hf := phase_all_finite ht hs hst β
  refine ⟨hf,phase_all_positive ht hs hst β,?_,phaseAll_irr_exact ht hs hst,?_ ,
    fun hβ ht' => rational_strictly_smaller ht' hst hβ,
    fun hβ ht' => rational_strictly_larger ht ht' hs hβ⟩
  · apply (phase_all_exponent ht hs hst β).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    unfold phaseScaledFullTail
    congr 2
    apply measure_congr
    filter_upwards [hf] with x hx
    exact propext (ENNReal.ofReal_lt_iff_lt_toReal hu hx)
  · rintro rfl
    exact phase_exponent_one_constant hs β

#print axioms phase_all_exponent_law
end FlintHills
