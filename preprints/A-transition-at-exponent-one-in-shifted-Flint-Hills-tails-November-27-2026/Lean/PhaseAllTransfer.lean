import PhaseAllRemainder
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace FlintHills
set_option maxHeartbeats 1600000

private theorem all_interval_finite (A : Set ℝ) : sineIntervalMeasure A ≠ ⊤ := by
  unfold sineIntervalMeasure
  rw [Measure.restrict_apply' measurableSet_Icc]
  refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

theorem phaseAlt_scaled_split {β : ℝ} (hb : β∈Icc (0:ℝ) 1) {s t q η u : ℝ}
    (ht : 0<t) (hq : 0<q) (hq1 : q≤1) (haq : (1/t)*q<1) (hqs : 1<(s/t)*q)
    (hη : 0 < η) (hη1 : η < 1) (N : ℕ) (hu : 0 < u) :
    phaseScaledFullTail β s t u ≤
      (1-η)^(-(1/t)) * phaseScaledPrefixTail β s t N ((1-η)*u) +
      η^(-(1/t)) * phaseAltRestConstant s t q N := by
  let A : Set ℝ := {x | (1-η)*u < phasePrefix β s t N x}
  let R : Set ℝ := {x | ENNReal.ofReal (η*u) < phaseRest β s t N x}
  have hA0 : 0 ≤ (1-η)*u := mul_nonneg (sub_nonneg.mpr hη1.le) hu.le
  have hR0 : 0 < η*u := mul_pos hη hu
  have hun : {x | ENNReal.ofReal u < phaseFull β s t x} ⊆ A ∪ R := by
    intro x hx
    by_contra hh
    have hA : phasePrefix β s t N x ≤ (1-η)*u := le_of_not_gt (fun h => hh (Or.inl h))
    have hR : phaseRest β s t N x ≤ ENNReal.ofReal (η*u) := le_of_not_gt (fun h => hh (Or.inr h))
    rw [mem_setOf_eq, phaseFull_eq_add β s t N x] at hx
    apply (not_le_of_gt hx)
    calc
      _ ≤ ENNReal.ofReal ((1-η)*u) + ENNReal.ofReal (η*u) :=
        add_le_add (ENNReal.ofReal_le_ofReal hA) hR
      _ = _ := by rw [← ENNReal.ofReal_add hA0 hR0.le]; congr 1; ring
  have hmul := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨all_interval_finite A,all_interval_finite R⟩)
    ((measure_mono (μ := sineIntervalMeasure) hun).trans (measure_union_le A R))
  rw [ENNReal.toReal_add (all_interval_finite A) (all_interval_finite R)] at hmul
  have hscale (a : ℝ) (ha : 0 < a) : u^(1/t) = a^(-(1/t)) * (a*u)^(1/t) := by
    rw [Real.mul_rpow ha.le hu.le,Real.rpow_neg ha.le]
    field_simp [(Real.rpow_pos_of_pos ha (1/t)).ne']
  calc
    _ ≤ u^(1/t) * ((sineIntervalMeasure A).toReal + (sineIntervalMeasure R).toReal) :=
      mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hu.le _)
    _ = (1-η)^(-(1/t)) * phaseScaledPrefixTail β s t N ((1-η)*u) +
        η^(-(1/t)) * ((η*u)^(1/t) * (sineIntervalMeasure R).toReal) := by
      rw [mul_add]
      congr 1
      · rw [phaseScaledPrefixTail, ← mul_assoc, ← hscale (1-η) (sub_pos.mpr hη1)]
      · rw [← mul_assoc, ← hscale η hη]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left
      (phaseAlt_scaled_remainder hb ht hq hq1 haq hqs N hR0) (Real.rpow_nonneg hη.le _)) _


noncomputable def phaseRawPrefixConstant (β s t : ℝ) (N : ℕ) : ℝ := by
  classical
  exact if β=0 then sinePrefixConstant s t N else phasePrefixConstant β s t N

theorem phase_raw_prefix_tail {β : ℝ} (hb : β∈Ico (0:ℝ) 1) (s : ℝ) {t : ℝ} (ht : 0<t) (N : ℕ) :
    Tendsto (phaseScaledPrefixTail β s t N) atTop (𝓝 (phaseRawPrefixConstant β s t N)) := by
  classical
  unfold phaseRawPrefixConstant
  by_cases h : β=0
  · subst β
    simp only [if_pos rfl]
    unfold phaseScaledPrefixTail sineIntervalMeasure
    have he : phasePrefix 0 s t N = sinePrefix s t N := by
      funext x
      simp only [phasePrefix,sinePrefix,phaseTerm,sineTerm,sub_zero]
    rw [he]
    exact sine_prefix_tail s ht N
  · simp only [if_neg h]
    unfold phaseScaledPrefixTail sineIntervalMeasure phasePrefixConstant
    exact phase_prefix_tail ⟨lt_of_le_of_ne hb.1 (Ne.symm h),hb.2⟩ s ht N

theorem phaseRawPrefix_mono {β : ℝ} (hb : β∈Ico (0:ℝ) 1) (s : ℝ) {t : ℝ} (ht : 0<t) :
    Monotone (phaseRawPrefixConstant β s t) := by
  intro M N hMN
  apply le_of_tendsto_of_tendsto (phase_raw_prefix_tail hb s ht M) (phase_raw_prefix_tail hb s ht N)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  apply mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (all_interval_finite _) (measure_mono ?_))
    (Real.rpow_nonneg hu _)
  intro x hx
  exact hx.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset.mpr hMN) (fun k _ _ => phaseTerm_nonneg β s t (k+1) x))

theorem all_scaled_le {β s t q u : ℝ} (hb : β∈Icc (0:ℝ) 1) (ht : 0<t)
    (hq : 0<q) (hq1 : q≤1) (haq : (1/t)*q<1) (hqs : 1<(s/t)*q) (hu : 0<u) :
    phaseScaledFullTail β s t u ≤ phaseAltRestConstant s t q 0 := by
  simpa only [phaseScaledFullTail,phaseRest,phaseFull,Nat.add_zero] using
    phaseAlt_scaled_remainder hb ht hq hq1 haq hqs 0 hu

theorem phaseRawPrefix_bdd {β s t q : ℝ} (hb : β∈Ico (0:ℝ) 1) (ht : 0<t)
    (hq : 0<q) (hq1 : q≤1) (haq : (1/t)*q<1) (hqs : 1<(s/t)*q) :
    BddAbove (Set.range (phaseRawPrefixConstant β s t)) := by
  refine ⟨phaseAltRestConstant s t q 0,?_⟩
  rintro _ ⟨N,rfl⟩
  apply le_of_tendsto (phase_raw_prefix_tail hb s ht N)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  exact (phasePrefixBelowFull β s t N hu.le).trans
    (all_scaled_le ⟨hb.1,hb.2.le⟩ ht hq hq1 haq hqs hu)

theorem phase_raw_all_exponent {β s t : ℝ} (hb : β∈Ico (0:ℝ) 1)
    (ht : 0<t) (hs : 1<s) (hst : t<s) :
    Tendsto (phaseScaledFullTail β s t) atTop (𝓝 (⨆ N,phaseRawPrefixConstant β s t N)) := by
  obtain ⟨q,hq,hq1,haq,hqs⟩ := choose_phase_exponent ht hs hst
  have hC := tendsto_atTop_ciSup (phaseRawPrefix_mono hb s ht)
    (phaseRawPrefix_bdd hb ht hq hq1 haq hqs)
  have hB : Tendsto (fun η : ℝ => (1-η)^(-(1/t))) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hK : ContinuousAt (fun η : ℝ => 1-η) (0:ℝ) := by fun_prop
    have h := (hK.rpow_const (p := -(1/t)) (Or.inl (by norm_num))).tendsto
    simpa using h.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  apply tail_transfer (phaseScaledFullTail β s t) (phaseScaledPrefixTail β s t)
    (phaseRawPrefixConstant β s t) (phaseAltRestConstant s t q) _
    (fun η => (1-η)^(-(1/t))) (fun η => η^(-(1/t)))
    (phase_raw_prefix_tail hb s ht) hC (phaseAltRest_zero hq) hB
  · intro N
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu using phasePrefixBelowFull β s t N hu
  · intro η hη hη1 N
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu using
      phaseAlt_scaled_split ⟨hb.1,hb.2.le⟩ ht hq hq1 haq hqs hη hη1 N hu

theorem phaseConstant_raw (β s t : ℝ) :
    phaseConstant β s t = ⨆ N,phaseRawPrefixConstant (Int.fract β) s t N := by
  classical
  by_cases h : Int.fract β=0 <;> simp [phaseConstant,phaseRawPrefixConstant,h]

theorem phase_all_exponent {s t : ℝ} (ht : 0<t) (hs : 1<s) (hst : t<s) (β : ℝ) :
    Tendsto (phaseScaledFullTail β s t) atTop (𝓝 (phaseConstant β s t)) := by
  rw [phaseConstant_raw,← phase_fractional_tail]
  exact phase_raw_all_exponent ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩ ht hs hst

#print axioms phase_all_exponent
end FlintHills
