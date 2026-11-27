import PhaseGrid
import PhaseIrrational
import SineInfiniteTail
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace FlintHills

noncomputable def phaseFull (β s t x : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (phaseTerm β s t (k+1) x)

noncomputable def phaseRest (β s t : ℝ) (N : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (phaseTerm β s t (k+N+1) x)

noncomputable def phaseScaledPrefixTail (β s t : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  u ^ (1/t) * (sineIntervalMeasure {x | u < phasePrefix β s t N x}).toReal

noncomputable def phaseScaledFullTail (β s t u : ℝ) : ℝ :=
  u ^ (1/t) * (sineIntervalMeasure {x | ENNReal.ofReal u < phaseFull β s t x}).toReal

noncomputable def phasePrefixConstant (β s t : ℝ) (N : ℕ) : ℝ :=
  ∑ a ∈ phasePoles β N, poleSides a * (phasePrefixCoefficient β s t N a) ^ (1/t)

theorem phaseFull_eq_add (β s t : ℝ) (N : ℕ) (x : ℝ) :
    phaseFull β s t x = ENNReal.ofReal (phasePrefix β s t N x) + phaseRest β s t N x := by
  rw [phaseFull, phasePrefix, phaseRest, ENNReal.ofReal_sum_of_nonneg (fun _ _ => phaseTerm_nonneg _ _ _ _ _)]
  exact (ENNReal.summable.sum_add_tsum_nat_add' (k := N)
    (f := fun k => ENNReal.ofReal (phaseTerm β s t (k+1) x))).symm

private theorem phase_interval_measure_lt_top (A : Set ℝ) : sineIntervalMeasure A ≠ ⊤ := by
  unfold sineIntervalMeasure
  rw [Measure.restrict_apply' measurableSet_Icc]
  refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

theorem phasePrefixBelowFull (β s t : ℝ) (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    phaseScaledPrefixTail β s t N u ≤ phaseScaledFullTail β s t u := by
  apply mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (phase_interval_measure_lt_top _) (measure_mono ?_))
    (Real.rpow_nonneg hu _)
  intro x hx
  rw [mem_setOf_eq,phaseFull_eq_add β s t N x]
  have hf : 0 < phasePrefix β s t N x := lt_of_le_of_lt hu hx
  exact ((ENNReal.ofReal_lt_ofReal_iff hf).2 hx).trans_le le_self_add

private theorem phaseTailMass_ne_top {s t : ℝ} (ht : 0 < t) (hst : t < s) (N : ℕ) :
    phaseTailMass s t N ≠ ⊤ := by
  have hp : 1 < s/t := (lt_div_iff₀ ht).2 (by simpa using hst)
  have hs₀ : Summable (fun k : ℕ => 1 / (k:ℝ)^(s/t)) :=
    Real.summable_one_div_nat_rpow.mpr hp
  have hs₁ := (summable_nat_add_iff (f := fun k : ℕ => 1/(k:ℝ)^(s/t)) (N+1)).mpr hs₀
  have hs : Summable (fun k : ℕ => 3 * (((k+N+1:ℕ):ℝ)^(-s/t))) := by
    convert hs₁.mul_left 3 using 1
    ext k
    rw [neg_div,Real.rpow_neg (Nat.cast_nonneg _),one_div,Nat.add_assoc]
  rw [phaseTailMass, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  exact ENNReal.ofReal_ne_top

noncomputable def phaseRestConstant (s t : ℝ) (N : ℕ) : ℝ :=
  (1/(1-1/t)) * (phaseTailMass s t N).toReal

theorem scaled_phase_remainder_le {β : ℝ} (hb : β∈Ioo (0:ℝ) 1) {s t : ℝ} (ht : 1 < t) (hst : t < s)
    (N : ℕ) {v : ℝ} (hv : 0 < v) :
    v^(1/t) * (sineIntervalMeasure {x | ENNReal.ofReal v < phaseRest β s t N x}).toReal ≤
      phaseRestConstant s t N := by
  have ht0 := zero_lt_one.trans ht
  have hp : (1:ℝ)/t < 1 := (div_lt_iff₀ ht0).2 (by simpa using ht)
  have h1 : 0 ≤ (1:ℝ)/(1-1/t) := one_div_nonneg.mpr (sub_nonneg.mpr hp.le)
  have hne := phaseTailMass_ne_top ht0 hst N
  have hr := phase_remainder_tail_le ⟨hb.1.le,hb.2.le⟩ s ht N v hv
  have htop : ENNReal.ofReal (1/(1-1/t)) * phaseTailMass s t N *
      ENNReal.ofReal (v^(-(1/t))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne) ENNReal.ofReal_ne_top
  have hh := ENNReal.toReal_mono htop hr
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hv.le _)] at hh
  calc
    _ ≤ v^(1/t) * ((1 / (1 - 1/t)) * (phaseTailMass s t N).toReal * v^(-(1/t))) :=
      mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hv.le _)
    _ = _ := by
      rw [phaseRestConstant, Real.rpow_neg hv.le]
      calc
        _ = (1 / (1 - 1 / t)) * (phaseTailMass s t N).toReal *
            (v ^ (1/t) * (v ^ (1/t))⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hv _).ne',mul_one]

theorem phaseScaledFullTail_le_restZero {β : ℝ} (hb : β∈Ioo (0:ℝ) 1) {s t : ℝ} (ht : 1 < t) (hst : t < s)
    {u : ℝ} (hu : 0 < u) : phaseScaledFullTail β s t u ≤ phaseRestConstant s t 0 := by
  simpa only [phaseScaledFullTail, phaseRest, phaseFull, Nat.add_zero] using
    scaled_phase_remainder_le hb ht hst 0 hu

theorem phasePrefixConstant_monotone {β : ℝ} (hb : β∈Ioo (0:ℝ) 1) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    Monotone (phasePrefixConstant β s t) := by
  intro M N hMN
  apply le_of_tendsto_of_tendsto (phase_prefix_tail hb s ht M) (phase_prefix_tail hb s ht N)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  apply mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (phase_interval_measure_lt_top _) (measure_mono ?_))
    (Real.rpow_nonneg hu _)
  intro x hx
  exact hx.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset.mpr hMN) (fun i _ _ => phaseTerm_nonneg β s t (i+1) x))

theorem phasePrefixConstant_bddAbove {β : ℝ} (hb : β∈Ioo (0:ℝ) 1) {s t : ℝ} (ht : 1 < t) (hst : t < s) :
    BddAbove (Set.range (phasePrefixConstant β s t)) := by
  refine ⟨phaseRestConstant s t 0, ?_⟩
  rintro _ ⟨N,rfl⟩
  apply le_of_tendsto (phase_prefix_tail hb s (zero_lt_one.trans ht) N)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  exact (phasePrefixBelowFull β s t N hu.le).trans (phaseScaledFullTail_le_restZero hb ht hst hu)

theorem phaseScaledFullTail_le_split {β : ℝ} (hb : β∈Ioo (0:ℝ) 1) {s t η u : ℝ} (ht : 1 < t) (hst : t < s)
    (hη : 0 < η) (hη1 : η < 1) (N : ℕ) (hu : 0 < u) :
    phaseScaledFullTail β s t u ≤
      (1-η)^(-(1/t)) * phaseScaledPrefixTail β s t N ((1-η)*u) +
      η^(-(1/t)) * phaseRestConstant s t N := by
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
      ⟨phase_interval_measure_lt_top A,phase_interval_measure_lt_top R⟩)
    ((measure_mono (μ := sineIntervalMeasure) hun).trans (measure_union_le A R))
  rw [ENNReal.toReal_add (phase_interval_measure_lt_top A) (phase_interval_measure_lt_top R)] at hmul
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
      (scaled_phase_remainder_le hb ht hst N hR0) (Real.rpow_nonneg hη.le _)) _

/-- End-to-end exact tail asymptotic for the infinite generalized sine series,
with its constant stated as the supremum of explicit finite rational-pole sums. -/
theorem phase_infinite_tail {β : ℝ} (hb : β∈Ioo (0:ℝ) 1) {s t : ℝ} (ht : 1 < t) (hst : t < s) :
    Tendsto (phaseScaledFullTail β s t) atTop (𝓝 (⨆ N, phasePrefixConstant β s t N)) := by
  have ht0 := zero_lt_one.trans ht
  have hC := tendsto_atTop_ciSup (phasePrefixConstant_monotone hb s ht0)
    (phasePrefixConstant_bddAbove hb ht hst)
  have hE : Tendsto (phaseRestConstant s t) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (phaseTailMass_tendsto_zero ht0 hst)
    change Tendsto (fun N => (1/(1-1/t)) * (phaseTailMass s t N).toReal) atTop (𝓝 0)
    simpa only [ENNReal.toReal_zero,mul_zero] using h.const_mul (1/(1-1/t))
  have hB : Tendsto (fun η : ℝ => (1-η)^(-(1/t))) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hK : ContinuousAt (fun η : ℝ => 1-η) (0:ℝ) := by fun_prop
    have h := (hK.rpow_const (p := -(1/t)) (Or.inl (by norm_num))).tendsto
    simpa using h.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  apply tail_transfer (phaseScaledFullTail β s t) (phaseScaledPrefixTail β s t)
    (phasePrefixConstant β s t) (phaseRestConstant s t) _ (fun η => (1-η)^(-(1/t)))
    (fun η => η^(-(1/t))) (fun N => phase_prefix_tail hb s ht0 N) hC hE hB
  · intro N; filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu using phasePrefixBelowFull β s t N hu
  · intro η hη hη1 N
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu using phaseScaledFullTail_le_split hb ht hst hη hη1 N hu


/-- A positive phase in the standard period. -/
theorem phase_infinite_irr_normalized {β s t : ℝ} (hb : β∈Ioo (0:ℝ) 1)
    (hi : Irrational β) (ht : 1<t) (hst : t<s) :
    Tendsto (phaseScaledFullTail β s t) atTop
      (𝓝 (∑' k : ℕ, (2/Real.pi)*((k+1:ℕ):ℝ)^(-s/t))) := by
  have ht0 : 0<t := zero_lt_one.trans ht
  have hst' : 1<s/t := (lt_div_iff₀ ht0).mpr (by simpa using hst)
  have hs : Summable (fun k : ℕ => 1/(k:ℝ)^(s/t)) :=
    Real.summable_one_div_nat_rpow.mpr hst'
  have hs' := (summable_nat_add_iff (f := fun k : ℕ => 1/(k:ℝ)^(s/t)) 1).mpr hs
  have hseries : Summable (fun k : ℕ => (2/Real.pi)*((k+1:ℕ):ℝ)^(-s/t)) := by
    convert hs'.mul_left (2/Real.pi) using 1
    ext k
    rw [neg_div,Real.rpow_neg (Nat.cast_nonneg _),one_div]
  have hC := tendsto_atTop_ciSup (phasePrefixConstant_monotone hb s ht0)
    (phasePrefixConstant_bddAbove hb ht hst)
  have hF := hseries.hasSum.tendsto_sum_nat
  have hF' := hF.congr (fun N => (irr_phase_prefixConstant hb hi ht0 N).symm)
  have he := tendsto_nhds_unique hC hF'
  rw [← he]
  exact phase_infinite_tail hb ht hst

theorem term_mod_phase (β s t : ℝ) (z : ℤ) (n : ℕ) (x : ℝ) :
    phaseTerm (β-(z:ℝ)) s t n x=phaseTerm β s t n x := by
  unfold phaseTerm
  have harg : Real.pi*((n:ℝ)*x-(β-(z:ℝ))) =
      Real.pi*((n:ℝ)*x-β)+(z:ℝ)*Real.pi := by ring
  rw [harg,Real.sin_add_int_mul_pi,abs_mul]
  have hsign : |(-1:ℝ)^z|=1 := by
    rw [← Real.norm_eq_abs,norm_zpow,norm_neg,norm_one,one_zpow]
  rw [hsign]
  simp

theorem scaledTail_mod_phase (β s t : ℝ) (z : ℤ) :
    phaseScaledFullTail (β-(z:ℝ)) s t = phaseScaledFullTail β s t := by
  funext u
  simp only [phaseScaledFullTail,phaseFull,term_mod_phase]

/-- The exact upper tail for every fixed irrational phase, with no small-phase restriction. -/
theorem phase_infinite_irr {β s t : ℝ} (hi : Irrational β) (ht : 1<t) (hst : t<s) :
    Tendsto (phaseScaledFullTail β s t) atTop
      (𝓝 (∑' k : ℕ, (2/Real.pi)*((k+1:ℕ):ℝ)^(-s/t))) := by
  let B := Int.fract β
  have hirr : Irrational B := hi.sub_intCast _
  have h0 : B≠0 := by simpa only [Int.cast_zero] using hirr.ne_int 0
  have hb : B∈Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne (Int.fract_nonneg β) h0.symm,Int.fract_lt_one β⟩
  have h := phase_infinite_irr_normalized hb hirr ht hst
  change Tendsto (phaseScaledFullTail (β-((⌊β⌋:ℤ):ℝ)) s t) atTop _ at h
  rw [scaledTail_mod_phase] at h
  exact h
#print axioms phase_infinite_tail
#print axioms phase_infinite_irr
end FlintHills
