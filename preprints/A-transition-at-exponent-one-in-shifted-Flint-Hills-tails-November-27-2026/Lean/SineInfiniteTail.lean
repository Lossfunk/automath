import SinePrefixTail
import SineRemainder
import TailTransfer

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills

noncomputable def sineIntervalMeasure : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

noncomputable def sineFull (s t x : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (sineTerm s t (k+1) x)

noncomputable def sineRest (s t : ℝ) (N : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (sineTerm s t (k+N+1) x)

noncomputable def scaledPrefixTail (s t : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  u ^ (1/t) * (sineIntervalMeasure {x | u < sinePrefix s t N x}).toReal

noncomputable def scaledFullTail (s t u : ℝ) : ℝ :=
  u ^ (1/t) * (sineIntervalMeasure {x | ENNReal.ofReal u < sineFull s t x}).toReal

noncomputable def sinePrefixConstant (s t : ℝ) (N : ℕ) : ℝ :=
  ∑ a ∈ prefixPoles N, poleSides a * (prefixPoleCoefficient s t N a) ^ (1/t)

theorem sineFull_eq_add (s t : ℝ) (N : ℕ) (x : ℝ) :
    sineFull s t x = ENNReal.ofReal (sinePrefix s t N x) + sineRest s t N x := by
  rw [sineFull, sinePrefix, sineRest, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sineTerm_nonneg _ _ _ _)]
  exact (ENNReal.summable.sum_add_tsum_nat_add' (k := N)
    (f := fun k => ENNReal.ofReal (sineTerm s t (k+1) x))).symm

private theorem interval_measure_lt_top (A : Set ℝ) : sineIntervalMeasure A ≠ ⊤ := by
  unfold sineIntervalMeasure
  rw [Measure.restrict_apply' measurableSet_Icc]
  refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

theorem prefixBelowFull (s t : ℝ) (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    scaledPrefixTail s t N u ≤ scaledFullTail s t u := by
  apply mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (interval_measure_lt_top _) (measure_mono ?_))
    (Real.rpow_nonneg hu _)
  intro x hx
  rw [mem_setOf_eq,sineFull_eq_add s t N x]
  have hf : 0 < sinePrefix s t N x := lt_of_le_of_lt hu hx
  exact ((ENNReal.ofReal_lt_ofReal_iff hf).2 hx).trans_le le_self_add

private theorem sineTailMass_ne_top {s t : ℝ} (ht : 0 < t) (hst : t < s) (N : ℕ) :
    sineTailMass s t N ≠ ⊤ := by
  have hp : 1 < s/t := (lt_div_iff₀ ht).2 (by simpa using hst)
  have hs₀ : Summable (fun k : ℕ => 1 / (k:ℝ)^(s/t)) :=
    Real.summable_one_div_nat_rpow.mpr hp
  have hs₁ := (summable_nat_add_iff (f := fun k : ℕ => 1/(k:ℝ)^(s/t)) (N+1)).mpr hs₀
  have hs : Summable (fun k : ℕ => 2 * (((k+N+1:ℕ):ℝ)^(-s/t))) := by
    convert hs₁.mul_left 2 using 1
    ext k
    rw [neg_div,Real.rpow_neg (Nat.cast_nonneg _),one_div,Nat.add_assoc]
  rw [sineTailMass, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  exact ENNReal.ofReal_ne_top

noncomputable def sineRestConstant (s t : ℝ) (N : ℕ) : ℝ :=
  (1/(1-1/t)) * (sineTailMass s t N).toReal

theorem scaled_sine_remainder_le {s t : ℝ} (ht : 1 < t) (hst : t < s)
    (N : ℕ) {v : ℝ} (hv : 0 < v) :
    v^(1/t) * (sineIntervalMeasure {x | ENNReal.ofReal v < sineRest s t N x}).toReal ≤
      sineRestConstant s t N := by
  have ht0 := zero_lt_one.trans ht
  have hp : (1:ℝ)/t < 1 := (div_lt_iff₀ ht0).2 (by simpa using ht)
  have h1 : 0 ≤ (1:ℝ)/(1-1/t) := one_div_nonneg.mpr (sub_nonneg.mpr hp.le)
  have hne := sineTailMass_ne_top ht0 hst N
  have hr := sine_remainder_tail_le s ht N v hv
  have htop : ENNReal.ofReal (1/(1-1/t)) * sineTailMass s t N *
      ENNReal.ofReal (v^(-(1/t))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne) ENNReal.ofReal_ne_top
  have hh := ENNReal.toReal_mono htop hr
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hv.le _)] at hh
  calc
    _ ≤ v^(1/t) * ((1 / (1 - 1/t)) * (sineTailMass s t N).toReal * v^(-(1/t))) :=
      mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hv.le _)
    _ = _ := by
      rw [sineRestConstant, Real.rpow_neg hv.le]
      calc
        _ = (1 / (1 - 1 / t)) * (sineTailMass s t N).toReal *
            (v ^ (1/t) * (v ^ (1/t))⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hv _).ne',mul_one]

theorem scaledFullTail_le_restZero {s t : ℝ} (ht : 1 < t) (hst : t < s)
    {u : ℝ} (hu : 0 < u) : scaledFullTail s t u ≤ sineRestConstant s t 0 := by
  simpa only [scaledFullTail, sineRest, sineFull, Nat.add_zero] using
    scaled_sine_remainder_le ht hst 0 hu

theorem sinePrefixConstant_monotone (s : ℝ) {t : ℝ} (ht : 0 < t) :
    Monotone (sinePrefixConstant s t) := by
  intro M N hMN
  apply le_of_tendsto_of_tendsto (sine_prefix_tail s ht M) (sine_prefix_tail s ht N)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  apply mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (interval_measure_lt_top _) (measure_mono ?_))
    (Real.rpow_nonneg hu _)
  intro x hx
  exact hx.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset.mpr hMN) (fun i _ _ => sineTerm_nonneg s t (i+1) x))

theorem sinePrefixConstant_bddAbove {s t : ℝ} (ht : 1 < t) (hst : t < s) :
    BddAbove (Set.range (sinePrefixConstant s t)) := by
  refine ⟨sineRestConstant s t 0, ?_⟩
  rintro _ ⟨N,rfl⟩
  apply le_of_tendsto (sine_prefix_tail s (zero_lt_one.trans ht) N)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  exact (prefixBelowFull s t N hu.le).trans (scaledFullTail_le_restZero ht hst hu)

theorem scaledFullTail_le_split {s t η u : ℝ} (ht : 1 < t) (hst : t < s)
    (hη : 0 < η) (hη1 : η < 1) (N : ℕ) (hu : 0 < u) :
    scaledFullTail s t u ≤
      (1-η)^(-(1/t)) * scaledPrefixTail s t N ((1-η)*u) +
      η^(-(1/t)) * sineRestConstant s t N := by
  let A : Set ℝ := {x | (1-η)*u < sinePrefix s t N x}
  let R : Set ℝ := {x | ENNReal.ofReal (η*u) < sineRest s t N x}
  have hA0 : 0 ≤ (1-η)*u := mul_nonneg (sub_nonneg.mpr hη1.le) hu.le
  have hR0 : 0 < η*u := mul_pos hη hu
  have hun : {x | ENNReal.ofReal u < sineFull s t x} ⊆ A ∪ R := by
    intro x hx
    by_contra hh
    have hA : sinePrefix s t N x ≤ (1-η)*u := le_of_not_gt (fun h => hh (Or.inl h))
    have hR : sineRest s t N x ≤ ENNReal.ofReal (η*u) := le_of_not_gt (fun h => hh (Or.inr h))
    rw [mem_setOf_eq, sineFull_eq_add s t N x] at hx
    apply (not_le_of_gt hx)
    calc
      _ ≤ ENNReal.ofReal ((1-η)*u) + ENNReal.ofReal (η*u) :=
        add_le_add (ENNReal.ofReal_le_ofReal hA) hR
      _ = _ := by rw [← ENNReal.ofReal_add hA0 hR0.le]; congr 1; ring
  have hmul := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨interval_measure_lt_top A,interval_measure_lt_top R⟩)
    ((measure_mono (μ := sineIntervalMeasure) hun).trans (measure_union_le A R))
  rw [ENNReal.toReal_add (interval_measure_lt_top A) (interval_measure_lt_top R)] at hmul
  have hscale (a : ℝ) (ha : 0 < a) : u^(1/t) = a^(-(1/t)) * (a*u)^(1/t) := by
    rw [Real.mul_rpow ha.le hu.le,Real.rpow_neg ha.le]
    field_simp [(Real.rpow_pos_of_pos ha (1/t)).ne']
  calc
    _ ≤ u^(1/t) * ((sineIntervalMeasure A).toReal + (sineIntervalMeasure R).toReal) :=
      mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hu.le _)
    _ = (1-η)^(-(1/t)) * scaledPrefixTail s t N ((1-η)*u) +
        η^(-(1/t)) * ((η*u)^(1/t) * (sineIntervalMeasure R).toReal) := by
      rw [mul_add]
      congr 1
      · rw [scaledPrefixTail, ← mul_assoc, ← hscale (1-η) (sub_pos.mpr hη1)]
      · rw [← mul_assoc, ← hscale η hη]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left
      (scaled_sine_remainder_le ht hst N hR0) (Real.rpow_nonneg hη.le _)) _

/-- End-to-end exact tail asymptotic for the infinite generalized sine series,
with its constant stated as the supremum of explicit finite rational-pole sums. -/
theorem sine_infinite_tail {s t : ℝ} (ht : 1 < t) (hst : t < s) :
    Tendsto (scaledFullTail s t) atTop (𝓝 (⨆ N, sinePrefixConstant s t N)) := by
  have ht0 := zero_lt_one.trans ht
  have hC := tendsto_atTop_ciSup (sinePrefixConstant_monotone s ht0)
    (sinePrefixConstant_bddAbove ht hst)
  have hE : Tendsto (sineRestConstant s t) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (sineTailMass_tendsto_zero ht0 hst)
    change Tendsto (fun N => (1/(1-1/t)) * (sineTailMass s t N).toReal) atTop (𝓝 0)
    simpa only [ENNReal.toReal_zero,mul_zero] using h.const_mul (1/(1-1/t))
  have hB : Tendsto (fun η : ℝ => (1-η)^(-(1/t))) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hK : ContinuousAt (fun η : ℝ => 1-η) (0:ℝ) := by fun_prop
    have h := (hK.rpow_const (p := -(1/t)) (Or.inl (by norm_num))).tendsto
    simpa using h.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  apply tail_transfer (scaledFullTail s t) (scaledPrefixTail s t)
    (sinePrefixConstant s t) (sineRestConstant s t) _ (fun η => (1-η)^(-(1/t)))
    (fun η => η^(-(1/t))) (fun N => sine_prefix_tail s ht0 N) hC hE hB
  · intro N; filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu using prefixBelowFull s t N hu
  · intro η hη hη1 N
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu using scaledFullTail_le_split ht hst hη hη1 N hu

#print axioms sine_infinite_tail
end FlintHills
