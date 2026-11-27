import PhaseFinal
import SineInterpretation
open Filter Set MeasureTheory
open scoped Topology BigOperators ENNReal
namespace FlintHills

private theorem phaseTailMass_ne_top_local {s t : ℝ} (ht : 0<t) (hst : t<s) :
    phaseTailMass s t 0≠⊤ := by
  have hp : 1<s/t := (lt_div_iff₀ ht).mpr (by simpa using hst)
  have hs₀ : Summable (fun k : ℕ => 1/(k:ℝ)^(s/t)) :=
    Real.summable_one_div_nat_rpow.mpr hp
  have hs₁ := (summable_nat_add_iff (f := fun k : ℕ => 1/(k:ℝ)^(s/t)) 1).mpr hs₀
  have hs : Summable (fun k : ℕ => 3 * (((k+1:ℕ):ℝ)^(-s/t))) := by
    convert hs₁.mul_left 3 using 1
    ext k
    rw [neg_div,Real.rpow_neg (Nat.cast_nonneg _),one_div]
  unfold phaseTailMass
  simp only [Nat.add_zero]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  exact ENNReal.ofReal_ne_top

theorem phase_full_ae_finite {s t : ℝ} (ht : 1<t) (hst : t<s) (β : ℝ) :
    ∀ᵐ x ∂sineIntervalMeasure, phaseFull β s t x≠⊤ := by
  let B := Int.fract β
  have hb : B∈Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have he (x : ℝ) : phaseFull B s t x = phaseFull β s t x := by
    show phaseFull (β-((Int.floor β:ℤ):ℝ)) s t x = _
    simp only [phaseFull,term_mod_phase]
  simp only [← he]
  have ht0 := zero_lt_one.trans ht
  have hp : 0<(1:ℝ)/t := one_div_pos.mpr ht0
  have hA : ENNReal.ofReal (1/(1-1/t))*phaseTailMass s t 0 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (phaseTailMass_ne_top_local ht0 hst)
  have hzero := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (tendsto_rpow_neg_atTop hp))
    (Or.inr hA)
  have hzero' : Tendsto (fun u : ℝ => ENNReal.ofReal (1/(1-1/t))*phaseTailMass s t 0 *
    ENNReal.ofReal (u^(-(1/t)))) atTop (𝓝 0) := by simpa using hzero
  rw [ae_iff]
  apply le_antisymm _ (zero_le _)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hzero'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  have h := phase_remainder_tail_le hb s ht 0 u hu
  simp only [Nat.add_zero] at h
  apply le_trans _ h
  apply measure_mono
  intro x hx
  change ¬phaseFull B s t x≠⊤ at hx
  change ENNReal.ofReal u<phaseFull B s t x
  rw [not_not.mp hx]
  exact ENNReal.ofReal_lt_top

theorem phase_constant_ge_one {s t : ℝ} (ht : 1<t) (hst : t<s) (β : ℝ) :
    2/Real.pi ≤ phaseConstant β s t := by
  classical
  have ht0 := zero_lt_one.trans ht
  unfold phaseConstant
  dsimp only
  by_cases h : Int.fract β=0
  · rw [if_pos h]
    have hc : sinePrefixConstant s t 1 = 2/Real.pi := by
      have hl := zero_isolated_prefix s ht0 1
      simp only [Finset.range_one,Finset.sum_singleton,Nat.zero_add,Nat.cast_one,
        Real.one_rpow,mul_one] at hl
      rw [← hl]
      apply Finset.sum_congr rfl
      intro a _
      simp only [prefixPoleCoefficient,Finset.range_one,Finset.sum_singleton,
        poleContribution,poleAmplitude,sub_zero]
    rw [← hc]
    exact le_ciSup (sinePrefixConstant_bddAbove ht hst) 1
  · rw [if_neg h]
    have hb := phase_fract_mem h
    have hc : phasePrefixConstant (Int.fract β) s t 1 = 2/Real.pi := by
      have hl := total_isolated_prefix hb s ht0 1
      simp only [Finset.range_one,Finset.sum_singleton,Nat.zero_add,Nat.cast_one,
        Real.one_rpow,mul_one] at hl
      rw [← hl]
      apply Finset.sum_congr rfl
      intro a ha
      rw [phase_side_two (phasePoles_subset hb 1 ha)]
      simp only [phasePrefixCoefficient,Finset.range_one,Finset.sum_singleton,
        poleContribution,poleAmplitude]
    rw [← hc]
    exact le_ciSup (phasePrefixConstant_bddAbove hb ht hst) 1

/-- The law for a uniform real parameter, stated using the a.e. finite sum. -/
theorem phase_real_tail_dichotomy {s t : ℝ} (ht : 1<t) (hst : t<s) (β : ℝ) :
    (∀ᵐ x ∂sineIntervalMeasure, phaseFull β s t x≠⊤) ∧
    0<phaseConstant β s t ∧
    Tendsto (fun u : ℝ => u^(1/t) *
      (sineIntervalMeasure {x | u < (phaseFull β s t x).toReal}).toReal)
      atTop (𝓝 (phaseConstant β s t)) ∧
    (Irrational β ↔ phaseConstant β s t=separatedConstant s t) ∧
    (¬Irrational β ↔ phaseConstant β s t<separatedConstant s t) := by
  have hf := phase_full_ae_finite ht hst β
  obtain ⟨hl,hi,hr⟩ := phase_dichotomy ht hst β
  refine ⟨hf,(div_pos (by norm_num) Real.pi_pos).trans_le (phase_constant_ge_one ht hst β),
    ?_,hi,hr⟩
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  unfold phaseScaledFullTail
  congr 2
  apply measure_congr
  filter_upwards [hf] with x hx
  exact propext (ENNReal.ofReal_lt_iff_lt_toReal hu hx)

#print axioms phase_real_tail_dichotomy
end FlintHills
