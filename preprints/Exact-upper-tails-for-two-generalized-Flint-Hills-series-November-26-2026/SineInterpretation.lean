import SineArithmetic

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills

theorem shiftedZeta_pos {s : ℝ} (hs : 1 < s) : 0 < shiftedZeta s := by
  have hp : Summable (fun n : ℕ => (n:ℝ)^(-s)) := by
    convert (Real.summable_one_div_nat_rpow.mpr hs) using 1
    ext n
    rw [Real.rpow_neg (Nat.cast_nonneg _),one_div]
  unfold shiftedZeta
  apply Summable.tsum_pos ((summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^(-s)) 1).mpr hp)
    (fun n => by positivity) 0
  simp

theorem sineTailConstant_pos {s t : ℝ} (ht : 1<t) (hst : t<s) :
    0 < zetaPoleFactor s t * (2 * totientPoleSeries (s/t)) := by
  have ht0 := zero_lt_one.trans ht
  have hp : 1 < s/t := (lt_div_iff₀ ht0).2 (by simpa using hst)
  have hz : 0 < zetaPoleFactor s t := mul_pos (inv_pos.mpr Real.pi_pos)
    (Real.rpow_pos_of_pos (shiftedZeta_pos (by linarith)) _)
  have hφ : 0 < totientPoleSeries (s/t) := by
    unfold totientPoleSeries
    apply Summable.tsum_pos (totientPoleSeries_summable hp) (fun d => by positivity) 0
    norm_num
  positivity

private theorem sineTailMass_ne_top' {s t : ℝ} (ht : 0 < t) (hst : t < s) (N : ℕ) :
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

/-- In the covered range the countable sum is finite almost surely. -/
theorem sineFull_ae_ne_top {s t : ℝ} (ht : 1 < t) (hst : t < s) :
    ∀ᵐ x ∂sineIntervalMeasure, sineFull s t x ≠ ⊤ := by
  have ht0 := zero_lt_one.trans ht
  have hp : 0 < (1:ℝ)/t := one_div_pos.mpr ht0
  have hA : ENNReal.ofReal (1/(1-1/t)) * sineTailMass s t 0 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (sineTailMass_ne_top' ht0 hst 0)
  have hzero := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (tendsto_rpow_neg_atTop hp))
    (Or.inr hA)
  have hzero' : Tendsto (fun u : ℝ => ENNReal.ofReal (1/(1-1/t)) * sineTailMass s t 0 *
    ENNReal.ofReal (u^(-(1/t)))) atTop (𝓝 0) := by simpa using hzero
  rw [ae_iff]
  apply le_antisymm _ (zero_le _)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hzero'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  have h := sine_remainder_tail_le s ht 0 u hu
  simp only [Nat.add_zero] at h
  apply le_trans _ h
  apply measure_mono
  intro x hx
  change ¬sineFull s t x ≠ ⊤ at hx
  change ENNReal.ofReal u < sineFull s t x
  rw [not_not.mp hx]
  exact ENNReal.ofReal_lt_top

/-- Probability for the ordinary real-valued sum, rather than its extended-real version. -/
theorem sine_infinite_real_tail_totient {s t : ℝ} (ht : 1 < t) (hst : t < s) :
    Tendsto (fun u : ℝ => u^(1/t) *
      (sineIntervalMeasure {x | u < (sineFull s t x).toReal}).toReal) atTop
      (𝓝 (zetaPoleFactor s t * (2 * totientPoleSeries (s/t)))) := by
  apply (sine_infinite_tail_totient ht hst).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  unfold scaledFullTail
  congr 2
  apply measure_congr
  filter_upwards [sineFull_ae_ne_top ht hst] with x hx
  exact propext (ENNReal.ofReal_lt_iff_lt_toReal hu hx)

#print axioms sineTailConstant_pos
#print axioms sineFull_ae_ne_top
#print axioms sine_infinite_real_tail_totient
end FlintHills
