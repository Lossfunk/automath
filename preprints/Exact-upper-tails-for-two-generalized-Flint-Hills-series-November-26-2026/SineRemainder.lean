import TailSumBound
import GridTail
import Mathlib.Analysis.PSeries

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace FlintHills

noncomputable def sineTailMass (s t : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (2 * (((k+N+1:ℕ):ℝ)^(-s/t)))

/-- Uniform remainder of the actual sine series. The sum in the event is
extended-real, so convergence of the series is not an input hypothesis. -/
theorem sine_remainder_tail_le (s : ℝ) {t : ℝ} (ht : 1 < t) (N : ℕ)
    (u : ℝ) (hu : 0 < u) :
    (volume.restrict (Icc (0:ℝ) 1))
      {x | ENNReal.ofReal u < ∑' k : ℕ, ENNReal.ofReal (sineTerm s t (k+N+1) x)}
      ≤ ENNReal.ofReal (1 / (1-1/t)) * sineTailMass s t N * ENNReal.ofReal (u^(-(1/t))) := by
  have ht₀ : 0 < t := zero_lt_one.trans ht
  have hp : (1:ℝ)/t < 1 := (div_lt_iff₀ ht₀).2 (by simpa using ht)
  exact sum_tail_le_at _ (fun k x => sineTerm s t (k+N+1) x)
    (fun k => sineTerm_measurable s ht₀ _) (fun k x => sineTerm_nonneg s t _ x)
    (1/t) hp (fun k => ENNReal.ofReal (2 * (((k+N+1:ℕ):ℝ)^(-s/t))))
    (fun k y hy => sineTerm_tail_le s ht₀ _ (Nat.succ_pos _) y hy) u hu

theorem sineTailMass_tendsto_zero {s t : ℝ} (ht : 0 < t) (hst : t < s) :
    Tendsto (sineTailMass s t) atTop (𝓝 0) := by
  have hp : 1 < s/t := (lt_div_iff₀ ht).2 (by simpa using hst)
  have hs₀ : Summable (fun k : ℕ => 1 / (k:ℝ)^(s/t)) :=
    Real.summable_one_div_nat_rpow.mpr hp
  have hs₁ : Summable (fun k : ℕ => 1 / (((k+1:ℕ):ℝ)^(s/t))) :=
    (summable_nat_add_iff (f := fun k : ℕ => 1 / (k:ℝ)^(s/t)) 1).mpr hs₀
  have hs : Summable (fun k : ℕ => 2 * (((k+1:ℕ):ℝ)^(-s/t))) := by
    convert hs₁.mul_left 2 using 1
    ext k
    rw [neg_div, Real.rpow_neg (Nat.cast_nonneg _), one_div]
  have hsum : (∑' k : ℕ, ENNReal.ofReal (2 * (((k+1:ℕ):ℝ)^(-s/t)))) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  apply ENNReal.tendsto_sum_nat_add _ hsum

#print axioms sine_remainder_tail_le
#print axioms sineTailMass_tendsto_zero
end FlintHills
