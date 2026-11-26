import RateTransfer
import RateSigmaRemainder

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace FlintHills

noncomputable def sigmaLimitValue (s t : ℝ) : ℝ :=
  2*totientPoleSeries (s/t)

theorem sigmaLimitValue_nonneg (s t : ℝ) : 0≤sigmaLimitValue s t := by
  unfold sigmaLimitValue totientPoleSeries
  positivity

private theorem interval_measure_ne_top (A : Set ℝ) : sineIntervalMeasure A ≠ ⊤ := by
  unfold sineIntervalMeasure
  rw [Measure.restrict_apply' measurableSet_Icc]
  refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

theorem sigmaPrefixBelowFull (s t : ℝ) (N : ℕ) {u : ℝ} (hu : 0≤u) :
    scaledSigmaPrefixTail s t N u≤scaledSigmaTail s t u := by
  apply mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (interval_measure_ne_top _)
    (interval_measure_mono_irr ?_)) (Real.rpow_nonneg hu _)
  intro x _ hI hx
  have hf : 0<sigmaPrefix s t N x := lt_of_le_of_lt hu hx
  exact ((ENNReal.ofReal_lt_ofReal_iff hf).2 hx).trans_le (sigmaPrefix_le_full_of_irr s t N x hI)

theorem sigma_limit_prefix_sandwich {s t η : ℝ} (ht : 1 < t) (hst : t < s)
    (hη : 0 < η) (hη1 : η < 1) (N : ℕ) :
    proxyConstant s t N ≤ sigmaLimitValue s t ∧
    sigmaLimitValue s t ≤ (1-η)^(-(1/t))*proxyConstant s t N +
      η^(-(1/t))*sigmaRestConstant s t N := by
  have hC : Tendsto (scaledSigmaTail s t) atTop (𝓝 (sigmaLimitValue s t)) :=
    sigma_infinite_tail_totient ht hst
  have hN := sigma_prefix_tail s (zero_lt_one.trans ht) N
  refine ⟨le_of_tendsto_of_tendsto hN hC ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    exact sigmaPrefixBelowFull s t N hu
  have hscale : Tendsto (fun x : ℝ => (1-η)*x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (sub_pos.mpr hη1)).mpr tendsto_id
  have hlim := ((hN.comp hscale).const_mul ((1-η)^(-(1/t)))).add_const
    (η^(-(1/t))*sigmaRestConstant s t N)
  apply le_of_tendsto_of_tendsto hC hlim
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  exact scaledSigmaTail_le_split ht hst hη hη1 N hu

/-- Gives the full quantitative error directly, without a separate
arithmetic rate for convergence of the finite rational-pole constants. -/
theorem sigma_rate_transfer_at {s t η u e : ℝ} (ht : 1<t) (hst : t<s)
    (hη : 0<η) (hηhalf : η≤1/2) (N : ℕ) (hu : 0<u)
    (he : 0≤e)
    (ha : |scaledSigmaPrefixTail s t N u - proxyConstant s t N|≤e)
    (hb : |scaledSigmaPrefixTail s t N ((1-η)*u) - proxyConstant s t N|≤e) :
    |scaledSigmaTail s t u - sigmaLimitValue s t| ≤
      2*e + 2*η*sigmaLimitValue s t + η^(-(1/t))*sigmaRestConstant s t N := by
  have hη1 : η<1 := by linarith
  have ht0 : 0<t := by linarith
  have hp : 0≤1/t := one_div_nonneg.mpr ht0.le
  have hp1 : 1/t≤1 := (div_le_iff₀ ht0).mpr (by simpa using ht.le)
  obtain ⟨hB0,hB1⟩ := threshold_factor_bound hp hp1 hη.le hηhalf
  obtain ⟨hCN,hUC⟩ := sigma_limit_prefix_sandwich ht hst hη hη1 N
  have hK : 0≤sigmaLimitValue s t := sigmaLimitValue_nonneg s t
  have hB : 0≤(1-η)^(-(1/t)) := zero_le_one.trans hB0
  have hM := mul_le_mul_of_nonneg_left hCN hB
  have hU := scaledSigmaTail_le_split ht hst hη hη1 N hu
  have hL := sigmaPrefixBelowFull s t N hu.le
  have hBk := mul_le_mul_of_nonneg_right hB1 hK
  have hDiff := mul_le_mul_of_nonneg_left hCN (sub_nonneg.mpr hB0)
  simp only [sub_mul, one_mul] at hDiff
  have hBe := mul_le_mul_of_nonneg_right (hB1.trans (by linarith : 1+2*η≤2)) he
  have hpp := mul_le_mul_of_nonneg_left ((abs_le.mp hb).2) hB
  rw [mul_sub] at hpp
  rw [add_mul, one_mul] at hBk
  apply abs_le.mpr
  constructor
  · linarith [(abs_le.mp ha).1]
  · linarith



#print axioms sigma_limit_prefix_sandwich
#print axioms sigma_rate_transfer_at
end FlintHills
