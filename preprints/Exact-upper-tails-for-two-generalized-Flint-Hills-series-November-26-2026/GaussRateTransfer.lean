import RateTransfer
import RateSigmaRemainder
import GaussTail

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace FlintHills

noncomputable def gaussLimitValue (s t : ℝ) : ℝ :=
  densityPoleSeries gaussDensity (s/t)

theorem gaussLimitValue_nonneg (s t : ℝ) : 0≤gaussLimitValue s t := by
  unfold gaussLimitValue densityPoleSeries
  apply tsum_nonneg
  intro r
  split
  · exact mul_nonneg (mul_nonneg (poleSides_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg r.den) _))
      (gaussDensity_nonneg _)
  · exact le_rfl

private theorem gauss_ne_top (A : Set ℝ) : gaussMeasure A ≠ ⊤ := measure_ne_top _ _

noncomputable def gaussRestConstant (s t : ℝ) (N : ℕ) : ℝ :=
  (Real.log 2)⁻¹ * sigmaRestConstant s t N

theorem gaussPrefixBelowFull (s t : ℝ) (N : ℕ) {u : ℝ} (hu : 0≤u) :
    scaledDensitySigmaPrefixTail gaussDensity s t N u≤scaledDensitySigmaTail gaussDensity s t u := by
  apply mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (gauss_ne_top _)
    (densityMeasure_mono_irr gaussDensity ?_)) (Real.rpow_nonneg hu _)
  intro x _ hI hx
  have hf : 0<sigmaPrefix s t N x := lt_of_le_of_lt hu hx
  exact ((ENNReal.ofReal_lt_ofReal_iff hf).2 hx).trans_le (sigmaPrefix_le_full_of_irr s t N x hI)

theorem gauss_limit_prefix_sandwich {s t η : ℝ} (ht : 1 < t) (hst : t < s)
    (hη : 0 < η) (hη1 : η < 1) (N : ℕ) :
    densityProxyConstant gaussDensity s t N ≤ gaussLimitValue s t ∧
    gaussLimitValue s t ≤ (1-η)^(-(1/t))*densityProxyConstant gaussDensity s t N +
      η^(-(1/t))*gaussRestConstant s t N := by
  have hC : Tendsto (scaledDensitySigmaTail gaussDensity s t) atTop (𝓝 (gaussLimitValue s t)) :=
    density_sigma_infinite_tail gaussDensity ht hst gaussDensity_continuous
      (fun x _ => gaussDensity_nonneg x) (fun x _ => gaussDensity_bdd x)
  have hN := density_sigma_prefix_tail gaussDensity s (zero_lt_one.trans ht) gaussDensity_continuous
    (fun x _ => gaussDensity_nonneg x) (fun x _ => gaussDensity_bdd x) N
  refine ⟨le_of_tendsto_of_tendsto hN hC ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    exact gaussPrefixBelowFull s t N hu
  have hscale : Tendsto (fun x : ℝ => (1-η)*x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (sub_pos.mpr hη1)).mpr tendsto_id
  have hlim := ((hN.comp hscale).const_mul ((1-η)^(-(1/t)))).add_const
    (η^(-(1/t))*gaussRestConstant s t N)
  apply le_of_tendsto_of_tendsto hC hlim
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  exact scaledDensitySigmaTail_le_split gaussDensity ht hst
    (fun x _ => gaussDensity_nonneg x) (fun x _ => gaussDensity_bdd x) hη hη1 N hu

/-- Gives the full quantitative error directly, without a separate
arithmetic rate for convergence of the finite rational-pole constants. -/
theorem gauss_rate_transfer_at {s t η u e : ℝ} (ht : 1<t) (hst : t<s)
    (hη : 0<η) (hηhalf : η≤1/2) (N : ℕ) (hu : 0<u)
    (he : 0≤e)
    (ha : |scaledDensitySigmaPrefixTail gaussDensity s t N u - densityProxyConstant gaussDensity s t N|≤e)
    (hb : |scaledDensitySigmaPrefixTail gaussDensity s t N ((1-η)*u) - densityProxyConstant gaussDensity s t N|≤e) :
    |scaledDensitySigmaTail gaussDensity s t u - gaussLimitValue s t| ≤
      2*e + 2*η*gaussLimitValue s t + η^(-(1/t))*gaussRestConstant s t N := by
  have hη1 : η<1 := by linarith
  have ht0 : 0<t := by linarith
  have hp : 0≤1/t := one_div_nonneg.mpr ht0.le
  have hp1 : 1/t≤1 := (div_le_iff₀ ht0).mpr (by simpa using ht.le)
  obtain ⟨hB0,hB1⟩ := threshold_factor_bound hp hp1 hη.le hηhalf
  obtain ⟨hCN,hUC⟩ := gauss_limit_prefix_sandwich ht hst hη hη1 N
  have hK : 0≤gaussLimitValue s t := gaussLimitValue_nonneg s t
  have hB : 0≤(1-η)^(-(1/t)) := zero_le_one.trans hB0
  have hM := mul_le_mul_of_nonneg_left hCN hB
  have hU := scaledDensitySigmaTail_le_split gaussDensity ht hst
    (fun x _ => gaussDensity_nonneg x) (fun x _ => gaussDensity_bdd x) hη hη1 N hu
  change scaledDensitySigmaTail gaussDensity s t u ≤
    (1-η)^(-(1/t))*scaledDensitySigmaPrefixTail gaussDensity s t N ((1-η)*u) +
      η^(-(1/t))*gaussRestConstant s t N at hU
  have hL := gaussPrefixBelowFull s t N hu.le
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



#print axioms gauss_limit_prefix_sandwich
#print axioms gauss_rate_transfer_at
end FlintHills
