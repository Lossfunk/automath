import SineInterpretation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace FlintHills

noncomputable def sineLimitValue (s t : ℝ) : ℝ :=
  zetaPoleFactor s t * (2*totientPoleSeries (s/t))

theorem sine_limit_prefix_sandwich {s t η : ℝ} (ht : 1 < t) (hst : t < s)
    (hη : 0 < η) (hη1 : η < 1) (N : ℕ) :
    sinePrefixConstant s t N ≤ sineLimitValue s t ∧
    sineLimitValue s t ≤ (1-η)^(-(1/t))*sinePrefixConstant s t N +
      η^(-(1/t))*sineRestConstant s t N := by
  have hC : Tendsto (scaledFullTail s t) atTop (𝓝 (sineLimitValue s t)) :=
    sine_infinite_tail_totient ht hst
  have hN := sine_prefix_tail s (zero_lt_one.trans ht) N
  refine ⟨le_of_tendsto_of_tendsto hN hC ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    exact prefixBelowFull s t N hu
  have hscale : Tendsto (fun x : ℝ => (1-η)*x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (sub_pos.mpr hη1)).mpr tendsto_id
  have hlim := ((hN.comp hscale).const_mul ((1-η)^(-(1/t)))).add_const
    (η^(-(1/t))*sineRestConstant s t N)
  apply le_of_tendsto_of_tendsto hC hlim
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  exact scaledFullTail_le_split ht hst hη hη1 N hu

theorem threshold_factor_bound {p η : ℝ} (hp : 0≤p) (hp1 : p≤1)
    (hη : 0≤η) (hηhalf : η≤1/2) :
    1 ≤ (1-η)^(-p) ∧ (1-η)^(-p) ≤ 1+2*η := by
  have hbase : 0 < 1-η := by linarith
  have hbase1 : 1-η ≤ 1 := by linarith
  constructor
  · have h := Real.rpow_le_rpow_of_exponent_ge hbase hbase1 (show -p≤0 by linarith)
    simpa only [Real.rpow_zero] using h
  · calc
      (1-η)^(-p) ≤ (1-η)^(-1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hbase hbase1 (by linarith)
      _ = 1/(1-η) := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1+2*η := by
        apply (div_le_iff₀ hbase).mpr
        nlinarith [mul_nonneg hη (show 0≤1-2*η by linarith)]

/-- Gives the full quantitative error directly, without a separate
arithmetic rate for convergence of the finite rational-pole constants. -/
theorem sine_rate_transfer_at {s t η u e : ℝ} (ht : 1<t) (hst : t<s)
    (hη : 0<η) (hηhalf : η≤1/2) (N : ℕ) (hu : 0<u)
    (he : 0≤e)
    (ha : |scaledPrefixTail s t N u - sinePrefixConstant s t N|≤e)
    (hb : |scaledPrefixTail s t N ((1-η)*u) - sinePrefixConstant s t N|≤e) :
    |scaledFullTail s t u - sineLimitValue s t| ≤
      2*e + 2*η*sineLimitValue s t + η^(-(1/t))*sineRestConstant s t N := by
  have hη1 : η<1 := by linarith
  have ht0 : 0<t := by linarith
  have hp : 0≤1/t := one_div_nonneg.mpr ht0.le
  have hp1 : 1/t≤1 := (div_le_iff₀ ht0).mpr (by simpa using ht.le)
  obtain ⟨hB0,hB1⟩ := threshold_factor_bound hp hp1 hη.le hηhalf
  obtain ⟨hCN,hUC⟩ := sine_limit_prefix_sandwich ht hst hη hη1 N
  have hK : 0≤sineLimitValue s t := (sineTailConstant_pos ht hst).le
  have hB : 0≤(1-η)^(-(1/t)) := zero_le_one.trans hB0
  have hM := mul_le_mul_of_nonneg_left hCN hB
  have hU := scaledFullTail_le_split ht hst hη hη1 N hu
  have hL := prefixBelowFull s t N hu.le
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

theorem balance_tail_exponent {p k N : ℝ} (hp : 0≤p) (hN : 0<N) :
    (N^(-k/(1+p)))^(-p) * N^(-k) = N^(-k/(1+p)) := by
  rw [← Real.rpow_mul hN.le, ← Real.rpow_add hN]
  congr 1
  field_simp [show 1+p≠0 by linarith]; ring

#print axioms sine_limit_prefix_sandwich
#print axioms sine_rate_transfer_at
#print axioms balance_tail_exponent
end FlintHills
