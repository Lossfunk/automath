import RateRemainder
import RateTransfer
import Mathlib.Algebra.Order.Floor.Semiring

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace FlintHills

noncomputable def sineRateExponent (s t : ℝ) : ℝ :=
  min (1/t) (min (1/2) ((s-t)/(2*t*(t+1))))

theorem sineRateExponent_pos {s t : ℝ} (ht : 1<t) (hst : t<s) :
    0 < sineRateExponent s t := by
  unfold sineRateExponent
  have ht0 : 0<t := by linarith
  have ht1 : 0<t+1 := by linarith
  exact lt_min (one_div_pos.mpr ht0)
    (lt_min (by norm_num) (div_pos (sub_pos.mpr hst) (by positivity)))

private theorem mul_rpow_pow_div {c u γ t : ℝ} (hc : 0<c) (hu : 0<u)
    (hγ : γ=1/(2*t)) (ht : 0<t) :
    (c*u^γ)^t/u = c^t*u^(-(1/2:ℝ)) := by
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg hu.le _), ← Real.rpow_mul hu.le]
  rw [show γ*t=1/2 by rw [hγ]; field_simp [ht.ne']; ring]
  rw [mul_div_assoc]
  congr 1
  calc
    u^(1/2:ℝ)/u = u^((1/2:ℝ)-1) := by rw [Real.rpow_sub hu, Real.rpow_one]
    _ = u^(-(1/2:ℝ)) := by norm_num

/-- From a uniform finite-window estimate, get a fully quantitative
infinite-sum result with no separate coefficient-series rate assumption. -/
theorem sine_rate_from_uniform_prefix {s t c C : ℝ}
    (ht : 1<t) (hst : t<s) (hc : 0<c) (hC : 0≤C)
    (hprefix : ∀ᶠ u : ℝ in atTop,
      ∀ (N : ℕ), 0 < N → (N:ℝ) ≤ c*u^(1/(2*t)) →
      ∀ v ∈ Icc (u/2) u,
        |scaledPrefixTail s t N v-sinePrefixConstant s t N| ≤
          C*((N:ℝ)^(-2:ℝ)+(N:ℝ)^t/u)) :
    ∃ A : ℝ, 0≤A ∧ ∀ᶠ u : ℝ in atTop,
      |scaledFullTail s t u-sineLimitValue s t| ≤ A*u^(-sineRateExponent s t) := by
  let γ : ℝ := 1/(2*t)
  let k : ℝ := s/t-1
  let a : ℝ := k/(1+1/t)
  let d : ℝ := c/2
  let B : ℝ := (1/(1-1/t)) * (2/(s/t-1))
  have ht0 : 0<t := by linarith
  have hp0 : 0≤1/t := one_div_nonneg.mpr ht0.le
  have hp1 : 1/t<1 := (div_lt_iff₀ ht0).mpr (by simpa using ht)
  have hk : 0<k := sub_pos.mpr ((lt_div_iff₀ ht0).mpr (by simpa using hst))
  have ha : 0<a := div_pos hk (by linarith)
  have hd : 0<d := by dsimp [d]; positivity
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hB : 0≤B := by
    dsimp [B]
    exact mul_nonneg (one_div_nonneg.mpr (sub_pos.mpr hp1).le)
      (div_nonneg (by norm_num) hk.le)
  have hK : 0≤sineLimitValue s t := (sineTailConstant_pos ht hst).le
  have hg₂ : γ*2=1/t := by dsimp [γ]; field_simp [ht0.ne']
  have hga : γ*a=(s-t)/(2*t*(t+1)) := by
    dsimp [γ,a,k]
    field_simp [ht0.ne', show t+1≠0 by linarith]

  let A : ℝ := 2*C*(d^(-2:ℝ)+c^t)+(2*sineLimitValue s t+B)*d^(-a)
  refine ⟨A, ?_, ?_⟩
  · dsimp [A]
    positivity
  have hxin : Tendsto (fun u : ℝ => c*u^γ) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr (tendsto_rpow_atTop hγ)
  have hdecay : Tendsto (fun u : ℝ => d^(-a)*u^(-(γ*a))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (mul_pos hγ ha)).const_mul (d^(-a))
  filter_upwards [hprefix, eventually_ge_atTop (1:ℝ), hxin.eventually_ge_atTop (2:ℝ),
    (tendsto_order.mp hdecay).2 (1/2:ℝ) (by norm_num)] with u huP hu1 hu2 hηu
  have hu : 0<u := zero_lt_one.trans_le hu1
  let N : ℕ := ⌊c*u^γ⌋₊
  have hN : 0<N := Nat.floor_pos.mpr (by linarith)
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hNhi : (N:ℝ)≤c*u^γ := Nat.floor_le (by linarith)
  have hNlo : d*u^γ≤(N:ℝ) := by
    have h := Nat.lt_floor_add_one (c*u^γ)
    change c*u^γ<(N:ℝ)+1 at h
    dsimp [d]
    linarith
  have hdU : 0<d*u^γ := mul_pos hd (Real.rpow_pos_of_pos hu _)
  let η : ℝ := (N:ℝ)^(-a)
  have hη0 : 0<η := Real.rpow_pos_of_pos hn _
  have hηdec : η≤d^(-a)*u^(-(γ*a)) := by
    calc
      η ≤ (d*u^γ)^(-a) := Real.rpow_le_rpow_of_nonpos hdU hNlo (by linarith)
      _ = _ := by rw [Real.mul_rpow hd.le (Real.rpow_nonneg hu.le _), ← Real.rpow_mul hu.le]; ring_nf
  have hηhalf : η≤1/2 := hηdec.trans hηu.le
  have hU1 : u ∈ Icc (u/2) u := ⟨by linarith,le_rfl⟩
  have hU2 : (1-η)*u ∈ Icc (u/2) u := ⟨by nlinarith,by nlinarith⟩
  let e : ℝ := C*((N:ℝ)^(-2:ℝ)+(N:ℝ)^t/u)
  have he : 0≤e := by dsimp [e]; positivity
  have htr := sine_rate_transfer_at ht hst hη0 hηhalf N hu he
    (huP N hN hNhi u hU1) (huP N hN hNhi _ hU2)
  have hrest : sineRestConstant s t N ≤ B*(N:ℝ)^(-k) := by
    simpa only [B,k,neg_sub] using (sineRestConstant_rate ht hst hN)
  have hrest' : η^(-(1/t))*sineRestConstant s t N ≤ B*η := by
    calc
      _ ≤ η^(-(1/t))*(B*(N:ℝ)^(-k)) :=
        mul_le_mul_of_nonneg_left hrest (Real.rpow_nonneg hη0.le _)
      _ = B*η := by
        rw [mul_left_comm]
        congr 1
        simpa [η,a,neg_div] using balance_tail_exponent hp0 hn (k := k)
  have hn2 : (N:ℝ)^(-2:ℝ)≤d^(-2:ℝ)*u^(-(γ*2)) := by
    calc
      _ ≤ (d*u^γ)^(-2:ℝ) := Real.rpow_le_rpow_of_nonpos hdU hNlo (by norm_num)
      _ = _ := by rw [Real.mul_rpow hd.le (Real.rpow_nonneg hu.le _), ← Real.rpow_mul hu.le]; ring_nf
  have hnt : (N:ℝ)^t/u≤c^t*u^(-(1/2:ℝ)) := by
    calc
      _ ≤ (c*u^γ)^t/u := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow hn.le hNhi ht0.le) hu.le
      _ = _ := mul_rpow_pow_div hc hu rfl ht0
  have hβ1 : sineRateExponent s t≤γ*2 := by
    rw [hg₂]; exact min_le_left _ _
  have hβ2 : sineRateExponent s t≤1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hβ3 : sineRateExponent s t≤γ*a := by
    rw [hga]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hpow1 := Real.rpow_le_rpow_of_exponent_le hu1 (neg_le_neg hβ1)
  have hpow2 := Real.rpow_le_rpow_of_exponent_le hu1 (neg_le_neg hβ2)
  have hpow3 := Real.rpow_le_rpow_of_exponent_le hu1 (neg_le_neg hβ3)
  have hD1 := hn2.trans (mul_le_mul_of_nonneg_left hpow1 (Real.rpow_nonneg hd.le _))
  have hD2 := hnt.trans (mul_le_mul_of_nonneg_left hpow2 (Real.rpow_nonneg hc.le _))
  have hD3 := hηdec.trans (mul_le_mul_of_nonneg_left hpow3 (Real.rpow_nonneg hd.le _))
  have he' := mul_le_mul_of_nonneg_left (add_le_add hD1 hD2) hC
  have hD := mul_le_mul_of_nonneg_right hD3 (by linarith : 0≤2*sineLimitValue s t+B)
  dsimp only [A]
  dsimp only [e] at htr
  rw [mul_add] at he'
  -- All inequalities are linear after distributing exact coefficient products.
  nlinarith only [htr, hrest', he', hD]

#print axioms sine_rate_from_uniform_prefix
end FlintHills
