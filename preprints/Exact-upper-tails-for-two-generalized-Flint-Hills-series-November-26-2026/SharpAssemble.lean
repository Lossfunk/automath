import SharpUniform
import RateSigmaTransfer

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace FlintHills

noncomputable def sharpSigmaExponent (s t : ℝ) : ℝ :=
  min (1/t) ((s-t)/(t*(t+1)))

/-- From a uniform finite-window estimate, get a fully quantitative
infinite-sum result with no separate coefficient-series rate assumption. -/
theorem sigma_sharp_rate_from_prefix {s t c C : ℝ}
    (ht : 1<t) (hst : t<s) (hc : 0<c) (hC : 0≤C)
    (hprefix : ∀ᶠ u : ℝ in atTop,
      ∀ (N : ℕ), 0 < N → (N:ℝ) ≤ c*u^(1/t) →
      ∀ v ∈ Icc (u/2) u,
        |scaledSigmaPrefixTail s t N v-proxyConstant s t N| ≤
          C*(u^(-(1/t))+u^(-sharpSigmaExponent s t))) :
    ∃ A : ℝ, 0≤A ∧ ∀ᶠ u : ℝ in atTop,
      |scaledSigmaTail s t u-sigmaLimitValue s t| ≤ A*u^(-sharpSigmaExponent s t) := by
  let γ : ℝ := 1/t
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
  have hK : 0≤sigmaLimitValue s t := sigmaLimitValue_nonneg s t
  have hga : γ*a=(s-t)/(t*(t+1)) := by
    dsimp [γ,a,k]
    field_simp [ht0.ne', show t+1≠0 by linarith]

  let A : ℝ := 4*C+(2*sigmaLimitValue s t+B)*d^(-a)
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
  let e : ℝ := C*(u^(-(1/t))+u^(-sharpSigmaExponent s t))
  have he : 0≤e := by dsimp [e]; positivity
  have htr := sigma_rate_transfer_at ht hst hη0 hηhalf N hu he
    (huP N hN hNhi u hU1) (huP N hN hNhi _ hU2)
  have hrest : sigmaRestConstant s t N ≤ B*(N:ℝ)^(-k) := by
    simpa only [B,k,neg_sub] using (sigmaRestConstant_rate ht hst hN)
  have hrest' : η^(-(1/t))*sigmaRestConstant s t N ≤ B*η := by
    calc
      _ ≤ η^(-(1/t))*(B*(N:ℝ)^(-k)) :=
        mul_le_mul_of_nonneg_left hrest (Real.rpow_nonneg hη0.le _)
      _ = B*η := by
        rw [mul_left_comm]
        congr 1
        simpa [η,a,neg_div] using balance_tail_exponent hp0 hn (k := k)
  have hβ1 : sharpSigmaExponent s t≤1/t := min_le_left _ _
  have hβ3 : sharpSigmaExponent s t≤γ*a := by
    rw [hga]; exact min_le_right _ _
  have hpow1 := Real.rpow_le_rpow_of_exponent_le hu1 (neg_le_neg hβ1)
  have hpow3 := Real.rpow_le_rpow_of_exponent_le hu1 (neg_le_neg hβ3)
  have hD3 := hηdec.trans (mul_le_mul_of_nonneg_left hpow3 (Real.rpow_nonneg hd.le _))
  have he' := mul_le_mul_of_nonneg_left (add_le_add hpow1 (le_rfl : u^(-sharpSigmaExponent s t) ≤ _)) hC
  have hD := mul_le_mul_of_nonneg_right hD3 (by linarith : 0≤2*sigmaLimitValue s t+B)
  dsimp only [A]
  dsimp only [e] at htr
  rw [mul_add] at he'
  nlinarith only [htr, hrest', he', hD]

theorem sigma_sharp_rate {s t : ℝ} (ht : 1<t) (hst : t<s) :
    ∃ A : ℝ, 0≤A ∧ ∀ᶠ u : ℝ in atTop,
      |scaledSigmaTail s t u-sigmaLimitValue s t| ≤ A*u^(-sharpSigmaExponent s t) := by
  have ht0 : 0<t := zero_lt_one.trans ht
  have hβ0 : 0<sharpSigmaExponent s t := lt_min (one_div_pos.mpr ht0)
    (div_pos (sub_pos.mpr hst) (mul_pos ht0 (by positivity)))
  have hβ1 : sharpSigmaExponent s t≤1 :=
    (min_le_left _ _).trans ((div_le_iff₀ ht0).mpr (by simpa using ht.le))
  have hk : 0<s/t-1 := sub_pos.mpr ((lt_div_iff₀ ht0).mpr (by simpa using hst))
  have heq : (s-t)/(t*(t+1)) = (s/t-1)/(t+1) := by
    field_simp [ht0.ne',show t+1≠0 by linarith]
  have hβk : t*sharpSigmaExponent s t<s/t-1 := by
    have hh : sharpSigmaExponent s t≤(s/t-1)/(t+1) := (min_le_right _ _).trans_eq heq
    have h₁ := mul_le_mul_of_nonneg_left hh ht0.le
    have he : t*((s/t-1)/(t+1)) < s/t-1 := by
      rw [← mul_div_assoc,div_lt_iff₀ (show 0<t+1 by positivity)]
      nlinarith
    exact h₁.trans_lt he
  obtain ⟨c,hc,C,hC,hpre⟩ := sigma_prefix_sharp_uniform_rate ht hst hβ0 hβ1 hβk
  exact sigma_sharp_rate_from_prefix ht hst hc hC hpre

#print axioms sigma_sharp_rate
end FlintHills
