import SigmaRateFinite

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills

private theorem proxyConstant_nonneg (s t : ℝ) (N : ℕ) :
    0≤proxyConstant s t N :=
  Finset.sum_nonneg (fun r _ => mul_nonneg (poleSides_nonneg _)
    (Real.rpow_nonneg (Nat.cast_nonneg r.den) _))

private theorem proxyConstant_mono (s t : ℝ) : Monotone (proxyConstant s t) := by
  intro M N h
  unfold proxyConstant
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    obtain ⟨h₁,h₂⟩ := (prefixRationalPoles_mem M r).mp hr
    exact (prefixRationalPoles_mem N r).mpr ⟨h₁,h₂.trans h⟩
  · intro r _ _
    exact mul_nonneg (poleSides_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg r.den) _)

private theorem proxyConstant_le_limit {s t : ℝ} (hp : 1<s/t) (N : ℕ) :
    proxyConstant s t N ≤ 2*totientPoleSeries (s/t) := by
  apply ge_of_tendsto (proxyConstant_tendsto hp)
  filter_upwards [eventually_ge_atTop N] with M hM
  exact proxyConstant_mono s t hM

private theorem sigma_gridGap_neg_power {N : ℕ} (hN : 0<N) (t : ℝ) :
    (gridGap N)^(-t) = (4:ℝ)^t * (N:ℝ)^(2*t) := by
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  unfold gridGap
  rw [one_div,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv,
    Real.mul_rpow (by norm_num) (sq_nonneg _),show (2:ℝ)=((2:ℕ):ℝ) by norm_num,
    Real.rpow_natCast_mul hN'.le 2 t]

private theorem upper_inflation_one {p d : ℝ} (hp : p≤1) (hd : 0≤d) (hd₁ : d≤1/2) :
    (1-d)^(-p) ≤ 1+2*d := by
  have hd0 : 0<1-d := by linarith
  calc
    _ ≤ (1-d)^(-1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hd0 (by linarith) (by linarith)
    _ = (1-d)⁻¹ := Real.rpow_neg_one _
    _ ≤ _ := by
      rw [← one_div,div_le_iff₀ hd0]
      nlinarith [mul_nonneg hd (sub_nonneg.mpr hd₁)]

/-- Uniform growing-cutoff error for the actual continued-fraction denominator
prefix, on all thresholds from u/2 to u. -/
theorem sigma_prefix_uniform_rate {s t : ℝ} (ht : 1<t) (hst : t<s) :
    ∃ c > 0, ∃ C ≥ 0, ∀ᶠ u : ℝ in atTop, ∀ N : ℕ,
      0<N → (N:ℝ) ≤ c*u^(1/(2*t)) → ∀ v ∈ Icc (u/2) u,
      |scaledSigmaPrefixTail s t N v - proxyConstant s t N| ≤
        C*((N:ℝ)^(-2:ℝ)+(N:ℝ)^t/u) := by
  let Z := max 1 (max (shiftedZeta s) (shiftedZeta (s+t)))
  let H := 2*(4:ℝ)^t * Z
  let c := (1/(4*H))^(1/(2*t))
  let K := 2*totientPoleSeries (s/t)
  have ht0 := zero_lt_one.trans ht
  have hp : (1:ℝ)/t≤1 := (div_le_iff₀ ht0).2 (by simpa using ht.le)
  have hp0 : 0<(1:ℝ)/t := one_div_pos.mpr ht0
  have hsdiv : 1<s/t := (lt_div_iff₀ ht0).2 (by simpa using hst)
  have hnZ : 1≤Z := le_max_left _ _
  have Zpos : 0<Z := zero_lt_one.trans_le hnZ
  have Hpos : 0<H := by unfold H; positivity
  have hc : 0<c := Real.rpow_pos_of_pos (one_div_pos.mpr (mul_pos (by norm_num) Hpos)) _
  have hK (N : ℕ) : proxyConstant s t N ≤ K := proxyConstant_le_limit hsdiv N
  have K0 : 0≤K := (proxyConstant_nonneg s t 0).trans (hK 0)
  refine ⟨c,hc,4*K*(1+c^2+2*(2:ℝ)^t*Z),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  intro N hN hNu v hv
  let δ := gridGap N
  let D := sigmaPrefixRegularBound s t N
  let S := sinePrefixSimpleSum (s+t) N
  let Cn := proxyConstant s t N
  let A := scaledSigmaPrefixTail s t N v
  have hNpos : (0:ℝ)<N := by exact_mod_cast hN
  have hNone : (1:ℝ)≤N := by exact_mod_cast hN
  have hvpos : 0<v := (half_pos hu).trans_le hv.1
  have hS : S≤Z := (sinePrefixSimpleSum_le_zeta (by linarith) N).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hD₁ : D≤(2*(2:ℝ)^t*Z)*(N:ℝ)^t := by
    have hZ : sinePrefixSimpleSum s N≤Z :=
      (sinePrefixSimpleSum_le_zeta (ht.trans hst) N).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hh := mul_le_mul_of_nonneg_left hZ
      (show 0≤2*(2:ℝ)^t*(N:ℝ)^t by positivity)
    convert hh using 1
    ring
  have hd4 : (2:ℝ)^t ≤ (4:ℝ)^t := Real.rpow_le_rpow (by norm_num) (by norm_num) ht0.le
  have hD₂ : D≤H*(N:ℝ)^(2*t) := by
    have hNp : (N:ℝ)^t ≤ (N:ℝ)^(2*t) :=
      Real.rpow_le_rpow_of_exponent_le hNone (by linarith)
    have hh : 2*(2:ℝ)^t*Z ≤ H := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd4 (by norm_num)) Zpos.le
    exact hD₁.trans (mul_le_mul hh hNp (by positivity) Hpos.le)
  have hNu₂ : (N:ℝ)^(2*t) ≤ u/(4*H) := by
    have hh := Real.rpow_le_rpow hNpos.le hNu (by positivity : 0≤2*t)
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hu.le _)] at hh
    have hpow (x : ℝ) (hx : 0≤x) : (x^(1/(2*t)))^(2*t) = x := by
      rw [← Real.rpow_mul hx,one_div_mul_cancel (by positivity : 2*t≠0),Real.rpow_one]
    dsimp [c] at hh
    rw [hpow _ (by positivity), hpow _ hu.le,one_div_mul_eq_div] at hh
    exact hh
  have hsmall : H*(N:ℝ)^(2*t) ≤ u/4 := by
    have hh := mul_le_mul_of_nonneg_left hNu₂ Hpos.le
    have he : H*(u/(4*H))=u/4 := by field_simp; ring
    rwa [he] at hh
  have hD : D<v := by linarith [hD₂.trans hsmall,hv.1]
  have hpow : δ^(-t) = (4:ℝ)^t * (N:ℝ)^(2*t) := sigma_gridGap_neg_power hN t
  have hfar : 2*δ^(-t)*S≤v := by
    rw [hpow]
    have hh := mul_le_mul_of_nonneg_left hS (show 0≤2*((4:ℝ)^t*(N:ℝ)^(2*t)) by positivity)
    have he : 2*((4:ℝ)^t*(N:ℝ)^(2*t))*Z=H*(N:ℝ)^(2*t) := by unfold H; ring
    rw [he] at hh
    exact hh.trans (hsmall.trans (by linarith [hv.1]))
  have hcorner : δ^(-t)≤v-D := by
    rw [hpow]
    have hh : (4:ℝ)^t*(N:ℝ)^(2*t) ≤ H*(N:ℝ)^(2*t) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hh := mul_le_mul_of_nonneg_left hnZ (show 0≤(4:ℝ)^t by positivity)
      dsimp [H]
      nlinarith [show 0≤(4:ℝ)^t*Z by positivity]
    linarith [hh.trans hsmall,hD₂.trans hsmall,hv.1]
  obtain ⟨hlo,hhi⟩ := sigmaPrefixTail_quantitative_bounds ht0 hst N hN hvpos hD hfar hcorner
  have hR : 0≤D/v := div_nonneg (sigmaPrefixRegularBound_nonneg _ _ _) hvpos.le
  have hR' : D/v≤1/2 := (div_le_iff₀ hvpos).2 (by linarith [hD₂.trans hsmall,hv.1])
  have hf := upper_inflation_one hp hR hR'
  have hUpper : A-Cn≤2*K*(D/v) := by
    have h₁ := hhi.trans
      (mul_le_mul_of_nonneg_right hf (proxyConstant_nonneg s t N))
    have h₂ := mul_le_mul_of_nonneg_left (hK N) (show 0≤2*(D/v) by positivity)
    change A≤(1+2*(D/v))*Cn at h₁
    change 2*(D/v)*Cn≤2*(D/v)*K at h₂
    linarith only [h₁,h₂,show (1+2*(D/v))*Cn = Cn+2*(D/v)*Cn by ring,
      show 2*K*(D/v) = 2*(D/v)*K by ring]
  have hLower : Cn-A≤2*K*v^(-(1/t)) := by
    change (1-2*v^(-(1/t)))*Cn≤A at hlo
    have hh := mul_le_mul_of_nonneg_left (hK N) (show 0≤2*v^(-(1/t)) by positivity)
    change 2*v^(-(1/t))*Cn≤2*v^(-(1/t))*K at hh
    linarith only [hlo,hh,show (1-2*v^(-(1/t)))*Cn = Cn-2*v^(-(1/t))*Cn by ring,
      show 2*K*v^(-(1/t)) = 2*v^(-(1/t))*K by ring]
  have hV : v^(-(1/t))≤2*u^(-(1/t)) := by
    have hh := Real.rpow_le_rpow_of_nonpos (half_pos hu) hv.1 (neg_nonpos.mpr hp0.le)
    rw [Real.div_rpow hu.le (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),
      div_inv_eq_mul] at hh
    have hh₂ : (2:ℝ)^(1/t)≤2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hp
    exact hh.trans (by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hh₂ (by positivity))
  have hU : u^(-(1/t))≤c^2*(N:ℝ)^(-2:ℝ) := by
    have hh := pow_le_pow_left₀ hNpos.le hNu 2
    have he : (u^(1/(2*t)))^2 = u^(1/t) := by
      rw [← Real.rpow_natCast (u^(1/(2*t))) 2,← Real.rpow_mul hu.le,
        show 1/(2*t)*((2:ℕ):ℝ)=1/t by push_cast; field_simp]
    rw [mul_pow,he] at hh
    rw [Real.rpow_neg hu.le,Real.rpow_neg hNpos.le,
      show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      ← div_eq_mul_inv]
    rw [← one_div,le_div_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (Real.rpow_nonneg hu.le (1/t)))
    rw [← mul_assoc,mul_comm ((u ^ (1/t))⁻¹) (c^2),mul_assoc,inv_mul_cancel₀
      (Real.rpow_pos_of_pos hu (1/t)).ne',mul_one] at h₁
    rwa [one_div]
  have hDv : D/v≤2*(2*(2:ℝ)^t*Z)*((N:ℝ)^t/u) := by
    have hh : D/v≤((2*(2:ℝ)^t*Z)*(N:ℝ)^t)/(u/2) :=
      (div_le_div_of_nonneg_right hD₁ hvpos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (half_pos hu) hv.1)
    convert hh using 1
    ring
  have hLo := hLower.trans (mul_le_mul_of_nonneg_left (hV.trans
    (mul_le_mul_of_nonneg_left hU (by norm_num : (0:ℝ)≤2))) (show 0≤2*K by positivity))
  have hHi := hUpper.trans (mul_le_mul_of_nonneg_left hDv (show 0≤2*K by positivity))
  apply abs_le.mpr
  constructor
  · have hh : 2*K*(2*(c^2*(N:ℝ)^(-2:ℝ)))≤
        4*K*(1+c^2+2*(2:ℝ)^t*Z)*((N:ℝ)^(-2:ℝ)+(N:ℝ)^t/u) := by
      calc
        _ = (4*K*c^2)*(N:ℝ)^(-2:ℝ) := by ring
        _ ≤ _ := mul_le_mul
          (mul_le_mul_of_nonneg_left (by
            have h : 0≤2*(2:ℝ)^t*Z := by positivity
            linarith) (by positivity))
          (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
    change Cn-A≤_ at hLo
    change -_≤A-Cn
    linarith [hLo.trans hh]
  · have hh : 2*K*(2*(2*(2:ℝ)^t*Z)*((N:ℝ)^t/u))≤
        4*K*(1+c^2+2*(2:ℝ)^t*Z)*((N:ℝ)^(-2:ℝ)+(N:ℝ)^t/u) := by
      calc
        _ = (4*K*(2*(2:ℝ)^t*Z))*((N:ℝ)^t/u) := by ring
        _ ≤ _ := mul_le_mul
          (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg c]) (by positivity))
          (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)
    exact hHi.trans hh

#print axioms sigma_prefix_uniform_rate
end FlintHills
