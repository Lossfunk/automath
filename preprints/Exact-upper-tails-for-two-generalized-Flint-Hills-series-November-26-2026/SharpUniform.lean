import SharpFinite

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


private theorem sharp_corner_factor {s t : ℝ} {N : ℕ} (hN : 0<N) (r : ℚ) :
    (r.den:ℝ)^(-(s+t))*(fareyRadius N r.den)^(-t) =
      (4*(N:ℝ))^t*(r.den:ℝ)^(-s) := by
  have hq : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  have hnd : (0:ℝ)<N := by exact_mod_cast hN
  have hR : fareyRadius N r.den = ((4*(N:ℝ))*(r.den:ℝ))⁻¹ := by
    unfold fareyRadius
    ring
  rw [hR,Real.inv_rpow (by positivity),
    Real.rpow_neg (show 0≤(4*(N:ℝ))*(r.den:ℝ) by positivity),inv_inv,
    Real.mul_rpow (by positivity) hq.le]
  rw [← mul_left_comm, mul_comm ((r.den:ℝ)^(-(s+t))) ((r.den:ℝ)^t),
    ← Real.rpow_add hq, show t+ -(s+t)= -s by ring]

/-- Sharpened finite-window estimate: the prefix may grow like u^(1/t), and
pole-dependent regular errors are averaged with their pole masses. -/
theorem sigma_prefix_sharp_uniform_rate {s t θ : ℝ} (ht : 1<t) (hst : t<s)
    (hθ : 0<θ) (hθ1 : θ≤1) (hκ : t*θ < s/t-1) :
    ∃ c>0, ∃ M≥0, ∀ᶠ u : ℝ in atTop, ∀ N : ℕ,
      0<N → (N:ℝ)≤c*u^(1/t) → ∀ v∈Icc (u/2) u,
      |scaledSigmaPrefixTail s t N v-proxyConstant s t N| ≤
        M*(u^(-(1/t))+u^(-θ)) := by
  let Z := max 1 (shiftedZeta s)
  let B := 2*(2:ℝ)^t*Z
  let H := 2*(4:ℝ)^t*Z
  let c := (1/(4*H))^(1/t)
  let s' := s-t^2*θ
  let K := 2*totientPoleSeries (s/t)
  let K' := 2*totientPoleSeries (s'/t)
  have ht0 := zero_lt_one.trans ht
  have hp : (1:ℝ)/t≤1 := (div_le_iff₀ ht0).2 (by simpa using ht.le)
  have hp0 : 0<(1:ℝ)/t := one_div_pos.mpr ht0
  have hKdiv : 1<s/t := (lt_div_iff₀ ht0).2 (by simpa using hst)
  have hs' : s'/t=s/t-t*θ := by dsimp [s']; field_simp; ring
  have hK'div : 1<s'/t := by rw [hs']; linarith
  have hnZ : 1≤Z := le_max_left _ _
  have hZ0 : 0<Z := zero_lt_one.trans_le hnZ
  have hH : 0<H := by unfold H; positivity
  have hB : 0<B := by unfold B; positivity
  have hc : 0<c := Real.rpow_pos_of_pos (one_div_pos.mpr (mul_pos (by norm_num) hH)) _
  have hK (N : ℕ) : proxyConstant s t N≤K := proxyConstant_le_limit hKdiv N
  have hK' (N : ℕ) : proxyConstant s' t N≤K' := proxyConstant_le_limit hK'div N
  have hK0 : 0≤K := (proxyConstant_nonneg s t 0).trans (hK 0)
  have hK'0 : 0≤K' := (proxyConstant_nonneg s' t 0).trans (hK' 0)
  let M := 4*K+2*(2*B)^θ*K'
  have hM : 0≤M := by unfold M; positivity
  refine ⟨c,hc,M,hM,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  intro N hN hNu v hv
  let P := prefixRationalPoles N
  let D (r : ℚ) := sharpRegularBound s t r.den N
  let W (r : ℚ) := poleSides (r:ℝ)*(r.den:ℝ)^(-(1+s/t))
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  have hv0 : 0<v := (half_pos hu).trans_le hv.1
  have hS : sinePrefixSimpleSum s N≤Z :=
    (sinePrefixSimpleSum_le_zeta (ht.trans hst) N).trans (le_max_right _ _)
  have hNu' : (N:ℝ)^t ≤ u/(4*H) := by
    have hh := Real.rpow_le_rpow hN0.le hNu ht0.le
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hu.le _)] at hh
    have hpow (x : ℝ) (hx : 0≤x) : (x^(1/t))^t=x := by
      rw [← Real.rpow_mul hx,one_div_mul_cancel ht0.ne',Real.rpow_one]
    dsimp [c] at hh
    rw [hpow _ (by positivity), hpow _ hu.le,one_div_mul_eq_div] at hh
    exact hh
  have hsmall : H*(N:ℝ)^t≤u/4 := by
    have hh := mul_le_mul_of_nonneg_left hNu' hH.le
    have he : H*(u/(4*H))=u/4 := by field_simp; ring
    rwa [he] at hh
  have hD₁ (r : ℚ) : D r≤B*(r.den:ℝ)^t := by
    have hh := mul_le_mul_of_nonneg_left hS (show 0≤2*(2:ℝ)^t*(r.den:ℝ)^t by positivity)
    change _ ≤ _ at hh
    exact hh.trans_eq (by unfold B; ring)
  have hD₂ (r : ℚ) (hr : r∈P) : D r≤u/4 := by
    have hd : (r.den:ℝ)≤N := by exact_mod_cast ((prefixRationalPoles_mem N r).1 hr).2
    have hB' : B≤H := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) (by norm_num) ht0.le)
        (show (0:ℝ)≤2 by norm_num)) hZ0.le
    exact (hD₁ r).trans ((mul_le_mul hB' (Real.rpow_le_rpow (Nat.cast_nonneg _) hd ht0.le)
      (by positivity) hH.le).trans hsmall)
  have hfar : 2*(4*(N:ℝ))^t*sinePrefixSimpleSum s N≤v := by
    have hh := mul_le_mul_of_nonneg_left hS (show 0≤2*(4*(N:ℝ))^t by positivity)
    rw [Real.mul_rpow (by norm_num) hN0.le] at hh
    have he : 2*((4:ℝ)^t*(N:ℝ)^t)*Z=H*(N:ℝ)^t := by unfold H; ring
    rw [he] at hh
    have htail : u/4≤v := by linarith [hv.1]
    simpa only [Real.mul_rpow (show (0:ℝ)≤4 by norm_num) hN0.le] using hh.trans (hsmall.trans htail)
  have hcorner (r : ℚ) (hr : r∈P) :
      (r.den:ℝ)^(-(s+t))*(fareyRadius N r.den)^(-t)≤v-D r := by
    rw [sharp_corner_factor hN r, Real.mul_rpow (by norm_num) hN0.le]
    have hr1 : (1:ℝ)≤r.den := by exact_mod_cast r.den_pos
    have hrr : (r.den:ℝ)^(-s)≤1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hr1
        (show -s≤0 by linarith)
    have h4 : (4:ℝ)^t≤H := by
      have hh := mul_le_mul_of_nonneg_left hnZ (show 0≤(4:ℝ)^t by positivity)
      dsimp [H]
      linarith only [hh,show 0≤(4:ℝ)^t*Z by positivity]
    have h₁ := mul_le_mul_of_nonneg_left hrr (show 0≤(4:ℝ)^t*(N:ℝ)^t by positivity)
    have h₂ := mul_le_mul_of_nonneg_right h4 (show 0≤(N:ℝ)^t by positivity)
    rw [mul_one] at h₁
    exact h₁.trans (h₂.trans (hsmall.trans (by linarith [hv.1,hD₂ r hr])))
  have hl (r : ℚ) (hr : r∈P) : D r<v := by linarith [hD₂ r hr,hv.1]
  obtain ⟨hlo,hhi⟩ := sigmaPrefixTail_sharp_bounds ht0 hst N hN hv0 hl hfar hcorner
  have hV : v^(-(1/t))≤2*u^(-(1/t)) := by
    have hh := Real.rpow_le_rpow_of_nonpos (half_pos hu) hv.1 (neg_nonpos.mpr hp0.le)
    rw [Real.div_rpow hu.le (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),
      div_inv_eq_mul] at hh
    have hh₂ : (2:ℝ)^(1/t)≤2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hp
    exact hh.trans (by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hh₂ (by positivity))
  have hLow : proxyConstant s t N-scaledSigmaPrefixTail s t N v ≤ 4*K*u^(-(1/t)) := by
    have he := mul_le_mul_of_nonneg_left (hK N) (show 0≤2*v^(-(1/t)) by positivity)
    have hh₁ : proxyConstant s t N-scaledSigmaPrefixTail s t N v ≤ 2*v^(-(1/t))*K := by
      rw [sub_mul,one_mul,mul_assoc] at hlo
      change 2*v^(-(1/t))*proxyConstant s t N ≤ _ at he
      linarith only [hlo,he,show 2*(v^(-(1/t))*proxyConstant s t N) =
        2*v^(-(1/t))*proxyConstant s t N by ring]
    have hh₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV (show (0:ℝ)≤2 by norm_num)) hK0
    exact hh₁.trans (hh₂.trans_eq (by ring))
  have hW (r : ℚ) : 0≤W r := mul_nonneg (poleSides_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hper (r : ℚ) (hr : r∈P) :
      (1-D r/v)^(-(1/t))*W r ≤ W r +
        (2*(2*B)^θ*u^(-θ)) * (poleSides (r:ℝ)*(r.den:ℝ)^(-(1+s'/t))) := by
    let q := (r.den:ℝ)
    let x := D r/v
    have hq : 0<q := by change (0:ℝ)<(r.den:ℝ); exact_mod_cast r.den_pos
    have hx0 : 0≤x := div_nonneg (sharpRegularBound_nonneg s t _ hq.le N) hv0.le
    have hx1 : x≤1/2 := (div_le_iff₀ hv0).2 (by linarith [hD₂ r hr,hv.1])
    have hf := upper_inflation_one hp hx0 hx1
    have hxB : x≤(2*B)*q^t/u := by
      have hh : x≤(B*q^t)/(u/2) :=
        (div_le_div_of_nonneg_right (hD₁ r) hv0.le).trans
          (div_le_div_of_nonneg_left (by positivity) (half_pos hu) hv.1)
      convert hh using 1; ring
    have hxθ : x≤x^θ := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_ge' hx0 (hx1.trans (by norm_num)) hθ.le hθ1)
    have hpow := Real.rpow_le_rpow hx0 hxB hθ.le
    have he : (((2*B)*q^t/u)^θ) = (2*B)^θ*q^(t*θ)*u^(-θ) := by
      rw [Real.div_rpow (by positivity) hu.le,Real.mul_rpow (by positivity) (Real.rpow_nonneg hq.le _),
        ← Real.rpow_mul hq.le,Real.rpow_neg hu.le,div_eq_mul_inv]
    rw [he] at hpow
    have hlin : 2*x*W r ≤ (2*(2*B)^θ*u^(-θ)) * (poleSides (r:ℝ)*q^(-(1+s'/t))) := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hxθ.trans hpow)
        (show (0:ℝ)≤2 by norm_num)) (hW r)
      refine hh.trans_eq ?_
      unfold W
      change 2*((2*B)^θ*q^(t*θ)*u^(-θ))*(poleSides (r:ℝ)*q^(-(1+s/t))) = _
      have hqpow : q^(t*θ)*q^(-(1+s/t))=q^(-(1+s'/t)) := by
        rw [← Real.rpow_add hq,hs']
        congr 1; ring
      calc
        _ = (2*(2*B)^θ*u^(-θ))*(poleSides (r:ℝ)*(q^(t*θ)*q^(-(1+s/t)))) := by ring
        _ = _ := by rw [hqpow]
    have hh := mul_le_mul_of_nonneg_right hf (hW r)
    change (1-x)^(-(1/t))*W r ≤ _
    rw [add_mul,one_mul,mul_assoc] at hh
    linarith only [hh,hlin,show 2*(x*W r)=2*x*W r by ring]
  have hsum := Finset.sum_le_sum (s := P) hper
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  change _ ≤ proxyConstant s t N + (2*(2*B)^θ*u^(-θ))*proxyConstant s' t N at hsum
  have hHigh : scaledSigmaPrefixTail s t N v-proxyConstant s t N ≤
      (2*(2*B)^θ*K')*u^(-θ) := by
    have hh := hhi.trans hsum
    have hKp := mul_le_mul_of_nonneg_left (hK' N)
      (show 0≤2*(2*B)^θ*u^(-θ) by positivity)
    linarith only [hh,hKp,show (2*(2*B)^θ*u^(-θ))*K'=(2*(2*B)^θ*K')*u^(-θ) by ring]
  have hMu : 4*K*u^(-(1/t))≤M*(u^(-(1/t))+u^(-θ)) := by
    apply mul_le_mul _ _ (Real.rpow_nonneg hu.le _) hM
    · unfold M; exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_right (Real.rpow_nonneg hu.le _)
  have hMθ : (2*(2*B)^θ*K')*u^(-θ)≤M*(u^(-(1/t))+u^(-θ)) := by
    apply mul_le_mul _ _ (Real.rpow_nonneg hu.le _) hM
    · unfold M
      exact le_add_of_nonneg_left (by positivity)
    · exact le_add_of_nonneg_left (Real.rpow_nonneg hu.le _)
  apply abs_le.mpr
  exact ⟨by have hh := hLow.trans hMu; linarith only [hh],hHigh.trans hMθ⟩

#print axioms sigma_prefix_sharp_uniform_rate
end FlintHills
