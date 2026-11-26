import RateFinite

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills

theorem sinePrefixSimpleSum_le_zeta {s : ℝ} (hs : 1<s) (N : ℕ) :
    sinePrefixSimpleSum s N ≤ shiftedZeta s := by
  have h₀ : Summable (fun n : ℕ => (n:ℝ)^(-s)) := by
    convert (Real.summable_one_div_nat_rpow.mpr hs) using 1
    ext n
    rw [Real.rpow_neg (Nat.cast_nonneg _),one_div]
  have h := (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^(-s)) 1).mpr h₀
  exact h.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)

private theorem inverse_factor_le {d : ℝ} (hd : 0≤d) (hd' : d≤1/2) :
    (1-d)⁻¹ ≤ 1+2*d := by
  rw [← one_div,div_le_iff₀ (by linarith : 0<1-d)]
  nlinarith [mul_nonneg hd (sub_nonneg.mpr hd')]

private theorem finite_inflation_factor {a b p : ℝ} (ha : 0≤a) (ha' : a≤1/2)
    (hb : 0≤b) (hb' : b≤1/2) (hp : p≤1) :
    (1-a)⁻¹ * (1-b)^(-p) ≤ 1 + 4*(a+b) := by
  have hposb : 0 < 1-b := by linarith
  have h1 : (1-b)^(-p) ≤ (1-b)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hposb (by linarith) (by linarith)
  calc
    _ ≤ (1+2*a)*(1+2*b) := mul_le_mul (inverse_factor_le ha ha')
      (h1.trans (inverse_factor_le hb hb')) (by positivity) (by positivity)
    _ ≤ _ := by
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hb')]

private theorem gridGap_half {N : ℕ} (hN : 0<N) : gridGap N ≤ 1/2 := by
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  unfold gridGap
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

private theorem gridGap_neg_power {N : ℕ} (hN : 0<N) (t : ℝ) :
    (gridGap N/2)^(-t) = (8:ℝ)^t * (N:ℝ)^(2*t) := by
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have h : gridGap N/2 = ((8:ℝ)*(N:ℝ)^2)⁻¹ := by
    unfold gridGap
    ring
  rw [h,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv,
    Real.mul_rpow (by norm_num) (sq_nonneg _),show (2:ℝ)=((2:ℕ):ℝ) by norm_num]
  rw [Real.rpow_natCast_mul hN'.le 2 t]

private theorem gridGap_le_rpow {N : ℕ} (hN : 0<N) :
    gridGap N ≤ (N:ℝ)^(-2:ℝ) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  rw [show (-2:ℝ)= -((2:ℕ):ℝ) by norm_num,Real.rpow_neg hn.le,Real.rpow_natCast,gridGap,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (N:ℝ)])

/-- Uniform growing-cutoff error for a finite sine prefix, on the full interval
of thresholds from u/2 to u. The implicit constants depend only on s and t. -/
theorem sine_prefix_uniform_rate {s t : ℝ} (ht : 1<t) (hst : t<s) :
    ∃ c > 0, ∃ C ≥ 0, ∀ᶠ u : ℝ in atTop, ∀ N : ℕ,
      0<N → (N:ℝ) ≤ c*u^(1/(2*t)) → ∀ v ∈ Icc (u/2) u,
      |scaledPrefixTail s t N v - sinePrefixConstant s t N| ≤
        C*((N:ℝ)^(-2:ℝ)+(N:ℝ)^t/u) := by
  let Z := max 1 (max (shiftedZeta s) (shiftedZeta (s+t)))
  let H := (8:ℝ)^t * Z
  let c := (1/(4*H))^(1/(2*t))
  let K := sineRestConstant s t 0
  have ht0 := zero_lt_one.trans ht
  have hnZ : 1≤Z := le_max_left _ _
  have Zpos : 0<Z := zero_lt_one.trans_le hnZ
  have h8 : 1≤(8:ℝ)^t := by
    exact Real.one_le_rpow (by norm_num) ht0.le
  have ZH : Z≤H := by simpa only [one_mul] using mul_le_mul_of_nonneg_right h8 Zpos.le
  have Hpos : 0<H := Zpos.trans_le ZH
  have hc : 0<c := Real.rpow_pos_of_pos (one_div_pos.mpr (mul_pos (by norm_num) Hpos)) _
  have hK (N : ℕ) : sinePrefixConstant s t N ≤ K :=
    le_of_tendsto (sine_prefix_tail s ht0 N) (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
      exact (prefixBelowFull s t N hu.le).trans (scaledFullTail_le_restZero ht hst hu))
  have hKN (N : ℕ) : 0≤sinePrefixConstant s t N :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (poleSides_nonneg a)
      (Real.rpow_nonneg (prefixPoleCoefficient_nonneg s t N a) _))
  have K0 : 0≤K := (hKN 0).trans (hK 0)
  refine ⟨c,hc,8*K*Z,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  intro N hN hNu v hv
  let δ := gridGap N
  let D := sinePrefixRegularBound s t N
  let S := sinePrefixSimpleSum (s+t) N
  have hp : (1:ℝ)/t≤1 := (div_le_iff₀ ht0).2 (by simpa using ht.le)
  have hNpos : (0:ℝ)<N := by exact_mod_cast hN
  have hNone : (1:ℝ)≤N := by exact_mod_cast hN
  have hvpos : 0<v := (half_pos hu).trans_le hv.1
  have hδ := gridGap_pos hN
  have hδ' := gridGap_half hN
  have hS : S≤Z := (sinePrefixSimpleSum_le_zeta (by linarith) N).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hD₁ : D≤(N:ℝ)^t*Z := by
    unfold D sinePrefixRegularBound
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sinePrefixSimpleSum_le_zeta (ht.trans hst) N).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hD₂ : D≤H*(N:ℝ)^(2*t) := by
    have hNp : (N:ℝ)^t ≤ (N:ℝ)^(2*t) :=
      Real.rpow_le_rpow_of_exponent_le hNone (by linarith)
    have hh := mul_le_mul hNp ZH Zpos.le (by positivity : 0≤(N:ℝ)^(2*t))
    linarith [hD₁.trans hh, mul_comm ((N:ℝ)^(2*t)) H]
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
  have hse : (δ/2)^(-t)*S ≤ u/4 := by
    have hh := mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg (by positivity : 0≤δ/2) (-t))
    rw [gridGap_neg_power hN] at hh
    have he : (8:ℝ)^t*(N:ℝ)^(2*t)*Z = H*(N:ℝ)^(2*t) := by unfold H; ring
    rw [he] at hh
    change (gridGap N/2)^(-t)*S ≤ u/4
    rw [gridGap_neg_power hN]
    exact hh.trans hsmall
  have hfar : (2*δ)^(-t)*S ≤ v := by
    have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0<δ/2)
      (by linarith : δ/2≤2*δ) (neg_nonpos.mpr ht0.le)
    exact (mul_le_mul_of_nonneg_right hh (sinePrefixSimpleSum_nonneg _ _)).trans (hse.trans (by linarith [hv.1]))
  have hcorner : (1-δ)^(-t)*S*δ^(-t) ≤ v-D := by
    have hh := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1/2)
      (by linarith : (1:ℝ)/2≤1-δ) (neg_nonpos.mpr ht0.le)
    have hm : ((1:ℝ)/2)^(-t)*S*δ^(-t) = (δ/2)^(-t)*S := by
      rw [show δ/2 = ((1:ℝ)/2)*δ by ring,Real.mul_rpow (by norm_num) hδ.le]
      ring
    have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
      (sinePrefixSimpleSum_nonneg (s+t) N)) (Real.rpow_nonneg hδ.le (-t))
    rw [hm] at hl
    exact hl.trans (hse.trans (by linarith [hv.1,hD₂.trans hsmall]))
  obtain ⟨hlo,hhi⟩ := sinePrefixTail_quantitative_bounds ht0 N hN hvpos hD hfar hcorner
  have hR : 0≤D/v := div_nonneg (sinePrefixRegularBound_nonneg _ _ _) hvpos.le
  have hR' : D/v ≤ 1/2 := (div_le_iff₀ hvpos).2 (by linarith [hv.1,hD₂.trans hsmall])
  have hfac := finite_inflation_factor hδ.le hδ' hR hR' hp
  have hdiff : |scaledPrefixTail s t N v-sinePrefixConstant s t N| ≤ 4*K*(δ+D/v) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    have hh := hhi.trans (mul_le_mul_of_nonneg_right hfac (hKN N))
    have hG := mul_le_mul_of_nonneg_left (hK N) (show 0≤4*(δ+D/v) by positivity)
    linarith only [hh,hG,show (1+4*(δ+D/v))*sinePrefixConstant s t N =
        sinePrefixConstant s t N+4*(δ+D/v)*sinePrefixConstant s t N by ring,
      show 4*K*(δ+D/v) = 4*(δ+D/v)*K by ring]
  have hDv : D/v≤2*Z*((N:ℝ)^t/u) := by
    have hh : D/v≤((N:ℝ)^t*Z)/(u/2) := by
      exact (div_le_div_of_nonneg_right hD₁ hvpos.le).trans (div_le_div_of_nonneg_left (by positivity) (half_pos hu) hv.1)
    convert hh using 1
    ring
  apply hdiff.trans
  have hh : δ+D/v ≤ 2*Z*((N:ℝ)^(-2:ℝ)+(N:ℝ)^t/u) := by
    have h₁ := gridGap_le_rpow hN
    have h₂ : (N:ℝ)^(-2:ℝ) ≤ 2*Z*(N:ℝ)^(-2:ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:ℝ)≤2*Z by linarith)
        (Real.rpow_nonneg hNpos.le (-2))
    linarith [h₁.trans h₂,hDv,mul_add (2*Z) ((N:ℝ)^(-2:ℝ)) ((N:ℝ)^t/u)]
  have he := mul_le_mul_of_nonneg_left hh (show 0≤4*K by positivity)
  exact he.trans_eq (by ring)

#print axioms sine_prefix_uniform_rate
end FlintHills
