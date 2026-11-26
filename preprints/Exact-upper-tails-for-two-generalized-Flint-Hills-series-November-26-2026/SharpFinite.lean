import SharpLocal

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills

private theorem radius_equiv {t K v d : ℝ} (ht : 0<t) (hK : 0≤K) (hv : 0<v) (hd : 0<d) :
    d < (K/v)^(1/t) ↔ v < K*d^(-t) := by
  have hr := Real.rpow_nonneg (div_nonneg hK hv.le) (1/t)
  have he : ((K/v)^(1/t))^t = K/v := by
    rw [← Real.rpow_mul (div_nonneg hK hv.le),one_div_mul_cancel ht.ne',Real.rpow_one]
  rw [← Real.rpow_lt_rpow_iff hd.le hr ht,he,lt_div_iff₀ hv,Real.rpow_neg hd.le,
    ← div_eq_mul_inv,lt_div_iff₀ (Real.rpow_pos_of_pos hd t)]
  rw [mul_comm v]

private theorem inv_lower_radius_exceed {t B u d K : ℝ}
    (ht : 0<t) (hB : 0<B) (hu : 0<u) (hd : 0<d) (hK : 0≤K)
    (h : d < (((B/u)^(1/t))⁻¹+K)⁻¹) :
    u < B*(max 0 (d⁻¹-K))^t := by
  let R := (B/u)^(1/t)
  have hR := Real.rpow_pos_of_pos (div_pos hB hu) (1/t)
  have hRK : 0<R⁻¹+K := add_pos_of_pos_of_nonneg (inv_pos.mpr hR) hK
  have h' : R⁻¹+K < d⁻¹ := by
    change d < (R⁻¹+K)⁻¹ at h
    rw [← one_div,lt_div_iff₀ hRK] at h
    rw [show d⁻¹ = 1/d from (one_div d).symm]
    rw [lt_div_iff₀ hd]
    linarith [mul_comm d (R⁻¹+K)]
  have hs : R⁻¹ < d⁻¹-K := by linarith
  have hpow := Real.rpow_lt_rpow (inv_nonneg.mpr hR.le) hs ht
  have he : (R⁻¹)^t = u/B := by
    dsimp [R]
    rw [Real.inv_rpow (Real.rpow_nonneg (div_nonneg hB.le hu.le) _),
      ← Real.rpow_mul (div_nonneg hB.le hu.le),one_div_mul_cancel ht.ne',Real.rpow_one,inv_div]
  rw [he,div_lt_iff₀ hB,mul_comm] at hpow
  rwa [max_eq_right ((inv_pos.mpr hR).trans hs).le]

private theorem lower_radius_normalized {s t u q : ℝ}
    (ht : 0<t) (hu : 0<u) (hq : 1≤q) (hst : t<s) :
    (1-2*u^(-(1/t)))*q^(-(1+s/t)) ≤
      u^(1/t)*((((q^(-(s+t))/u)^(1/t))⁻¹+2*q^2)⁻¹) := by
  let p := (1:ℝ)/t
  let B := q^(-(s+t))
  let R := (B/u)^p
  let z := q^(-(1+s/t))
  have hq₀ : 0<q := zero_lt_one.trans_le hq
  have hB := Real.rpow_pos_of_pos hq₀ (-(s+t))
  have hR := Real.rpow_pos_of_pos (div_pos hB hu) p
  have hZ := Real.rpow_pos_of_pos hq₀ (-(1+s/t))
  have hRp : R = z * u^(-p) := by
    dsimp [R,B,p,z]
    rw [Real.div_rpow hB.le hu.le,← Real.rpow_mul hq₀.le,
      show (-(s+t))*(1/t)= -(1+s/t) by field_simp; ring,
      Real.rpow_neg hu.le,div_eq_mul_inv]
  have hRscale : u^p*R=z := by
    rw [hRp,Real.rpow_neg hu.le]
    field_simp [(Real.rpow_pos_of_pos hu p).ne']
  have hK : 0≤2*q^2*R := by positivity
  have hle : 2*q^2*R ≤ 2*u^(-p) := by
    have he : q^2*z = q^(1-s/t) := by
      dsimp [z]
      nth_rw 1 [← Real.rpow_natCast]
      rw [← Real.rpow_add hq₀]
      congr 1
      push_cast
      ring
    have hqt : q^(1-s/t)≤1 := by
      have hp' : 1<s/t := (lt_div_iff₀ ht).2 (by simpa using hst)
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hq
        (show 1-s/t≤0 by linarith)
    calc
      _ = 2*(q^(1-s/t)*u^(-p)) := by rw [hRp,← he]; ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hqt (Real.rpow_nonneg hu.le (-p))]
  have hInv : (R⁻¹+2*q^2)⁻¹ = R/(1+2*q^2*R) := by
    have hp' : 0<1+2*q^2*R := by linarith
    have hpos : 0<R⁻¹+2*q^2 := by positivity
    field_simp [hR.ne',hp'.ne',hpos.ne']
  have hs : 1-2*u^(-p) ≤ (1+2*q^2*R)⁻¹ := by
    have hb : 1-2*q^2*R ≤ (1+2*q^2*R)⁻¹ := by
      rw [← one_div,le_div_iff₀ (by linarith : 0<1+2*q^2*R)]
      nlinarith only [sq_nonneg (2*q^2*R)]
    exact (by linarith : 1-2*u^(-p)≤1-2*q^2*R).trans hb
  change (1-2*u^(-p))*z ≤ u^p*(R⁻¹+2*q^2)⁻¹
  rw [hInv, ← mul_div_assoc,hRscale,div_eq_mul_inv,mul_comm z]
  exact mul_le_mul_of_nonneg_right hs hZ.le

theorem sigmaPrefixTail_sharp_bounds {s t u : ℝ} (ht : 0<t) (hst : t<s)
    (N : ℕ) (hN : 0<N) (hu : 0<u)
    (hD : ∀ r∈prefixRationalPoles N, sharpRegularBound s t r.den N < u)
    (hfar : 2*(4*(N:ℝ))^t*sinePrefixSimpleSum s N ≤ u)
    (hcorner : ∀ r∈prefixRationalPoles N,
      (r.den:ℝ)^(-(s+t)) * (fareyRadius N r.den)^(-t) ≤ u-sharpRegularBound s t r.den N) :
    (1-2*u^(-(1/t)))*proxyConstant s t N ≤ scaledSigmaPrefixTail s t N u ∧
      scaledSigmaPrefixTail s t N u ≤ ∑ r ∈ prefixRationalPoles N,
        (1-sharpRegularBound s t r.den N/u)^(-(1/t)) *
          (poleSides (r:ℝ)*(r.den:ℝ)^(-(1+s/t))) := by
  classical
  let P := prefixRationalPoles N
  let δ (r : ℚ) := fareyRadius N r.den
  let D (r : ℚ) := sharpRegularBound s t r.den N
  let C (r : ℚ) := (r.den:ℝ)^(-(s+t))
  let L (r : ℚ) := (((C r/u)^(1/t))⁻¹+2*(r.den:ℝ)^2)⁻¹
  let U (r : ℚ) := (C r/(u-D r))^(1/t)
  let EL := ⋃ r ∈ P, poleInterval (r:ℝ) (L r)
  let EU := ⋃ r ∈ P, poleInterval (r:ℝ) (U r)
  let R := Set.range ((↑) : ℚ → ℝ)
  let E := (Icc (0:ℝ) 1 \ R) ∩ {x | u < sigmaPrefix s t N x}
  have hq0 (r : ℚ) : 0<(r.den:ℝ) := by exact_mod_cast r.den_pos
  have hδ (r : ℚ) : 0<δ r := fareyRadius_pos hN (hq0 r)
  have hp : 0<(1:ℝ)/t := one_div_pos.mpr ht
  have hUD (r : ℚ) (hr : r∈P) : 0<u-D r := sub_pos.mpr (hD r hr)
  have hD0 (r : ℚ) : 0≤D r := sharpRegularBound_nonneg s t _ (hq0 r).le N
  have hC (r : ℚ) : 0<C r := Real.rpow_pos_of_pos (hq0 r) _
  have hUC (r : ℚ) (hr : r∈P) : 0≤U r ∧ U r≤δ r := by
    refine ⟨Real.rpow_nonneg (div_nonneg (hC r).le (hUD r hr).le) _, ?_⟩
    exact le_of_not_gt (fun hn => (not_lt_of_ge (hcorner r hr))
      ((radius_equiv ht (hC r).le (hUD r hr) (hδ r)).mp hn))
  have hLC (r : ℚ) (hr : r∈P) : 0≤L r ∧ L r≤δ r := by
    let d := (C r/u)^(1/t)
    have hd : 0<d := Real.rpow_pos_of_pos (div_pos (hC r) hu) _
    have hq : 0≤2*(r.den:ℝ)^2 := by positivity
    have h₁ : L r ≤ d := by
      change (d⁻¹+2*(r.den:ℝ)^2)⁻¹ ≤ d
      rw [← one_div]
      exact (div_le_iff₀ (add_pos_of_pos_of_nonneg (inv_pos.mpr hd) hq)).mpr (by
        rw [mul_add,mul_inv_cancel₀ hd.ne']
        linarith [mul_nonneg hd.le hq])
    have h₂ : d ≤ U r := Real.rpow_le_rpow (div_nonneg (hC r).le hu.le)
      (div_le_div_of_nonneg_left (hC r).le (hUD r hr) (sub_le_self _ (hD0 r))) hp.le
    exact ⟨inv_nonneg.mpr (add_nonneg (inv_nonneg.mpr hd.le) hq),h₁.trans (h₂.trans (hUC r hr).2)⟩
  have hL : EL \ R ⊆ E := by
    intro x hx
    obtain ⟨r,hr,hxr⟩ := Set.mem_iUnion₂.mp hx.1
    have hI : Irrational x := hx.2
    have hxd : 0< |x-(r:ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hI ⟨r,h.symm⟩))
    have hnear : |x-(r:ℝ)|<L r := abs_lt.mpr ⟨by linarith [hxr.2.1],by linarith [hxr.2.2]⟩
    have hh := inv_lower_radius_exceed ht (hC r) hu hxd
      (show 0≤2*(r.den:ℝ)^2 by positivity) hnear
    have hlow := sigmaByRational_lower s ht x hI r
    have hu' : u<sigmaByRational s t x r := hh.trans_le hlow
    have hhi : sigmaByRational s t x r ≤ sigmaPrefix s t N x :=
      Finset.single_le_sum (fun b _ => sigmaByRational_nonneg s t x b) hr
    exact ⟨⟨hxr.1,hx.2⟩,hu'.trans_le hhi⟩
  have hU : E ⊆ EU := by
    intro x hx
    have hI : Irrational x := hx.1.2
    have hnei : x ∈ ⋃ r ∈ P, poleInterval (r:ℝ) (δ r) := by
      by_contra hn
      have hf : ∀ r ∈ P, δ r ≤ |x-(r:ℝ)| := by
        intro r hr
        apply le_of_not_gt
        intro hh
        have h : x∈poleInterval (r:ℝ) (δ r) := ⟨hx.1.1,⟨by linarith [(abs_lt.mp hh).1],
          by linarith [(abs_lt.mp hh).2]⟩⟩
        exact hn (Set.mem_iUnion₂.mpr ⟨r,hr,h⟩)
      exact (not_le_of_gt hx.2) ((sigmaPrefix_sharp_off_grid_bound s ht hN hI hf).trans hfar)
    obtain ⟨r,hr,hxr⟩ := Set.mem_iUnion₂.mp hnei
    have hxd : 0< |x-(r:ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hI ⟨r,h.symm⟩))
    have hnear : |x-(r:ℝ)|<δ r := abs_lt.mpr ⟨by linarith [hxr.2.1],by linarith [hxr.2.2]⟩
    have hhi := sigmaPrefix_sharp_local_upper s ht hr hI hxd hnear.le
    have hh : u-D r < C r*|x-(r:ℝ)|^(-t) := by
      have hu' : u<sigmaPrefix s t N x := hx.2
      have hh := hu'.trans_le hhi
      change u < C r * |x-(r:ℝ)|^(-t) + D r at hh
      linarith
    have htest := abs_lt.mp ((radius_equiv ht (hC r).le (hUD r hr) hxd).mpr hh)
    exact Set.mem_iUnion₂.mpr ⟨r,hr,⟨hxr.1,⟨by linarith [htest.1],by linarith [htest.2]⟩⟩⟩
  have hE : volume E = sineIntervalMeasure {x | u < sigmaPrefix s t N x} := by
    have heq : E = ({x | u < sigmaPrefix s t N x} ∩ Icc (0:ℝ) 1) \ R := by
      ext x
      simp only [E,mem_inter_iff,mem_diff,mem_setOf_eq]
      tauto
    rw [heq,measure_diff_null rational_range_volume_zero,sineIntervalMeasure,
      Measure.restrict_apply' measurableSet_Icc]
  have hEL := measure_mono (μ := volume) hL
  rw [measure_diff_null rational_range_volume_zero,hE] at hEL
  have hEU := measure_mono (μ := volume) hU
  rw [hE] at hEU
  have hIV : volume (Icc (0:ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hTop : volume EU ≠ ⊤ := by
    refine ne_top_of_le_ne_top hIV (measure_mono ?_)
    intro x hx
    obtain ⟨a,ha,hx'⟩ := Set.mem_iUnion₂.mp hx
    exact hx'.1
  have hLo := mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (by
      unfold sineIntervalMeasure
      rw [Measure.restrict_apply' measurableSet_Icc]
      exact ne_top_of_le_ne_top hIV (measure_mono inter_subset_right)) hEL) (Real.rpow_nonneg hu.le (1/t))
  have hHi := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hTop hEU) (Real.rpow_nonneg hu.le (1/t))
  rw [variable_union_volume N L hLC,Finset.mul_sum] at hLo
  rw [variable_union_volume N U hUC,Finset.mul_sum] at hHi
  have hLsum : (1-2*u^(-(1/t)))*proxyConstant s t N ≤
      ∑ r ∈ P, u^(1/t)*(poleSides (r:ℝ)*L r) := by
    unfold proxyConstant
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    have hq₁ : 1≤(r.den:ℝ) := by exact_mod_cast r.den_pos
    have hh := mul_le_mul_of_nonneg_left (lower_radius_normalized ht hu hq₁ hst) (poleSides_nonneg (r:ℝ))
    convert hh using 1 <;> dsimp [L,C] <;> ring
  have hUeach (r : ℚ) (hr : r∈P) : u^(1/t)*(poleSides (r:ℝ)*U r) =
      (1-D r/u)^(-(1/t)) * (poleSides (r:ℝ)*(r.den:ℝ)^(-(1+s/t))) := by
    have hposR : 0<1-D r/u := by rw [sub_pos,div_lt_one hu]; exact hD r hr
    have hUD' : u-D r=(1-D r/u)*u := by field_simp
    unfold U C
    rw [hUD', Real.div_rpow (hC r).le (mul_nonneg hposR.le hu.le),
      Real.mul_rpow hposR.le hu.le, ← Real.rpow_mul (hq0 r).le,
      show (-(s+t))*(1/t)= -(1+s/t) by field_simp; ring,
      Real.rpow_neg hposR.le]
    rw [div_eq_mul_inv ((r.den:ℝ)^(-(1+s/t))) ((1-D r/u)^(1/t)*u^(1/t)),mul_inv_rev]
    calc
      _ = ((1-D r/u)^(1/t))⁻¹*(poleSides (r:ℝ)*(r.den:ℝ)^(-(1+s/t))) *
         (u^(1/t)*(u^(1/t))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hu (1/t)).ne',mul_one]
  refine ⟨hLsum.trans hLo,hHi.trans ?_⟩
  exact le_of_eq (Finset.sum_congr rfl hUeach)

#print axioms sigmaPrefixTail_sharp_bounds
end FlintHills
