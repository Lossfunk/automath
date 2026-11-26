import DensityRateIntervals

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills

private theorem gauss_ne_top (A : Set ℝ) : gaussMeasure A ≠ ⊤ :=
  densityMeasure_ne_top (fun x _ => gaussDensity_bdd x) A

private theorem gauss_grid_union_quantitative (N : ℕ) (hN : 0<N) (r : ℝ → ℝ)
    (hR : ∀ a ∈ prefixPoles N, 0≤r a ∧ r a≤gridGap N) :
    let C := ∑ a ∈ prefixPoles N, gaussDensity a * (poleSides a * r a)
    let A := (gaussMeasure (⋃ a ∈ prefixPoles N, poleInterval a (r a))).toReal
    (1-2*gridGap N)*C ≤ A ∧ A ≤ (1+2*gridGap N)*C := by
  dsimp
  rw [measure_biUnion_finset]
  · rw [ENNReal.toReal_sum (fun _ _ => gauss_ne_top _),Finset.mul_sum,Finset.mul_sum]
    exact ⟨Finset.sum_le_sum (fun a ha => by simpa only [mul_assoc] using (gauss_interval_quantitative hN ha (hR a ha).1 (hR a ha).2).1),
      Finset.sum_le_sum (fun a ha => by simpa only [mul_assoc] using (gauss_interval_quantitative hN ha (hR a ha).1 (hR a ha).2).2)⟩
  · intro a ha b hb hab
    exact (gridGap_disjoint hN ha hb hab).mono (poleInterval_mono _ (hR _ ha).2) (poleInterval_mono _ (hR _ hb).2)
  · intro a _
    exact measurableSet_Icc.inter measurableSet_Ioo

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

theorem gaussSigmaPrefixTail_quantitative_bounds {s t u : ℝ} (ht : 0<t) (hst : t<s)
    (N : ℕ) (hN : 0<N) (hu : 0<u) (hD : sigmaPrefixRegularBound s t N < u)
    (hfar : 2*(gridGap N)^(-t)*sinePrefixSimpleSum (s+t) N ≤ u)
    (hcorner : (gridGap N)^(-t) ≤ u-sigmaPrefixRegularBound s t N) :
    (1-2*gridGap N)*((1-2*u^(-(1/t)))*densityProxyConstant gaussDensity s t N) ≤
        scaledDensitySigmaPrefixTail gaussDensity s t N u ∧
      scaledDensitySigmaPrefixTail gaussDensity s t N u ≤
        (1+2*gridGap N)*((1-sigmaPrefixRegularBound s t N/u)^(-(1/t)) *
          densityProxyConstant gaussDensity s t N) := by
  classical
  let δ := gridGap N
  let D := sigmaPrefixRegularBound s t N
  let P := prefixPoles N
  let e : ℚ ↪ ℝ := ⟨Rat.cast,Rat.cast_injective⟩
  let q (a : ℝ) : ℝ := if ha : a ∈ Set.range e then ((Classical.choose ha).den:ℝ) else 1
  have hqcast (r : ℚ) : q (r:ℝ) = (r.den:ℝ) := by
    have h : (r:ℝ)∈Set.range e := ⟨r,rfl⟩
    dsimp [q]
    rw [dif_pos h]
    have hr : ((Classical.choose h : ℚ):ℝ)=(r:ℝ) := Classical.choose_spec h
    rw [Rat.cast_injective hr]
  have hqone (a : ℝ) : 1≤q a := by
    dsimp [q]; split
    · rename_i ha
      let r : ℚ := Classical.choose ha
      exact_mod_cast r.den_pos
    · exact le_rfl
  let C (a : ℝ) := (q a)^(-(s+t))
  let L (a : ℝ) := (((C a/u)^(1/t))⁻¹+2*(q a)^2)⁻¹
  let U (a : ℝ) := (C a/(u-D))^(1/t)
  let EL := ⋃ a ∈ P, poleInterval a (L a)
  let EU := ⋃ a ∈ P, poleInterval a (U a)
  let R := Set.range ((↑) : ℚ → ℝ)
  let E := (Icc (0:ℝ) 1 \ R) ∩ {x | u < sigmaPrefix s t N x}
  have hδ : 0<δ := gridGap_pos hN
  have hp : 0<(1:ℝ)/t := one_div_pos.mpr ht
  have hUD : 0<u-D := sub_pos.mpr hD
  have hD0 : 0≤D := sigmaPrefixRegularBound_nonneg s t N
  have hC (a : ℝ) : 0<C a := Real.rpow_pos_of_pos (zero_lt_one.trans_le (hqone a)) _
  have hC1 (a : ℝ) : C a≤1 := by
    dsimp [C]
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le (hqone a)
      (show -(s+t) ≤ 0 by linarith)
  have hUC (a : ℝ) : 0≤U a ∧ U a≤δ := by
    refine ⟨Real.rpow_nonneg (div_nonneg (hC a).le hUD.le) _, ?_⟩
    have hh : C a*δ^(-t) ≤ u-D := by
      have := mul_le_mul_of_nonneg_right (hC1 a) (Real.rpow_nonneg hδ.le (-t))
      exact this.trans (by simpa only [one_mul] using hcorner)
    exact le_of_not_gt (fun hn => (not_lt_of_ge hh) ((radius_equiv ht (hC a).le hUD hδ).mp hn))
  have hLC (a : ℝ) : 0≤L a ∧ L a≤δ := by
    let d := (C a/u)^(1/t)
    have hd : 0<d := Real.rpow_pos_of_pos (div_pos (hC a) hu) _
    have hq : 0≤2*(q a)^2 := by positivity
    have h₁ : L a ≤ d := by
      change (d⁻¹+2*(q a)^2)⁻¹ ≤ d
      rw [← one_div]
      exact (div_le_iff₀ (add_pos_of_pos_of_nonneg (inv_pos.mpr hd) hq)).mpr (by
        rw [mul_add,mul_inv_cancel₀ hd.ne']
        linarith [mul_nonneg hd.le hq])
    have h₂ : d ≤ U a := Real.rpow_le_rpow (div_nonneg (hC a).le hu.le)
      (div_le_div_of_nonneg_left (hC a).le hUD (sub_le_self _ hD0)) hp.le
    exact ⟨inv_nonneg.mpr (add_nonneg (inv_nonneg.mpr hd.le) hq),h₁.trans (h₂.trans (hUC a).2)⟩
  have hL : EL \ R ⊆ E := by
    intro x hx
    obtain ⟨a,ha,hxa⟩ := Set.mem_iUnion₂.mp hx.1
    have ha' := ha
    change a∈prefixPoles N at ha'
    rw [← prefixRationalPoles_cast N] at ha'
    obtain ⟨r,hr,hrc⟩ := Finset.mem_map.mp ha'
    change (r:ℝ)=a at hrc
    have hI : Irrational x := hx.2
    have hxd : 0< |x-a| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hI ⟨r,hrc.trans h.symm⟩))
    have hnear : |x-a|<L a := abs_lt.mpr ⟨by linarith [hxa.2.1],by linarith [hxa.2.2]⟩
    have hh := inv_lower_radius_exceed ht (hC a) hu hxd
      (show 0≤2*(q a)^2 by positivity) hnear
    rw [← hrc] at hh
    dsimp [C] at hh
    rw [hqcast] at hh
    have hlow := sigmaByRational_lower s ht x hI r
    have hu' : u<sigmaByRational s t x r := hh.trans_le hlow
    have hhi : sigmaByRational s t x r ≤ sigmaPrefix s t N x :=
      Finset.single_le_sum (fun b _ => sigmaByRational_nonneg s t x b) hr
    exact ⟨⟨hxa.1,hx.2⟩,hu'.trans_le hhi⟩
  have hU : E ⊆ EU := by
    intro x hx
    have hI : Irrational x := hx.1.2
    have hnei : x ∈ ⋃ a ∈ P, poleInterval a δ := by
      by_contra hn
      have hf : ∀ a ∈ prefixPoles N, δ ≤ |x-a| := by
        intro a ha
        apply le_of_not_gt
        intro hh
        have h : x∈poleInterval a δ := ⟨hx.1.1,⟨by linarith [(abs_lt.mp hh).1],
          by linarith [(abs_lt.mp hh).2]⟩⟩
        exact hn (Set.mem_iUnion₂.mpr ⟨a,ha,h⟩)
      exact (not_le_of_gt hx.2) ((sigmaPrefix_off_grid_bound s ht hN hI hf).trans hfar)
    obtain ⟨a,ha,hxa⟩ := Set.mem_iUnion₂.mp hnei
    have ha' := ha
    change a∈prefixPoles N at ha'
    rw [← prefixRationalPoles_cast N] at ha'
    obtain ⟨r,hr,hrc⟩ := Finset.mem_map.mp ha'
    change (r:ℝ)=a at hrc
    have hxd : 0< |x-a| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hI ⟨r,hrc.trans h.symm⟩))
    have hnear : |x-a|<δ := abs_lt.mpr ⟨by linarith [hxa.2.1],by linarith [hxa.2.2]⟩
    have hhi := sigmaPrefix_local_upper s ht hr hI (hrc.symm ▸ hxd) (hrc.symm ▸ hnear.le)
    have hh : u-D < C a*|x-a|^(-t) := by
      rw [← hrc]
      dsimp [C]
      rw [hqcast]
      have hu' : u<sigmaPrefix s t N x := hx.2
      linarith
    have htest := abs_lt.mp ((radius_equiv ht (hC a).le hUD hxd).mpr hh)
    exact Set.mem_iUnion₂.mpr ⟨a,ha,⟨hxa.1,⟨by linarith [htest.1],by linarith [htest.2]⟩⟩⟩
  have hnRat : gaussMeasure R = 0 := densityMeasure_countable_null _ (Set.countable_range _)
  have hE : gaussMeasure E = gaussMeasure {x | u < sigmaPrefix s t N x} := by
    have heq : E = (Icc (0:ℝ) 1 ∩ {x | u < sigmaPrefix s t N x}) \ R := by
      ext x
      simp only [E,mem_inter_iff,mem_diff,mem_setOf_eq]
      tauto
    rw [heq,measure_diff_null hnRat]
    exact densityMeasure_Icc_inter _ _
  have hEL := measure_mono (μ := gaussMeasure) hL
  rw [measure_diff_null hnRat,hE] at hEL
  have hEU := measure_mono (μ := gaussMeasure) hU
  rw [hE] at hEU
  let W (r : ℝ → ℝ) := ∑ a ∈ P, gaussDensity a*(poleSides a*r a)
  have hLraw := (gauss_grid_union_quantitative N hN L (fun a _ => hLC a)).1
  have hUraw := (gauss_grid_union_quantitative N hN U (fun a _ => hUC a)).2
  have hLo : u^(1/t)*((1-2*δ)*W L) ≤ scaledDensitySigmaPrefixTail gaussDensity s t N u :=
    mul_le_mul_of_nonneg_left (hLraw.trans (ENNReal.toReal_mono (gauss_ne_top _) hEL)) (Real.rpow_nonneg hu.le _)
  have hHi : scaledDensitySigmaPrefixTail gaussDensity s t N u ≤ u^(1/t)*((1+2*δ)*W U) :=
    mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono (gauss_ne_top _) hEU).trans hUraw) (Real.rpow_nonneg hu.le _)
  have hP : (∑ a ∈ P, poleSides a*(q a)^(-(1+s/t))*gaussDensity a) =
      densityProxyConstant gaussDensity s t N := by
    unfold P densityProxyConstant
    rw [← prefixRationalPoles_cast N,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro r hr
    change poleSides (r:ℝ)*(q (r:ℝ))^(-(1+s/t))*gaussDensity (r:ℝ) = _
    rw [hqcast]
  have hLsum : (1-2*u^(-(1/t)))*densityProxyConstant gaussDensity s t N ≤
      u^(1/t)*W L := by
    unfold W
    rw [← hP, Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    have hh := mul_le_mul_of_nonneg_left (lower_radius_normalized ht hu (hqone a) hst)
      (mul_nonneg (poleSides_nonneg a) (gaussDensity_nonneg a))
    convert hh using 1 <;> dsimp [L,C] <;> ring
  have hposR : 0<1-D/u := by rw [sub_pos,div_lt_one hu]; exact hD
  have hUeach (a : ℝ) : u^(1/t)*(gaussDensity a*(poleSides a*U a)) =
      (1-D/u)^(-(1/t)) * (poleSides a*(q a)^(-(1+s/t))*gaussDensity a) := by
    have hUD' : u-D=(1-D/u)*u := by field_simp
    unfold U C
    rw [hUD', Real.div_rpow (hC a).le (mul_nonneg hposR.le hu.le),
      Real.mul_rpow hposR.le hu.le, ← Real.rpow_mul (zero_lt_one.trans_le (hqone a)).le,
      show (-(s+t))*(1/t)= -(1+s/t) by field_simp; ring,
      Real.rpow_neg hposR.le]
    field_simp [(Real.rpow_pos_of_pos hu (1/t)).ne',(Real.rpow_pos_of_pos hposR (1/t)).ne']; ring
  have hUsum : u^(1/t)*W U = (1-D/u)^(-(1/t))*densityProxyConstant gaussDensity s t N := by
    unfold W
    rw [Finset.mul_sum]
    simp_rw [hUeach]
    rw [← Finset.mul_sum,hP]
  have hNon : 0≤1-2*δ := by
    have hn : (1:ℝ)≤N := by exact_mod_cast hN
    unfold δ gridGap
    have hd : 0<4*(N:ℝ)^2 := by positivity
    have he : 2*(1/(4*(N:ℝ)^2))≤1 := by
      rw [mul_one_div,div_le_one hd]; nlinarith
    linarith
  change (1-2*δ)*((1-2*u^(-(1/t)))*densityProxyConstant gaussDensity s t N) ≤ _ ∧
    _ ≤ (1+2*δ)*((1-D/u)^(-(1/t))*densityProxyConstant gaussDensity s t N)
  have heL : u^(1/t)*((1-2*δ)*W L) = (1-2*δ)*(u^(1/t)*W L) := by ring
  have heU : u^(1/t)*((1+2*δ)*W U) = (1+2*δ)*(u^(1/t)*W U) := by ring
  rw [heL] at hLo
  rw [heU,hUsum] at hHi
  exact ⟨(mul_le_mul_of_nonneg_left hLsum hNon).trans hLo,hHi⟩

#print axioms gaussSigmaPrefixTail_quantitative_bounds
end FlintHills
