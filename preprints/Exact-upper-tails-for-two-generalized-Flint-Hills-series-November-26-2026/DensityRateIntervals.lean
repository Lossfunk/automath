import GaussTail
import SigmaRateUniform

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills

/-- The Gauss density varies at most by |x-a|/log 2 on the unit interval. -/
theorem gaussDensity_local_lipschitz {x a : ℝ} (hx : 0≤x) (ha : 0≤a) :
    |gaussDensity x-gaussDensity a| ≤ (Real.log 2)⁻¹*|x-a| := by
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hxa : (1+x)*(1+a)≥1 := by nlinarith [mul_nonneg hx ha]
  have hEq : gaussDensity x-gaussDensity a =
      (Real.log 2)⁻¹ * ((a-x)/((1+x)*(1+a))) := by
    rw [gaussDensity_eq hx,gaussDensity_eq ha]
    field_simp [hl.ne',show 1+x≠0 by linarith,show 1+a≠0 by linarith]
    ring
  rw [hEq,abs_mul,abs_of_pos (inv_pos.mpr hl),abs_div,abs_of_pos (zero_lt_one.trans_le hxa),
    abs_sub_comm a x]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hl.le)
  exact (div_le_iff₀ (zero_lt_one.trans_le hxa)).mpr (by nlinarith [mul_nonneg (abs_nonneg (x-a)) (sub_nonneg.mpr hxa)])

theorem gaussDensity_lower {a : ℝ} (ha : a∈Icc (0:ℝ) 1) :
    (Real.log 2)⁻¹/2 ≤ gaussDensity a := by
  have hp : 0<Real.log 2 := Real.log_pos (by norm_num)
  rw [gaussDensity_eq ha.1,mul_inv_rev]
  have hh : (1:ℝ)/2 ≤ (1+a)⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by linarith [ha.1]) (by linarith [ha.2])
  nlinarith [mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr hp.le)]

private theorem gaussRadiusProb_ne_top (A : Set ℝ) : gaussMeasure A ≠ ⊤ :=
  densityMeasure_ne_top (fun x _ => gaussDensity_bdd x) A

theorem gauss_interval_quantitative {N : ℕ} (hN : 0<N) {a r : ℝ} (ha : a∈prefixPoles N)
    (hr0 : 0≤r) (hr : r≤gridGap N) :
    let R := poleSides a * r
    let d := 2*gridGap N
    (1-d)*(gaussDensity a)*R ≤ (gaussMeasure (poleInterval a r)).toReal ∧
      (gaussMeasure (poleInterval a r)).toReal ≤ (1+d)*(gaussDensity a)*R := by
  have haU := prefixPoles_subset N ha
  have hδ := gridGap_endpoint_ok hN a ha
  have hVol := pole_ball_volume haU hδ.1 hδ.2.1 hδ.2.2 hr0 hr
  let B := (Real.log 2)⁻¹
  let A := poleInterval a r
  have hBox (x : ℝ) (hx : x∈A) : |gaussDensity x-gaussDensity a| ≤ 2*gridGap N*gaussDensity a := by
    have hxr : |x-a|≤r := abs_le.mpr ⟨by linarith [hx.2.1],by linarith [hx.2.2]⟩
    have hh := gaussDensity_local_lipschitz hx.1.1 haU.1
    have hh' := mul_le_mul_of_nonneg_left (hxr.trans hr) (show 0≤B by
      unfold B; exact inv_nonneg.mpr (Real.log_pos (by norm_num)).le)
    have hb := gaussDensity_lower haU
    have hδ0 : 0≤gridGap N := (gridGap_pos hN).le
    nlinarith only [hh,hh',mul_le_mul_of_nonneg_right hb (show 0≤2*gridGap N by positivity)]
  have hb := densityMeasure_volume_bounds gaussDensity (A := A)
    (measurableSet_Icc.inter measurableSet_Ioo) inter_subset_left
    ((1-2*gridGap N)*gaussDensity a) ((1+2*gridGap N)*gaussDensity a)
    (fun x hx => by have := (abs_le.mp (hBox x hx)).1; linarith)
    (fun x hx => by have := (abs_le.mp (hBox x hx)).2; linarith)
  have hNon : 0≤(1-2*gridGap N)*gaussDensity a := by
    apply mul_nonneg _ (gaussDensity_nonneg a)
    have hn : (1:ℝ)≤N := by exact_mod_cast hN
    unfold gridGap
    have hd : 0<4*(N:ℝ)^2 := by positivity
    have he : 2*(1/(4*(N:ℝ)^2))≤1 := by
      rw [mul_one_div,div_le_one hd]; nlinarith
    linarith
  have hPos : 0≤(1+2*gridGap N)*gaussDensity a := by
    have := (gridGap_pos hN).le
    exact mul_nonneg (by positivity) (gaussDensity_nonneg a)
  have hV : volume A = ENNReal.ofReal (poleSides a*r) := hVol
  rw [hV] at hb
  have h0 := ENNReal.toReal_mono (gaussRadiusProb_ne_top A) hb.1
  have h1 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hb.2
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hNon,ENNReal.toReal_ofReal
    (mul_nonneg (poleSides_nonneg _) hr0)] at h0
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hPos,ENNReal.toReal_ofReal
    (mul_nonneg (poleSides_nonneg _) hr0)] at h1
  exact ⟨h0,h1⟩

#print axioms gauss_interval_quantitative
end FlintHills
