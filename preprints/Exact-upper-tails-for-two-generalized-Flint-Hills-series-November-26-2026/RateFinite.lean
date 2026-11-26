import RateFinitePointwise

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

private theorem grid_union_volume (N : ℕ) (hN : 0<N) (r : ℝ → ℝ)
    (hR : ∀ a ∈ prefixPoles N, 0≤r a ∧ r a≤gridGap N) :
    (volume (⋃ a ∈ prefixPoles N, poleInterval a (r a))).toReal =
      ∑ a ∈ prefixPoles N, poleSides a * r a := by
  rw [measure_biUnion_finset]
  · have hh (a : ℝ) (ha : a∈prefixPoles N) :
      volume (poleInterval a (r a)) = ENNReal.ofReal (poleSides a*r a) := by
      have h := gridGap_endpoint_ok hN a ha
      exact pole_ball_volume (prefixPoles_subset N ha) h.1 h.2.1 h.2.2 (hR a ha).1 (hR a ha).2
    rw [ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl (fun a ha => by
        rw [hh a ha,ENNReal.toReal_ofReal (mul_nonneg (poleSides_nonneg _) (hR a ha).1)])
    · intro a ha
      rw [hh a ha]
      exact ENNReal.ofReal_ne_top
  · intro a ha b hb hab
    exact (gridGap_disjoint hN ha hb hab).mono (poleInterval_mono _ (hR _ ha).2) (poleInterval_mono _ (hR _ hb).2)
  · intro a _
    exact measurableSet_Icc.inter measurableSet_Ioo

private theorem gridGap_le_half {N : ℕ} (hN : 0<N) : gridGap N ≤ 1/2 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold gridGap
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

theorem sinePrefixTail_quantitative_bounds {s t u : ℝ} (ht : 0<t) (N : ℕ) (hN : 0<N)
    (hu : 0<u) (hD : sinePrefixRegularBound s t N < u)
    (hfar : (2*gridGap N)^(-t)*sinePrefixSimpleSum (s+t) N ≤ u)
    (hcorner : (1-gridGap N)^(-t)*sinePrefixSimpleSum (s+t) N*(gridGap N)^(-t) ≤
      u-sinePrefixRegularBound s t N) :
    sinePrefixConstant s t N ≤ scaledPrefixTail s t N u ∧
      scaledPrefixTail s t N u ≤ (1-gridGap N)⁻¹ *
        (1-sinePrefixRegularBound s t N/u)^(-(1/t)) * sinePrefixConstant s t N := by
  classical
  let δ := gridGap N
  let D := sinePrefixRegularBound s t N
  let C a := prefixPoleCoefficient s t N a
  let L a := (C a/u)^(1/t)
  let U a := (((1-δ)^(-t)*C a)/(u-D))^(1/t)
  let P := prefixPoles N
  let EU := ⋃ a ∈ P, poleInterval a (U a)
  let EL := ⋃ a ∈ P, poleInterval a (L a)
  let E := (Icc (0:ℝ) 1 \ (P : Set ℝ)) ∩ {x | u < sinePrefix s t N x}
  have hδ : 0<δ := gridGap_pos hN
  have hδ1 : 0<1-δ := by have := gridGap_le_half hN; dsimp [δ]; linarith
  have hp : 0<(1:ℝ)/t := one_div_pos.mpr ht
  have hUD : 0<u-D := sub_pos.mpr hD
  have hC (a : ℝ) : 0≤C a := prefixPoleCoefficient_nonneg s t N a
  have hD0 : 0≤D := sinePrefixRegularBound_nonneg s t N
  have hpow : 1 ≤ (1-δ)^(-t) := by
    have hh := Real.rpow_le_rpow_of_nonpos hδ1 (show 1-δ≤(1:ℝ) by linarith) (neg_nonpos.mpr ht.le)
    simpa using hh
  have hU0 (a : ℝ) : 0≤(1-δ)^(-t)*C a :=
    mul_nonneg (Real.rpow_nonneg hδ1.le _) (hC a)
  have hcorner' (a : ℝ) : (1-δ)^(-t)*C a*δ^(-t) ≤ u-D := by
    apply le_trans _ hcorner
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (prefixPoleCoefficient_le_simple s ht N a) (Real.rpow_nonneg hδ1.le _)) (Real.rpow_nonneg hδ.le _)
  have hUC (a : ℝ) : 0≤U a ∧ U a≤δ := by
    refine ⟨Real.rpow_nonneg (div_nonneg (hU0 a) hUD.le) _, ?_⟩
    exact le_of_not_gt (fun hh => (not_lt_of_ge (hcorner' a)) ((radius_equiv ht (hU0 a) hUD hδ).mp hh))
  have hLC (a : ℝ) : 0≤L a ∧ L a≤δ := by
    refine ⟨Real.rpow_nonneg (div_nonneg (hC a) hu.le) _, ?_⟩
    have hcl := mul_le_mul_of_nonneg_right (show C a ≤ (1-δ)^(-t)*C a by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow (hC a)) (Real.rpow_nonneg hδ.le (-t))
    have hh : C a * δ^(-t) ≤ u := hcl.trans ((hcorner' a).trans (sub_le_self _ hD0))
    exact le_of_not_gt (fun hn => (not_lt_of_ge hh) ((radius_equiv ht (hC a) hu hδ).mp hn))
  have hL : EL \ (P : Set ℝ) ⊆ E := by
    intro x hx
    obtain ⟨a,ha,hxa⟩ := Set.mem_iUnion₂.mp hx.1
    have hxd : 0 < |x-a| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hx.2 (h.symm ▸ ha)))
    have hnear : |x-a|<L a := abs_lt.mpr ⟨by linarith [hxa.2.1],by linarith [hxa.2.2]⟩
    have ha' := ha
    change a ∈ prefixPoles N at ha'
    rw [← prefixRationalPoles_cast N] at ha'
    obtain ⟨r,hr,hrc⟩ := Finset.mem_map.mp ha'
    change (r:ℝ)=a at hrc
    have hh := (radius_equiv ht (hC a) hu hxd).mp hnear
    have hxs : x∈Icc (0:ℝ) 1 := hxa.1
    have h := (sinePrefix_local_quantitative s ht hr hxs (hrc.symm ▸ hxd)
      (hrc.symm ▸ hnear.le.trans (hLC a).2)).1
    rw [hrc] at h
    exact ⟨⟨hxs,hx.2⟩,hh.trans_le h⟩
  have hU : E ⊆ EU := by
    intro x hx
    obtain ⟨hxu,hxP⟩ := hx.1
    have hnei : x ∈ ⋃ a ∈ P, poleInterval a δ := by
      by_contra hn
      have hf : ∀ a∈prefixPoles N, δ ≤ |x-a| := by
        intro a ha
        apply le_of_not_gt
        intro hh
        have h : x∈poleInterval a δ := ⟨hxu,⟨by linarith [(abs_lt.mp hh).1],
          by linarith [(abs_lt.mp hh).2]⟩⟩
        exact hn (Set.mem_iUnion₂.mpr ⟨a,ha,h⟩)
      have hh := sinePrefix_off_grid_bound s ht hN hxu hf
      exact (not_le_of_gt hx.2) (hh.trans hfar)
    obtain ⟨a,ha,hxa⟩ := Set.mem_iUnion₂.mp hnei
    have hxd : 0 < |x-a| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hxP (h.symm ▸ ha)))
    have hnear : |x-a|<δ := abs_lt.mpr ⟨by linarith [hxa.2.1],by linarith [hxa.2.2]⟩
    have ha' := ha
    change a ∈ prefixPoles N at ha'
    rw [← prefixRationalPoles_cast N] at ha'
    obtain ⟨r,hr,hrc⟩ := Finset.mem_map.mp ha'
    change (r:ℝ)=a at hrc
    have h := (sinePrefix_local_quantitative s ht hr hxu (hrc.symm ▸ hxd)
      (hrc.symm ▸ hnear.le)).2
    rw [hrc] at h
    have hh := (radius_equiv ht (hU0 a) hUD hxd).mpr (by
      have hh : u < sinePrefix s t N x := hx.2
      linarith)
    exact Set.mem_iUnion₂.mpr ⟨a,ha,⟨hxu,⟨by linarith [(abs_lt.mp hh).1],
      by linarith [(abs_lt.mp hh).2]⟩⟩⟩
  have hpnull : volume (P : Set ℝ) = 0 := P.finite_toSet.countable.measure_zero _
  have hE : volume E = sineIntervalMeasure {x | u < sinePrefix s t N x} := by
    have heq : E = ({x | u < sinePrefix s t N x} ∩ Icc (0:ℝ) 1) \ (P : Set ℝ) := by
      ext x
      simp only [E,mem_inter_iff,mem_diff,mem_setOf_eq]
      tauto
    rw [heq,measure_diff_null hpnull,sineIntervalMeasure,Measure.restrict_apply' measurableSet_Icc]
  have hEL := measure_mono (μ := volume) hL
  rw [measure_diff_null hpnull,hE] at hEL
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
  rw [grid_union_volume N hN L (fun a _ => hLC a),Finset.mul_sum] at hLo
  rw [grid_union_volume N hN U (fun a _ => hUC a),Finset.mul_sum] at hHi
  have hLsum : (∑ a ∈ P, u^(1/t)*(poleSides a*L a)) = sinePrefixConstant s t N := by
    apply Finset.sum_congr rfl
    intro a ha
    unfold L
    rw [Real.div_rpow (hC a) hu.le]
    field_simp [(Real.rpow_pos_of_pos hu (1/t)).ne']; simp [C]
  have hposR : 0 < 1-D/u := by
    rw [sub_pos,div_lt_one hu]
    exact hD
  have hUR (a : ℝ) : u^(1/t)*(poleSides a*U a) =
      (1-δ)⁻¹*(1-D/u)^(-(1/t))*(poleSides a*(C a)^(1/t)) := by
    have hUD' : u-D = (1-D/u)*u := by field_simp
    unfold U
    rw [hUD', Real.div_rpow (hU0 a) (mul_nonneg hposR.le hu.le),
      Real.mul_rpow (Real.rpow_nonneg hδ1.le _) (hC a), Real.mul_rpow hposR.le hu.le,
      ← Real.rpow_mul hδ1.le, show (-t)*(1/t)= -1 by field_simp,
      Real.rpow_neg_one,Real.rpow_neg hposR.le]
    field_simp [(Real.rpow_pos_of_pos hu (1/t)).ne',(Real.rpow_pos_of_pos hposR (1/t)).ne',hδ1.ne']; ring
  rw [hLsum] at hLo
  simp_rw [hUR] at hHi
  rw [← Finset.mul_sum] at hHi
  exact ⟨hLo,hHi⟩

#print axioms sinePrefixTail_quantitative_bounds
end FlintHills
