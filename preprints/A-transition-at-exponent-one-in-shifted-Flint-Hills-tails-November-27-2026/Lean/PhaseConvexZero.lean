import PhaseConvexGap
open Filter Set
open scoped Topology BigOperators
namespace FlintHills
set_option maxHeartbeats 1200000

theorem zero_convex_gap {s t : ℝ} (ht : 0<t) (hlt : t<1) (hs : 1<s) :
    separatedConstant s t < (⨆ N, sinePrefixConstant s t N) := by
  classical
  have hst := hlt.trans hs
  have hp1 : 1 ≤ (1:ℝ)/t := (le_div_iff₀ ht).mpr (by simpa using hlt.le)
  let δ := collisionGain s t 0 1 / 2
  have hδ : 0<δ := div_pos (collision_gain_pos s ht hlt 0 1) (by norm_num)
  have hfin (N : ℕ) (hN : 1<N) :
      (∑ k∈Finset.range N,(2/Real.pi)*((k+1:ℕ):ℝ)^(-s/t)) + δ ≤
      sinePrefixConstant s t N := by
    let P := prefixPoles N
    let R := Finset.range N
    let f := poleContribution 0 s t
    let W := fun r : ℝ => poleSides r * ∑ k∈R, (f r k)^(1/t)
    let Z := fun r : ℝ => poleSides r * (∑ k∈R, f r k)^(1/t)
    have hP : (0:ℝ)∈P := by
      apply mem_prefixPoles_of_sine_zero (k:=0) (by omega) (by simp)
      simp
    have hzSigma (r : ℝ) : prefixPoleCoefficient s t N r = ∑ k∈R, f r k := by
      unfold prefixPoleCoefficient
      apply Finset.sum_congr rfl
      intro k _
      simp only [f,poleContribution,sub_zero,poleAmplitude]
    have hZ : sinePrefixConstant s t N = ∑ r∈P,Z r := by
      apply Finset.sum_congr rfl
      intro r _
      simp only [Z,hzSigma]
    have le_point (r : ℝ) : 0≤Z r-W r := by
      have hh := rpow_superadd_sum R (f r) (fun k _ => contrib_nonneg _ _ _ _ _) hp1
      have hw : 0≤poleSides r := by unfold poleSides; split <;> norm_num
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hh hw)
    have le0 : δ≤Z 0 - W 0 := by
      have hh := rpow_superadd_with_pair_gain R (f 0) (fun k _=>contrib_nonneg _ _ _ _ _)
        (Finset.mem_range.mpr (show 0<N by omega)) (Finset.mem_range.mpr hN)
        (show (0:ℕ)≠1 by decide) hp1
      have ee (k : ℕ) : f 0 k = poleAmplitude s t k := by
        dsimp [f]
        unfold poleContribution
        simp
      rw [ee 0,ee 1] at hh
      have hside : poleSides (0:ℝ)=1 := by simp [poleSides]
      simp only [W,Z,hside,one_mul,δ,collisionGain]
      linarith only [hh]
    have hsum := Finset.single_le_sum (fun r (_ : r∈P) => le_point r) hP
    rw [Finset.sum_sub_distrib] at hsum
    rw [hZ,← zero_isolated_prefix s ht N]
    have hW : (∑ a∈P,∑ k∈R,poleSides a*(f a k)^(1/t)) = ∑ a∈P,W a := by
      apply Finset.sum_congr rfl
      intro a _
      unfold W
      rw [Finset.mul_sum]
    change (∑ a∈P,∑ k∈R,poleSides a*(f a k)^(1/t))+δ≤∑ r∈P,Z r
    rw [hW]
    linarith only [le0,hsum]
  obtain ⟨q,hq,hq1,haq,hqs⟩ := choose_phase_exponent ht hs hst
  have hb : (0:ℝ)∈Ico (0:ℝ) 1 := ⟨le_refl _,zero_lt_one⟩
  have hraw : phaseRawPrefixConstant 0 s t = sinePrefixConstant s t := by
    funext N
    simp [phaseRawPrefixConstant]
  have hC := tendsto_atTop_ciSup (phaseRawPrefix_mono hb s ht)
    (phaseRawPrefix_bdd hb ht hq hq1 haq hqs)
  rw [hraw] at hC
  have hF := (isolated_prefix_limit ht hst).add_const δ
  have he := le_of_tendsto_of_tendsto hF hC (by
    filter_upwards [eventually_gt_atTop (1:ℕ)] with N hN
    exact hfin N hN)
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hδ) he
#print axioms zero_convex_gap
end FlintHills
