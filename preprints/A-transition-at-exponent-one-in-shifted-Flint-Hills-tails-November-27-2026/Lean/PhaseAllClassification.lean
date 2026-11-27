import PhaseAllTransfer
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
namespace FlintHills
set_option maxHeartbeats 1200000

theorem phaseAll_prefix_iso_of_irr {β s t : ℝ} (hβ : Irrational β) (ht : 0<t) (N : ℕ) :
    phaseRawPrefixConstant (Int.fract β) s t N =
      ∑ k∈Finset.range N, (2/Real.pi)*((k+1:ℕ):ℝ)^(-s/t) := by
  have hF : Irrational (Int.fract β) := hβ.sub_intCast _
  have hn : Int.fract β≠0 := by simpa only [Int.cast_zero] using hF.ne_int (0:ℤ)
  classical
  unfold phaseRawPrefixConstant
  rw [if_neg hn]
  exact irr_phase_prefixConstant (phase_fract_mem hn) hF ht N

theorem phaseAll_absorb_limit {s t β : ℝ} (ht : 0<t) (hs : 1<s) (hst : t<s)
    (h : ∀ N, phaseRawPrefixConstant (Int.fract β) s t N =
      ∑ k∈Finset.range N, (2/Real.pi)*((k+1:ℕ):ℝ)^(-s/t)) :
    phaseConstant β s t = separatedConstant s t := by
  obtain ⟨q,hq,hq1,haq,hqs⟩ := choose_phase_exponent ht hs hst
  have hb : Int.fract β∈Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  have hA := tendsto_atTop_ciSup (phaseRawPrefix_mono hb s ht)
    (phaseRawPrefix_bdd hb ht hq hq1 haq hqs)
  have he := (isolated_prefix_limit ht hst).congr (fun N => (h N).symm)
  rw [phaseConstant_raw]
  exact tendsto_nhds_unique hA he

theorem phaseAll_irr_exact {s t β : ℝ} (ht : 0<t) (hs : 1<s) (hst : t<s)
    (hβ : Irrational β) : phaseConstant β s t = separatedConstant s t :=
  phaseAll_absorb_limit ht hs hst (phaseAll_prefix_iso_of_irr hβ ht)

theorem phase_prefix_one_exponent {β : ℝ} (hb : β∈Ico (0:ℝ) 1) (s : ℝ) (N : ℕ) :
    phaseRawPrefixConstant β s 1 N =
      ∑ k∈Finset.range N, (2/Real.pi)*((k+1:ℕ):ℝ)^(-s/1) := by
  classical
  unfold phaseRawPrefixConstant
  by_cases hz : β=0
  · rw [if_pos hz,← zero_isolated_prefix s (by norm_num : (0:ℝ)<1) N]
    unfold sinePrefixConstant
    apply Finset.sum_congr rfl
    intro r _
    unfold prefixPoleCoefficient poleContribution poleAmplitude
    simp only [sub_zero,div_one,Real.rpow_one]
    rw [Finset.mul_sum]
  · have hB : β∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hb.1 (Ne.symm hz),hb.2⟩
    rw [if_neg hz,← total_isolated_prefix hB s (by norm_num : (0:ℝ)<1) N]
    unfold phasePrefixConstant
    apply Finset.sum_congr rfl
    intro r hr
    rw [phase_side_two (phasePoles_subset hB N hr)]
    unfold phasePrefixCoefficient poleContribution poleAmplitude
    simp only [div_one,Real.rpow_one]
    rw [Finset.mul_sum]

theorem phase_exponent_one_constant {s : ℝ} (hs : 1<s) (β : ℝ) :
    phaseConstant β s 1 = separatedConstant s 1 :=
  phaseAll_absorb_limit zero_lt_one hs hs
    (phase_prefix_one_exponent ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩ s)

#print axioms phaseAll_irr_exact
#print axioms phase_exponent_one_constant
end FlintHills
