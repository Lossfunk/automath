import PhaseConvexity
open Filter Set
open scoped Topology BigOperators
namespace FlintHills
set_option maxHeartbeats 1200000

noncomputable def collisionGain (s t : ℝ) (i j : ℕ) : ℝ :=
  2*((poleAmplitude s t i+poleAmplitude s t j)^(1/t) -
    ((poleAmplitude s t i)^(1/t)+(poleAmplitude s t j)^(1/t)))

theorem collision_gain_pos (s : ℝ) {t : ℝ} (ht : 0<t) (hlt : t<1) (i j : ℕ) :
    0<collisionGain s t i j := by
  have h := rpow_merge_strict_convex (amp_pos s t i) (amp_pos s t j)
    ((lt_div_iff₀ ht).mpr (by simpa using hlt) : 1<(1:ℝ)/t)
  unfold collisionGain
  linarith

theorem finite_convex_gap {β s t : ℝ} (hb : β∈Ioo (0:ℝ) 1) (ht : 0<t) (hlt : t<1)
    {i j N : ℕ} (hi : i<N) (hj : j<N) (hne : i≠j)
    {a : ℝ} (hz1 : Real.sin (Real.pi*(((i+1:ℕ):ℝ)*a-β))=0)
    (hz2 : Real.sin (Real.pi*(((j+1:ℕ):ℝ)*a-β))=0) (ha : a∈Icc (0:ℝ) 1) :
    (∑ k∈Finset.range N, (2/Real.pi)*((k+1:ℕ):ℝ)^(-s/t)) + collisionGain s t i j ≤
    phasePrefixConstant β s t N := by
  classical
  have hp1 : 1 ≤ (1:ℝ)/t := (le_div_iff₀ ht).mpr (by simpa using hlt.le)
  let P := phasePoles β N
  let R := Finset.range N
  let f := poleContribution β s t
  let W := fun r : ℝ => ∑ k∈R, 2*(f r k)^(1/t)
  let Z := fun r : ℝ => 2*(∑ k∈R, f r k)^(1/t)
  have hP : a∈P := mem_phasePoles_of_sine_zero hb hi ha hz1
  have h0 : phasePrefixConstant β s t N = ∑ r∈P,Z r := by
    apply Finset.sum_congr rfl
    intro r hr
    exact congrArg (fun x : ℝ => x*(∑ k∈R, f r k)^(1/t))
      (phase_side_two (phasePoles_subset hb N hr))
  have le_point (r : ℝ) : 0≤Z r-W r := by
    have h := rpow_superadd_sum R (f r) (fun k _ => contrib_nonneg _ _ _ _ _) hp1
    unfold W Z
    rw [← Finset.mul_sum]
    linarith
  have le_a : collisionGain s t i j≤Z a-W a := by
    have h := rpow_superadd_with_pair_gain R (f a) (fun k _ => contrib_nonneg _ _ _ _ _)
      (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) hne hp1
    have e1 : f a i = poleAmplitude s t i := by
      dsimp [f]
      rw [poleContribution,if_pos hz1]
    have e2 : f a j = poleAmplitude s t j := by
      dsimp [f]
      rw [poleContribution,if_pos hz2]
    rw [e1,e2] at h
    unfold W Z collisionGain
    rw [← Finset.mul_sum]
    linarith only [h]
  rw [h0,← total_isolated_prefix hb s ht N]
  change (∑ r∈P,W r) + collisionGain s t i j ≤ ∑ r∈P,Z r
  have hsum := Finset.single_le_sum (fun r (_ : r∈P) => le_point r) hP
  rw [Finset.sum_sub_distrib] at hsum
  linarith only [le_a,hsum]


theorem repeated_convex_gap {β s t : ℝ} (hb : β∈Ioo (0:ℝ) 1) (ht : 0<t)
    (hlt : t<1) (hs : 1<s) {a : ℝ} (ha : a∈Icc (0:ℝ) 1) {i j : ℕ} (hne : i≠j)
    (hz1 : Real.sin (Real.pi*(((i+1:ℕ):ℝ)*a-β))=0)
    (hz2 : Real.sin (Real.pi*(((j+1:ℕ):ℝ)*a-β))=0) :
    separatedConstant s t < (⨆ N,phasePrefixConstant β s t N) := by
  have hst := hlt.trans hs
  obtain ⟨q,hq,hq1,haq,hqs⟩ := choose_phase_exponent ht hs hst
  have hb0 : β∈Ico (0:ℝ) 1 := ⟨hb.1.le,hb.2⟩
  have hraw : phaseRawPrefixConstant β s t = phasePrefixConstant β s t := by
    funext N
    classical
    simp only [phaseRawPrefixConstant,if_neg (ne_of_gt hb.1)]
  have hC := tendsto_atTop_ciSup (phaseRawPrefix_mono hb0 s ht)
    (phaseRawPrefix_bdd hb0 ht hq hq1 haq hqs)
  rw [hraw] at hC
  have hF := (isolated_prefix_limit ht hst).add_const (collisionGain s t i j)
  have hh := le_of_tendsto_of_tendsto hF hC (by
    filter_upwards [eventually_gt_atTop (max i j)] with N hN
    exact finite_convex_gap hb ht hlt ((le_max_left i j).trans_lt hN)
      ((le_max_right i j).trans_lt hN) hne hz1 hz2 ha)
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (collision_gain_pos s ht hlt i j)) hh

theorem rational_convex_gap {β s t : ℝ} (hb : β∈Ioo (0:ℝ) 1)
    (ht : 0<t) (hlt : t<1) (hs : 1<s) (hβ : ¬Irrational β) :
    separatedConstant s t < (⨆ N,phasePrefixConstant β s t N) := by
  classical
  have hrat : β∈Set.range ((↑) : ℚ → ℝ) := not_not.mp hβ
  obtain ⟨q,rfl⟩ := hrat
  have hq : 0<q.den := q.pos
  apply repeated_convex_gap hb ht hlt hs ⟨hb.1.le,hb.2.le⟩
    (i:=0) (j:=q.den) (by omega)
  · apply zeroPhase_iff.mpr
    exact ⟨0,by simp⟩
  · apply zeroPhase_iff.mpr
    refine ⟨q.num,?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    calc
      _ = (q.den:ℝ)*(q:ℝ) := by ring
      _ = (q.num:ℝ) := by
        rw [Rat.cast_def]
        field_simp [show (q.den:ℝ)≠0 by exact_mod_cast hq.ne']

#print axioms rational_convex_gap
end FlintHills
