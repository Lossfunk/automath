import PhaseGroup
open Filter Set
open scoped Topology BigOperators
namespace FlintHills

noncomputable def collisionLoss (s t : ℝ) (i j : ℕ) : ℝ :=
  2*((poleAmplitude s t i)^(1/t) + (poleAmplitude s t j)^(1/t) -
    (poleAmplitude s t i + poleAmplitude s t j)^(1/t))

theorem collision_loss_pos (s : ℝ) {t : ℝ} (ht : 1<t) (i j : ℕ) :
    0<collisionLoss s t i j := by
  have h := rpow_merge_strict (amp_pos s t i) (amp_pos s t j)
    ((div_lt_iff₀ (zero_lt_one.trans ht)).mpr (by simpa using ht) : (1:ℝ)/t<1)
  unfold collisionLoss
  linarith

theorem finite_collision_gap {β s t : ℝ} (hb : β∈Ioo (0:ℝ) 1) (ht : 1<t)
    {i j N : ℕ} (hi : i<N) (hj : j<N) (hne : i≠j)
    {a : ℝ} (hz1 : Real.sin (Real.pi*(((i+1:ℕ):ℝ)*a-β))=0)
    (hz2 : Real.sin (Real.pi*(((j+1:ℕ):ℝ)*a-β))=0) (ha : a∈Icc (0:ℝ) 1) :
    phasePrefixConstant β s t N + collisionLoss s t i j ≤
    ∑ k∈Finset.range N, (2/Real.pi)*((k+1:ℕ):ℝ)^(-s/t) := by
  classical
  have ht0 := zero_lt_one.trans ht
  have hp := one_div_pos.mpr ht0
  have hp1 : (1:ℝ)/t ≤ 1 := (div_le_iff₀ ht0).mpr (by simpa using ht.le)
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
  have le_point (r : ℝ) : 0≤W r-Z r := by
    have h := rpow_subadd_sum R (f r) (fun k _ => contrib_nonneg _ _ _ _ _) hp hp1
    unfold W Z
    rw [← Finset.mul_sum]
    linarith
  have le_a : collisionLoss s t i j≤W a-Z a := by
    have h := rpow_subadd_with_pair_penalty R (f a) (fun k _ => contrib_nonneg _ _ _ _ _)
      (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) hne hp hp1
    have e1 : f a i = poleAmplitude s t i := by
      dsimp [f]
      rw [poleContribution,if_pos hz1]
    have e2 : f a j = poleAmplitude s t j := by
      dsimp [f]
      rw [poleContribution,if_pos hz2]
    rw [e1,e2] at h
    unfold W Z collisionLoss
    rw [← Finset.mul_sum]
    linarith only [h]
  rw [h0,← total_isolated_prefix hb s ht0 N]
  change (∑ r∈P,Z r) + collisionLoss s t i j ≤ ∑ r∈P,W r
  have hsum := Finset.single_le_sum (fun r (_ : r∈P) => le_point r) hP
  rw [Finset.sum_sub_distrib] at hsum
  linarith only [le_a,hsum]

noncomputable def separatedConstant (s t : ℝ) : ℝ :=
  ∑' k : ℕ, (2/Real.pi)*((k+1:ℕ):ℝ)^(-s/t)

theorem isolated_prefix_limit {s t : ℝ} (ht : 0<t) (hst : t<s) :
    Tendsto (fun N => ∑ i∈Finset.range N, (2/Real.pi)*((i+1:ℕ):ℝ)^(-s/t))
      atTop (𝓝 (separatedConstant s t)) := by
  have hst' : 1<s/t := (lt_div_iff₀ ht).mpr (by simpa using hst)
  have hs : Summable (fun k : ℕ => 1/(k:ℝ)^(s/t)) :=
    Real.summable_one_div_nat_rpow.mpr hst'
  have hs' := (summable_nat_add_iff (f := fun k : ℕ => 1/(k:ℝ)^(s/t)) 1).mpr hs
  have hseries : Summable (fun k : ℕ => (2/Real.pi)*((k+1:ℕ):ℝ)^(-s/t)) := by
    convert hs'.mul_left (2/Real.pi) using 1
    ext k
    rw [neg_div,Real.rpow_neg (Nat.cast_nonneg _),one_div]
  exact hseries.hasSum.tendsto_sum_nat

theorem repeated_phase_pole_gap {β s t : ℝ} (hb : β∈Ioo (0:ℝ) 1) (ht : 1<t)
    (hst : t<s) {a : ℝ} (ha : a∈Icc (0:ℝ) 1) {i j : ℕ} (hne : i≠j)
    (hz1 : Real.sin (Real.pi*(((i+1:ℕ):ℝ)*a-β))=0)
    (hz2 : Real.sin (Real.pi*(((j+1:ℕ):ℝ)*a-β))=0) :
    (⨆ N, phasePrefixConstant β s t N) < separatedConstant s t := by
  have ht0 := zero_lt_one.trans ht
  have hC := tendsto_atTop_ciSup (phasePrefixConstant_monotone hb s ht0)
    (phasePrefixConstant_bddAbove hb ht hst)
  have hF := isolated_prefix_limit ht0 hst
  have htend := hC.add_const (collisionLoss s t i j)
  have hh := le_of_tendsto_of_tendsto htend hF (by
    filter_upwards [eventually_gt_atTop (max i j)] with N hN
    exact finite_collision_gap hb ht ((le_max_left i j).trans_lt hN)
      ((le_max_right i j).trans_lt hN) hne hz1 hz2 ha)
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (collision_loss_pos s ht i j)) hh

theorem rational_phase_gap {β s t : ℝ} (hb : β∈Ioo (0:ℝ) 1)
    (ht : 1<t) (hst : t<s) (hβ : ¬Irrational β) :
    (⨆ N, phasePrefixConstant β s t N) < separatedConstant s t := by
  classical
  have hrat : β∈Set.range ((↑) : ℚ → ℝ) := not_not.mp hβ
  obtain ⟨q,rfl⟩ := hrat
  have hq : 0<q.den := q.pos
  apply repeated_phase_pole_gap hb ht hst ⟨hb.1.le,hb.2.le⟩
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

#print axioms rational_phase_gap
end FlintHills
