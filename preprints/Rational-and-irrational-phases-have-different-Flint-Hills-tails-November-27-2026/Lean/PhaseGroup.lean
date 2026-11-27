import PhaseConcavity
open scoped Topology BigOperators
open Filter Set
namespace FlintHills

noncomputable def poleAmplitude (s t : ℝ) (k : ℕ) : ℝ :=
  (((k+1:ℕ):ℝ)^(-s))*(Real.pi*((k+1:ℕ):ℝ))^(-t)

noncomputable def poleContribution (β s t : ℝ) (a : ℝ) (k : ℕ) : ℝ := by
  classical
  exact if Real.sin (Real.pi*(((k+1:ℕ):ℝ)*a-β))=0 then poleAmplitude s t k else 0

theorem amp_pos (s t : ℝ) (k : ℕ) : 0<poleAmplitude s t k := by
  unfold poleAmplitude
  positivity

theorem contrib_nonneg (β s t a : ℝ) (k : ℕ) : 0≤poleContribution β s t a k := by
  unfold poleContribution
  split
  · exact (amp_pos _ _ _).le
  · exact le_refl _

noncomputable def oneGrid (β : ℝ) (k : ℕ) : Finset ℝ := by
  classical
  exact (Finset.range (k+1)).image fun j : ℕ => ((j:ℝ)+β)/((k+1:ℕ):ℝ)

theorem oneGrid_sub {β : ℝ} {k N : ℕ} (hk : k<N) : oneGrid β k ⊆ phasePoles β N := by
  classical
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr hk,ha⟩

theorem mem_oneGrid_iff {β : ℝ} (hb : β∈Ioo (0:ℝ) 1) {k : ℕ} {a : ℝ}
    (ha : a∈Icc (0:ℝ) 1) :
    a∈oneGrid β k ↔ Real.sin (Real.pi*(((k+1:ℕ):ℝ)*a-β))=0 := by
  classical
  constructor
  · intro he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    exact grid_phase_zero _ _ (Nat.succ_pos k) _
  · intro hs
    obtain ⟨m,hm⟩ := zeroPhase_iff.mp hs
    have ha0 : (0:ℝ)≤((k+1:ℕ):ℝ)*a := mul_nonneg (by positivity) ha.1
    have ha1 : ((k+1:ℕ):ℝ)*a≤((k+1:ℕ):ℝ) := by
      simpa using mul_le_mul_of_nonneg_left ha.2 (show (0:ℝ)≤((k+1:ℕ):ℝ) by positivity)
    have hm0 : (0:ℤ)≤m := by
      by_contra hn
      have hx : m≤ -1 := by omega
      have hy : (m:ℝ)≤ -1 := by exact_mod_cast hx
      linarith [hb.2]
    have hmk : m<(k+1:ℕ) := by
      exact_mod_cast (show (m:ℝ)<((k+1:ℕ):ℝ) by linarith [hb.1])
    have hmt : (m.toNat:ℤ)=m := Int.toNat_of_nonneg hm0
    have hmt' : (m.toNat:ℝ)=(m:ℝ) := by exact_mod_cast hmt
    have hmk' : m.toNat<k+1 := by omega
    apply Finset.mem_image.mpr
    refine ⟨m.toNat,Finset.mem_range.mpr hmk',?_⟩
    rw [hmt',div_eq_iff (by positivity)]
    linarith [mul_comm a (((k+1:ℕ):ℝ))]

theorem oneGrid_card (β : ℝ) (k : ℕ) : (oneGrid β k).card=k+1 := by
  classical
  unfold oneGrid
  rw [Finset.card_image_of_injective,Finset.card_range]
  intro a b he
  have hK : ((k+1:ℕ):ℝ)≠0 := by positivity
  have hh := congrArg (fun x : ℝ => x*((k+1:ℕ):ℝ)) he
  simp only [div_mul_cancel₀ _ hK,add_left_inj] at hh
  exact_mod_cast hh

theorem amp_scale (s : ℝ) {t : ℝ} (ht : 0<t) (k : ℕ) :
    ((k+1:ℕ):ℝ)*(2*(poleAmplitude s t k)^(1/t)) =
      (2/Real.pi)*((k+1:ℕ):ℝ)^(-s/t) := by
  have hK : (0:ℝ)<((k+1:ℕ):ℝ) := by positivity
  unfold poleAmplitude
  rw [Real.mul_rpow (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg (mul_nonneg Real.pi_pos.le hK.le) _),
    ← Real.rpow_mul hK.le, ← Real.rpow_mul (mul_nonneg Real.pi_pos.le hK.le),
    show -t*(1/t)= -1 by field_simp, Real.rpow_neg_one, show -s*(1/t)= -s/t by ring]
  field_simp [Real.pi_ne_zero,hK.ne']
  ring

theorem total_isolated_prefix {β : ℝ} (hb : β∈Ioo (0:ℝ) 1) (s : ℝ)
    {t : ℝ} (ht : 0<t) (N : ℕ) :
    (∑ a∈phasePoles β N, ∑ k∈Finset.range N, 2*(poleContribution β s t a k)^(1/t)) =
      (∑ k∈Finset.range N, (2/Real.pi)*((k+1:ℕ):ℝ)^(-s/t)) := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hsub := oneGrid_sub (β:=β) (Finset.mem_range.mp hk)
  calc
    _ = ∑ a∈oneGrid β k, 2*(poleContribution β s t a k)^(1/t) := by
      symm
      apply Finset.sum_subset hsub
      intro a ha hn
      have hu := phasePoles_subset hb N ha
      have hf : Real.sin (Real.pi*(((k+1:ℕ):ℝ)*a-β))≠0 :=
        fun h => hn ((mem_oneGrid_iff hb ⟨hu.1.le,hu.2.le⟩).mpr h)
      rw [poleContribution,if_neg hf,Real.zero_rpow (one_div_ne_zero ht.ne'),mul_zero]
    _ = ∑ a∈oneGrid β k, 2*(poleAmplitude s t k)^(1/t) := by
      apply Finset.sum_congr rfl
      intro a ha
      have hu := phasePoles_subset hb N (hsub ha)
      rw [poleContribution,if_pos ((mem_oneGrid_iff hb ⟨hu.1.le,hu.2.le⟩).mp ha)]
    _ = _ := by
      rw [Finset.sum_const,oneGrid_card,nsmul_eq_mul]
      exact amp_scale s ht k

#print axioms total_isolated_prefix
end FlintHills
