import PhaseGap
import SineArithmetic
open Filter Set
open scoped Topology BigOperators
namespace FlintHills

noncomputable def zeroGrid (k : ℕ) : Finset ℝ := by
  classical
  exact (Finset.range (k+2)).image fun j : ℕ => (j:ℝ)/((k+1:ℕ):ℝ)

theorem zeroGrid_inj (k : ℕ) : Function.Injective (fun j : ℕ => (j:ℝ)/((k+1:ℕ):ℝ)) := by
  intro i j h
  have hK : ((k+1:ℕ):ℝ)≠0 := by positivity
  have hh := congrArg (fun x : ℝ => x*((k+1:ℕ):ℝ)) h
  simp only [div_mul_cancel₀ _ hK] at hh
  exact_mod_cast hh

theorem zeroGrid_iff {k : ℕ} {a : ℝ} (ha : a∈Icc (0:ℝ) 1) :
    a∈zeroGrid k ↔ Real.sin (Real.pi*(((k+1:ℕ):ℝ)*a))=0 := by
  classical
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    simpa only [add_zero,sub_zero] using grid_phase_zero 0 (k+1) (Nat.succ_pos k) j
  · intro hs
    have hz : Real.sin (Real.pi*(((k+1:ℕ):ℝ)*a-0))=0 := by simpa only [sub_zero]
    obtain ⟨m,hm⟩ := zeroPhase_iff.mp hz
    rw [sub_zero] at hm
    have ha0 : (0:ℝ)≤((k+1:ℕ):ℝ)*a := mul_nonneg (by positivity) ha.1
    have ha1 : ((k+1:ℕ):ℝ)*a≤((k+1:ℕ):ℝ) := by
      simpa using mul_le_mul_of_nonneg_left ha.2 (show (0:ℝ)≤((k+1:ℕ):ℝ) by positivity)
    have hm0 : (0:ℤ)≤m := by rw [hm] at ha0; exact_mod_cast ha0
    have hmk : m≤(k+1:ℕ) := by rw [hm] at ha1; exact_mod_cast ha1
    have hmt : (m.toNat:ℤ)=m := Int.toNat_of_nonneg hm0
    have hmt' : (m.toNat:ℝ)=(m:ℝ) := by exact_mod_cast hmt
    have hmk' : m.toNat<k+2 := by omega
    apply Finset.mem_image.mpr
    refine ⟨m.toNat,Finset.mem_range.mpr hmk',?_⟩
    rw [hmt',div_eq_iff (by positivity)]
    linarith [mul_comm a (((k+1:ℕ):ℝ))]

theorem zeroGrid_sides (k : ℕ) : (∑ a∈zeroGrid k,poleSides a) = 2*((k+1:ℕ):ℝ) := by
  classical
  have h0 : (0:ℝ)∈zeroGrid k := Finset.mem_image.mpr ⟨0,by simp,by simp⟩
  have h1 : (1:ℝ)∈zeroGrid k := by
    refine Finset.mem_image.mpr ⟨k+1,Finset.mem_range.mpr (by omega),?_⟩
    exact div_self (by positivity)
  have hc : (zeroGrid k).card=k+2 := by
    unfold zeroGrid
    rw [Finset.card_image_of_injective _ (zeroGrid_inj k),Finset.card_range]
  have eq (a : ℝ) : poleSides a = 2-(if a=0 then 1 else 0)-(if a=1 then 1 else 0) := by
    unfold poleSides
    by_cases hz : a=0
    · norm_num [hz]
    by_cases ho : a=1
    · norm_num [ho]
    simp [hz,ho]
  simp only [eq,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hc]
  have s0 : (∑ a∈zeroGrid k, if a=0 then (1:ℝ) else 0)=1 := by simp [h0]
  have s1 : (∑ a∈zeroGrid k, if a=1 then (1:ℝ) else 0)=1 := by simp [h1]
  rw [s0,s1]
  push_cast
  ring

theorem zero_isolated_prefix (s : ℝ) {t : ℝ} (ht : 0<t) (N : ℕ) :
    (∑ a∈prefixPoles N, ∑ k∈Finset.range N,
      poleSides a*(poleContribution 0 s t a k)^(1/t)) =
      ∑ k∈Finset.range N, (2/Real.pi)*((k+1:ℕ):ℝ)^(-s/t) := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hsub : zeroGrid k⊆prefixPoles N :=
    fun _ ha => Finset.mem_biUnion.mpr ⟨k,hk,ha⟩
  calc
    _ = ∑ a∈zeroGrid k, poleSides a*(poleContribution 0 s t a k)^(1/t) := by
      symm
      apply Finset.sum_subset hsub
      intro a ha hn
      have hf : Real.sin (Real.pi*(((k+1:ℕ):ℝ)*a-0))≠0 := by
        rw [sub_zero]
        exact fun h => hn ((zeroGrid_iff (prefixPoles_subset N ha)).mpr h)
      rw [poleContribution,if_neg hf,Real.zero_rpow (one_div_ne_zero ht.ne'),mul_zero]
    _ = ∑ a∈zeroGrid k, poleSides a*(poleAmplitude s t k)^(1/t) := by
      apply Finset.sum_congr rfl
      intro a ha
      have he := (zeroGrid_iff (prefixPoles_subset N (hsub ha))).mp ha
      rw [poleContribution,if_pos (by simpa only [sub_zero] using he)]
    _ = _ := by
      rw [← Finset.sum_mul,zeroGrid_sides]
      calc
        _ = ((k+1:ℕ):ℝ)*(2*(poleAmplitude s t k)^(1/t)) := by ring
        _ = _ := amp_scale s ht k

theorem zero_phase_gap {s t : ℝ} (ht : 1<t) (hst : t<s) :
    (⨆ N, sinePrefixConstant s t N) < separatedConstant s t := by
  classical
  have ht0 := zero_lt_one.trans ht
  have hp := one_div_pos.mpr ht0
  have hp1 : (1:ℝ)/t ≤ 1 := (div_le_iff₀ ht0).mpr (by simpa using ht.le)
  let δ := collisionLoss s t 0 1 / 2
  have hδ : 0<δ := div_pos (collision_loss_pos s ht 0 1) (by norm_num)
  have hfin (N : ℕ) (hN : 1<N) :
      sinePrefixConstant s t N + δ ≤
      ∑ k∈Finset.range N,(2/Real.pi)*((k+1:ℕ):ℝ)^(-s/t) := by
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
    have le_point (r : ℝ) : 0≤W r-Z r := by
      have hh := rpow_subadd_sum R (f r) (fun k _ => contrib_nonneg _ _ _ _ _) hp hp1
      have hw : 0≤poleSides r := by unfold poleSides; split <;> norm_num
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hh hw)
    have le0 : δ≤W 0 - Z 0 := by
      have hh := rpow_subadd_with_pair_penalty R (f 0) (fun k _=>contrib_nonneg _ _ _ _ _)
        (Finset.mem_range.mpr (show 0<N by omega)) (Finset.mem_range.mpr hN)
        (show (0:ℕ)≠1 by decide) hp hp1
      have ee (k : ℕ) : f 0 k = poleAmplitude s t k := by
        dsimp [f]
        unfold poleContribution
        simp
      rw [ee 0,ee 1] at hh
      have hside : poleSides (0:ℝ)=1 := by simp [poleSides]
      simp only [W,Z,hside,one_mul,δ,collisionLoss]
      linarith only [hh]
    have hsum := Finset.single_le_sum (fun r (_ : r∈P) => le_point r) hP
    rw [Finset.sum_sub_distrib] at hsum
    rw [hZ,← zero_isolated_prefix s ht0 N]
    have hW : (∑ a∈P,∑ k∈R,poleSides a*(f a k)^(1/t)) = ∑ a∈P,W a := by
      apply Finset.sum_congr rfl
      intro a _
      unfold W
      rw [Finset.mul_sum]
    change (∑ r∈P,Z r)+δ≤∑ a∈P,∑ k∈R,poleSides a*(f a k)^(1/t)
    rw [hW]
    linarith only [le0,hsum]
  have hC := tendsto_atTop_ciSup (sinePrefixConstant_monotone s ht0)
    (sinePrefixConstant_bddAbove ht hst)
  have hF := isolated_prefix_limit ht0 hst
  have he := le_of_tendsto_of_tendsto (hC.add_const δ) hF (by
    filter_upwards [eventually_gt_atTop (1:ℕ)] with N hN
    exact hfin N hN)
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hδ) he
#print axioms zero_phase_gap
end FlintHills
