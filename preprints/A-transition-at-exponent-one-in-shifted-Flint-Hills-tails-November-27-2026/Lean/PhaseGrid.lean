import PhasePolesTail
import TailSumBound
import Mathlib.Analysis.PSeries
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace FlintHills

theorem shifted_round_range (n : ℕ) {β x : ℝ} (hβ : β∈Icc (0:ℝ) 1)
    (hx : x∈Icc (0:ℝ) 1) :
    -1 ≤ round ((n:ℝ)*x-β) ∧ round ((n:ℝ)*x-β) ≤ (n:ℤ) := by
  let y := (n:ℝ)*x-β
  have hy : -1≤y := by dsimp [y]; linarith [mul_nonneg (Nat.cast_nonneg n) hx.1,hβ.2]
  have hyn : y≤(n:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hx.2 (show (0:ℝ)≤(n:ℝ) from Nat.cast_nonneg n)
    dsimp [y]
    linarith [hβ.1]
  have he := abs_le.mp (abs_sub_round y)
  change -1≤round y ∧ round y≤(n:ℤ)
  constructor
  · by_cases hh : (-1:ℤ)≤round y
    · exact hh
    exfalso
    have h' : round y≤-2 := by omega
    have hr : ((round y:ℤ):ℝ)≤-2 := by exact_mod_cast h'
    have hle := sub_le_sub hy hr
    norm_num at hle
    exact not_le_of_gt (by norm_num : (1/2:ℝ)<1) (hle.trans he.2)
  · by_cases hh : round y≤(n:ℤ)
    · exact hh
    exfalso
    have h' : (n:ℤ)+1≤round y := by omega
    have hr : (n:ℝ)+1≤((round y:ℤ):ℝ) := by exact_mod_cast h'
    have hle := sub_le_sub hyn hr
    have hle' : y-((round y:ℤ):ℝ)≤-1 := by
      calc
        _ ≤ (n:ℝ)-((n:ℝ)+1) := hle
        _ = _ := by ring
    exact not_le_of_gt (by norm_num : (-1:ℝ)< -(1/2)) (he.1.trans hle')

theorem measure_phase_grid_near_le {β : ℝ} (hb : β∈Icc (0:ℝ) 1)
    (n : ℕ) (hn : 0<n) (δ : ℝ) (hd : 0≤δ) :
    (volume.restrict (Icc (0:ℝ) 1)) {x | nearestIntDistance ((n:ℝ)*x-β)<δ}
      ≤ ENNReal.ofReal (6*δ) := by
  let r : ℝ := δ/(n:ℝ)
  have hnR : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  let I (k : Fin (n+2)) : Set ℝ :=
    Ioo ((((k:ℕ):ℝ)-1+β)/(n:ℝ)-r) ((((k:ℕ):ℝ)-1+β)/(n:ℝ)+r)
  have hcover : (Icc (0:ℝ) 1 ∩ {x | nearestIntDistance ((n:ℝ)*x-β)<δ}) ⊆ ⋃ k,I k := by
    intro x hx
    let p : ℤ := round ((n:ℝ)*x-β)
    obtain ⟨hlo,hhi⟩ := shifted_round_range n hb hx.1
    have hp : 0≤p+1 := by dsimp [p]; omega
    let k := (p+1).toNat
    have hk : (k:ℤ)=p+1 := Int.toNat_of_nonneg hp
    have hkn : k<n+2 := by change p≤(n:ℤ) at hhi; omega
    have hcast : (k:ℝ)=(p:ℝ)+1 := by exact_mod_cast hk
    refine mem_iUnion.2 ⟨⟨k,hkn⟩,?_⟩
    have hdist : |(n:ℝ)*x-β-(p:ℝ)|<δ := hx.2
    obtain ⟨h1,h2⟩ := abs_lt.mp hdist
    change ((k:ℝ)-1+β)/(n:ℝ)-δ/(n:ℝ)<x ∧
      x<((k:ℝ)-1+β)/(n:ℝ)+δ/(n:ℝ)
    rw [← sub_div,← add_div,div_lt_iff₀ hnR,lt_div_iff₀ hnR,hcast]
    constructor <;> linarith [mul_comm (n:ℝ) x]
  rw [Measure.restrict_apply' measurableSet_Icc,inter_comm]
  calc
    _ ≤ volume (⋃ k,I k) := measure_mono hcover
    _ ≤ ∑ k, volume (I k) := measure_iUnion_fintype_le volume I
    _ = ENNReal.ofReal (((n:ℝ)+2)*(2*r)) := by
      have hvol (k : Fin (n+2)) : volume (I k) = ENNReal.ofReal (2*r) := by
        dsimp [I]
        rw [Real.volume_Ioo]
        congr 1
        ring
      simp only [hvol,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast (n+2),← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        Nat.cast_add,Nat.cast_ofNat]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      dsimp [r]
      rw [show ((n:ℝ)+2)*(2*(δ/(n:ℝ)))=(((n:ℝ)+2)*2*δ)/(n:ℝ) by ring]
      apply (div_le_iff₀ hnR).2
      have hnr : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
      nlinarith [mul_nonneg (sub_nonneg.mpr hnr) hd]

theorem phaseTerm_nonneg (β s t : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ phaseTerm β s t n x := by
  unfold phaseTerm
  positivity

theorem phaseTerm_measurable (β s : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Measurable (phaseTerm β s t n) := by
  have hcont : Continuous fun x : ℝ => |Real.sin (Real.pi*((n:ℝ)*x-β))| := by fun_prop
  have hp := hcont.rpow_const (p := t) (fun _ => Or.inr ht.le)
  have he : phaseTerm β s t n = fun x =>
      (n:ℝ)^(-s) * (|Real.sin (Real.pi*((n:ℝ)*x-β))| ^ t)⁻¹ := by
    ext x
    rw [phaseTerm, Real.rpow_neg (abs_nonneg _)]
  rw [he]
  exact measurable_const.mul hp.measurable.inv

/-- Individual upper tails of the generalized sine series on [0,1]. -/
theorem phaseTerm_tail_le {β : ℝ} (hb : β∈Icc (0:ℝ) 1) (s : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) (hn : 0 < n)
    (u : ℝ) (hu : 0 < u) :
    (volume.restrict (Icc (0:ℝ) 1)) {x | u < phaseTerm β s t n x}
      ≤ ENNReal.ofReal (3 * (n:ℝ)^(-s/t)) * ENNReal.ofReal (u^(-(1/t))) := by
  let a : ℝ := (n:ℝ)^(-s)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : 0 < a := Real.rpow_pos_of_pos hnR _
  let v : ℝ := (a/u)^(1/t)
  have hv : 0 < v := Real.rpow_pos_of_pos (div_pos ha hu) _
  have hset : {x | u < phaseTerm β s t n x} ⊆
      {x | nearestIntDistance ((n:ℝ)*x-β) < v/2} := by
    intro x hx
    let b := |Real.sin (Real.pi*((n:ℝ)*x-β))|
    change u < a*b^(-t) at hx
    have hb₀ : 0 ≤ b := abs_nonneg _
    have hb : 0 < b := by
      by_contra hp
      have he : b = 0 := le_antisymm (le_of_not_gt hp) hb₀
      rw [he, Real.zero_rpow (neg_ne_zero.mpr ht.ne'), mul_zero] at hx
      linarith
    have hb' : 0 < b^t := Real.rpow_pos_of_pos hb _
    rw [Real.rpow_neg hb₀, ← div_eq_mul_inv, lt_div_iff₀ hb', mul_comm u] at hx
    have hbt : b^t < a/u := (lt_div_iff₀ hu).2 hx
    have hvp : v^t = a/u := by
      dsimp [v]
      rw [← Real.rpow_mul (div_nonneg ha.le hu.le), one_div_mul_cancel ht.ne', Real.rpow_one]
    have hbv : b < v :=
      (Real.rpow_lt_rpow_iff hb₀ hv.le ht).mp (by rw [hvp]; exact hbt)
    have hdist := two_mul_dist_le_abs_sine ((n:ℝ)*x-β)
    change 2*nearestIntDistance ((n:ℝ)*x-β) ≤ b at hdist
    change nearestIntDistance ((n:ℝ)*x-β) < v/2
    linarith
  calc
    _ ≤ (volume.restrict (Icc (0:ℝ) 1))
        {x | nearestIntDistance ((n:ℝ)*x-β) < v/2} := measure_mono hset
    _ ≤ ENNReal.ofReal (6*(v/2)) := measure_phase_grid_near_le hb n hn _ (by positivity)
    _ = _ := by
      have h : v = (n:ℝ)^(-s/t)*u^(-(1/t)) := by
        dsimp [v,a]
        rw [Real.div_rpow (Real.rpow_nonneg hnR.le _) hu.le,
          ← Real.rpow_mul hnR.le, Real.rpow_neg hu.le, div_eq_mul_inv]
        congr 2
        ring
      rw [h, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 3 * (n:ℝ)^(-s/t))]
      congr 1
      ring

#print axioms phaseTerm_tail_le

noncomputable def phaseTailMass (s t : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (3 * (((k+N+1:ℕ):ℝ)^(-s/t)))

/-- Uniform remainder of the actual sine series. The sum in the event is
extended-real, so convergence of the series is not an input hypothesis. -/
theorem phase_remainder_tail_le {β : ℝ} (hb : β∈Icc (0:ℝ) 1) (s : ℝ) {t : ℝ} (ht : 1 < t) (N : ℕ)
    (u : ℝ) (hu : 0 < u) :
    (volume.restrict (Icc (0:ℝ) 1))
      {x | ENNReal.ofReal u < ∑' k : ℕ, ENNReal.ofReal (phaseTerm β s t (k+N+1) x)}
      ≤ ENNReal.ofReal (1 / (1-1/t)) * phaseTailMass s t N * ENNReal.ofReal (u^(-(1/t))) := by
  have ht₀ : 0 < t := zero_lt_one.trans ht
  have hp : (1:ℝ)/t < 1 := (div_lt_iff₀ ht₀).2 (by simpa using ht)
  exact sum_tail_le_at _ (fun k x => phaseTerm β s t (k+N+1) x)
    (fun k => phaseTerm_measurable β s ht₀ _) (fun k x => phaseTerm_nonneg β s t _ x)
    (1/t) hp (fun k => ENNReal.ofReal (3 * (((k+N+1:ℕ):ℝ)^(-s/t))))
    (fun k y hy => phaseTerm_tail_le hb s ht₀ _ (Nat.succ_pos _) y hy) u hu

theorem phaseTailMass_tendsto_zero {s t : ℝ} (ht : 0 < t) (hst : t < s) :
    Tendsto (phaseTailMass s t) atTop (𝓝 0) := by
  have hp : 1 < s/t := (lt_div_iff₀ ht).2 (by simpa using hst)
  have hs₀ : Summable (fun k : ℕ => 1 / (k:ℝ)^(s/t)) :=
    Real.summable_one_div_nat_rpow.mpr hp
  have hs₁ : Summable (fun k : ℕ => 1 / (((k+1:ℕ):ℝ)^(s/t))) :=
    (summable_nat_add_iff (f := fun k : ℕ => 1 / (k:ℝ)^(s/t)) 1).mpr hs₀
  have hs : Summable (fun k : ℕ => 3 * (((k+1:ℕ):ℝ)^(-s/t))) := by
    convert hs₁.mul_left 3 using 1
    ext k
    rw [neg_div, Real.rpow_neg (Nat.cast_nonneg _), one_div]
  have hsum : (∑' k : ℕ, ENNReal.ofReal (3 * (((k+1:ℕ):ℝ)^(-s/t)))) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  apply ENNReal.tendsto_sum_nat_add _ hsum

#print axioms phase_remainder_tail_le
#print axioms phaseTailMass_tendsto_zero
end FlintHills
