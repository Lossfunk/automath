import Mathlib.Algebra.Order.Round
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace FlintHills

noncomputable def nearestIntDistance (y : ℝ) : ℝ :=
  |y - (round y : ℝ)|

theorem round_mul_range (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ round ((n:ℝ)*x) ∧ round ((n:ℝ)*x) ≤ (n:ℤ) := by
  let y : ℝ := (n:ℝ)*x
  have hy : 0 ≤ y := mul_nonneg (by positivity) hx.1
  have hyn : y ≤ (n:ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg n)
  have he := abs_le.mp (abs_sub_round y)
  change 0 ≤ round y ∧ round y ≤ (n:ℤ)
  constructor
  · by_contra h
    have h' : round y ≤ -1 := by omega
    have hr : ((round y:ℤ):ℝ) ≤ -1 := by exact_mod_cast h'
    linarith [he.2]
  · by_contra h
    have h' : (n:ℤ)+1 ≤ round y := by omega
    have hr : (n:ℝ)+1 ≤ ((round y:ℤ):ℝ) := by exact_mod_cast h'
    linarith [he.1]

/-- The near-integer event on the unit interval lies in the union
of equally sized intervals around grid points. -/
theorem measure_grid_near_le (n : ℕ) (hn : 0 < n) (δ : ℝ) (hd : 0 ≤ δ) :
    (volume.restrict (Icc (0:ℝ) 1)) {x | nearestIntDistance ((n:ℝ)*x) < δ}
      ≤ ENNReal.ofReal (4*δ) := by
  let r : ℝ := δ/(n:ℝ)
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hr : 0 ≤ r := div_nonneg hd hnR.le
  let I (k : Fin (n+1)) : Set ℝ :=
    Ioo (((k:ℕ):ℝ)/(n:ℝ)-r) (((k:ℕ):ℝ)/(n:ℝ)+r)
  have hcover : (Icc (0:ℝ) 1) ∩ {x | nearestIntDistance ((n:ℝ)*x) < δ} ⊆ ⋃ k, I k := by
    intro x hx
    obtain ⟨hlo,hhi⟩ := round_mul_range n hx.1
    let k := (round ((n:ℝ)*x)).toNat
    have hk : (k:ℤ) = round ((n:ℝ)*x) := Int.toNat_of_nonneg hlo
    have hkn : k < n+1 := by omega
    have hcast : (k:ℝ) = (round ((n:ℝ)*x):ℝ) := by exact_mod_cast hk
    refine mem_iUnion.2 ⟨⟨k,hkn⟩, ?_⟩
    change ((k:ℝ)/(n:ℝ)-r < x) ∧ (x < (k:ℝ)/(n:ℝ)+r)
    have hh : |(n:ℝ)*x-(k:ℝ)| < δ := by
      rw [hcast]
      exact hx.2
    obtain ⟨ha,hb⟩ := abs_lt.mp hh
    change (k:ℝ)/(n:ℝ)-δ/(n:ℝ) < x ∧ x < (k:ℝ)/(n:ℝ)+δ/(n:ℝ)
    rw [← sub_div, ← add_div, div_lt_iff₀ hnR, lt_div_iff₀ hnR]
    constructor <;> linarith [mul_comm (n:ℝ) x]
  rw [Measure.restrict_apply' measurableSet_Icc, inter_comm]
  calc
    _ ≤ volume (⋃ k, I k) := measure_mono hcover
    _ ≤ ∑ k, volume (I k) := measure_iUnion_fintype_le volume I
    _ = ENNReal.ofReal (((n:ℝ)+1)*(2*r)) := by
      have hvol (k : Fin (n+1)) : volume (I k) = ENNReal.ofReal (2*r) := by
        dsimp [I]
        rw [Real.volume_Ioo]
        congr 1
        ring
      simp only [hvol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast (n+1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        Nat.cast_add, Nat.cast_one]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      dsimp [r]
      rw [show ((n:ℝ)+1)*(2*(δ/(n:ℝ))) = (((n:ℝ)+1)*2*δ)/(n:ℝ) by ring]
      apply (div_le_iff₀ hnR).2
      have hnr : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      nlinarith [mul_nonneg (sub_nonneg.mpr hnr) hd]

#print axioms measure_grid_near_le

theorem two_mul_dist_le_abs_sine (y : ℝ) :
    2 * nearestIntDistance y ≤ |Real.sin (Real.pi*y)| := by
  let z : ℝ := y - (round y : ℝ)
  have hz : |z| ≤ 1/2 := abs_sub_round y
  have harg : 0 ≤ Real.pi * |z| := by positivity
  have hπ : Real.pi*|z| ≤ Real.pi/2 := by
    calc
      _ ≤ Real.pi*(1/2) := mul_le_mul_of_nonneg_left hz Real.pi_pos.le
      _ = _ := by ring
  have hlow := Real.mul_le_sin harg hπ
  have he : 2/Real.pi*(Real.pi*|z|) = 2*|z| := by field_simp [Real.pi_ne_zero]; ring
  rw [he] at hlow
  have hangle : Real.pi*y = Real.pi*z + (round y:ℝ)*Real.pi := by dsimp [z]; ring
  have hsign : |(-1:ℝ)^(round y)| = 1 := by
    rw [← Real.norm_eq_abs, norm_zpow, norm_neg, norm_one, one_zpow]
  rw [hangle, Real.sin_add_int_mul_pi, abs_mul, hsign, one_mul]
  change 2 * |z| ≤ |Real.sin (Real.pi*z)|
  by_cases h : 0 ≤ z
  · rw [abs_of_nonneg h] at hlow ⊢
    exact hlow.trans (le_abs_self _)
  · have hh : Real.pi*|z| = -(Real.pi*z) := by
      rw [abs_of_nonpos (le_of_not_ge h), mul_neg]
    rw [hh, Real.sin_neg] at hlow
    exact hlow.trans (neg_le_abs _)

noncomputable def sineTerm (s t : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (n:ℝ)^(-s) * |Real.sin (Real.pi*((n:ℝ)*x))| ^ (-t)

theorem sineTerm_nonneg (s t : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ sineTerm s t n x := by
  unfold sineTerm
  positivity

theorem sineTerm_measurable (s : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Measurable (sineTerm s t n) := by
  have hcont : Continuous fun x : ℝ => |Real.sin (Real.pi*((n:ℝ)*x))| := by fun_prop
  have hp := hcont.rpow_const (p := t) (fun _ => Or.inr ht.le)
  have he : sineTerm s t n = fun x =>
      (n:ℝ)^(-s) * (|Real.sin (Real.pi*((n:ℝ)*x))| ^ t)⁻¹ := by
    ext x
    rw [sineTerm, Real.rpow_neg (abs_nonneg _)]
  rw [he]
  exact measurable_const.mul hp.measurable.inv

/-- Individual upper tails of the generalized sine series on [0,1]. -/
theorem sineTerm_tail_le (s : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) (hn : 0 < n)
    (u : ℝ) (hu : 0 < u) :
    (volume.restrict (Icc (0:ℝ) 1)) {x | u < sineTerm s t n x}
      ≤ ENNReal.ofReal (2 * (n:ℝ)^(-s/t)) * ENNReal.ofReal (u^(-(1/t))) := by
  let a : ℝ := (n:ℝ)^(-s)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : 0 < a := Real.rpow_pos_of_pos hnR _
  let v : ℝ := (a/u)^(1/t)
  have hv : 0 < v := Real.rpow_pos_of_pos (div_pos ha hu) _
  have hset : {x | u < sineTerm s t n x} ⊆
      {x | nearestIntDistance ((n:ℝ)*x) < v/2} := by
    intro x hx
    let b := |Real.sin (Real.pi*((n:ℝ)*x))|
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
    have hdist := two_mul_dist_le_abs_sine ((n:ℝ)*x)
    change 2*nearestIntDistance ((n:ℝ)*x) ≤ b at hdist
    change nearestIntDistance ((n:ℝ)*x) < v/2
    linarith
  calc
    _ ≤ (volume.restrict (Icc (0:ℝ) 1))
        {x | nearestIntDistance ((n:ℝ)*x) < v/2} := measure_mono hset
    _ ≤ ENNReal.ofReal (4*(v/2)) := measure_grid_near_le n hn _ (by positivity)
    _ = _ := by
      have h : v = (n:ℝ)^(-s/t)*u^(-(1/t)) := by
        dsimp [v,a]
        rw [Real.div_rpow (Real.rpow_nonneg hnR.le _) hu.le,
          ← Real.rpow_mul hnR.le, Real.rpow_neg hu.le, div_eq_mul_inv]
        congr 2
        ring
      rw [h, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (n:ℝ)^(-s/t))]
      congr 1
      ring

#print axioms sineTerm_tail_le
end FlintHills
