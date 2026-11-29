import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FractionalSplits
open Real
open scoped BigOperators

noncomputable def score (α p : ℝ) : ℝ := p * (log (1/p)) ^ α
noncomputable def leaf (α w a : ℝ) : ℝ := a * (log (w/a)) ^ α

lemma chord_bound {α L h : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hL : 0 < L) (hh : 0 ≤ h) (hhL : h ≤ L) :
    α * h * L^(α-1) ≤ L^α - (L-h)^α ∧
    L^α - (L-h)^α ≤ h * L^(α-1) := by
  let u : ℝ := (L-h)/L
  have hu : 0 ≤ u := div_nonneg (by linarith) hL.le
  have hu' : u ≤ 1 := (div_le_iff₀ hL).mpr (by linarith)
  have hmul : L*u = L-h := by dsimp [u]; field_simp
  have huE : u = 1-h/L := by dsimp [u]; field_simp
  have hupper := Real.self_le_rpow_of_le_one hu hu' hα'
  have hlower' := rpow_one_add_le_one_add_mul_self (s := -h/L)
    (by have := (div_le_one hL).mpr hhL; rw [neg_div]; linarith) hα hα'
  have hlower : u^α ≤ 1-α*(h/L) := by rw [huE]; rw [neg_div] at hlower'; convert hlower' using 1 <;> ring_nf
  have hexp : L^(α-1) = L^α / L := by rw [Real.rpow_sub hL,Real.rpow_one]
  rw [← hmul,Real.mul_rpow hL.le hu,hexp]
  constructor
  · have hn := mul_le_mul_of_nonneg_left hlower (Real.rpow_nonneg hL.le α)
    calc
      _ = L^α - L^α*(1-α*(h/L)) := by ring
      _ ≤ _ := sub_le_sub_left hn _
  · have hn := mul_le_mul_of_nonneg_left hupper (Real.rpow_nonneg hL.le α)
    calc
      _ ≤ L^α - L^α*u := sub_le_sub_left hn _
      _ = _ := by rw [huE]; ring

lemma log_inverse_mono {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    log (1/b) ≤ log (1/a) :=
  Real.log_le_log (one_div_pos.mpr (ha.trans_le hb)) (one_div_le_one_div_of_le ha hb)

lemma rare_side_atom {α τ p a w : ℝ}
    (hα : 0 < α) (hα' : α ≤ 1) (hτ : 0 < τ) (hτ' : τ < 1)
    (hp₀ : 0 ≤ p) (hpτ : p ≤ τ) (ha₀ : 0 ≤ a) (hap : a ≤ p)
    (haw : a ≤ w) (hw : w ≤ 1) :
    a*(log (1/p))^α - leaf α w a ≤
      a*(log (1/w))*(log (1/τ))^(α-1) := by
  by_cases ha : a = 0
  · simp [ha,leaf]
  have hap' : 0 < a := lt_of_le_of_ne ha₀ (Ne.symm ha)
  have hp : 0 < p := hap'.trans_le hap
  have hw₀ : 0 < w := hap'.trans_le haw
  have hLτ : 0 < log (1/τ) := Real.log_pos ((lt_div_iff₀ hτ).mpr (by simpa using hτ'))
  have hL := log_inverse_mono hp hpτ
  have hy : 0 ≤ log (w/a) := Real.log_nonneg ((le_div_iff₀ hap').mpr (by simpa using haw))
  have hwlog : 0 ≤ log (1/w) := Real.log_nonneg ((le_div_iff₀ hw₀).mpr (by simpa using hw))
  have hW := Real.log_le_log (div_pos hap' (mul_pos hw₀ hp))
    (show a/(w*p) ≤ 1/w by
      apply (div_le_div_iff₀ (mul_pos hw₀ hp) hw₀).mpr
      linarith only [mul_le_mul_of_nonneg_left hap hw₀.le])
  rw [Real.log_div ha (mul_ne_zero hw₀.ne' hp.ne'), Real.log_mul hw₀.ne' hp.ne',
    Real.log_div (by norm_num : (1:ℝ) ≠ 0) hw₀.ne', Real.log_one] at hW
  have hh : log (1/p) - log (w/a) ≤ log (1/w) := by
    rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) hp.ne',
      Real.log_div hw₀.ne' hap'.ne',
      Real.log_div (by norm_num : (1:ℝ) ≠ 0) hw₀.ne', Real.log_one]
    linarith
  by_cases hsmall : log (1/p) ≤ log (w/a)
  · have hh' := Real.rpow_le_rpow ((hLτ.le).trans hL) hsmall hα.le
    unfold leaf
    nlinarith only [mul_le_mul_of_nonneg_left hh' ha₀,
      mul_nonneg (mul_nonneg ha₀ hwlog) (Real.rpow_nonneg hLτ.le (α-1))]
  · have hc := (chord_bound hα.le hα' (hLτ.trans_le hL)
        (sub_nonneg.mpr (le_of_not_ge hsmall)) (by linarith : log (1/p)-log (w/a) ≤ log (1/p))).2
    rw [sub_sub_cancel] at hc
    have hpow := Real.rpow_le_rpow_of_exponent_nonpos hLτ hL (by linarith : α-1 ≤ 0)
    have hu := hc.trans ((mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (hLτ.le.trans hL) _)).trans
      (mul_le_mul_of_nonneg_left hpow hwlog))
    unfold leaf
    nlinarith only [mul_le_mul_of_nonneg_left hu ha₀]

/-- Discarding all labels of parent mass at most τ loses at most
the entropy of the split times log(1/τ)^(α-1). This holds for any
finite set of split sides, not just binary thresholds. -/
theorem rare_gain_tail {I J : Type*} [Fintype J] (R : Finset I)
    {α τ : ℝ} (hα : 0 < α) (hα' : α ≤ 1) (hτ : 0 < τ) (hτ' : τ < 1)
    (p : I → ℝ) (w : J → ℝ) (a : J → I → ℝ)
    (hp : ∀ i ∈ R, 0 ≤ p i ∧ p i ≤ τ)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1)
    (ha : ∀ j i, 0 ≤ a j i ∧ a j i ≤ p i ∧ a j i ≤ w j)
    (hp_sum : ∀ i ∈ R, ∑ j, a j i = p i)
    (hw_sum : ∀ j, ∑ i ∈ R, a j i ≤ w j) :
    ∑ i ∈ R, (score α (p i) - ∑ j, leaf α (w j) (a j i)) ≤
      (∑ j, w j * log (1/w j)) * (log (1/τ))^(α-1) := by
  classical
  have he (i : I) (hi : i ∈ R) :
      score α (p i) - ∑ j, leaf α (w j) (a j i) =
      ∑ j, (a j i * (log (1/p i))^α - leaf α (w j) (a j i)) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum i hi,score]
  calc
    _ = ∑ i ∈ R, ∑ j, (a j i * (log (1/p i))^α - leaf α (w j) (a j i)) :=
      Finset.sum_congr rfl he
    _ ≤ ∑ i ∈ R, ∑ j, a j i * log (1/w j) * (log (1/τ))^(α-1) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j _
      exact rare_side_atom hα hα' hτ hτ' (hp i hi).1 (hp i hi).2 (ha j i).1 (ha j i).2.1
        (ha j i).2.2 (hw j).2
    _ = ∑ j, (∑ i ∈ R, a j i) * log (1/w j) * (log (1/τ))^(α-1) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      have hj : 0 ≤ log (1/w j) := by
        by_cases hz : w j = 0
        · simp [hz]
        · exact Real.log_nonneg ((le_div_iff₀ (lt_of_le_of_ne (hw j).1 (Ne.symm hz))).mpr
            (by simpa using (hw j).2))
      have hτlog : 0 ≤ log (1/τ) :=
        Real.log_nonneg ((le_div_iff₀ hτ).mpr (by simpa using hτ'.le))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw_sum j) hj)
        (Real.rpow_nonneg hτlog _)

#print axioms rare_gain_tail
end FractionalSplits
