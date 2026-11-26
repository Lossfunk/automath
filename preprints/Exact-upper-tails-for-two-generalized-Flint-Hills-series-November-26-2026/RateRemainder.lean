import SineInfiniteTail
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace FlintHills

theorem pseries_tail_bound {a : ℝ} (ha : 1 < a) {N : ℕ} (hN : 0 < N) :
    (∑' j : ℕ, ((j+N+1 : ℕ):ℝ)^(-a)) ≤ (N:ℝ)^(1-a)/(a-1) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hs0 : Summable (fun j : ℕ => (j:ℝ)^(-a)) := by
    convert (Real.summable_one_div_nat_rpow.mpr ha) using 1
    ext j
    rw [Real.rpow_neg (Nat.cast_nonneg _), one_div]
  have hs : Summable (fun j : ℕ => ((j+N+1 : ℕ):ℝ)^(-a)) := by
    simpa only [Nat.add_assoc] using
      (summable_nat_add_iff (f := fun j : ℕ => (j:ℝ)^(-a)) (N+1)).mpr hs0
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  filter_upwards with M
  have hant : AntitoneOn (fun x : ℝ => x^(-a)) (Icc (N:ℝ) ((N:ℝ)+M)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hn.trans_le hx.1) hxy (by linarith)
  have hsum := hant.sum_le_integral
  have hint : (∫ x in (N:ℝ)..((N:ℝ)+M), x^(-a)) =
      (((N:ℝ)+M)^(-a+1)-(N:ℝ)^(-a+1))/(-a+1) := by
    apply integral_rpow
    right
    constructor
    · linarith
    · rw [uIcc_of_le (le_add_of_nonneg_right (Nat.cast_nonneg _))]
      exact fun hx => (not_le_of_gt hn) hx.1
  rw [hint] at hsum
  have hsum' : (∑ j ∈ Finset.range M, ((j+N+1:ℕ):ℝ)^(-a)) ≤
      (((N:ℝ)+M)^(-a+1)-(N:ℝ)^(-a+1))/(-a+1) := by
    convert hsum using 1
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    rw [add_comm (j:ℝ), add_assoc]
  apply hsum'.trans
  rw [show -a+1 = -(a-1) by ring, div_neg]
  rw [← neg_div, neg_sub, show 1-a = -(a-1) by ring]
  exact div_le_div_of_nonneg_right
    (sub_le_self _ (Real.rpow_nonneg (by positivity) _)) (by linarith)

theorem sineRestConstant_rate {s t : ℝ} (ht : 1 < t) (hst : t < s) {N : ℕ} (hN : 0 < N) :
    sineRestConstant s t N ≤
      ((1/(1-1/t)) * (2/(s/t-1))) * (N:ℝ)^(1-s/t) := by
  have ht0 : 0 < t := by linarith
  have ha : 1 < s/t := (lt_div_iff₀ ht0).2 (by simpa using hst)
  have hs0 : Summable (fun j : ℕ => (j:ℝ)^(-(s/t))) := by
    convert (Real.summable_one_div_nat_rpow.mpr ha) using 1
    ext j
    rw [Real.rpow_neg (Nat.cast_nonneg _), one_div]
  have hs : Summable (fun j : ℕ => 2*((j+N+1 : ℕ):ℝ)^(-s/t)) := by
    rw [neg_div]
    simpa only [Nat.add_assoc] using
      ((summable_nat_add_iff (f := fun j : ℕ => (j:ℝ)^(-(s/t))) (N+1)).mpr hs0).mul_left 2
  simp only [sineRestConstant, sineTailMass]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs,
    ENNReal.toReal_ofReal (tsum_nonneg (fun _ => by positivity)), tsum_mul_left, neg_div]
  have hp : 0 ≤ (1/(1-1/t):ℝ) :=
    one_div_nonneg.mpr (sub_nonneg.mpr ((div_le_iff₀ ht0).2 (by simpa using ht.le)))
  have h := mul_le_mul_of_nonneg_left (pseries_tail_bound ha hN) (show (0:ℝ) ≤ 2 by norm_num)
  convert mul_le_mul_of_nonneg_left h hp using 1; ring

#print axioms pseries_tail_bound
#print axioms sineRestConstant_rate
end FlintHills
