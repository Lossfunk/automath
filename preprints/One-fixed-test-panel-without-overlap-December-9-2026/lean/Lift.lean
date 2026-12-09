import Clip
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt

open scoped BigOperators
open Set
namespace RiskModulus
noncomputable section
variable {I : Type*} [Fintype I]

def scaledMask (p q : I → ℝ) (s : ℝ) : I → ℝ :=
  fun i => if q i = 0 then 1 else min 1 (s * (p i / q i))

def supported (p q : I → ℝ) (i : I) : ℝ :=
  if 0 < p i ∧ 0 < q i then 1 else 0

theorem modulus_at_any_budget (p q : I → ℝ) (r : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hr : 0 < r) (hcap : r < energy q (supported p q)) :
    ∃ c > 0, energy q (mask p q c) = r := by
  let T := 1 + ∑ i, q i / p i
  have hT : 0 < T := by
    have h := Finset.sum_nonneg (s := (Finset.univ : Finset I))
      (fun i _ => div_nonneg (hq i) (hp i))
    dsimp [T]; linarith
  have h0 : energy q (scaledMask p q 0) = 0 := by
    unfold energy
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : q i = 0 <;> simp [scaledMask, h]
  have hu : energy q (scaledMask p q T) = energy q (supported p q) := by
    unfold energy
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : q i = 0
    · simp [hi]
    · have hqi : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hi)
      by_cases hj : p i = 0
      · simp [scaledMask, supported, hi, hj]
      · have hpi : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hj)
        have hz : q i / p i ≤ T := by
          have H := Finset.single_le_sum (s := (Finset.univ : Finset I))
            (fun j _ => div_nonneg (hq j) (hp j)) (Finset.mem_univ i)
          dsimp [T]; linarith
        have ht : 1 ≤ T * (p i / q i) := by
          calc
            1 = (q i / p i) * (p i / q i) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_right hz (div_nonneg (hp i) (hq i))
        simp [scaledMask, supported, hi, hpi, hqi, min_eq_left ht]
  have hC : Continuous (fun s => energy q (scaledMask p q s)) := by
    unfold energy
    apply continuous_finset_sum
    intro i _
    by_cases hi : q i = 0
    · simp [hi]; exact continuous_const
    · simp only [scaledMask, if_neg hi]
      exact continuous_const.mul ((continuous_const.min (continuous_id.mul continuous_const)).pow _)
  have him : r ∈ (fun s => energy q (scaledMask p q s)) '' Icc 0 T := by
    apply intermediate_value_Icc hT.le hC.continuousOn
    rw [h0, hu]
    exact ⟨hr.le,hcap.le⟩
  obtain ⟨s, hs, he⟩ := him
  change energy q (scaledMask p q s) = r at he
  have hpos : 0 < s := by
    by_contra! hn
    have hz : s = 0 := le_antisymm hn hs.1
    rw [hz, h0] at he
    linarith
  refine ⟨s⁻¹, inv_pos.mpr hpos, ?_⟩
  have heq : mask p q s⁻¹ = scaledMask p q s := by
    funext i
    by_cases hi : q i = 0
    · simp [mask, scaledMask, hi]
    · simp only [mask, scaledMask, if_neg hi]
      congr 1
      field_simp <;> ring
  rw [heq,he]

def avg {J : Type*} [Fintype J] (a f : J → ℝ) : ℝ := ∑ j, a j * f j

/-- A one-sided test bound under a likelihood ratio L. No nonzero per-item
reference allocation is needed; positivity merely applies to the likelihood. -/
theorem event_gap_entropy {J : Type*} [Fintype J] (a L h : J → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hn : ∑ j, a j = 1)
    (hL : ∀ j, 0 < L j) (hE : avg a L = 1) (hh : box h) :
    avg a h - avg a (fun j => L j * h j) ≤
      12 * avg a (fun j => -Real.log (L j)) + 1/12 := by
  have hmass : (∑ j, a j * (L j - 1)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_one]
    rw [show (∑ j, a j * L j) = 1 from hE, hn, sub_self]
  have hpoint (j : J) :
      (1 - L j) * h j ≤ 12 * (L j - 1 - Real.log (L j)) + (L j + 1)/24 := by
    let s := Real.sqrt (L j)
    have hsq : s^2 = L j := Real.sq_sqrt (hL j).le
    have hs : 0 < s := Real.sqrt_pos.2 (hL j)
    have hlog : Real.log (L j) ≤ 2 * (s - 1) := by
      rw [← hsq, Real.log_pow]
      norm_num
      linarith [Real.log_le_sub_one_of_pos hs]
    have hdist : (s - 1)^2 ≤ L j - 1 - Real.log (L j) := by nlinarith
    have hfac : (s + 1)^2 ≤ 2 * (L j + 1) := by nlinarith [sq_nonneg (s - 1)]
    have hmid : (1 - L j) * h j ≤ 12*(s - 1)^2 + (s + 1)^2/48 := by
      by_cases H : 1 ≤ L j
      · have hmul := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr H) (hh j).1
        linarith [sq_nonneg (s - 1), sq_nonneg (s + 1)]
      · have hm := mul_le_mul_of_nonneg_left (hh j).2 (sub_nonneg.mpr (le_of_not_ge H))
        nlinarith [sq_nonneg (24*(s-1) + (s+1))]
    linarith
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset J))
    (fun j _ => mul_le_mul_of_nonneg_left (hpoint j) (ha j))
  have he1 : (∑ j, a j * ((1 - L j) * h j)) =
      avg a h - avg a (fun j => L j * h j) := by
    unfold avg
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have he2 : (∑ j, a j * (12 * (L j - 1 - Real.log (L j)) + (L j + 1) / 24)) =
      12 * avg a (fun j => -Real.log (L j)) + 1/12 := by
    have heq : (∑ j, a j * (12 * (L j - 1 - Real.log (L j)) + (L j + 1) / 24)) =
      12 * (∑ j, a j * (L j - 1)) + 12 * avg a (fun j => -Real.log (L j)) +
        ((avg a L) + ∑ j, a j)/24 := by
      unfold avg
      rw [div_eq_mul_inv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq, hmass,hE,hn]
    ring
  rwa [he1, he2] at H

end
end RiskModulus
