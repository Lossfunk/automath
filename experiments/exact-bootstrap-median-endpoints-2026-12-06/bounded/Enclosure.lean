import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace BoundedMedian

/-- Upper endpoint deliberately uses floor+1 (even for exact division). -/
theorem round_ratio (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℚ) ≤ (a : ℚ) / b ∧
    (a : ℚ) / b ≤ ((a / b + 1 : ℕ) : ℚ) := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hb').2
    exact_mod_cast Nat.div_mul_le_self a b
  · apply (div_le_iff₀ hb').2
    have h := (Nat.lt_mul_div_succ a hb).le
    rw [mul_comm] at h
    exact_mod_cast h

theorem ratio_step (a b l u : ℕ) (hb : 0 < b) {x : ℚ}
    (hl : (l : ℚ) ≤ x) (hu : x ≤ u) :
    ((l*a/b : ℕ) : ℚ) ≤ x*a/b ∧ x*a/b ≤ ((u*a/b+1 : ℕ) : ℚ) := by
  have ha : (0 : ℚ) ≤ a := Nat.cast_nonneg a
  have hb' : (0 : ℚ) ≤ b := Nat.cast_nonneg b
  constructor
  · refine (round_ratio (l*a) b hb).1.trans ?_
    push_cast
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl ha) hb'
  · refine le_trans ?_ (round_ratio (u*a) b hb).2
    push_cast
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu ha) hb'

theorem product_step (s l u p q : ℕ) (hs : 0 < s) {x y : ℚ}
    (hl : (l : ℚ) ≤ x) (hu : x ≤ u) (hp : (p : ℚ) ≤ y) (hq : y ≤ q) :
    ((l*p/s : ℕ) : ℚ) ≤ x*y/s ∧ x*y/s ≤ ((u*q/s+1 : ℕ) : ℚ) := by
  have hx : 0 ≤ x := (Nat.cast_nonneg l).trans hl
  have hy : 0 ≤ y := (Nat.cast_nonneg p).trans hp
  constructor
  · refine (round_ratio (l*p) s hs).1.trans ?_
    push_cast
    exact div_le_div_of_nonneg_right (mul_le_mul hl hp (Nat.cast_nonneg p) hx)
      (Nat.cast_nonneg s)
  · refine le_trans ?_ (round_ratio (u*q) s hs).2
    push_cast
    exact div_le_div_of_nonneg_right (mul_le_mul hu hq hy (Nat.cast_nonneg u))
      (Nat.cast_nonneg s)

theorem interval_difference {l u p q x y : ℚ}
    (hl : l ≤ x) (hu : x ≤ u) (hp : p ≤ y) (hq : y ≤ q) (hxy : y ≤ x) :
    max 0 (l-q) ≤ x-y ∧ x-y ≤ u-p := by
  constructor
  · exact max_le (by linarith) (by linarith)
  · linarith

theorem normalizer_decision {lo hi zlo zhi w z : ℚ}
    (hl : lo ≤ w) (hh : w ≤ hi) (hz : zlo ≤ z) (hz' : z ≤ zhi)
    (hpos : 0 < z) (p : ℚ) (hp : 0 ≤ p) :
    (hi < p*zlo → w/z < p) ∧ (p*zhi ≤ lo → p ≤ w/z) := by
  constructor
  · intro h
    apply (div_lt_iff₀ hpos).2
    exact (hh.trans_lt h).trans_le (mul_le_mul_of_nonneg_left hz hp)
  · intro h
    apply (le_div_iff₀ hpos).2
    exact (mul_le_mul_of_nonneg_left hz' hp).trans (h.trans hl)

/-- Unnormalized binomial ratios to the right of floor((n+1)a/n) are at most one. -/
theorem right_ratio_bound (n k a : ℤ) (h : (n+1)*a ≤ (k+1)*n) :
    (n-k)*a ≤ (k+1)*(n-a) := by nlinarith

/-- Unnormalized ratios to the left of that mode are at most one. -/
theorem left_ratio_bound (n k a : ℤ) (h : k*n ≤ (n+1)*a) :
    k*(n-a) ≤ (n-k+1)*a := by nlinarith

/-- Constant factors in all 128-bit products are below 2^62. -/
theorem safe_u128 (a b : ℕ) (ha : a < 2^62) (hb : b < 2^62) : a*b+1 < 2^128 := by
  have h : a*b ≤ (2^62 : ℕ) * 2^62 := Nat.mul_le_mul ha.le hb.le
  omega

#print axioms round_ratio
#print axioms ratio_step
#print axioms product_step
#print axioms interval_difference
#print axioms normalizer_decision
#print axioms right_ratio_bound
#print axioms left_ratio_bound
#print axioms safe_u128

open scoped BigOperators

theorem sum_interval {ι : Type*} (F : Finset ι) (l u x : ι → ℚ)
    (hl : ∀ i ∈ F, l i ≤ x i) (hu : ∀ i ∈ F, x i ≤ u i) :
    (∑ i ∈ F, l i) ≤ (∑ i ∈ F, x i) ∧ (∑ i ∈ F, x i) ≤ (∑ i ∈ F, u i) :=
  ⟨Finset.sum_le_sum hl, Finset.sum_le_sum hu⟩

/-- Scaling at the mode cancels between the CDF numerator and normalizer. -/
theorem common_scale_normalizes (a b scale : ℚ) (hs : scale ≠ 0) :
    (scale*a)/(scale*b) = a/b := by
  rw [mul_div_mul_left _ _ hs]

/-- Composes the certificate with monotonicity of the exact CDF. -/
theorem bounded_first_crossing (f : ℤ → ℚ) (mono : Monotone f) (k : ℤ)
    {before after lo hi zL zU zBefore zAfter p : ℚ}
    (hp : 0 ≤ p) (hprev : f (k-1) = before/zBefore) (hnext : f k = after/zAfter)
    (hBefore : 0 < zBefore) (hAfter : 0 < zAfter)
    (hle : before ≤ hi) (hge : lo ≤ after) (hZL : zL ≤ zBefore) (hZU : zAfter ≤ zU)
    (under : hi < p*zL) (over : p*zU ≤ lo) :
    p ≤ f k ∧ ∀ y < k, f y < p := by
  constructor
  · rw [hnext]
    exact (normalizer_decision hge (le_refl after) (le_refl zAfter) hZU hAfter p hp).2 over
  · intro y hy
    have h : y ≤ k-1 := by omega
    refine (mono h).trans_lt ?_
    rw [hprev]
    exact (normalizer_decision (le_refl before) hle hZL (le_refl zBefore) hBefore p hp).1 under

/-- Static budget for the sum buffers, and the size of any single factor. -/
theorem scale_budget (n : ℕ) (hn : n ≤ 10000) :
    (n+2)*(2^48 : ℕ)+1 < 2^62 ∧ (n+1)*(n+1) < 2^62 := by
  have h1 := Nat.mul_le_mul_right (2^48) (show n+2 ≤ 10002 by omega)
  have h2 := Nat.mul_le_mul (show n+1 ≤ 10001 by omega) (show n+1 ≤ 10001 by omega)
  omega

#print axioms sum_interval
#print axioms common_scale_normalizes
#print axioms bounded_first_crossing
#print axioms scale_budget
end BoundedMedian
