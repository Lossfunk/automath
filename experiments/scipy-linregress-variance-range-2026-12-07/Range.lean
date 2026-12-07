import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Here a and b are the positive square roots of the two variances.
theorem split_root_equivalence (c a b : ℝ) :
    c / a / b = c / (a * b) := by
  rw [div_div]

-- Cauchy–Schwarz gives c ≤ a*b for the magnitude c of the covariance.
theorem split_root_upper_bound (c a b : ℝ) (ha : 0 < a) (hc : c ≤ a * b) :
    c / a ≤ b := by
  apply (div_le_iff₀ ha).2
  simpa [mul_comm] using hc

-- Choosing a ≤ b prevents an intermediate dip below both the input and
-- output magnitudes. This is a range statement in the real model.
theorem split_root_no_extra_underflow (c a b : ℝ)
    (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b) :
    min c (c / a / b) ≤ c / a := by
  by_cases hb : 1 ≤ b
  · apply le_trans (min_le_right _ _)
    apply (div_le_iff₀ (lt_of_lt_of_le ha hab)).2
    calc
      c / a = (c / a) * 1 := (mul_one _).symm
      _ ≤ (c / a) * b := mul_le_mul_of_nonneg_left hb (div_nonneg hc ha.le)
  · apply le_trans (min_le_left _ _)
    apply (le_div_iff₀ ha).2
    calc
      c * a ≤ c * 1 := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_le_of_lt hab (lt_of_not_ge hb))) hc
      _ = c := mul_one _

-- Product-safety guard: use an ordinary-range path only if its full
-- denominator product lies between the actual finite range endpoints.
theorem range_guard_safe (a b tiny big : ℝ) (hb : 0 < b)
    (lower : tiny / b ≤ a) (upper : a ≤ big / b) :
    tiny ≤ a * b ∧ a * b ≤ big :=
  ⟨(div_le_iff₀ hb).1 lower, (le_div_iff₀ hb).1 upper⟩

#print axioms split_root_equivalence
#print axioms split_root_upper_bound
#print axioms split_root_no_extra_underflow
#print axioms range_guard_safe

-- Rescaling each column by a positive constant scales its root and the
-- covariance consistently. The tested r value (hence its t statistic for a
-- fixed sample size) is invariant in exact arithmetic.
theorem independent_unit_invariance (c a b k l : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) :
    (c * (k * l)) / (a * k) / (b * l) = c / a / b := by
  rw [div_div, div_div]
  have h : (a * k) * (b * l) = (a * b) * (k * l) := by ring
  rw [h, mul_div_mul_right _ _ (mul_ne_zero hk hl)]

#print axioms independent_unit_invariance
