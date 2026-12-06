import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ExactTimestampMean

/-- A merge can retain the two integer limb sums independently. -/
theorem limb_merge (base a b c d : ℤ) :
    (base*a+b)+(base*c+d) = base*(a+c)+(b+d) := by ring

/-- Decompose the limb sums by the group count before reconstruction. -/
theorem reduced_numerator (base h l n : ℤ) :
    base*h+l =
      n*(base*(h/n)+l/n) + (base*(h%n)+l%n) := by
  have hh := Int.ediv_add_emod h n
  have hl := Int.ediv_add_emod l n
  calc
    _ = base*(n*(h/n)+h%n)+(n*(l/n)+l%n) := by rw [hh,hl]
    _ = _ := by ring

/-- The only mixed-limb division before finalization fits signed 64-bit. -/
theorem reduced_numerator_bound (n rH rL : ℤ)
    (hn : n ≤ 2^31) (hH : 0 ≤ rH ∧ rH < n) (hL : 0 ≤ rL ∧ rL < n) :
    0 ≤ (2^32 : ℤ)*rH+rL ∧ (2^32 : ℤ)*rH+rL < 2^63 := by
  constructor <;> omega

/-- Endpoint with floor rounding; the group agrees independent of merges. -/
theorem recombine_floor (base h l n : ℤ) (hn : n ≠ 0) :
    (base*h+l)/n = base*(h/n)+l/n+(base*(h%n)+l%n)/n := by
  conv_lhs => rw [reduced_numerator base h l n]
  rw [Int.mul_add_ediv_left _ _ hn]

#print axioms limb_merge
#print axioms reduced_numerator
#print axioms reduced_numerator_bound
#print axioms recombine_floor


theorem signed_limbs (t : ℤ) (h : -(2^63 : ℤ) ≤ t ∧ t < 2^63) :
    (-(2^31 : ℤ) ≤ t/(2^32 : ℤ) ∧ t/(2^32 : ℤ) < 2^31) ∧
    (0 ≤ t%(2^32 : ℤ) ∧ t%(2^32 : ℤ) < 2^32) := by
  have b : (0 : ℤ) < 2^32 := by decide
  have hm := Int.emod_lt_of_pos t b
  have hn := Int.emod_nonneg t b.ne'
  have ht := Int.ediv_add_emod t (2^32 : ℤ)
  constructor
  · omega
  · exact ⟨hn,hm⟩

theorem limb_sums_fit (n hi lo : ℤ) (hn : 0 ≤ n ∧ n ≤ 2^31)
    (hHi : -(2^31 : ℤ)*n ≤ hi ∧ hi ≤ (2^31-1)*n)
    (hLo : 0 ≤ lo ∧ lo ≤ (2^32-1)*n) :
    (-(2^63 : ℤ) ≤ hi ∧ hi < 2^63) ∧ (0 ≤ lo ∧ lo < 2^63) := by omega

theorem excluding_nat_preserves_mean_lower_bound (n z : ℤ) (hn : 0 < n)
    (h : (-(2^63 : ℤ)+1)*n ≤ z) : -(2^63 : ℤ) < z/n := by
  have hmod := Int.emod_lt_of_pos z hn
  have hsum := Int.ediv_add_emod z n
  by_contra! he
  have hs := mul_le_mul_of_nonneg_right he hn.le
  nlinarith

#print axioms signed_limbs
#print axioms limb_sums_fit
#print axioms excluding_nat_preserves_mean_lower_bound


theorem midpoint_test (n r : ℚ) (hn : 0 < n) :
    (r/n < 1/2 ↔ 2*r < n) ∧ (r/n = 1/2 ↔ 2*r = n) ∧ (1/2 < r/n ↔ n < 2*r) := by
  constructor
  · rw [div_lt_iff₀ hn]; constructor <;> intro h <;> linarith
  · constructor
    · rw [div_eq_iff hn.ne']; constructor <;> intro h <;> linarith
    · rw [lt_div_iff₀ hn]; constructor <;> intro h <;> linarith

theorem tie_comparison_fits (n r : ℤ) (hr : 0 ≤ r ∧ r < n) (hn : n ≤ 2^31) :
    0 ≤ 2*r ∧ 2*r < (2^63 : ℤ) := by omega

#print axioms midpoint_test
#print axioms tie_comparison_fits
end ExactTimestampMean
