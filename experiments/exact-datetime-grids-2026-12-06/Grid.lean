import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-- Integer interpolation can split a large product into a step and
a small remainder product, without changing the floor. -/
theorem split_exact (d n i : Nat) (hn : 0 < n) :
    i * d / n = i * (d/n) + (i * (d%n))/n := by
  have h : i * d = n * (i * (d/n)) + i * (d%n) := calc
    i * d = i * (n * (d/n) + d%n) := by rw [Nat.div_add_mod]
    _ = _ := by ring
  rw [h, Nat.mul_add_div hn]

/-- Products and their sum used for an offset lie within the span. -/
theorem offset_bounded (d n i : Nat) (hn : 0 < n) (hi : i ≤ n) :
    i * (d/n) + (i*(d%n))/n ≤ d := by
  rw [← split_exact d n i hn]
  calc
    i*d/n ≤ n*d/n := Nat.div_le_div_right (Nat.mul_le_mul_right d hi)
    _ = d := Nat.mul_div_cancel_left d hn

theorem endpoints_exact (span n : Nat) (h : 0 < n) :
    0*span/n = 0 ∧ n*span/n = span := by
  simp [Nat.mul_div_cancel_left span h]

/-- Descending uses the reverse of the ascending grid, including floor
semantics for negative offsets. Both expressions interpolate the same endpoints. -/
theorem reverse_index (a b n i : Int) (hn : 0 < n) :
    b + i*(a-b)/n = a + (n-i)*(b-a)/n := by
  have he : (n-i)*(b-a) = i*(a-b) + n*(b-a) := by ring
  rw [he, Int.add_mul_ediv_left _ _ (by omega)]
  ring

/-- Integer-origin translation changes only the origin, not fractional rounding. -/
theorem origin_shift (a b c n i : Int) :
    (a+c) + i*((b+c)-(a+c))/n = (a + i*(b-a)/n)+c := by
  have he : (b+c)-(a+c) = b-a := by omega
  rw [he]
  omega

#print axioms split_exact
#print axioms offset_bounded
#print axioms endpoints_exact
#print axioms reverse_index
#print axioms origin_shift

/-- The guarded remainder product is safe at every grid point. -/
theorem remainder_product_fits (i n r limit : Nat) (hi : i ≤ n)
    (h : n*r ≤ limit) : i*r ≤ limit := (Nat.mul_le_mul_right r hi).trans h

/-- Converting a bounded offset back to a signed tick never leaves the interval. -/
theorem tick_in_interval (lo hi offset : Int) (h0 : 0 ≤ offset)
    (h1 : offset ≤ hi-lo) : lo ≤ lo+offset ∧ lo+offset ≤ hi := by omega

#print axioms remainder_product_fits
#print axioms tick_in_interval
