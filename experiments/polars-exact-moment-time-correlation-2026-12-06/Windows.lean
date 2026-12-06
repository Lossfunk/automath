import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/- The closed right endpoint and strict left endpoint cover all peers;
   sortedness makes both pointer predicates initial segments. -/
theorem lo_prefix {t : Nat → Int} (hs : Monotone t) (a w : Int)
    {i j : Nat} (hij : i ≤ j) (h : t j ≤ a - w) : t i ≤ a - w :=
  le_trans (hs hij) h

theorem hi_prefix {t : Nat → Int} (hs : Monotone t) (a : Int)
    {i j : Nat} (hij : i ≤ j) (h : t j ≤ a) : t i ≤ a :=
  le_trans (hs hij) h

theorem membership_by_two_cuts {t : Nat → Int} {a w : Int} {i l r : Nat}
    (hl : (i < l ↔ t i ≤ a - w)) (hr : (i < r ↔ t i ≤ a)) :
    (l ≤ i ∧ i < r) ↔ a - w < t i ∧ t i ≤ a := by
  rw [← not_lt, hl, not_le, hr]

open scoped BigOperators
theorem moments_disjoint_sum {ι : Type*} [DecidableEq ι] (g : ι → Int)
    (a b : Finset ι) (h : Disjoint a b) :
    (∑ i ∈ a ∪ b, g i) = (∑ i ∈ a, g i) + ∑ i ∈ b, g i :=
  Finset.sum_union h

/- Cancellation in the pair-difference (equivalently centered Pearson)
   numerator is exact before the final conversion to floating point. -/
theorem affine_numerator (n x y p a b : Int) :
    n * (p + a*y + b*x + n*a*b) - (x+n*a)*(y+n*b) = n*p-x*y := by ring

theorem moment_machine_bound (n bound : Int)
    (h : n * bound < 2^63)
    (s : Int) (hl : -(n * bound) ≤ s) (hu : s ≤ n * bound) :
    -(2^63 : Int) < s ∧ s < (2^63 : Int) := by omega

#print axioms lo_prefix
#print axioms hi_prefix
#print axioms membership_by_two_cuts
#print axioms moments_disjoint_sum
#print axioms affine_numerator
#print axioms moment_machine_bound
