import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Int

namespace TiedRanksEncoding

/-- At a fixed sample size, removing a common rank offset and scaling by a
positive common divisor do not change which allocations lie below a cutoff. -/
theorem fixed_size_order (k a g s t : ℤ) (hg : 0 < g) :
    k*a + g*s ≤ k*a + g*t ↔ s ≤ t := by
  rw [add_le_add_iff_left, Int.mul_le_mul_left hg]

/-- Passing to the smaller group replaces its score by the pooled total minus
the original team's score, so inclusive tails exchange. -/
theorem complement_order (total s cutoff : ℤ) :
    total - s ≤ total - cutoff ↔ cutoff ≤ s := by omega

#print axioms fixed_size_order
#print axioms complement_order
end TiedRanksEncoding
