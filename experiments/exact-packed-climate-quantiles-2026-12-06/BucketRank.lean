import Lean

/-- Prefix counts at a bucket, and prefix counts relative to that bucket. -/
def crosses (below through rank : Nat) : Prop :=
  below ≤ rank ∧ rank < through

theorem refine_rank (prior insideLo insideHi rank : Nat) (h : prior ≤ rank) :
    crosses (prior + insideLo) (prior + insideHi) rank ↔
    crosses insideLo insideHi (rank - prior) := by
  unfold crosses
  omega

theorem different_buckets_cannot_both_win (a b c d rank : Nat) (h : b ≤ c) :
    ¬ (crosses a b rank ∧ crosses c d rank) := by
  unfold crosses
  omega

theorem merge_ranks (a b c d : Nat) :
    (a + b) + (c + d) = (a + c) + (b + d) := by omega

theorem reconstruct_word (x : Nat) (hx : x < 65536) :
    256 * (x / 256) + x % 256 = x ∧ x / 256 < 256 := by omega

theorem packed_order (x y : Int) (h : x ≤ y) (m b : Int) (hm : 0 ≤ m) :
    x*m+b ≤ y*m+b :=
  Int.add_le_add_right (Int.mul_le_mul_of_nonneg_right h hm) b

#print axioms refine_rank
#print axioms different_buckets_cannot_both_win
#print axioms merge_ranks
#print axioms reconstruct_word
#print axioms packed_order
