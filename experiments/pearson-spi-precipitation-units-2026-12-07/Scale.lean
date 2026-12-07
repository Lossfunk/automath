import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

def isTrace (x : ℚ) : Prop := x < 1 / 2000

theorem unit_flip : ¬ isTrace (1 / 10) ∧ isTrace ((1 / 10 : ℚ) / 1000) := by
  norm_num [isTrace]

theorem scaled_threshold (x threshold scale : ℚ) (hs : 0 < scale) :
    scale * x < scale * threshold ↔ x < threshold :=
  mul_lt_mul_left hs

theorem zero_is_unit_invariant (x scale : ℚ) (hs : 0 < scale) :
    scale * x = 0 ↔ x = 0 := by
  simp [mul_eq_zero, ne_of_gt hs]

#print axioms unit_flip
#print axioms scaled_threshold
#print axioms zero_is_unit_invariant

-- Unbiased probability-weighted moments for four sorted samples.
def b0 (a b c d : ℚ) : ℚ := (a + b + c + d) / 4
def b1 (a b c d : ℚ) : ℚ := (0*a + b + 2*c + 3*d) / 12
def b2 (a b c d : ℚ) : ℚ := (0*a + 0*b + c + 3*d) / 12
def l2 (a b c d : ℚ) : ℚ := 2 * b1 a b c d - b0 a b c d
def l3 (a b c d : ℚ) : ℚ := 6 * b2 a b c d - 6 * b1 a b c d + b0 a b c d

theorem low_outlier_boundary (a b : ℚ) : l3 a b b b = -l2 a b b b := by
  unfold l3 l2 b0 b1 b2
  ring

theorem high_outlier_boundary (a b : ℚ) : l3 a a a b = l2 a a a b := by
  unfold l3 l2 b0 b1 b2
  ring

#print axioms low_outlier_boundary
#print axioms high_outlier_boundary
