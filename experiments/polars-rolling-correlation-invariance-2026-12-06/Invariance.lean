import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

theorem difference_affine (s b x y : ℝ) :
    (s*x+b) - (s*y+b) = s*(x-y) := by ring

theorem pair_cross_affine (sx sy bx byy x₁ x₂ y₁ y₂ : ℝ) :
    ((sx*x₁+bx)-(sx*x₂+bx))*((sy*y₁+byy)-(sy*y₂+byy)) =
      (sx*sy)*((x₁-x₂)*(y₁-y₂)) := by ring

theorem divide_roots_separately (c rx ry : ℝ) :
    c / (rx * ry) = c / rx / ry := (div_div c rx ry).symm

theorem positive_scale_cancels (c rx ry sx sy : ℝ) (hx : sx ≠ 0) (hy : sy ≠ 0) :
    (sx * sy * c) / ((sx * rx) * (sy * ry)) = c / (rx * ry) := by
  rw [show (sx * rx) * (sy * ry) = (sx * sy) * (rx * ry) by ring]
  exact mul_div_mul_left c (rx * ry) (mul_ne_zero hx hy)

#print axioms difference_affine
#print axioms pair_cross_affine
#print axioms divide_roots_separately
#print axioms positive_scale_cancels
