import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Matrix
open scoped BigOperators
namespace Series

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- One pivot of exact elimination, with determinant multiplier retained. -/
theorem single_pivot (d : ℚ) (hd : d ≠ 0) (b : Matrix Unit n ℚ)
    (c : Matrix n Unit ℚ) (D : Matrix n n ℚ) :
    (fromBlocks (diagonal (fun _ : Unit => d)) b c D).det =
      d * (D - c * (d⁻¹ • b)).det := by
  let P : Matrix Unit Unit ℚ := diagonal (fun _ => d)
  let R : Matrix (Unit ⊕ n) (Unit ⊕ n) ℚ := fromBlocks 1 (-(d⁻¹ • b)) 0 1
  have hR : R.det = 1 := by simp [R, Matrix.det_fromBlocks_zero₂₁]
  have hcancel : P * (-(d⁻¹ • b)) + b = 0 := by
    ext i j
    cases i
    simp [P, Matrix.diagonal_mul, hd]
  have hmul : fromBlocks P b c D * R =
      fromBlocks P 0 c (D - c * (d⁻¹ • b)) := by
    simp only [R, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
      add_zero, hcancel]
    rw [Matrix.mul_neg, neg_add_eq_sub]
  have h := congrArg Matrix.det hmul
  simpa [P, Matrix.det_mul, hR, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal] using h

theorem degree_two_diagonal (a b s : ℚ) (h : a + b ≠ 0) :
    s + a - a*a/(a+b) = s + a*b/(a+b) := by
  field_simp
  ring

theorem degree_two_off_diagonal (a b w : ℚ) :
    -w - ((-a)*(-b))/(a+b) = -(w + a*b/(a+b)) := by
  simp
  ring

theorem clear_rows (a : n → ℚ) (M : Matrix n n ℚ) :
    (diagonal a * M).det = (∏ i, a i) * M.det := by
  rw [Matrix.det_mul, Matrix.det_diagonal]

end Series
#print axioms Series.single_pivot
#print axioms Series.degree_two_diagonal
#print axioms Series.degree_two_off_diagonal
#print axioms Series.clear_rows
