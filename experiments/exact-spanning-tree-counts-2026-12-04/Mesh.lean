import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

open Matrix
open scoped BigOperators

namespace Mesh

variable {t c : Type*} [Fintype t] [DecidableEq t] [Fintype c] [DecidableEq c]

theorem swap_product (A : Matrix t c ℤ) (B : Matrix c t ℤ) :
    (1 + A * B).det = (1 + B * A).det := by
  have h := Matrix.det_mul_comm
    (fromBlocks (1 : Matrix t t ℤ) A (-B) (1 : Matrix c c ℤ))
    (fromBlocks (1 : Matrix t t ℤ) (0 : Matrix t c ℤ) B (1 : Matrix c c ℤ))
  rw [add_comm (1 : Matrix c c ℤ)]
  simpa [fromBlocks_multiply, Matrix.det_fromBlocks_zero₂₁, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg,
    Matrix.neg_mul] using h

/-- Algebraic equality of the two count matrices in grounded tree coordinates.
T is the grounded tree incidence, and T * X is the grounded chord incidence.
The caller supplies the unimodular determinant of T. -/
theorem grounded_eq_mesh (T : Matrix t t ℤ) (X : Matrix t c ℤ)
    (hT : T.det = 1 ∨ T.det = -1) :
    (T * Tᵀ + (T * X) * (T * X)ᵀ).det = (1 + Xᵀ * X).det := by
  have hfactor :
      T * Tᵀ + (T * X) * (T * X)ᵀ = T * (1 + X * Xᵀ) * Tᵀ := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hfactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    swap_product X Xᵀ]
  rcases hT with h | h <;> simp [h]

set_option linter.unusedSectionVars false
def sqDist (u v : t → ℤ) : ℤ := ∑ i, (u i - v i)^2

/-- In rooted tree edge coordinates, squared differences of path indicators
are tree distances. Four such distances give the entry without storing the path. -/
theorem four_distances (u v x y : t → ℤ) :
    2 * (∑ i, (u i-v i) * (x i-y i)) =
      sqDist u y + sqDist v x - sqDist u x - sqDist v y := by
  unfold sqDist
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem bit_square_eq_abs (a b : ℤ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (a-b)^2 = |a-b| := by
  rcases ha with h | h <;> rcases hb with k | k <;> simp [h,k]

end Mesh
#print axioms Mesh.grounded_eq_mesh
#print axioms Mesh.four_distances
#print axioms Mesh.bit_square_eq_abs
