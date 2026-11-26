import VariationalTrace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
open scoped BigOperators Matrix
namespace CenteredTrace
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

noncomputable def averaging : Matrix ι ι ℝ :=
  Matrix.of (fun _ _ => (Fintype.card ι : ℝ)⁻¹)

omit [DecidableEq ι] in
lemma card_nonzero : (Fintype.card ι : ℝ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

omit [DecidableEq ι] [Nonempty ι] in
lemma averaging_mv (z : ι → ℝ) (i : ι) :
    (averaging *ᵥ z) i = (Fintype.card ι : ℝ)⁻¹ * (∑ j, z j) := by
  simp [averaging, Matrix.mulVec, dotProduct, Finset.mul_sum]

lemma averaging_one : (averaging *ᵥ (1 : ι → ℝ)) = 1 := by
  ext i
  rw [averaging_mv]
  simp [inv_mul_cancel₀, card_nonzero (ι:=ι)]

omit [DecidableEq ι] [Nonempty ι] in
lemma averaging_transpose : (averaging : Matrix ι ι ℝ)ᵀ = averaging := rfl

/-- For a symmetric graph Laplacian, strict positivity except on constants
is sufficient for invertibility after adding the projection on constants. -/
theorem shift_invertible (M : Matrix ι ι ℝ)
    (hz : ∀ z : ι → ℝ, z ⬝ᵥ (M *ᵥ z) = 0 → ∀ i j, z i = z j)
    (hpos : ∀ z : ι → ℝ, 0 ≤ z ⬝ᵥ (M *ᵥ z)) :
    IsUnit (M + averaging) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  have hxy : (M+averaging) *ᵥ (x-y) = 0 := by rw [mulVec_sub,h,sub_self]
  let z := x-y
  change (M+averaging) *ᵥ z = 0 at hxy
  have hzJ : z ⬝ᵥ (averaging *ᵥ z) =
      (Fintype.card ι : ℝ)⁻¹ * (∑ j, z j)^2 := by
    unfold dotProduct
    simp_rw [averaging_mv, ← Finset.sum_mul]
    ring
  have hzA : z ⬝ᵥ (M *ᵥ z) + (Fintype.card ι : ℝ)⁻¹ * (∑ j, z j)^2 = 0 := by
    have h' := congrArg (dotProduct z) hxy
    rwa [add_mulVec, dotProduct_add, hzJ, dotProduct_zero] at h'
  have hp : 0 < (Fintype.card ι : ℝ)⁻¹ := by positivity
  have hm0 : z ⬝ᵥ (M *ᵥ z) = 0 :=
    le_antisymm (by linarith [mul_nonneg hp.le (sq_nonneg (∑ j,z j))]) (hpos z)
  have hS : (∑ j,z j) = 0 := by
    by_contra h
    exact (ne_of_gt (mul_pos hp (sq_pos_of_ne_zero h)))
      (by linarith only [hm0,hzA])
  ext i
  have hi : (∑ j,z j) = (Fintype.card ι : ℝ) * z i := by
    have h : ∀ j, z j = z i := fun j => hz z hm0 j i
    simp [h]
  have hzi : z i = 0 := (mul_eq_zero.mp (hi.symm.trans hS)).resolve_left card_nonzero
  exact sub_eq_zero.mp hzi

#print axioms shift_invertible

noncomputable def centeredInverse (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (M + averaging)⁻¹ - averaging

lemma shift_mul_ones (M : Matrix ι ι ℝ) (hrow : ∀ i, ∑ j, M i j = 0) :
    (M+averaging) *ᵥ (1 : ι → ℝ) = 1 := by
  have h : M *ᵥ (1 : ι → ℝ) = 0 := by
    ext i
    simp [Matrix.mulVec, dotProduct, hrow]
  rw [add_mulVec,h,averaging_one,zero_add]

lemma shift_inv_mul_ones (M : Matrix ι ι ℝ) (hrow : ∀ i, ∑ j, M i j = 0)
    (hu : IsUnit (M+averaging)) : (M+averaging)⁻¹ *ᵥ (1 : ι → ℝ) = 1 := by
  conv_lhs => rw [← shift_mul_ones M hrow, mulVec_mulVec,
    nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det (M+averaging)).mp hu), one_mulVec]

lemma centered_inverse_rows (M : Matrix ι ι ℝ) (hrow : ∀ i, ∑ j, M i j = 0)
    (hu : IsUnit (M+averaging)) (i : ι) : ∑ j, centeredInverse M i j = 0 := by
  have hh : centeredInverse M *ᵥ (1 : ι → ℝ) = 0 := by
    rw [centeredInverse,sub_mulVec,shift_inv_mul_ones M hrow hu,averaging_one,sub_self]
  have h := congrFun hh i
  simpa [Matrix.mulVec,dotProduct] using h

lemma shift_inv_transpose (M : Matrix ι ι ℝ) (hs : Mᵀ = M) :
    ((M+averaging)⁻¹)ᵀ = (M+averaging)⁻¹ := by
  rw [transpose_nonsing_inv,transpose_add,hs,averaging_transpose]

def contrast (i j : ι) : ι → ℝ := Pi.single i 1 - Pi.single j 1

omit [Nonempty ι] in
lemma contrast_sum (i j : ι) : ∑ k, contrast i j k = 0 := by
  simp [contrast, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply]

omit [Nonempty ι] in
lemma contrast_dot (i j : ι) (z : ι → ℝ) :
    z ⬝ᵥ contrast i j = z i - z j := by
  rw [contrast,dotProduct_sub,dotProduct_single_one,dotProduct_single_one]

lemma shift_inv_contrast_centered (M : Matrix ι ι ℝ) (hrow : ∀ i, ∑ j, M i j = 0)
    (hu : IsUnit (M+averaging)) (hs : Mᵀ = M) (i j : ι) :
    ∑ k, ((M+averaging)⁻¹ *ᵥ contrast i j) k = 0 := by
  rw [← one_dotProduct, dotProduct_mulVec, ← mulVec_transpose,
    shift_inv_transpose M hs, shift_inv_mul_ones M hrow hu, one_dotProduct, contrast_sum]

lemma shift_inv_contrast_solves (M : Matrix ι ι ℝ) (hrow : ∀ i, ∑ j, M i j = 0)
    (hu : IsUnit (M+averaging)) (hs : Mᵀ = M) (i j : ι) :
    M *ᵥ ((M+averaging)⁻¹ *ᵥ contrast i j) = contrast i j := by
  let y := (M+averaging)⁻¹ *ᵥ contrast i j
  have hJ : averaging *ᵥ y = 0 := by
    ext k
    rw [averaging_mv,shift_inv_contrast_centered M hrow hu hs i j, mul_zero]
    rfl
  have hA : (M+averaging) *ᵥ y = contrast i j := by
    dsimp only [y]
    rw [mulVec_mulVec,mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (M+averaging)).mp hu),one_mulVec]
  rwa [add_mulVec,hJ,add_zero] at hA

#print axioms shift_inv_contrast_solves
end CenteredTrace
