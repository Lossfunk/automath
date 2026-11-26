import FisherTrace

open scoped BigOperators Matrix
namespace CenteredTrace
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The shifted inverse minus the averaging projection is inverse Fisher
information on the sum-zero subspace, and acts as zero on constants. -/
theorem centeredInverse_spec (M : Matrix ι ι ℝ)
    (hrow : ∀ i, ∑ j, M i j = 0) (hs : Mᵀ = M)
    (hpos : ∀ z : ι → ℝ, 0 ≤ z ⬝ᵥ (M *ᵥ z))
    (hz : ∀ z : ι → ℝ, z ⬝ᵥ (M *ᵥ z) = 0 → ∀ i j, z i = z j) :
    M * centeredInverse M = 1 - averaging ∧
      centeredInverse M *ᵥ (1 : ι → ℝ) = 0 ∧
      ∀ z : ι → ℝ, (∑ i,z i) = 0 →
        (∑ i,(centeredInverse M *ᵥ z) i) = 0 ∧ M *ᵥ (centeredInverse M *ᵥ z) = z := by
  let Q := (M+averaging)⁻¹
  have hu := shift_invertible M hz hpos
  have hQsymm : Qᵀ = Q := shift_inv_transpose M hs
  have hQr (i : ι) : ∑ j, Q i j = 1 := by
    have h := congrFun (shift_inv_mul_ones M hrow hu) i
    simpa [Matrix.mulVec,dotProduct,Q] using h
  have hQc (i : ι) : ∑ j, Q j i = 1 := by
    have h : ∀ j, Q j i = Q i j := fun j => congrFun (congrFun hQsymm i) j
    simpa only [h] using hQr i
  have hJQ : averaging * Q = averaging := by
    ext i j
    change (∑ k, (Fintype.card ι : ℝ)⁻¹ * Q k j) = (Fintype.card ι : ℝ)⁻¹
    rw [← Finset.mul_sum,hQc,mul_one]
  have hMJ : M * averaging = 0 := by
    ext i j
    change (∑ k, M i k * (Fintype.card ι : ℝ)⁻¹) = 0
    rw [← Finset.sum_mul,hrow,zero_mul]
  have hAQ : (M+averaging)*Q = 1 :=
    mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (M+averaging)).mp hu)
  rw [add_mul,hJQ] at hAQ
  have hM : M * centeredInverse M = 1 - averaging := by
    change M*(Q-averaging) = _
    rw [mul_sub,hMJ,sub_zero]
    exact eq_sub_of_add_eq hAQ
  have hJ (z : ι → ℝ) (hz : (∑ i,z i) = 0) : averaging *ᵥ z = 0 := by
    ext i
    rw [averaging_mv,hz,mul_zero]
    rfl
  have hcenter : (centeredInverse M)ᵀ = centeredInverse M := by
    change (Q-averaging)ᵀ = Q-averaging
    rw [transpose_sub,hQsymm,averaging_transpose]
  have hzero : centeredInverse M *ᵥ (1 : ι → ℝ) = 0 := by
    rw [centeredInverse,sub_mulVec,shift_inv_mul_ones M hrow hu,averaging_one,sub_self]
  refine ⟨hM,hzero,fun z hsum => ⟨?_,?_⟩⟩
  · rw [← one_dotProduct,dotProduct_mulVec,← mulVec_transpose,hcenter,hzero,zero_dotProduct]
  · rw [mulVec_mulVec,hM,sub_mulVec,one_mulVec,hJ z hsum,sub_zero]

#print axioms centeredInverse_spec
end CenteredTrace
