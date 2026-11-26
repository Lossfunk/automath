import ShiftedLaplacian

open scoped BigOperators Matrix
namespace CenteredTrace
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

noncomputable def matrixForm (M : Matrix ι ι ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun z w => z ⬝ᵥ (M *ᵥ w))
    (fun z z' w => add_dotProduct z z' _)
    (fun c z w => smul_dotProduct c z _)
    (fun z w w' => by dsimp only; rw [mulVec_add,dotProduct_add])
    (fun c z w => by dsimp only; rw [mulVec_smul,dotProduct_smul])

omit [DecidableEq ι] [Nonempty ι] in
lemma matrixForm_apply (M : Matrix ι ι ℝ) (z w : ι → ℝ) :
    matrixForm M z w = z ⬝ᵥ (M *ᵥ w) := rfl

noncomputable def contrastForm (i j : ι) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun z := z i - z j
  map_add' z w := by simp only [Pi.add_apply]; ring
  map_smul' c z := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [DecidableEq ι] [Nonempty ι] in
lemma matrixForm_symm (M : Matrix ι ι ℝ) (hs : Mᵀ = M) (z w : ι → ℝ) :
    matrixForm M z w = matrixForm M w z := by
  simp only [matrixForm_apply]
  calc
    z ⬝ᵥ (M *ᵥ w) = (z ᵥ* M) ⬝ᵥ w := dotProduct_mulVec _ _ _
    _ = (M *ᵥ z) ⬝ᵥ w := by rw [← mulVec_transpose,hs]
    _ = w ⬝ᵥ (M *ᵥ z) := dotProduct_comm _ _

theorem resistance_eq_centeredInverse (M : Matrix ι ι ℝ)
    (hrow : ∀ i, ∑ j, M i j = 0) (hs : Mᵀ = M)
    (hpos : ∀ z : ι → ℝ, 0 ≤ z ⬝ᵥ (M *ᵥ z))
    (hz : ∀ z : ι → ℝ, z ⬝ᵥ (M *ᵥ z) = 0 → ∀ i j, z i = z j)
    (i j : ι) :
    sSup (Set.insert 0 (Set.range fun z : ι → ℝ => (z i-z j)^2/(z ⬝ᵥ (M *ᵥ z)))) =
      centeredInverse M i i + centeredInverse M j j -
        centeredInverse M i j - centeredInverse M j i := by
  let y := (M+averaging)⁻¹ *ᵥ contrast i j
  have hu := shift_invertible M hz hpos
  have hy : M *ᵥ y = contrast i j := shift_inv_contrast_solves M hrow hu hs i j
  have hr (z : ι → ℝ) : matrixForm M z y = contrastForm i j z := by
    rw [matrixForm_apply,hy,contrast_dot]
    rfl
  have he := resistance_eq_representer_energy (matrixForm M) (contrastForm i j) y
      (matrixForm_symm M hs) (fun z => by rw [matrixForm_apply]; exact hpos z) hr
  change sSup (Set.insert 0 (Set.range fun z : ι → ℝ => (z i-z j)^2/(z ⬝ᵥ (M *ᵥ z)))) =
    matrixForm M y y at he
  rw [he,hr y]
  change y i-y j = _
  dsimp only [y]
  rw [contrast,mulVec_sub,mulVec_single_one,mulVec_single_one]
  simp only [Pi.sub_apply,transpose_apply,centeredInverse,Matrix.sub_apply,averaging,Matrix.of_apply]
  ring

theorem trace_eq_resistance (M : Matrix ι ι ℝ)
    (hrow : ∀ i, ∑ j, M i j = 0) (hs : Mᵀ = M)
    (hpos : ∀ z : ι → ℝ, 0 ≤ z ⬝ᵥ (M *ᵥ z))
    (hz : ∀ z : ι → ℝ, z ⬝ᵥ (M *ᵥ z) = 0 → ∀ i j, z i = z j) :
    (centeredInverse M).trace =
      (∑ i, ∑ j, sSup (Set.insert 0 (Set.range fun z : ι → ℝ =>
        (z i-z j)^2/(z ⬝ᵥ (M *ᵥ z))))) / (2 * (Fintype.card ι : ℝ)) := by
  simp_rw [resistance_eq_centeredInverse M hrow hs hpos hz]
  exact trace_eq_pair_average _ (centered_inverse_rows M hrow (shift_invertible M hz hpos))

#print axioms trace_eq_resistance
end CenteredTrace
