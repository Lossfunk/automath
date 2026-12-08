import Sampling
import Mathlib.LinearAlgebra.Dual.Lemmas

open scoped BigOperators
open Matrix
namespace CommProbe

variable {F : Type*} [Field F]
variable {I R : Type*} [Fintype I] [Fintype R] [DecidableEq I]

theorem displacement_factor (d s : I → F) (U : Matrix I R F) (V : Matrix R I F) :
    displacement (diagonal d + U * V) s =
      ((Matrix.of fun i b => match b with
          | Sum.inl k => U i k
          | Sum.inr k => -s i * U i k) : Matrix I (R ⊕ R) F) *
      ((Matrix.of fun b j => match b with
          | Sum.inl k => V k j * s j
          | Sum.inr k => V k j) : Matrix (R ⊕ R) I F) := by
  ext i j
  have hdiag : diagonal d i j * (s j - s i) = 0 := by
    by_cases h : i = j
    · subst j; simp
    · simp [Matrix.diagonal_apply_ne _ h]
  simp only [displacement, add_apply, add_mul, hdiag, zero_add, Matrix.mul_apply,
    Fintype.sum_sum_type, Matrix.of_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

def image (K : Matrix I I F) : Submodule F (I → F) :=
  LinearMap.range K.mulVecLin

theorem image_dim_le (d s : I → F) (U : Matrix I R F) (V : Matrix R I F) :
    Module.finrank F (image (displacement (diagonal d + U * V) s)) ≤ 2 * Fintype.card R := by
  rw [image, displacement_factor, Matrix.mulVecLin_mul]
  apply le_trans (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))
  simpa [Module.finrank_pi, two_mul] using LinearMap.finrank_range_le
    (Matrix.mulVecLin
      ((Matrix.of fun i b => match b with
        | Sum.inl k => U i k
        | Sum.inr k => -s i * U i k) : Matrix I (R ⊕ R) F))

theorem bad_span_count (K : Matrix I I F) (c : I → ℕ) (hc : Function.Injective c)
    (W : Submodule F (I → F)) (hW : W < image K)
    (d : ℕ) (hd : ∀ i, c i ≤ d) (T : Finset F) : by classical exact
    (T.filter (fun t => K *ᵥ moment c t ∈ W)).card ≤ d := by
  classical
  have hex : ∃ j, K.col j ∉ W := by
    by_cases he : ∃ j, K.col j ∉ W
    · exact he
    have he := not_exists.mp he
    exfalso
    apply (not_le_of_gt hW)
    rw [image, Matrix.range_mulVecLin]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr (fun i => not_not.mp (he i)))
  obtain ⟨j, hj⟩ := hex
  obtain ⟨f, hf, hWf⟩ := W.exists_dual_map_eq_bot_of_nmem hj inferInstance
  have expr (t : F) : f (K *ᵥ moment c t) = ∑ i, f (K.col i) * moment c t i := by
    have he : K *ᵥ moment c t = ∑ i, moment c t i • K.col i := by
      ext s
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [he, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_comm]
  refine (Finset.card_le_card (t := T.filter
      (fun t => ∑ i, f (K.col i) * moment c t i = 0)) ?_).trans
    (bad_parameter_count c hc _ ⟨j, hf⟩ d hd T)
  intro t ht
  obtain ⟨htT, htW⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨htT, ?_⟩
  rw [← expr]
  have hm : f (K *ᵥ moment c t) ∈ W.map f := Submodule.mem_map_of_mem htW
  simpa [hWf] using hm

end CommProbe
