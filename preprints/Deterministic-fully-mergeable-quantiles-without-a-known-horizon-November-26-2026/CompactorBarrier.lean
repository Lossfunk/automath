import WindowNecessity

open scoped BigOperators Topology
namespace CompatibleCompactor
open Finset

def packedCount (B : ℕ → ℕ) (H : ℕ) : ℝ := ∑ h ∈ range H, (B h : ℝ)
def packedMass (B : ℕ → ℕ) (H : ℕ) : ℝ := ∑ h ∈ range H, 2^h*(B h : ℝ)

/-- The exact-window and packed-state witness statements, together, exclude
logarithmic-squared storage at any accuracy threshold below one half. -/
theorem windows_exclude_log_square (B : ℕ → ℕ) (hB : ∀ h, 0 < B h)
    (hmon : Monotone B) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hwin : noBadWindow B δ) :
    ¬ ∃ C > 0, ∀ H : ℕ, 1 ≤ H →
         packedCount B H ≤ C*(1+Real.log (packedMass B H))^2 := by
  intro hcap
  have hBp (i : ℕ) : 0 < (B i:ℝ) := by exact_mod_cast hB i
  have hB1 (i : ℕ) : 1 ≤ (B i:ℝ) := by exact_mod_cast hB i
  have h0 {H : ℕ} (hH : 1 ≤ H) : 0 ∈ range H := mem_range.mpr (by omega)
  have hc (H : ℕ) (hH : 1 ≤ H) : 1 ≤ packedCount B H :=
    (hB1 0).trans (single_le_sum (fun i _ => (hBp i).le) (h0 hH))
  have hm1 (H : ℕ) (hH : 1 ≤ H) : 1 ≤ packedMass B H := by
    unfold packedMass
    calc
      1 ≤ (2:ℝ)^0*(B 0 : ℝ) := by simpa only [pow_zero,one_mul] using hB1 0
      _ ≤ _ := single_le_sum (fun i _ => mul_nonneg (by positivity) (hBp i).le) (h0 hH)
  have hm (H : ℕ) (_ : 1 ≤ H) : packedMass B H ≤ 2^H*packedCount B H := by
    unfold packedMass packedCount
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_right _ (hBp i).le
    exact pow_le_pow_right₀ (by norm_num) (mem_range.mp hi).le
  have hsing : Summable (fun i => 1/(B i:ℝ)) :=
    windows_force_summability B hB hmon hδ hδ1 hwin
  apply reciprocal_excludes_quadratic (fun i => (B i:ℝ)) hBp hsing
  exact packed_implies_quadratic _ _ hc (fun H hH => zero_lt_one.trans_le (hm1 H hH)) hm hcap hm1

#print axioms windows_exclude_log_square

theorem windows_exclude_eventual_log_square (B : ℕ → ℕ) (hB : ∀ h, 0 < B h)
    (hmon : Monotone B) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hwin : noBadWindow B δ) :
    ¬ ∃ C > 0, ∀ᶠ H : ℕ in Filter.atTop,
         packedCount B H ≤ C*(1+Real.log (packedMass B H))^2 := by
  rintro ⟨C,hC,hCev⟩
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hCev
  apply windows_exclude_log_square B hB hmon hδ hδ1 hwin
  refine ⟨max C (packedCount B N),hC.trans_le (le_max_left _ _),?_⟩
  intro H hH
  by_cases h : N ≤ H
  · exact (hN H h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have hS : packedCount B H ≤ packedCount B N := by
      unfold packedCount
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
    have hi : (1:ℝ) ≤ packedMass B H := by
      have hBN : (1:ℝ) ≤ B 0 := by exact_mod_cast hB 0
      unfold packedMass
      exact hBN.trans (by
        simpa only [pow_zero,one_mul] using
          (single_le_sum (fun i _ => show 0 ≤ (2:ℝ)^i*(B i:ℝ) by positivity)
          (mem_range.mpr (show 0 < H by omega))))
    have hL : 1 ≤ (1+Real.log (packedMass B H))^2 := by
      nlinarith [Real.log_nonneg hi, sq_nonneg (Real.log (packedMass B H))]
    have hmax : 0 ≤ max C (packedCount B N) := hC.le.trans (le_max_left _ _)
    exact (hS.trans (le_max_right _ _)).trans
      (by simpa using mul_le_mul_of_nonneg_left hL hmax)

#print axioms windows_exclude_eventual_log_square
end CompatibleCompactor
