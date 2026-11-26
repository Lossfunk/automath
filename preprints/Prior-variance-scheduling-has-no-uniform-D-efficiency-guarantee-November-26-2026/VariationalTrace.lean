import CenteredTrace
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CenteredTrace
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A representer for a functional realizes the variational resistance
in any positive semidefinite bilinear form. -/
theorem resistance_eq_representer_energy
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ) (y : V)
    (hs : ∀ x z, B x z = B z x) (hp : ∀ z, 0 ≤ B z z)
    (hr : ∀ z, B z y = L z) :
    sSup (Set.insert 0 (Set.range fun z : V => (L z)^2 / B z z)) = B y y := by
  have hLy : L y = B y y := (hr y).symm
  have ub (z : V) : (L z)^2 / B z z ≤ B y y := by
    by_cases hz : B z z = 0
    · simp [hz, hp]
    · have hzp : 0 < B z z := lt_of_le_of_ne (hp z) (Ne.symm hz)
      have h := hp (y - (L z / B z z) • z)
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul] at h
      rw [hs y z, hr z] at h
      rw [div_mul_cancel₀ _ hz,sub_self,mul_zero,sub_zero] at h
      rw [show L z ^ 2 / B z z = L z / B z z * L z by ring]
      linarith
  have hb0 : B y y ∈ upperBounds (Set.insert 0 (Set.range fun z : V => (L z)^2 / B z z)) := by
    intro x hx
    rcases hx with rfl | ⟨z, rfl⟩
    · exact hp y
    · exact ub z
  apply le_antisymm
  · apply csSup_le ⟨0,Set.mem_insert _ _⟩
    exact hb0
  · have h := le_csSup ⟨B y y,hb0⟩ (Set.mem_insert_of_mem 0 (Set.mem_range_self y))
    rw [hLy] at h
    by_cases hy : B y y = 0
    · simpa [hy] using h
    · simpa [pow_two, mul_div_cancel_right₀ _ hy] using h

#print axioms resistance_eq_representer_energy
end CenteredTrace
