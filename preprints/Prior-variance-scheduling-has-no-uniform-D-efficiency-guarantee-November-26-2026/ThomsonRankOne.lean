import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace ThomsonRankOne
variable {E V : Type*} [Fintype E]

/-- A flow is feasible if it represents the given linear observation, tested
against every potential. This definition also works for general rank-one directions. -/
def Feasible (a : E → V → ℝ) (L : V → ℝ) (f : E → ℝ) : Prop :=
  ∀ z, ∑ e, f e * a e z = L z

noncomputable def flowEnergy (c f : E → ℝ) : ℝ := ∑ e, (f e)^2 / c e

/-- Thomson's principle in finite rank-one coordinates. The provided
representer has a minimizing feasible flow, with its exact energy. -/
theorem minimum_flow (a : E → V → ℝ) (L : V → ℝ) (c : E → ℝ)
    (hc : ∀ e, 0 < c e) (y : V) (h : ∀ z, ∑ e, c e * a e y * a e z = L z) :
    ∃ f₀, Feasible a L f₀ ∧ flowEnergy c f₀ = L y ∧
      ∀ f, Feasible a L f → L y ≤ flowEnergy c f := by
  let f₀ : E → ℝ := fun e => c e * a e y
  refine ⟨f₀,h,?_,?_⟩
  · unfold flowEnergy
    rw [← h y]
    apply Finset.sum_congr rfl
    intro e he
    dsimp [f₀]
    field_simp [(hc e).ne']
    ring
  · intro f hf
    have hh := h y
    have hfy := hf y
    have H : 0 ≤ ∑ e, (f e - c e*a e y)^2 / c e :=
      Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (hc e).le
    have he (e : E) :
        (f e - c e*a e y)^2 / c e = (f e)^2/c e - 2*(f e*a e y) + c e*a e y*a e y := by
      field_simp [(hc e).ne']
      <;> ring
    simp_rw [he] at H
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hh,hfy] at H
    unfold flowEnergy
    linarith

#print axioms minimum_flow
end ThomsonRankOne
