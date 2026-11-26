import Mathlib.MeasureTheory.Constructions.Pi
import ThomsonRankOne
import VariationalTrace
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace ExpectedThomson
open MeasureTheory
open scoped BigOperators
variable {E V : Type*} [Fintype E] [AddCommGroup V] [Module ℝ V]

noncomputable def form (a : E → V →ₗ[ℝ] ℝ) (c : E → ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  ∑ e, c e • LinearMap.mk₂ ℝ (fun x y => a e x * a e y)
    (fun x x' y => by simp only [map_add,add_mul])
    (fun x t y => by simp only [map_smul,smul_eq_mul]; ring)
    (fun x y y' => by simp only [map_add,mul_add])
    (fun x t y => by simp only [map_smul,smul_eq_mul]; ring)

lemma form_apply (a : E → V →ₗ[ℝ] ℝ) (c : E → ℝ) (x y : V) :
    form a c x y = ∑ e, c e * a e x * a e y := by
  simp only [form,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.mk₂_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro _ _
  ring

noncomputable def value (a : E → V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ) (c : E → ℝ) : ℝ :=
  sSup (Set.insert 0 (Set.range fun z => (L z)^2 / form a c z z))

def Solves (a : E → V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ) (c : E → ℝ) (y : V) : Prop :=
  ∀ z, form a c y z = L z

lemma form_symm (a : E → V →ₗ[ℝ] ℝ) (c : E → ℝ) (x y : V) :
    form a c x y = form a c y x := by
  simp only [form_apply]
  apply Finset.sum_congr rfl
  intro _ _
  ring

lemma form_nonneg (a : E → V →ₗ[ℝ] ℝ) {c : E → ℝ} (h : ∀ e, 0 ≤ c e) (z : V) :
    0 ≤ form a c z z := by
  rw [form_apply]
  exact Finset.sum_nonneg fun e _ => by
    rw [show c e * a e z * a e z = c e * (a e z)^2 by ring]
    exact mul_nonneg (h e) (sq_nonneg _)

lemma value_eq_L (a : E → V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ) (c : E → ℝ)
    (hc : ∀ e, 0 < c e) (y : V) (hy : Solves a L c y) :
    value a L c = L y := by
  unfold value
  rw [CenteredTrace.resistance_eq_representer_energy _ _ _ (form_symm a c)
      (form_nonneg a (fun e => (hc e).le)) (fun z => (form_symm a c z y).trans (hy z)), hy y]

lemma value_min_flow (a : E → V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ) (c : E → ℝ)
    (hc : ∀ e, 0 < c e) (y : V) (hy : Solves a L c y) :
    ∃ f₀, ThomsonRankOne.Feasible (fun e z => a e z) L f₀ ∧
      ThomsonRankOne.flowEnergy c f₀ = value a L c ∧
      ∀ f, ThomsonRankOne.Feasible (fun e z => a e z) L f →
        value a L c ≤ ThomsonRankOne.flowEnergy c f := by
  rw [value_eq_L a L c hc y hy]
  exact ThomsonRankOne.minimum_flow _ _ _ hc y (fun z => by rw [← form_apply]; exact hy z)

lemma dual_bound (a : E → V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ) (c : E → ℝ)
    (hc : ∀ e, 0 < c e) (y : V) (hy : Solves a L c y) (z : V) :
    2 * L z - form a c z z ≤ value a L c := by
  have H := form_nonneg a (fun e => (hc e).le) (z-y)
  simp only [map_sub,LinearMap.sub_apply] at H
  rw [form_symm a c z y,hy z,hy y] at H
  rw [value_eq_L a L c hc y hy]
  linarith

lemma value_nonneg (a : E → V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ) (c : E → ℝ)
    (hc : ∀ e, 0 < c e) (y : V) (hy : Solves a L c y) :
    0 ≤ value a L c := by
  simpa using dual_bound a L c hc y hy 0

lemma value_scale (a : E → V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ) (c : E → ℝ)
    (hc : ∀ e, 0 < c e) (r : ℝ) (hr : 0 < r) (y : V) (hy : Solves a L c y) :
    value a L (fun e => r*c e) = (1/r)*value a L c := by
  have H : Solves a L (fun e => r*c e) ((1/r) • y) := by
    intro z
    rw [form_apply, ← hy z,form_apply]
    apply Finset.sum_congr rfl
    intro e _
    rw [map_smul,smul_eq_mul]
    field_simp
    ring
  rw [value_eq_L _ _ _ (fun e => mul_pos hr (hc e)) _ H, value_eq_L a L c hc y hy, map_smul,smul_eq_mul]


section Expectation
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable def arith (c : Ω → E → ℝ) (e : E) : ℝ := ∫ ω, c ω e ∂μ
noncomputable def harm (c : Ω → E → ℝ) (e : E) : ℝ := (∫ ω, 1/c ω e ∂μ)⁻¹

lemma positive_integral {f : Ω → ℝ} (h : ∀ ω, 0 < f ω) (I : Integrable f μ) :
    0 < ∫ ω, f ω ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun ω => (h ω).le) I]
  rw [show Function.support f = Set.univ from Set.eq_univ_of_forall fun ω => (h ω).ne',
    measure_univ]
  exact zero_lt_one

theorem expected_value_sandwich (a : E → V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ)
    (c : Ω → E → ℝ) (hc : ∀ ω e, 0 < c ω e)
    (I : ∀ e, Integrable (fun ω => c ω e) μ)
    (J : ∀ e, Integrable (fun ω => 1/c ω e) μ)
    (hp : ∀ c' : E → ℝ, (∀ e, 0 < c' e) → ∃ y, Solves a L c' y)
    (hm : Measurable (fun ω => value a L (c ω))) :
    Integrable (fun ω => value a L (c ω)) μ ∧
      value a L (arith μ c) ≤ (∫ ω, value a L (c ω) ∂μ) ∧
      (∫ ω, value a L (c ω) ∂μ) ≤ value a L (harm μ c) := by
  have hA (e : E) : 0 < arith μ c e := positive_integral μ (fun ω => hc ω e) (I e)
  have hH (e : E) : 0 < harm μ c e := inv_pos.mpr
    (positive_integral μ (fun ω => one_div_pos.mpr (hc ω e)) (J e))
  obtain ⟨yH, hYH⟩ := hp _ hH
  obtain ⟨f, hF, hFe, _⟩ := value_min_flow a L _ hH yH hYH
  obtain ⟨yA, hYA⟩ := hp _ hA
  have Hupper (ω : Ω) : value a L (c ω) ≤ ThomsonRankOne.flowEnergy (c ω) f := by
    obtain ⟨y,hy⟩ := hp _ (hc ω)
    obtain ⟨_,_,_,h⟩ := value_min_flow a L _ (hc ω) y hy
    exact h f hF
  have Hnon (ω : Ω) : 0 ≤ value a L (c ω) := by
    obtain ⟨y, hy⟩ := hp _ (hc ω)
    exact value_nonneg a L _ (hc ω) y hy
  have Ui (e : E) : Integrable (fun ω => (f e)^2 / c ω e) μ := by
    simpa [div_eq_mul_inv] using (J e).const_mul ((f e)^2)
  have UI : Integrable (fun ω => ThomsonRankOne.flowEnergy (c ω) f) μ :=
    integrable_finset_sum _ fun e _ => Ui e
  have VI : Integrable (fun ω => value a L (c ω)) μ :=
    UI.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Hnon ω)]
      exact Hupper ω)
  have Qi (e : E) : Integrable (fun ω => c ω e * a e yA * a e yA) μ :=
    ((I e).mul_const _).mul_const _
  have QI : Integrable (fun ω => form a (c ω) yA yA) μ := by
    simp_rw [form_apply]
    exact integrable_finset_sum _ (fun e _ => Qi e)
  have LI : Integrable (fun ω => 2*L yA - form a (c ω) yA yA) μ :=
    (integrable_const _).sub QI
  refine ⟨VI, ?_, ?_⟩
  · have H := integral_mono LI VI (fun ω => by
      obtain ⟨y,hy⟩ := hp _ (hc ω)
      exact dual_bound a L _ (hc ω) y hy yA)
    have HE : (∫ ω, form a (c ω) yA yA ∂μ) = form a (arith μ c) yA yA := by
      simp_rw [form_apply]
      rw [integral_finset_sum _ (fun e _ => Qi e)]
      apply Finset.sum_congr rfl
      intro e _
      rw [integral_mul_const, integral_mul_const]
      rfl
    calc
      _ = (∫ ω, 2*L yA - form a (c ω) yA yA ∂μ) := by
        rw [integral_sub (integrable_const _) QI, HE, hYA yA,
          value_eq_L _ _ _ hA _ hYA]
        simp [Measure.real]
        ring
      _ ≤ _ := H
  · have H := integral_mono VI UI Hupper
    calc
      _ ≤ ∫ ω, ThomsonRankOne.flowEnergy (c ω) f ∂μ := H
      _ = _ := by
        rw [← hFe]
        simp_rw [ThomsonRankOne.flowEnergy]
        rw [integral_finset_sum _ (fun e _ => Ui e)]
        apply Finset.sum_congr rfl
        intro e _
        simp_rw [div_eq_mul_inv]
        rw [integral_const_mul]
        simp [harm, one_div]

end Expectation

end ExpectedThomson
