import MomentRobustD
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Moments.MGFAnalytic

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Real

namespace RobustD

lemma gaussianExp_deriv_polynomials (v : ℝ) :
  let F : ℝ → ℝ := fun t => Real.exp (v*t^2/2)
  (iteratedDeriv 2 F 0 = v) ∧ (iteratedDeriv 4 F 0 = 3*v^2) := by
  dsimp only
  let F : ℝ → ℝ := fun t => Real.exp (v*t^2/2)
  let P (t : ℝ) := v*t
  let Q (t : ℝ) := v + P t^2
  let R (t : ℝ) := (3*v) * P t + P t^3
  have dp (t : ℝ) : HasDerivAt P v t := by
    have h := (hasDerivAt_id t).const_mul v
    simpa only [P, id_eq, mul_one] using h
  have dF (t : ℝ) : HasDerivAt F (P t * F t) t := by
    have h := (((hasDerivAt_id t).pow 2).const_mul v).div_const 2
    have he := h.exp
    convert he using 1 <;> simp [P, F, mul_comm, mul_left_comm] <;> ring
  have dQ (t : ℝ) : HasDerivAt Q (2*v * P t) t := by
    have h := ((hasDerivAt_const t v).add ((dp t).pow 2))
    convert h using 1 <;> simp [Q] <;> ring
  have dR0 : HasDerivAt R (3*v^2) 0 := by
    have h := ((dp 0).const_mul (3*v)).add ((dp 0).pow 3)
    convert h using 1 <;> simp [R,P] <;> ring
  have h1 : iteratedDeriv 1 F = fun t => P t * F t := by
    rw [show (1:ℕ)=0+1 by norm_num,iteratedDeriv_succ,iteratedDeriv_zero]
    funext t
    exact (dF t).deriv
  have h2 : iteratedDeriv 2 F = fun t => Q t * F t := by
    rw [show (2:ℕ)=1+1 by norm_num,iteratedDeriv_succ,h1]
    funext t
    have h := ((dp t).mul (dF t)).deriv
    convert h using 1 <;> simp [Q] <;> ring
  have h3 : iteratedDeriv 3 F = fun t => R t * F t := by
    rw [show (3:ℕ)=2+1 by norm_num,iteratedDeriv_succ,h2]
    funext t
    have h := ((dQ t).mul (dF t)).deriv
    convert h using 1 <;> simp [R,Q] <;> ring
  change (iteratedDeriv 2 F 0 = v) ∧ (iteratedDeriv 4 F 0 = 3*v^2)
  constructor
  · simp [h2,Q,P,F]
  · rw [show (4:ℕ)=3+1 by norm_num,iteratedDeriv_succ,h3]
    have h := (dR0.mul (dF 0)).deriv
    simpa [R,Q,P,F] using h

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

theorem centered_gaussian_second_fourth_moments (X : Ω → ℝ) (v : ℝ≥0)
    (hX : μ.map X = gaussianReal 0 v) :
    ((∫ ω, (X ω)^2 ∂μ) = (v:ℝ)) ∧
    ((∫ ω, (X ω)^4 ∂μ) = 3*(v:ℝ)^2) ∧
    Integrable (fun ω => (X ω)^2) μ ∧
    Integrable (fun ω => (X ω)^4) μ := by
  have hm : mgf X μ = fun t => Real.exp ((v:ℝ)*t^2/2) := by
    funext t
    simpa using mgf_gaussianReal hX t
  have hSet : integrableExpSet X μ = Set.univ := by
    ext t
    simp only [Set.mem_univ, iff_true]
    change Integrable (fun ω => Real.exp (t * X ω)) μ
    by_contra h
    have hz : mgf X μ t = 0 := integral_undef h
    rw [hm] at hz
    exact (Real.exp_pos _).ne' hz
  have h0 : (0:ℝ) ∈ interior (integrableExpSet X μ) := by simp [hSet]
  have h2I : Integrable (fun ω => (X ω)^2) μ := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet h0 2
  have h4I : Integrable (fun ω => (X ω)^4) μ := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet h0 4
  have h := gaussianExp_deriv_polynomials (v:ℝ)
  have H2 := iteratedDeriv_mgf_zero h0 2
  have H4 := iteratedDeriv_mgf_zero h0 4
  rw [hm,h.1] at H2
  rw [hm,h.2] at H4
  exact ⟨H2.symm,H4.symm,h2I,h4I⟩

section Grounded
open Matrix
variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E]
variable [IsProbabilityMeasure μ]

/-- This nominal objective uses only prior Gaussian contrast variances, not
a joint distribution or quadrature. -/
noncomputable def gaussianVarianceNominal (A : E → Matrix I I ℝ)
    (p : E → ℝ) (ve : E → ℝ≥0) : ℝ :=
  Real.log (info A (fun e => p e * (Real.exp (-(ve e:ℝ)/4) / 4))).det

/-- Centered Gaussian marginal contrasts need not be independent. Their
variance-only deterministic D objective gives the explicit quadratic bound. -/
theorem grounded_bradley_terry_gaussian_d_efficiency (p q : E → ℝ)
    (u v : E → Option I) (θ : Option I → Ω → ℝ) (ve : E → ℝ≥0) (V : ℝ≥0) (η : ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ e, 0 ≤ q e)
    (hnp : (info (fun e => groundEdge (u e) (v e)) (fun e => p e / 4)).PosDef)
    (hnq : (info (fun e => groundEdge (u e) (v e)) (fun e => q e / 4)).PosDef)
    (hθ : ∀ i, Measurable (θ i))
    (hLaw : ∀ e, μ.map (compareGap u v θ e) = gaussianReal 0 (ve e))
    (hV : ∀ e, ve e ≤ V)
    (hOpt : gaussianVarianceNominal (fun e => groundEdge (u e) (v e)) q ve ≤
      gaussianVarianceNominal (fun e => groundEdge (u e) (v e)) p ve + (Fintype.card I : ℝ) * η)
    [Nonempty I] :
    let A := fun e => groundEdge (u e) (v e)
    let D := compareGap u v θ
    Real.exp (-(Real.exp ((V:ℝ)/4) * (V:ℝ)^2 / 8)-η) ≤
      Real.exp ((expectedScore μ A p D - expectedScore μ A q D) / Fintype.card I) := by
  dsimp only
  let A := fun e => groundEdge (u e) (v e)
  let D := compareGap u v θ
  have HM e := centered_gaussian_second_fourth_moments μ (D e) (ve e) (hLaw e)
  have hK e : Real.exp ((∫ ω, (D e ω)^2 ∂μ) / 4) *
      (∫ ω, (D e ω)^4 ∂μ) / 24 ≤ Real.exp ((V:ℝ)/4) * (V:ℝ)^2 / 8 := by
    rw [(HM e).1,(HM e).2.1]
    have h : (ve e:ℝ) ≤ V := by exact_mod_cast hV e
    have he := Real.exp_le_exp.mpr (show (ve e:ℝ)/4 ≤ (V:ℝ)/4 by linarith)
    have hs : (ve e:ℝ)^2 ≤ (V:ℝ)^2 := by
      have h0 : (0:ℝ) ≤ ve e := by positivity
      have := mul_self_le_mul_self h0 h
      simpa only [pow_two] using this
    have hm := mul_le_mul he hs (sq_nonneg _) (Real.exp_pos _).le
    linarith
  have HN (a : E → ℝ) : quadraticNominal μ A a D = gaussianVarianceNominal A a ve := by
    unfold quadraticNominal gaussianVarianceNominal quadraticReference
    simp_rw [fun e => (HM e).1]
  apply grounded_bradley_terry_moment_d_efficiency μ p q u v θ _ η hp hq hnp hnq hθ
    (fun e => (HM e).2.2.1) (fun e => (HM e).2.2.2) hK
  change quadraticNominal μ A q D ≤ quadraticNominal μ A p D + _
  simpa only [HN] using hOpt

end Grounded

end RobustD

#print axioms RobustD.centered_gaussian_second_fourth_moments

#print axioms RobustD.grounded_bradley_terry_gaussian_d_efficiency
