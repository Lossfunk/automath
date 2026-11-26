import GaussianAWeight
import GraphFisher

namespace ConstructiveA
open MeasureTheory ProbabilityTheory GaussianWeightTangent ExpectedThomson
open scoped NNReal BigOperators

structure SamplingDesign (E I : Type*) [Fintype E] extends EdgeFamily E I where
  allocation : E → ℝ
  positive : ∀ e, 0 < allocation e
  total : ∑ e, allocation e = 1

variable {E I : Type*} [Fintype E] [Fintype I] [DecidableEq I] [Nonempty I]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable def logitWeight (x : ℝ) : ℝ := (invWeight x)⁻¹

lemma logitWeight_pos (x : ℝ) : 0 < logitWeight x := inv_pos.mpr (invWeight_pos x)

lemma logitWeight_eq (x : ℝ) :
    logitWeight x = (1/(1+Real.exp (-x)))*(1-1/(1+Real.exp (-x))) := by
  unfold logitWeight invWeight
  rw [Real.exp_neg]
  have h := (Real.exp_pos x).ne'
  have h1 : 1 + (Real.exp x)⁻¹ ≠ 0 := by positivity
  have h2 : 2 + Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
  field_simp [h,h1,h2]
  ring

lemma logitWeight_cont : Continuous logitWeight := by
  have hc : Continuous invWeight := by unfold invWeight; fun_prop
  exact hc.inv₀ (fun x => (invWeight_pos x).ne')

lemma invWeight_integrable (m : ℝ) (v : ℝ≥0) :
    Integrable invWeight (gaussianReal m v) := by
  have P : Integrable (fun x : ℝ => Real.exp x) (gaussianReal m v) := by
    simpa using gaussian_exp_integrable m 1 v
  have Q : Integrable (fun x : ℝ => Real.exp (-x)) (gaussianReal m v) := by
    simpa using gaussian_exp_integrable m (-1) v
  exact ((integrable_const (2:ℝ)).add P).add Q

lemma logitWeight_integrable (m : ℝ) (v : ℝ≥0) :
    Integrable logitWeight (gaussianReal m v) := by
  apply (integrable_const (1/2:ℝ)).mono' logitWeight_cont.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (logitWeight_pos x).le]
    rw [one_div]
    unfold logitWeight
    exact (inv_le_inv₀ (invWeight_pos x) (by norm_num : (0:ℝ)<2)).mpr
      (by unfold invWeight; linarith [Real.exp_pos x,Real.exp_pos (-x)])

def scoreDiff (g : EdgeFamily E I) (X : Ω → I → ℝ) (e : E) (ω : Ω) : ℝ :=
  X ω (g.src e) - X ω (g.dst e)

noncomputable def randomConductance (d : SamplingDesign E I) (X : Ω → I → ℝ) (ω : Ω) (e : E) : ℝ :=
  d.allocation e * logitWeight (scoreDiff d.toEdgeFamily X e ω)

noncomputable def closedHarmonic (d : SamplingDesign E I) (m : E → ℝ) (v : E → ℝ≥0) (e : E) : ℝ :=
  d.allocation e / (2 + Real.exp ((v e:ℝ)/2) * (Real.exp (m e)+Real.exp (-(m e))))

omit [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace Ω] in
lemma conductance_pos (d : SamplingDesign E I) (X : Ω → I → ℝ) (ω : Ω) (e : E) :
    0 < randomConductance d X ω e := mul_pos (d.positive e) (logitWeight_pos _)

omit [Fintype I] [DecidableEq I] [Nonempty I] in
lemma conductance_meas (d : SamplingDesign E I) (X : Ω → I → ℝ)
    (hX : ∀ i, Measurable (fun ω => X ω i)) (e : E) :
    Measurable (fun ω => randomConductance d X ω e) :=
  (logitWeight_cont.measurable.comp ((hX _).sub (hX _))).const_mul _

omit [Fintype I] [DecidableEq I] [Nonempty I] [IsProbabilityMeasure μ] in
lemma marginal_calculation (d : SamplingDesign E I) (X : Ω → I → ℝ)
    (hX : ∀ i, Measurable (fun ω => X ω i)) (m : E → ℝ) (v : E → ℝ≥0)
    (hG : ∀ e, μ.map (scoreDiff d.toEdgeFamily X e) = gaussianReal (m e) (v e)) (e : E) :
    Integrable (fun ω => randomConductance d X ω e) μ ∧
    Integrable (fun ω => 1/randomConductance d X ω e) μ ∧
    arith μ (randomConductance d X) e * (∫ ω, 1/randomConductance d X ω e ∂μ)
      ≤ Real.exp (v e:ℝ) ∧
    harm μ (randomConductance d X) e = closedHarmonic d m v e := by
  let f := scoreDiff d.toEdgeFamily X e
  let p := d.allocation e
  have hf : Measurable f := (hX _).sub (hX _)
  have H1 : Integrable logitWeight (μ.map f) := by rw [hG e]; exact logitWeight_integrable _ _
  have H2 : Integrable invWeight (μ.map f) := by rw [hG e]; exact invWeight_integrable _ _
  have hi (ω : Ω) : 1/randomConductance d X ω e = p⁻¹ * invWeight (f ω) := by
    simp [randomConductance,logitWeight, f,p,one_div,mul_inv,mul_comm]
  have IA : Integrable (fun ω => randomConductance d X ω e) μ :=
    (H1.comp_measurable hf).const_mul _
  have IH : Integrable (fun ω => 1/randomConductance d X ω e) μ := by
    simp_rw [hi]
    exact (H2.comp_measurable hf).const_mul _
  have A : arith μ (randomConductance d X) e =
      p * (∫ x, logitWeight x ∂gaussianReal (m e) (v e)) := by
    unfold arith randomConductance
    rw [integral_const_mul, ← integral_map hf.aemeasurable H1.aestronglyMeasurable, hG e]
  have H : (∫ ω, 1/randomConductance d X ω e ∂μ) =
      p⁻¹ * (∫ x, invWeight x ∂gaussianReal (m e) (v e)) := by
    simp_rw [hi]
    rw [integral_const_mul, ← integral_map hf.aemeasurable H2.aestronglyMeasurable, hG e]
  refine ⟨IA,IH,?_,?_⟩
  · rw [A,H]
    have Hp : p ≠ 0 := (d.positive e).ne'
    convert gaussian_weight_mean_product (m e) (v e) using 1
    unfold logitWeight
    field_simp [Hp]
    ring
  · rw [harm,H,gaussian_reciprocal_weight_expectation]
    simp [closedHarmonic,p,div_eq_mul_inv,mul_comm]

noncomputable def deterministicHarmonicRisk (d : SamplingDesign E I) (m : E → ℝ) (v : E → ℝ≥0) : ℝ :=
  traceRisk d.toEdgeFamily (closedHarmonic d m v)

noncomputable def bayesARisk (d : SamplingDesign E I) (X : Ω → I → ℝ) : ℝ :=
  expectedTrace μ d.toEdgeFamily (randomConductance d X)

theorem gaussian_harmonic_sandwich (d : SamplingDesign E I) (X : Ω → I → ℝ)
    (hX : ∀ i, Measurable (fun ω => X ω i)) (m : E → ℝ) (v : E → ℝ≥0)
    (hG : ∀ e, μ.map (scoreDiff d.toEdgeFamily X e) = gaussianReal (m e) (v e))
    (K : ℝ) (hK : ∀ e, (v e:ℝ) ≤ K) :
    Integrable (fun ω => traceRisk d.toEdgeFamily (randomConductance d X ω)) μ ∧
    bayesARisk μ d X ≤ deterministicHarmonicRisk d m v ∧
    deterministicHarmonicRisk d m v ≤ Real.exp K * bayesARisk μ d X := by
  have H e := marginal_calculation μ d X hX m v hG e
  have HH : harm μ (randomConductance d X) = closedHarmonic d m v :=
    funext fun e => (H e).2.2.2
  have S := expected_trace_sandwich μ d.toEdgeFamily (randomConductance d X)
    (conductance_pos d X) (conductance_meas d X hX) (fun e => (H e).1) (fun e => (H e).2.1)
  have C := harmonic_certificate μ d.toEdgeFamily (randomConductance d X)
    (conductance_pos d X) (conductance_meas d X hX) (fun e => (H e).1) (fun e => (H e).2.1)
    (Real.exp K) (Real.exp_pos K) (fun e => ((H e).2.2.1).trans (Real.exp_le_exp.mpr (hK e)))
  rw [HH] at S C
  exact ⟨S.1,S.2.2,C⟩

variable {E' : Type*} [Fintype E']

/-- An η-competitive deterministic harmonic solver is η exp(K)-competitive
for expected inverse Fisher trace, against any connected rival support. -/
theorem gaussian_harmonic_solver_factor
    (d : SamplingDesign E I) (d' : SamplingDesign E' I) (X : Ω → I → ℝ)
    (hX : ∀ i, Measurable (fun ω => X ω i))
    (m : E → ℝ) (v : E → ℝ≥0) (m' : E' → ℝ) (v' : E' → ℝ≥0)
    (hG : ∀ e, μ.map (scoreDiff d.toEdgeFamily X e) = gaussianReal (m e) (v e))
    (hG' : ∀ e, μ.map (scoreDiff d'.toEdgeFamily X e) = gaussianReal (m' e) (v' e))
    (K K' η : ℝ) (hK : ∀ e, (v e:ℝ) ≤ K) (hK' : ∀ e, (v' e:ℝ) ≤ K')
    (hη : 0 ≤ η)
    (hopt : deterministicHarmonicRisk d m v ≤ η*deterministicHarmonicRisk d' m' v') :
    bayesARisk μ d X ≤ (η*Real.exp K')*bayesARisk μ d' X := by
  have A := gaussian_harmonic_sandwich μ d X hX m v hG K hK
  have B := gaussian_harmonic_sandwich μ d' X hX m' v' hG' K' hK'
  exact (A.2.1.trans hopt).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left B.2.2 hη)

#print axioms logitWeight_eq
#print axioms gaussian_harmonic_sandwich
#print axioms gaussian_harmonic_solver_factor

end ConstructiveA
