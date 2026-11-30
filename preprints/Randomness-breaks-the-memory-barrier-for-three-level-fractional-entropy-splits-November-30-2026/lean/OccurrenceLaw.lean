import SuffixMoment
import Concentration
import Mathlib.MeasureTheory.Measure.Count

namespace FractionalSplits.Randomized
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

def Ranks {I : Type*} (f : I → ℕ) := Σ i : I, Fin (f i)

instance {I : Type*} [Fintype I] (f : I → ℕ) : Fintype (Ranks f) :=
  inferInstanceAs (Fintype (Σ i : I, Fin (f i)))
instance {I : Type*} (f : I → ℕ) : MeasurableSpace (Ranks f) := ⊤
instance {I : Type*} (f : I → ℕ) : MeasurableSingletonClass (Ranks f) :=
  ⟨fun _ => trivial⟩

noncomputable section

def uniformRanks {I : Type*} (f : I → ℕ) (m : ℕ) : Measure (Ranks f) :=
  ENNReal.ofReal ((m:ℝ)⁻¹) • Measure.count

lemma integral_uniformRanks {I : Type*} [Fintype I] (f : I → ℕ) (m : ℕ)
    (g : Ranks f → ℝ) :
    (∫ a, g a ∂uniformRanks f m) = (∑ i, ∑ r : Fin (f i), g ⟨i,r⟩)/(m:ℝ) := by
  have h0 : 0 ≤ (m:ℝ)⁻¹ := by positivity
  rw [uniformRanks, integral_smul_measure, integral_count, ENNReal.toReal_ofReal h0]
  rw [show (∑ a : Ranks f, g a) = ∑ i, ∑ r : Fin (f i), g ⟨i,r⟩ from
    Fintype.sum_sigma g]
  simp [div_eq_mul_inv, mul_comm]

def empiricalScore {I : Type*} [Fintype I] (f : I → ℕ) (m : ℕ) : ℝ :=
  ∑ i, score (1/2) (f i/(m:ℝ))

theorem randomized_leaf_bad {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k m : ℕ} (hk : 0 < k)
    (f : I → ℕ) (hm : 0 < m) (hfm : ∑ i, f i = m)
    (R : Fin k → Ω → Ranks f) (hR : ∀ i, Measurable (R i))
    (hLaw : ∀ i, Measure.map (R i) μ = uniformRanks f m)
    (hInd : Pairwise (fun i j => IndepFun (R i) (R j) μ))
    {a : ℝ} (ha : 0 < a) :
    μ {ω | a ≤ |((k:ℝ)⁻¹ * ∑ i, suffixSample m (R i ω).2)-empiricalScore f m|} ≤
      ENNReal.ofReal ((1+2*Real.log m)/((k:ℝ)*a^2)) := by
  let g : Ranks f → ℝ := fun a => suffixSample m a.2
  have hg : Measurable g := fun _ _ => trivial
  let X : Fin k → Ω → ℝ := fun i => g ∘ R i
  have hX (i : Fin k) : Measurable (X i) := hg.comp (hR i)
  have hLp (i : Fin k) : MemLp (X i) 2 μ := by
    exact MemLp.of_bound (hX i).aestronglyMeasurable
      (∑ v : Ranks f, |g v|)
      (Filter.Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun r _ => abs_nonneg (g r)) (Finset.mem_univ (R i ω))))
  have he (i : Fin k) : (∫ ω, X i ω ∂μ) = empiricalScore f m := by
    change (∫ ω, g (R i ω) ∂μ) = _
    rw [← integral_map (hR i).aemeasurable hg.aestronglyMeasurable, hLaw,
      integral_uniformRanks]
    simpa only [g, Fin.sum_univ_eq_sum_range, empiricalScore] using
      suffix_uniform_expectation f m hm
  have hv (i : Fin k) : (∫ ω, (X i ω)^2 ∂μ) ≤ 1+2*Real.log m := by
    change (∫ ω, g (R i ω)^2 ∂μ) ≤ _
    rw [← integral_map (hR i).aemeasurable (hg.pow_const 2).aestronglyMeasurable, hLaw,
      integral_uniformRanks]
    change (∑ i, ∑ r : Fin (f i), suffixSample m (r:ℕ)^2)/(m:ℝ) ≤ _
    convert suffix_uniform_second_moment f m hm hfm using 2
    exact Finset.sum_congr rfl (fun i _ => Fin.sum_univ_eq_sum_range (fun r => suffixSample m r ^ 2) (f i))
  exact average_bad_probability μ k hk X _ _ _ ha hLp
    (fun _ _ hij => (hInd hij).comp hg hg) he hv

#print axioms randomized_leaf_bad
end
end FractionalSplits.Randomized
