import Mathlib.Probability.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FractionalSplits.Randomized
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- Constant-confidence estimate using k independent finite-variance samples.
The proof allows pairwise independence and does not assume bounded samples. -/
theorem average_bad_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℕ) (hk : 0 < k)
    (X : Fin k → Ω → ℝ) (target B a : ℝ) (ha : 0 < a)
    (hLp : ∀ i, MemLp (X i) 2 μ)
    (hIndep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = target)
    (hmom : ∀ i, ∫ ω, (X i ω)^2 ∂μ ≤ B) :
    μ {ω | a ≤ |((k:ℝ)⁻¹ * ∑ i, X i ω) - target|} ≤
      ENNReal.ofReal (B/((k:ℝ)*a^2)) := by
  classical
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  let A : Ω → ℝ := (k:ℝ)⁻¹ • (∑ i, X i)
  have hA : MemLp A 2 μ := by
    apply MemLp.const_smul
    exact memLp_finset_sum' _ (fun i _ => hLp i)
  have hmeanA : ∫ ω, A ω ∂μ = target := by
    simp only [A, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, integral_const_mul]
    rw [integral_finset_sum _ (fun i _ => (hLp i).integrable one_le_two)]
    simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk'.ne']
  have hvarX (i : Fin k) : variance (X i) μ ≤ B := by
    rw [variance_def' (hLp i)]
    exact (sub_le_self _ (sq_nonneg _)).trans (hmom i)
  have hvarSum : variance (∑ i, X i) μ ≤ k*B := by
    rw [IndepFun.variance_sum (fun i _ => hLp i) (fun _ _ _ _ h => hIndep h)]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hvarX i))
  have hvarA : variance A μ ≤ B/(k:ℝ) := by
    change variance ((k:ℝ)⁻¹ • ∑ i, X i) μ ≤ _
    rw [variance_smul]
    calc
      _ ≤ ((k:ℝ)⁻¹)^2 * ((k:ℝ)*B) := mul_le_mul_of_nonneg_left hvarSum (sq_nonneg _)
      _ = _ := by field_simp [hk'.ne'] <;> ring
  have hc := meas_ge_le_variance_div_sq (μ := μ) hA ha
  rw [hmeanA] at hc
  have hratio : variance A μ / a^2 ≤ B / ((k:ℝ)*a^2) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hvarA (sq_nonneg _)
  have hfin := hc.trans (ENNReal.ofReal_le_ofReal hratio)
  simpa only [A, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using hfin

#print axioms average_bad_probability
end FractionalSplits.Randomized
