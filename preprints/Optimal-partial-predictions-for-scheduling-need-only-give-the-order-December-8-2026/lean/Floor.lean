import Finish
import Mathlib.Analysis.SpecialFunctions.Integrals

open Set MeasureTheory Finset
open scoped BigOperators Interval
noncomputable section
namespace RankTransfer
set_option maxHeartbeats 1000000

def unit (a t : ℝ) : ℝ := (Iic a).indicator (fun _ => 1) t

def surv {n : ℕ} (b : Fin n → ℝ) (t : ℝ) := ∑ i, unit (b i) t

def cross {n : ℕ} (a b : Fin n → ℝ) : ℝ := ∑ i, ∑ j, min (a i) (b j)

lemma unit_mul (a b t : ℝ) : unit a t * unit b t = unit (min a b) t := by
  unfold unit
  by_cases h₁ : t ≤ a <;> by_cases h₂ : t ≤ b <;>
    simp [Set.indicator, h₁,h₂,le_min_iff]

lemma unit_integrable (a M : ℝ) : IntervalIntegrable (unit a) volume 0 M := by
  rw [intervalIntegrable_iff]
  exact (intervalIntegrable_iff.mp intervalIntegrable_const).indicator measurableSet_Iic

lemma unit_integral {a M : ℝ} (ha : 0 ≤ a) (hb : a ≤ M) :
    (∫ t in (0:ℝ)..M, unit a t) = a := by
  rw [intervalIntegral.integral_of_le (ha.trans hb)]
  unfold unit
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm (Iic a), Ioc_inter_Iic]
  simp [inf_eq_right.mpr hb, measureReal_def, Measure.restrict_apply, Real.volume_Ioc, ha]

lemma unit_mul_integrable (a b M : ℝ) :
    IntervalIntegrable (fun t => unit a t * unit b t) volume 0 M := by
  simpa only [unit_mul] using (unit_integrable (min a b) M)

lemma surv_product {n : ℕ} (a b : Fin n → ℝ) (t : ℝ) :
    surv a t * surv b t = ∑ i, ∑ j, unit (a i) t * unit (b j) t := by
  unfold surv
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

lemma pointsum_integrable {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (M : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 M) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume 0 M := by
  have he : (∑ i ∈ s, f i) = fun t => ∑ i ∈ s, f i t := by
    funext t
    rw [Finset.sum_apply]
  rw [← he]
  exact IntervalIntegrable.sum s hf

lemma surv_integrable {n : ℕ} (a b : Fin n → ℝ) (M : ℝ) :
    IntervalIntegrable (fun t => surv a t * surv b t) volume 0 M := by
  simp only [surv_product]
  refine pointsum_integrable Finset.univ _ M ?_
  intro i _
  exact pointsum_integrable Finset.univ _ M (fun j _ => unit_mul_integrable (a i) (b j) M)

lemma surv_integral {n : ℕ} (a b : Fin n → ℝ) {M : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hM : ∀ i, a i ≤ M) :
    (∫ t in (0:ℝ)..M, surv a t * surv b t) = cross a b := by
  simp only [surv_product, cross]
  rw [intervalIntegral.integral_finset_sum]
  · apply sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finset_sum]
    · apply sum_congr rfl
      intro j _
      simp only [unit_mul]
      exact unit_integral (le_min (ha i) (hb j)) ((min_le_left _ _).trans (hM i))
    · intro j _
      exact unit_mul_integrable (a i) (b j) M
  · intro i _
    exact pointsum_integrable Finset.univ _ M (fun j _ => unit_mul_integrable (a i) (b j) M)

lemma min_scale {v w : ℝ} (p : ℝ) (hp : 0 ≤ p) :
    min (p*v) (p*w) = p*min v w := by
  rcases le_total v w with h|h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h hp)]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h hp)]

theorem floor_cross {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) :
    cross (fun i => b i/400) b ≤ cross b b / 20 := by
  let a := fun i => b i/400
  let M := ∑ i, b i
  have hM : ∀ i, b i ≤ M := fun i =>
    single_le_sum (fun j (_ : j ∈ Finset.univ) => hb j) (mem_univ i)
  have hMp : 0 ≤ M := sum_nonneg (fun i (_ : i ∈ Finset.univ) => hb i)
  have ha : ∀ i, 0 ≤ a i := by
    intro i; dsimp [a]; linarith [hb i]
  have hMa : ∀ i, a i ≤ M := by
    intro i; dsimp [a]; linarith [hb i,hM i]
  have hsq : 0 ≤ ∫ t in (0:ℝ)..M, (20*surv a t-surv b t)^2 :=
    intervalIntegral.integral_nonneg hMp (fun _ _ => sq_nonneg _)
  have hs : ∀ t, (20*surv a t-surv b t)^2 =
      (400*(surv a t*surv a t)+surv b t*surv b t)-40*(surv a t*surv b t) := by
    intro t; ring
  simp only [hs] at hsq
  rw [intervalIntegral.integral_sub
      (((surv_integrable a a M).const_mul 400).add (surv_integrable b b M))
      ((surv_integrable a b M).const_mul 40),
      intervalIntegral.integral_add ((surv_integrable a a M).const_mul 400) (surv_integrable b b M),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      surv_integral a a ha ha hMa, surv_integral b b hb hb hM, surv_integral a b ha hb hMa] at hsq
  have hscale : cross a a = (1/400)*cross b b := by
    unfold cross
    simp only [a, div_eq_inv_mul, min_scale (400:ℝ)⁻¹ (by norm_num), ← mul_sum]
    norm_num
  rw [hscale] at hsq
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<20)).2 (by linarith)

#print axioms floor_cross
end RankTransfer
