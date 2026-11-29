import Stability
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

namespace FractionalSplits
open Real
open scoped BigOperators
noncomputable section
open Classical

theorem binary_tail_uniform {I : Type*} (R : Finset I)
    {α τ : ℝ} (hα : 0 < α) (hα' : α ≤ 1) (hτ : 0 < τ) (hτ' : τ < 1)
    (p : I → ℝ) (w : Bool → ℝ) (a : Bool → I → ℝ)
    (hp : ∀ i ∈ R, 0 ≤ p i ∧ p i ≤ τ)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1)
    (ha : ∀ j i, 0 ≤ a j i ∧ a j i ≤ p i ∧ a j i ≤ w j)
    (hp_sum : ∀ i ∈ R, ∑ j, a j i = p i)
    (hw_sum : ∀ j, ∑ i ∈ R, a j i ≤ w j)
    (hws : (∑ j, w j) = 1) :
    ∑ i ∈ R, (score α (p i) - ∑ j, leaf α (w j) (a j i)) ≤
      log 2 * (log (1/τ))^(α-1) := by
  have ht := rare_gain_tail R hα hα' hτ hτ' p w a hp hw ha hp_sum hw_sum
  have hwE : w true = 1-w false := by
    simp only [Fintype.sum_bool] at hws 
    linarith
  have hE : (∑ j : Bool, w j * log (1/w j)) = binEntropy (w false) := by
    simp [Fintype.sum_bool,hwE,binEntropy,one_div,add_comm]
  rw [hE] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right binEntropy_le_log_two
    (Real.rpow_nonneg (Real.log_nonneg ((le_div_iff₀ hτ).mpr (by simpa using hτ'.le))) _))

variable {I J : Type*} [Fintype I]

def gain (α : ℝ) (p : I → ℝ) (w : Bool → ℝ) (a : Bool → I → ℝ) : ℝ :=
  ∑ i, (score α (p i) - ∑ b, leaf α (w b) (a b i))

def keptGain (K : Finset I) (α : ℝ) (p : I → ℝ) (w : Bool → ℝ) (a : Bool → I → ℝ) : ℝ :=
  ∑ i ∈ K, (score α (p i) - ∑ b, leaf α (w b) (a b i))

/-- Uniform end-to-end approximation given lower interval estimates,
with only the score on the fixed retained label set needed at query time. -/
theorem candidate_regret (K : Finset I) {α τ η δ : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hτ : 0 < τ) (hτ' : τ < 1) (hη : 0 ≤ η)
    (p : I → ℝ) (w wh : J → Bool → ℝ) (a ah : J → Bool → I → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hps : (∑ i, p i) = 1)
    (hmass : ∀ i, i ∈ K → τ/2 ≤ p i) (hrare : ∀ i, i ∉ K → p i ≤ τ)
    (hw : ∀ j b, 0 ≤ w j b ∧ w j b ≤ 1)
    (ha : ∀ j b i, 0 ≤ a j b i ∧ a j b i ≤ p i ∧ a j b i ≤ w j b)
    (hws : ∀ j, (∑ b, w j b) = 1)
    (hasp : ∀ j i, (∑ b, a j b i) = p i)
    (hasw : ∀ j b, (∑ i, a j b i) = w j b)
    (hwh : ∀ j b, wh j b ≤ 1 ∧ |w j b - wh j b| ≤ η)
    (hah : ∀ j b i, i ∈ K → 0 ≤ ah j b i ∧ ah j b i ≤ wh j b ∧ |a j b i - ah j b i| ≤ η)
    (selected : J) (best : ∀ j, keptGain K α p (wh j) (ah j) ≤ keptGain K α p (wh selected) (ah selected) + δ)
    (opt : J) :
    gain α p (w opt) (a opt) - gain α p (w selected) (a selected) ≤
       log 2 * (log (1/τ))^(α-1) + 24/τ * η^(min α (1-α)) + δ := by
  let z := η^(min α (1-α))
  have hz₀ : 0 ≤ z := Real.rpow_nonneg hη _
  have hγ : 0 ≤ min α (1-α) := le_min hα.le (by linarith)
  have hcard : (K.card:ℝ) ≤ 2/τ := by
    have h₁ : ∑ _ ∈ K, τ/2 ≤ ∑ i ∈ K, p i := Finset.sum_le_sum hmass
    have h₂ : ∑ i ∈ K, p i ≤ ∑ i, p i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (hp i).1)
    have h := h₁.trans h₂
    simp only [hps,Finset.sum_const,nsmul_eq_mul] at h
    exact (le_div_iff₀ hτ).mpr (by linarith)
  let R := Kᶜ
  have hsum (b : Bool) (j : J) : ∑ i ∈ R, a j b i ≤ w j b := by
    rw [← hasw]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (ha j b i).1)
  have tail (j : J) : 0 ≤ gain α p (w j) (a j) - keptGain K α p (w j) (a j) ∧
      gain α p (w j) (a j) - keptGain K α p (w j) (a j) ≤ log 2 * (log (1/τ))^(α-1) := by
    have he : gain α p (w j) (a j) - keptGain K α p (w j) (a j) =
        ∑ i ∈ R, (score α (p i) - ∑ b, leaf α (w j b) (a j b i)) := by
      unfold gain keptGain
      have hup := Finset.sum_add_sum_compl K (fun i => score α (p i) - ∑ b, leaf α (w j b) (a j b i))
      change _ - _ = ∑ i ∈ Kᶜ, _
      linarith only [hup]
    rw [he]
    refine ⟨?_,?_⟩
    · apply Finset.sum_nonneg
      intro i _
      exact sub_nonneg.mpr (nonnegative_atom hα hα'.le (hp i).1 (hp i).2
        (w j) (fun b => a j b i) (fun b => (hw j b).1)
        (fun b => ⟨(ha j b i).1,(ha j b i).2.2⟩) (hws j) (hasp j i))
    · apply binary_tail_uniform R hα hα'.le hτ hτ' p (w j) (a j)
        (fun i hi => ⟨(hp i).1,hrare i (Finset.mem_compl.mp hi)⟩)
        (hw j) (ha j) (fun i _ => hasp j i) (fun b => hsum b j) (hws j)
  have stable (j : J) : |keptGain K α p (w j) (a j) - keptGain K α p (wh j) (ah j)| ≤ 12/τ*z := by
    unfold keptGain
    rw [← Finset.sum_sub_distrib]
    have he (i : I) :
        (score α (p i) - ∑ b, leaf α (w j b) (a j b i)) -
        (score α (p i) - ∑ b, leaf α (wh j b) (ah j b i)) =
        ∑ b, (leaf α (wh j b) (ah j b i) - leaf α (w j b) (a j b i)) := by
      rw [Finset.sum_sub_distrib]
      ring
    simp_rw [he]
    calc
      _ ≤ ∑ i ∈ K, ∑ b : Bool, |leaf α (wh j b) (ah j b i) - leaf α (w j b) (a j b i)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ _i ∈ K, ∑ _b : Bool, 3*z := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro b _
        rw [abs_sub_comm]
        have h := leaf_stability hα hα' (ha j b i).1 (hah j b i hi).1
          (ha j b i).2.2 (hah j b i hi).2.1 (hw j b).2 (hwh j b).1
        have h₁ := Real.rpow_le_rpow (abs_nonneg _) (hah j b i hi).2.2 hγ
        have h₂ := Real.rpow_le_rpow (abs_nonneg _) (hwh j b).2 hγ
        exact h.trans (by change _ ≤ 3*η^(min α (1-α)); linarith only [h₁,h₂])
      _ = (K.card:ℝ)*(6*z) := by simp only [Fintype.sum_bool,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_bool,Nat.cast_ofNat]; ring
      _ ≤ _ := by
        calc
          _ ≤ (2/τ)*(6*z) := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = _ := by ring
  have h := cut_max_regret (fun j => gain α p (w j) (a j))
    (fun j => keptGain K α p (wh j) (ah j))
    (log 2 * (log (1/τ))^(α-1)+12/τ*z) (12/τ*z) δ
    (fun j => ⟨by linarith only [(tail j).1,(abs_le.mp (stable j)).1],
      by linarith only [(tail j).2,(abs_le.mp (stable j)).2]⟩) selected best opt
  change _ ≤ _ + 24/τ*z + δ
  exact h.trans (by ring_nf; rfl)

#print axioms candidate_regret
end
end FractionalSplits
