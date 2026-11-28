import SeparatedLower
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

variable {T S : Type*} [Fintype T] [DecidableEq T] [Fintype S]

theorem hard_class (q τ Δ : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (hτ : |τ| ≤ q/2) (hΔ : 0 < Δ) (hd : Δ ≤ q/4)
    (σ : T → Bool) (i : T) :
    let P := realized (hardPair q τ Δ hq hq1 hτ hΔ.le hd) σ
    discordance P i=q ∧ Δ < |pairedMean P i - τ| ∧ (τ < pairedMean P i ↔ σ i = true) := by
  change (cell q (mixtureMean τ Δ (if σ i then 1 else 0)) 0 +
      cell q (mixtureMean τ Δ (if σ i then 1 else 0)) 1 = q) ∧
      Δ < |cell q (mixtureMean τ Δ (if σ i then 1 else 0)) 0 -
        cell q (mixtureMean τ Δ (if σ i then 1 else 0)) 1-τ| ∧
      (τ < cell q (mixtureMean τ Δ (if σ i then 1 else 0)) 0 -
        cell q (mixtureMean τ Δ (if σ i then 1 else 0)) 1 ↔ σ i=true)
  simp only [cell_zero,cell_one]
  set μ := mixtureMean τ Δ (if σ i then 1 else 0) with hμ
  rw [show (q+μ)/2-(q-μ)/2=μ by ring]
  refine ⟨by ring, ?_⟩
  cases h : σ i with
  | false =>
    simp only [hμ, h, Bool.false_eq_true, if_false, mixtureMean, iff_false, mul_zero, zero_sub, mul_neg]
    have he : τ + -((3/2)*Δ*1) - τ = -((3/2)*Δ) := by ring
    rw [he,abs_neg,abs_of_pos (by positivity)]
    exact ⟨by linarith,not_lt_of_ge (by linarith)⟩
  | true =>
    simp only [hμ, h, if_true, mixtureMean, iff_true]
    have he : τ+(3/2)*Δ*(2*1-1)-τ = (3/2)*Δ := by ring
    rw [he,abs_of_pos (by positivity)]
    exact ⟨by linarith,by linarith⟩

theorem hard_prevalence (q τ Δ : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (hτ : |τ| ≤ q/2) (hΔ : 0 < Δ) (hd : Δ ≤ q/4) (σ : T → Bool) :
    prevalence (fun _ : T => 1/(Fintype.card T:ℝ)) τ
      (realized (hardPair q τ Δ hq hq1 hτ hΔ.le hd) σ) = signFraction σ := by
  classical
  unfold prevalence signFraction
  simp only [fun i => (hard_class q τ Δ hq hq1 hτ hΔ hd σ i).2.2,div_eq_mul_inv,one_mul,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  cases h : σ i <;> simp [h,bit]

theorem finite_panel_comparison_lower (q τ Δ ε δ : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (hτ : |τ| ≤ q/2) (hΔ : 0 < Δ) (hd : Δ ≤ q/4)
    (he : 0 < ε) (he' : ε ≤ 1/16) (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (hm : 0 < Fintype.card T) (hsize : 1 ≤ (Fintype.card T:ℝ)*ε^2*δ)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (hn : (∑ s,w s)=1)
    (t : S → PairTree T Interval) (B : ℕ) (ht : ∀ s,(t s).Capped B)
    (hcov : ∀ p : OutcomeLaw T, (∀ i, discordance p i = q) → (∀ i, Δ < |pairedMean p i-τ|) →
      1-δ ≤ probability w t p (intervalValid (prevalence (fun _ : T => 1/(Fintype.card T:ℝ)) τ p) ε)) :
    q * Real.log (121/(320*δ)) / (1152*ε^2*Δ^2) ≤ (B:ℝ) := by
  have h := hard_interval_budget q τ Δ ε δ hq hq1 hτ hΔ hd he he' hδ hδ' hm hsize w hw hn t B ht
    (fun σ => by
      rw [← hard_prevalence q τ Δ hq hq1 hτ hΔ hd σ]
      exact hcov _ (fun i => (hard_class q τ Δ hq hq1 hτ hΔ hd σ i).1)
        (fun i => (hard_class q τ Δ hq hq1 hτ hΔ hd σ i).2.1))
  let a := 1152*ε^2*Δ^2/q
  have ha : 0 < a := by dsimp [a]; positivity
  have H := Real.log_le_log (show 0 < (121:ℝ)/(320*δ) by positivity) h
  change Real.log _ ≤ Real.log ((1+a)^B) at H
  rw [Real.log_pow] at H
  have HH : Real.log (121/(320*δ)) ≤ (B:ℝ)*a := by
    have hlog : Real.log (1+a) ≤ a := by
      simpa using Real.log_le_sub_one_of_pos (show 0<1+a by positivity)
    exact H.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg B))
  apply (div_le_iff₀ (show 0 < 1152*ε^2*Δ^2 by positivity)).mpr
  have HH' := mul_le_mul_of_nonneg_left HH hq.le
  unfold a at HH'
  rwa [show q*((B:ℝ)*(1152*ε^2*Δ^2/q))=(B:ℝ)*(1152*ε^2*Δ^2) by field_simp [hq.ne']] at HH'

end PairedDiscordance
#print axioms PairedDiscordance.finite_panel_comparison_lower
