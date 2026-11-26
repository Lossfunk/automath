import DesignEnergy
import ContrastRestriction

namespace BradleyTerryA
open MeasureTheory
open scoped Matrix BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def fullFisher (s : ℝ) (p : Sample V) :=
  laplacian (conductance (fullAllocation s) s p)

noncomputable def hubFisher (h : V) (s : ℝ) (p : Sample V) :=
  laplacian (conductance (hubAllocation h) s p)

lemma full_trace_eq_pairRisk (hn : 1 < size V) (s : ℝ) (p : Sample V) :
    (CenteredTrace.centeredInverse (fullFisher s p)).trace = pairRisk (fullModel s p) := by
  have hrow : ∀ i, ∑ j, fullFisher s p i j = 0 := laplacian_row_zero _
  have hsymm : (fullFisher s p)ᵀ = fullFisher s p := by
    ext i j
    exact laplacian_symm _ (conductance_symm _ (fullAllocation_symm s) s p) j i
  have hmodel (z : Sample V) : z ⬝ᵥ (fullFisher s p *ᵥ z) = fullModel s p z :=
    full_laplacian_model _ _ _
  have hnn (z : Sample V) : 0 ≤ z ⬝ᵥ (fullFisher s p *ᵥ z) := by
    rw [hmodel]
    apply le_trans _ (fullModel_dominates hn s p z)
    exact Finset.sum_nonneg fun i _ => mul_nonneg (fullStar_nonneg hn s p i) (sq_nonneg _)
  have hz (z : Sample V) (he : z ⬝ᵥ (fullFisher s p *ᵥ z) = 0) (i j : Option V) : z i = z j := by
    by_contra h
    have H := full_graphEnergy_pos hn s p z ⟨i,j,h⟩
    rw [hmodel] at he
    exact H.ne' he
  rw [CenteredTrace.trace_eq_resistance _ hrow hsymm hnn hz]
  simp only [hmodel, pairRisk, resistance]

lemma hub_trace_eq_pairRisk (h : V) (hn : 1 < size V) (s : ℝ) (p : Sample V) :
    (CenteredTrace.centeredInverse (hubFisher h s p)).trace = pairRisk (hubModel h s p) := by
  have hrow : ∀ i, ∑ j, hubFisher h s p i j = 0 := laplacian_row_zero _
  have hsymm : (hubFisher h s p)ᵀ = hubFisher h s p := by
    ext i j
    exact laplacian_symm _ (conductance_symm _ (hubAllocation_symm h) s p) j i
  have hmodel (z : Sample V) : z ⬝ᵥ (hubFisher h s p *ᵥ z) = hubModel h s p z :=
    hub_laplacian_model _ _ _ _
  have hnn (z : Sample V) : 0 ≤ z ⬝ᵥ (hubFisher h s p *ᵥ z) := by
    rw [hmodel]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hubC_nonneg h hn s p i) (sq_nonneg _)
  have hz (z : Sample V) (he : z ⬝ᵥ (hubFisher h s p *ᵥ z) = 0) (i j : Option V) : z i = z j := by
    by_contra hne
    have H := hub_graphEnergy_pos h hn s p z ⟨i,j,hne⟩
    rw [hmodel] at he
    exact H.ne' he
  rw [CenteredTrace.trace_eq_resistance _ hrow hsymm hnn hz]
  simp only [hmodel, pairRisk, resistance]

noncomputable def fullTraceRisk (V : Type*) [Fintype V] [DecidableEq V] (s : ℝ) : ℝ :=
  ∫ p : Sample V, (CenteredTrace.centeredInverse (fullFisher s p)).trace
    ∂iidGaussian (Option V)

noncomputable def hubTraceRisk (h : V) (s : ℝ) : ℝ :=
  ∫ p : Sample V, (CenteredTrace.centeredInverse (hubFisher h s p)).trace
    ∂iidGaussian (Option V)

lemma fisher_traces_integrable (h : V) (hn : 1 < size V) (s : ℝ) :
    Integrable (fun p : Sample V => (CenteredTrace.centeredInverse (fullFisher s p)).trace)
       (iidGaussian (Option V)) ∧
    Integrable (fun p : Sample V => (CenteredTrace.centeredInverse (hubFisher h s p)).trace)
       (iidGaussian (Option V)) := by
  simp_rw [full_trace_eq_pairRisk hn s, hub_trace_eq_pairRisk h hn s]
  exact ⟨fullRisk_integrable hn s, hubRisk_integrable h hn s⟩

theorem explicit_unbounded_fisher_trace_ratio (n : ℕ) (hn : 2 ≤ n) (h : Fin (n^4)) :
    0 < hubTraceRisk h n ∧
    (n : ℝ)^2 / ratioConstant ≤ fullTraceRisk (Fin (n^4)) n / hubTraceRisk h n := by
  have hnR : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : 1 < size (Fin (n^4)) := by
    have H : (2:ℝ)^4 ≤ (n:ℝ)^4 := pow_le_pow_left₀ (by norm_num) hnR 4
    rw [show size (Fin (n^4)) = (n:ℝ)^4 by simp [size]]
    linarith
  unfold fullTraceRisk hubTraceRisk
  simp_rw [full_trace_eq_pairRisk hs, hub_trace_eq_pairRisk h hs]
  exact ⟨hubRisk_pos h hs n, explicit_unbounded_ratio n hn h⟩

#print axioms explicit_unbounded_fisher_trace_ratio
#print axioms fisher_traces_integrable


theorem arbitrarily_bad_centered_fisher_A_risk (T : ℝ) :
    ∃ (n : ℕ) (h : Fin (n^4)), 2 ≤ n ∧ 0 < hubTraceRisk h n ∧
      T < fullTraceRisk (Fin (n^4)) n / hubTraceRisk h n := by
  obtain ⟨n, hN⟩ := exists_nat_gt (max 2 (T*ratioConstant))
  have hN2 : (2 : ℝ) < (n : ℝ) := (le_max_left _ _).trans_lt hN
  have hN2' : 2 ≤ n := by exact_mod_cast hN2.le
  have hpos : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) hN2'
  have h : Fin (n^4) := ⟨0, pow_pos hpos _⟩
  obtain ⟨H0, H⟩ := explicit_unbounded_fisher_trace_ratio n hN2' h
  refine ⟨n,h,hN2',H0,?_⟩
  apply lt_of_lt_of_le _ H
  apply (lt_div_iff₀ ratioConstant_pos).mpr
  have G : T*ratioConstant < (n:ℝ) := (le_max_right _ _).trans_lt hN
  nlinarith

#print axioms arbitrarily_bad_centered_fisher_A_risk

end BradleyTerryA
