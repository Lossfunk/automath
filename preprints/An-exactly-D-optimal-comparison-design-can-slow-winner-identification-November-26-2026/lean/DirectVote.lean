import IIDBayes
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace FinalistSeparation

lemma minimum_le_sqrt_mul {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    min a b≤Real.sqrt (a*b) := by
  have hp := mul_nonneg ha hb
  apply (Real.le_sqrt (le_min ha hb) hp).mpr
  rw [pow_two]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min ha hb) ha

lemma sqrt_finite_product {I : Type*} (s : Finset I) (f : I → ℝ)
    (hn : ∀ i, 0≤f i) :
    Real.sqrt (∏ i∈s, f i) = ∏ i∈s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Real.sqrt_mul (hn a),ih]

/-- The likelihood decision rule achieves a product affinity upper bound. -/
theorem iid_likelihood_upper {X : Type*} [Fintype X] [DecidableEq X] (a b : X → ℝ)
    (ha : ∀ x, 0≤a x) (hb : ∀ x, 0≤b x) (N : ℕ) :
    ∃ g : (Fin N → X) → ℝ, (∀ t, 0≤g t ∧ g t≤1) ∧
      priorError a b g ≤ (∑ x, Real.sqrt (a x*b x))^N/2 := by
  let g (t : Fin N → X) : ℝ := if iidMass b t ≤ iidMass a t then 1 else 0
  have hg t : 0≤g t ∧ g t≤1 := by unfold g; split <;> norm_num
  refine ⟨g,hg,?_⟩
  have hpoint (t : Fin N → X) :
      iidMass a t*(1-g t)+iidMass b t*g t = min (iidMass a t) (iidMass b t) := by
    unfold g
    split
    · rename_i ht
      simp [min_eq_right ht]
    · rename_i ht
      simp [min_eq_left (le_of_lt (lt_of_not_ge ht))]
  unfold priorError
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp_rw [hpoint]
  have hh : (∑ t : Fin N → X, Real.sqrt (iidMass a t * iidMass b t)) =
      (∑ x, Real.sqrt (a x*b x))^N := by
    simp only [iidMass,← Finset.prod_mul_distrib]
    simp_rw [sqrt_finite_product _ _ (fun i => mul_nonneg (ha _) (hb _))]
    rw [Finset.sum_pow']
    simp
  rw [← hh]
  exact Finset.sum_le_sum (fun t _ => minimum_le_sqrt_mul
    (prod_nonnegative Finset.univ _ (fun _ => ha _))
    (prod_nonnegative Finset.univ _ (fun _ => hb _)))

theorem direct_comparison_upper (p : ℝ) (hp : 1/2 < p) (hp₁ : p≤1) (N : ℕ) :
    ∃ g : (Fin N → Bool) → ℝ, (∀ t, 0≤g t ∧ g t≤1) ∧
      priorError (bernMass p) (bernMass (1-p)) g ≤
        (2*Real.sqrt (p*(1-p)))^N/2 := by
  have h : 0≤p := by linarith
  have hc : 0≤1-p ∧ 1-p≤1 := ⟨by linarith,by linarith⟩
  obtain ⟨g,hg,he⟩ := iid_likelihood_upper (bernMass p) (bernMass (1-p))
    (bernMass_pos ⟨h,hp₁⟩) (bernMass_pos hc) N
  refine ⟨g,hg,?_⟩
  have e : (∑ x : Bool, Real.sqrt (bernMass p x*bernMass (1-p) x)) =
      2*Real.sqrt (p*(1-p)) := by rw [Fintype.sum_bool]; simp [bernMass,mul_comm,two_mul]
  rwa [e] at he

#print axioms direct_comparison_upper
end FinalistSeparation
