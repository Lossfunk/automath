import FiniteBayes
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators
namespace FinalistSeparation

noncomputable def iidMass {X : Type*} (f : X → ℝ) {N : ℕ} (x : Fin N → X) : ℝ :=
  ∏ i, f (x i)

lemma prod_nonnegative {I : Type*} (S : Finset I) (f : I → ℝ)
    (h : ∀ i, 0≤f i) : 0≤∏ i∈S,f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    exact mul_nonneg (h i) ih

noncomputable def priorError {X : Type*} [Fintype X]
    (a b : X → ℝ) {N : ℕ} (g : (Fin N → X) → ℝ) : ℝ :=
  (∑ x, (iidMass a x * (1-g x) + iidMass b x * g x))/2

theorem iid_common_event_lower {X : Type*} [Fintype X] [DecidableEq X]
    (a b : X → ℝ) (S : Finset X) (N : ℕ) (g : (Fin N → X) → ℝ)
    (ha : ∀ x, 0≤a x) (hb : ∀ x, 0≤b x) (hg : ∀ t, 0≤g t ∧ g t≤1)
    (hab : ∀ x∈S, a x = b x) :
    (∑ x∈S, a x)^N/2 ≤ priorError a b g := by
  have h := common_transcript_error (iidMass a (N:=N)) (iidMass b (N:=N)) g
    (Fintype.piFinset (fun _ : Fin N => S))
    (fun _ => prod_nonnegative Finset.univ _ (fun i => ha _)) (fun _ => prod_nonnegative Finset.univ _ (fun i => hb _))
    hg (fun t ht => Finset.prod_congr rfl fun i _ => hab _ ((Fintype.mem_piFinset.mp ht) i))
  rw [Finset.sum_pow']
  exact h

noncomputable def bernMass (p : ℝ) (y : Bool) : ℝ := if y then p else 1-p

lemma bernMass_pos {p : ℝ} (h : 0≤p ∧ p≤1) (y : Bool) :
    0≤bernMass p y := by
  cases y
  · exact sub_nonneg.mpr h.2
  · exact h.1

lemma bernMass_sum (p : ℝ) : ∑ y, bernMass p y=1 := by
  rw [Fintype.sum_bool]
  simp [bernMass]

noncomputable def experiment {E : Type*}
    (p success : E → ℝ) (x : E×Bool) : ℝ :=
  p x.1 * bernMass (success x.1) x.2

/-- Selecting edges IID, failure to select any informative edge gives a
strict information-theoretic obstruction for even randomized decisions. -/
theorem pair_trial_no_hit_lower {E : Type*} [Fintype E] [DecidableEq E]
    (p s₀ s₁ : E → ℝ) (info : Finset E) (N : ℕ)
    (g : (Fin N → E×Bool) → ℝ)
    (hp : ∀ e, 0≤p e) (hps : ∑ e,p e=1)
    (h₀ : ∀ e, 0≤s₀ e ∧ s₀ e≤1) (h₁ : ∀ e, 0≤s₁ e ∧ s₁ e≤1)
    (hg : ∀ t, 0≤g t ∧ g t≤1) (eq : ∀ e∉info, s₀ e=s₁ e) :
    (1-∑ e∈info, p e)^N/2 ≤ priorError (experiment p s₀) (experiment p s₁) g := by
  let S := infoᶜ ×ˢ (Finset.univ : Finset Bool)
  have hh := iid_common_event_lower (experiment p s₀) (experiment p s₁) S N g
    (fun x => mul_nonneg (hp x.1) (bernMass_pos (h₀ _) _))
    (fun x => mul_nonneg (hp x.1) (bernMass_pos (h₁ _) _))
    hg (fun x hx => by
      have hs : x.1∉info := Finset.mem_compl.mp (Finset.mem_product.mp hx).1
      simp [experiment,eq x.1 hs])
  have he : (∑ x∈S, experiment p s₀ x)=1-∑ e∈info,p e := by
    unfold S
    rw [Finset.sum_product]
    have hsum e : (∑ b : Bool, experiment p s₀ (e,b)) = p e := by
      simp only [experiment]
      rw [←Finset.mul_sum,bernMass_sum,mul_one]
    simp_rw [hsum]
    have h := Finset.sum_compl_add_sum info p
    rw [hps] at h
    linarith
  rwa [he] at hh

#print axioms pair_trial_no_hit_lower
end FinalistSeparation
