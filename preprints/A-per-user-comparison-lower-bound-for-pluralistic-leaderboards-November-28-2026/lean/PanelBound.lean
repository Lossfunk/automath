import Transcript
import Mathlib.Data.Nat.Choose.Bounds

noncomputable section
open scoped BigOperators Polynomial
namespace Leaderboard
open QueryTree

variable {I S : Type*} [Fintype I] [DecidableEq I] {n r : ℕ}

theorem flag_marginal {n : ℕ} (L : ℝ) (P : (Fin (n+1) → Bool) → Prop) :
    eventMass (markedWeight L uniformWeight n 0) (fun v => P v.1) =
      eventMass (flagWeight L) P := by
  classical
  unfold eventMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : P f
  · simp only [hf, if_true, markedWeight, ite_self, ← Finset.mul_sum]
    rw [Fintype.sum_prod_type, sum_separable]
    simp only [rowMass_total, uniformWeight_one]
    ring
  · simp [hf]

theorem panel_total (L : ℝ) {μ : ℝ[X] →ₗ[ℝ] ℝ} (hμ : μ 1 = 1)
    (a : I → Fin (n+1)) : (∑ v, panelMass L μ a v) = 1 := by
  unfold panelMass
  rw [productWeight_sum]
  simp only [markedWeight_total L μ hμ, Finset.prod_const_one]

omit [DecidableEq I] in
theorem panel_nonneg (L : ℝ) (hL : 0 ≤ L) (h1 : L ≤ 1) {μ : ℝ[X] →ₗ[ℝ] ℝ}
    (hμ : ∀ k j, 0 ≤ rankWeight μ k j) (a : I → Fin (n+1)) (v : I → BallotData n) :
    0 ≤ panelMass L μ a v := productWeight_nonneg _ (fun i => markedWeight_nonneg L hL h1 μ hμ n (a i)) v

theorem panel_flag_event (L : ℝ) (P : (Fin (n+1) → Bool) → Prop) (i : I) :
    eventMass (panelMass L uniformWeight (fun _ : I => (0 : Fin (n+1)))) (fun v => P (v i).1) =
      eventMass (flagWeight L) P := by
  classical
  let e (j : I) (v : BallotData n) := j = i → P v.1
  have he : (fun v : I → BallotData n => P (v i).1) = fun v => ∀ j, e j (v j) := by
    funext v; apply propext; constructor
    · rintro hv j rfl; exact hv
    · intro hv; exact hv i rfl
  rw [he]
  unfold panelMass
  rw [product_eventMass _ e, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hr : ∏ j ∈ Finset.univ.erase i, eventMass (markedWeight L uniformWeight n 0) (e j) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have hn := (Finset.mem_erase.mp hj).1
    simp [eventMass, e, hn, markedWeight_total L _ uniformWeight_one]
  rw [hr, mul_one]
  simpa only [e, implies_true, true_implies] using flag_marginal L P

theorem uniform_rank_nonneg (k j : ℕ) : 0 ≤ rankWeight uniformWeight k j := by
  by_cases h : j ≤ k
  · rw [uniformWeight_rank _ _ h]; positivity
  · rw [rankWeight_eq_choose_mul, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]
    simp

theorem panel_leak (L : ℝ) (hL : 0 ≤ L) (h1 : L ≤ 1) (d : ℕ) :
    eventMass (panelMass L uniformWeight (fun _ : I => (0 : Fin (n+1))))
      (fun v => ¬ good r d v) ≤ (Fintype.card I : ℝ) * ((2*r).choose d : ℝ) * L^(d+1) := by
  classical
  let w := panelMass L uniformWeight (fun _ : I => (0 : Fin (n+1)))
  have hnon : ∀ v, 0 ≤ w v := panel_nonneg L hL h1 (uniform_rank_nonneg) _
  have he : (fun v : I → BallotData n => ¬ good r d v) =
      (fun v => ∃ i ∈ (Finset.univ : Finset I), leak (slots n r) 0 d (v i).1) := by
    funext v; simp [good]
  rw [he]
  apply (eventMass_finset_union w hnon _ (fun i v => leak (slots n r) 0 d (v i).1)).trans
  have hrow (i : I) : eventMass w (fun v => leak (slots n r) 0 d (v i).1) ≤
      ((2*r).choose d : ℝ) * L^(d+1) := by
    rw [show eventMass w (fun v => leak (slots n r) 0 d (v i).1) = _ from panel_flag_event L _ i]
    apply (challenger_flag_leak L hL h1 0 (slots n r) zero_not_slots d).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose d (slots_card_le n r)) (by positivity)
  calc
    _ ≤ ∑ _i : I, ((2*r).choose d : ℝ) * L^(d+1) := Finset.sum_le_sum fun i _ => hrow i
    _ = _ := by simp [mul_assoc]

theorem event_as_payoff {Ω B : Type*} [Fintype Ω] (w : Ω → ℝ) (E : B → Prop) (f : Ω → B) :
    eventMass w (fun v => E (f v)) = (open Classical in ∑ v, w v * (if E (f v) then 1 else 0)) := by
  classical
  unfold eventMass
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : E (f v) <;> simp [h]

theorem transcript_lower (L : ℝ) (hL : 0 ≤ L) (h1 : L ≤ 1) (μ : ℝ[X] →ₗ[ℝ] ℝ) (s : ℕ)
    (hn : ∀ k j, 0 ≤ rankWeight μ k j)
    (hm : ∀ k j, k ≤ s → j ≤ k → rankWeight μ k j = 1 / ((k:ℝ)+1))
    (a : I → Fin (n+1)) (t : QueryTree (RankQuery I n) S) (ht : capped t r) (E : S → Prop) :
    eventMass (panelMass L uniformWeight a) (fun v => E (run (answer v) t)) ≤
    eventMass (panelMass L μ a) (fun v => E (run (answer v) t)) +
      (Fintype.card I : ℝ) * ((2*r).choose (s+1) : ℝ) * L^(s+2) := by
  classical
  let z : I → Fin (n+1) := fun _ => 0
  let w := panelMass L uniformWeight z
  let u := panelMass L μ z
  let f (v : I → BallotData n) := run (answer v) (recode (discover a) [] t)
  have re (ν : ℝ[X] →ₗ[ℝ] ℝ) :
      eventMass (panelMass L ν a) (fun v => E (run (answer v) t)) =
        eventMass (panelMass L ν z) (fun v => E (f v)) := by
    rw [event_as_payoff _ E (fun v => run (answer v) t), event_as_payoff _ E f]
    exact discovery_preserves_expectation L ν a t (fun y => if E y then 1 else 0)
  rw [re uniformWeight, re μ]
  change eventMass w (fun v => E (f v)) ≤ eventMass u (fun v => E (f v)) + _
  have hw : ∀ v, 0 ≤ w v := panel_nonneg L hL h1 (uniform_rank_nonneg) _
  have hu : ∀ v, 0 ≤ u v := panel_nonneg L hL h1 hn _
  calc
    _ ≤ eventMass w (fun v => (good r (s+1) v ∧ E (f v)) ∨ ¬good r (s+1) v) := by
      apply eventMass_mono w hw; intro v hv
      by_cases hg : good r (s+1) v
      · exact Or.inl ⟨hg,hv⟩
      · exact Or.inr hg
    _ ≤ eventMass w (fun v => good r (s+1) v ∧ E (f v)) + eventMass w (fun v => ¬good r (s+1) v) :=
      eventMass_union_bound w hw _ _
    _ = eventMass u (fun v => good r (s+1) v ∧ E (f v)) + eventMass w (fun v => ¬good r (s+1) v) := by
      rw [good_output_mass L μ s hm a t ht E]
    _ ≤ _ := add_le_add (eventMass_mono u hu fun v h => h.2) (panel_leak L hL h1 (s+1))

end Leaderboard
#print axioms Leaderboard.transcript_lower
