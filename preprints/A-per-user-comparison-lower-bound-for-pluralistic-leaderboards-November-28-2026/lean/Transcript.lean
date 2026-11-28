import BudgetSlots
import ProjectedLaw

noncomputable section
open scoped BigOperators Polynomial
namespace Leaderboard
open QueryTree

variable {I S : Type*} [Fintype I] [DecidableEq I] {n r : ℕ}

def slots (n r : ℕ) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun x => x ≠ 0 ∧ x.val ≤ 2*r

theorem zero_not_slots : (0 : Fin (n+1)) ∉ slots n r := by simp [slots]

theorem mem_insert_slots (x : Fin (n+1)) (hx : x.val ≤ 2*r) :
    x ∈ insert 0 (slots n r) := by
  by_cases h : x = 0 <;> simp [slots, h, hx]

theorem slots_card_le (n r : ℕ) : (slots n r).card ≤ 2*r := by
  classical
  let f : Fin (n+1) → ℕ := fun x => x.val-1
  apply (Finset.card_le_card_of_injOn f ?_ ?_).trans_eq (Finset.card_range _)
  · intro a ha
    obtain ⟨hne,hv⟩ := (Finset.mem_filter.mp ha).2
    have hpos : 0 < a.val := by
      by_contra! hh
      exact hne (Fin.ext (by simpa using hh))
    exact Finset.mem_range.mpr (by dsimp [f]; omega)
  · intro a ha b hb he
    have hp (x : Fin (n+1)) (hx : x ∈ slots n r) : 0 < x.val := by
      by_contra! hh
      exact (Finset.mem_filter.mp hx).2.1 (Fin.ext (by simpa using hh))
    have h₁ := hp a ha
    have h₂ := hp b hb
    apply Fin.ext
    dsimp only [f] at he
    omega

def capped (t : QueryTree (RankQuery I n) S) (r : ℕ) :=
  ∀ z ∈ leaves t, ∀ i, perUser z.1 i ≤ r

def good (r d : ℕ) (v : I → BallotData n) :=
  ∀ i, ¬ leak (slots n r) 0 d (v i).1

def rowEvent (p : List (RankQuery I n × Bool)) (i : I) (v : BallotData n) :=
  ∀ z ∈ p, z.1.1 = i →
    decide (markedScore v z.1.2.1 < markedScore v z.1.2.2) = z.2

omit [Fintype I] [DecidableEq I] in
theorem satisfies_rows (p : List (RankQuery I n × Bool)) (v : I → BallotData n) :
    satisfies (answer v) p ↔ ∀ i, rowEvent p i (v i) := by
  constructor
  · intro h i z hz hi
    subst i
    exact h z hz
  · intro h z hz
    exact h z.1.1 z hz rfl

theorem good_leaf_mass (L : ℝ) (μ : ℝ[X] →ₗ[ℝ] ℝ) (s : ℕ)
    (hm : ∀ k j, k ≤ s → j ≤ k → rankWeight μ k j = 1 / ((k:ℝ)+1))
    (p : List (RankQuery I n × Bool))
    (hp : ∀ z ∈ p, z.1.2.1.val ≤ 2*r ∧ z.1.2.2.val ≤ 2*r) :
    eventMass (panelMass L μ (fun _ : I => (0 : Fin (n+1))))
      (fun v => good r (s+1) v ∧ satisfies (answer v) p) =
    eventMass (panelMass L uniformWeight (fun _ : I => (0 : Fin (n+1))))
      (fun v => good r (s+1) v ∧ satisfies (answer v) p) := by
  have he : (fun v : I → BallotData n => good r (s+1) v ∧ satisfies (answer v) p) =
      (fun v => ∀ i, ¬ leak (slots n r) 0 (s+1) (v i).1 ∧ rowEvent p i (v i)) := by
    funext v; apply propext
    rw [satisfies_rows]
    exact forall_and.symm
  rw [he]
  unfold panelMass
  apply product_event_transport _ _ (fun i v => ¬ leak (slots n r) 0 (s+1) v.1 ∧ rowEvent p i v)
    (fun i v => ¬ leak (slots n r) 0 (s+1) v.1 ∧ rowEvent p i v)
  intro i
  apply marked_good_event L μ 0 (slots n r) zero_not_slots hm
  intro v w h
  have eq (z : RankQuery I n × Bool) (hz : z ∈ p) :
      decide (markedScore v z.1.2.1 < markedScore v z.1.2.2) =
        decide (markedScore w z.1.2.1 < markedScore w z.1.2.2) := by
    obtain ⟨h₁,h₂⟩ := hp z hz
    have hxy := h _ (mem_insert_slots _ h₁) _ (mem_insert_slots _ h₂)
    by_cases hv : markedScore v z.1.2.1 < markedScore v z.1.2.2
    · simp [hv,hxy.mp hv]
    · have hw := fun hh => hv (hxy.mpr hh)
      simp only [decide_eq_false hv, decide_eq_false hw]
  constructor <;> intro hv z hz hi
  · exact (eq z hz).symm.trans (hv z hz hi)
  · exact (eq z hz).trans (hv z hz hi)

def masked {Ω : Type*} (w : Ω → ℝ) (G : Ω → Prop) (x : Ω) : ℝ :=
  open Classical in if G x then w x else 0

theorem masked_event {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (G E : Ω → Prop) :
    eventMass (masked w G) E = eventMass w (fun v => G v ∧ E v) := by
  classical
  unfold eventMass
  apply Finset.sum_congr rfl
  intro v _
  by_cases hg : G v <;> by_cases he : E v <;> simp [masked,hg,he]

theorem good_output_mass (L : ℝ) (μ : ℝ[X] →ₗ[ℝ] ℝ) (s : ℕ)
    (hm : ∀ k j, k ≤ s → j ≤ k → rankWeight μ k j = 1 / ((k:ℝ)+1))
    (a : I → Fin (n+1)) (t : QueryTree (RankQuery I n) S) (ht : capped t r) (E : S → Prop) :
    eventMass (panelMass L μ (fun _ : I => (0 : Fin (n+1)))) (fun v =>
      good r (s+1) v ∧ E (run (answer v) (recode (discover a) [] t))) =
    eventMass (panelMass L uniformWeight (fun _ : I => (0 : Fin (n+1)))) (fun v =>
      good r (s+1) v ∧ E (run (answer v) (recode (discover a) [] t))) := by
  classical
  rw [← masked_event, ← masked_event]
  let f := fun v : I → BallotData n => run (answer v) (recode (discover a) [] t)
  have event_as_expectation (w : (I → BallotData n) → ℝ) :
      eventMass w (fun v => E (f v)) = ∑ v, w v * (if E (f v) then 1 else 0) := by
    unfold eventMass
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp
  change eventMass _ (fun v => E (f v)) = eventMass _ (fun v => E (f v))
  rw [event_as_expectation, event_as_expectation]
  dsimp only [f]
  let payoff (y : S) : ℝ := if E y then 1 else 0
  rw [expectation_paths _ answer _ payoff, expectation_paths _ answer _ payoff,
    leaves_recode, List.map_map, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  simp only [Function.comp_apply, masked_event]
  rw [good_leaf_mass L μ s hm _ (fun w hw => recodePath_slot_bound a z.1 r (ht z hz) w hw)]

end Leaderboard
#print axioms Leaderboard.good_output_mass
