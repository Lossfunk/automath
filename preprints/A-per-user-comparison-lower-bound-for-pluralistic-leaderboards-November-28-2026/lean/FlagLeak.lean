import ProductFlags
import Mathlib.Data.Finset.Powerset

noncomputable section
open scoped BigOperators
namespace Leaderboard

theorem eventMass_finset_union {Ω T : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (t : Finset T) (p : T → Ω → Prop) :
    eventMass w (fun x => ∃ a ∈ t, p a x) ≤ ∑ a ∈ t, eventMass w (p a) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      unfold eventMass
      simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      have hp : (fun x => ∃ b ∈ insert a t, p b x) =
          (fun x => p a x ∨ ∃ b ∈ t, p b x) := by
        funext x
        apply propext
        simp only [Finset.mem_insert, exists_eq_or_imp]
      rw [hp]
      exact (eventMass_union_bound w hw _ _).trans (add_le_add_left ih _)

/-- Union bound for a distinguished flagged position and at least d flagged
ordinary positions. Valid even if d exceeds the number of ordinary slots. -/
theorem challenger_flag_leak {U : Type*} [Fintype U] [DecidableEq U] (L : ℝ)
    (hL : 0 ≤ L) (h1 : L ≤ 1) (a : U) (t : Finset U) (ha : a ∉ t) (d : ℕ) :
    eventMass (flagWeight L) (fun f => f a = true ∧ d ≤ (t.filter fun u => f u = true).card) ≤
      (t.card.choose d : ℝ) * L ^ (d+1) := by
  classical
  let p (v : Finset U) (f : U → Bool) := ∀ u ∈ insert a v, f u = true
  have hs : ∀ f : U → Bool, (f a = true ∧ d ≤ (t.filter fun u => f u = true).card) →
      ∃ v ∈ t.powersetCard d, p v f := by
    intro f hf
    obtain ⟨v, hvt, hcard⟩ := Finset.exists_subset_card_eq hf.2
    have hsub : v ⊆ t := hvt.trans (Finset.filter_subset _ _)
    refine ⟨v, Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, ?_⟩
    intro u hu
    obtain rfl | huv := Finset.mem_insert.mp hu
    · exact hf.1
    · exact (Finset.mem_filter.mp (hvt huv)).2
  apply (eventMass_mono (flagWeight L) (flagWeight_nonneg hL h1) hs).trans
  apply (eventMass_finset_union (flagWeight L) (flagWeight_nonneg hL h1) _ p).trans
  apply le_of_eq
  calc
    _ = ∑ _v ∈ t.powersetCard d, L^(d+1) := by
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hv
      have hav : a ∉ v := fun hh => ha (hsub hh)
      rw [show eventMass (flagWeight L) (p v) = L^((insert a v).card) from all_true_mass L _,
        Finset.card_insert_of_not_mem hav, hcard]
    _ = _ := by simp [Finset.card_powersetCard]

end Leaderboard

#print axioms Leaderboard.challenger_flag_leak
