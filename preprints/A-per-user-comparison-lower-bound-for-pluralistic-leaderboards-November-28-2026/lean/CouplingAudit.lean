import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

noncomputable section
open scoped BigOperators
namespace Leaderboard

def eventMass {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (e : Ω → Prop) : ℝ :=
  open Classical in ∑ x, if e x then w x else 0

theorem eventMass_mono {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    {e f : Ω → Prop} (h : ∀ x, e x → f x) :
    eventMass w e ≤ eventMass w f := by
  classical
  apply Finset.sum_le_sum
  intro x _
  by_cases he : e x
  · simp [he, h x he]
  · by_cases hf : f x <;> simp [he, hf, hw]

theorem eventMass_union_bound {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (e f : Ω → Prop) : eventMass w (fun x => e x ∨ f x) ≤ eventMass w e + eventMass w f := by
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases he : e x <;> by_cases hf : f x <;> simp [he, hf, hw]

theorem eventMass_complement {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hn : (∑ x, w x) = 1) (e : Ω → Prop) :
    eventMass w (fun x => ¬e x) + eventMass w e = 1 := by
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib, ← hn]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : e x <;> simp [h]

/-- A finite coupling changes the probability of any decision event by at most
the exceptional mass. No assumptions on the dependence of the two outputs. -/
theorem coupled_transfer {Ω T : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) {bad : Ω → Prop} {v₀ v₁ : Ω → T}
    (h : ∀ x, ¬bad x → v₀ x = v₁ x) (event : T → Prop) :
    eventMass w (fun x => event (v₀ x)) ≤
      eventMass w (fun x => event (v₁ x)) + eventMass w bad := by
  classical
  apply le_trans _ (eventMass_union_bound w hw _ _)
  apply eventMass_mono w hw
  intro x h0
  by_cases hb : bad x
  · exact Or.inr hb
  · exact Or.inl (h x hb ▸ h0)

/-- False-positive and false-negative errors cannot both be below 3/8 when
a coupling of the transcript laws disagrees with probability at most 1/4. -/
theorem coupled_audit {Ω T : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hn : (∑ x, w x) = 1) {bad : Ω → Prop} {v₀ v₁ : Ω → T}
    (h : ∀ x, ¬bad x → v₀ x = v₁ x) (hb : eventMass w bad ≤ 1/4) (test : T → Prop) :
    3/8 ≤ eventMass w (fun x => test (v₀ x)) ∨
      3/8 ≤ eventMass w (fun x => ¬ test (v₁ x)) := by
  have hτ := coupled_transfer hw (fun x hx => (h x hx).symm) test
  have hc := eventMass_complement w hn (fun x => test (v₁ x))
  by_contra! hm
  linarith only [hτ, hc, hm.1, hm.2, hb]

end Leaderboard
#print axioms Leaderboard.coupled_audit
