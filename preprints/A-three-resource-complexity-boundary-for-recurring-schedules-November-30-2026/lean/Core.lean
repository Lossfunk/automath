import Mathlib.Tactic.Tauto
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Basic

namespace PolyPhase

def Meets (p : ℕ) (X : ℕ → Prop) : Prop := ∀ t, ∃ j < p, X (t + j)

def Apart (X Y : ℕ → Prop) : Prop := ∀ t, ¬ (X t ∧ Y t)

lemma Apart.symm {X Y : ℕ → Prop} (h : Apart X Y) : Apart Y X := fun t h' => h t h'.symm

end PolyPhase

namespace PolyDensity23
open PolyPhase

/-- A two-day edge and a conflicting three-day edge exhaust the
middle of any three-day interval on which the first edge is absent. -/
lemma long_iff_missing_short {S L : ℕ → Prop}
    (hs : Meets 2 S) (hl : Meets 3 L) (ha : Apart S L) (t : ℕ) :
    L (t+1) ↔ ¬ S (t+1) := by
  constructor
  · exact fun h h' => ha (t+1) ⟨h',h⟩
  · intro h
    have h0 : S t := by
      obtain ⟨j,hj,hh⟩ := hs t
      interval_cases j
      · simpa using hh
      · exact False.elim (h hh)
    have h2 : S (t+2) := by
      obtain ⟨j,hj,hh⟩ := hs (t+1)
      interval_cases j
      · exact False.elim (h (by simpa using hh))
      · exact hh
    obtain ⟨j,hj,hh⟩ := hl t
    interval_cases j
    · exact False.elim (ha t ⟨h0,by simpa using hh⟩)
    · exact hh
    · exact False.elim (ha (t+2) ⟨h2,hh⟩)

/-- An alternating chain of shorts and longs propagates equality among
the longs, in any schedule (not just periodic schedules). -/
lemma chain_sync {s : ℕ} (S L : ℕ → ℕ → Prop)
    (hs : ∀ i < s, Meets 2 (S i)) (hl : ∀ i ≤ s, Meets 3 (L i))
    (hleft : ∀ i < s, Apart (S i) (L i))
    (hright : ∀ i < s, Apart (S i) (L (i+1)))
    (i : ℕ) (hi : i ≤ s) (t : ℕ) : L 0 (t+1) ↔ L i (t+1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : i < s := by omega
    exact (ih (by omega)).trans
      ((long_iff_missing_short (hs i h) (hl i (by omega)) (hleft i h) t).trans
        (long_iff_missing_short (hs i h) (hl (i+1) hi) (hright i h) t).symm)

/-- The alternating chain, closed by a long-long conflict, is
unschedulable. This applies to arbitrary infinite schedules. -/
theorem alternating_odd_cycle_obstruction {s : ℕ} (S L : ℕ → ℕ → Prop)
    (hs : ∀ i < s, Meets 2 (S i)) (hl : ∀ i ≤ s, Meets 3 (L i))
    (hleft : ∀ i < s, Apart (S i) (L i))
    (hright : ∀ i < s, Apart (S i) (L (i+1)))
    (hclose : Apart (L 0) (L s)) : False := by
  obtain ⟨j,_,hj⟩ := hl 0 (Nat.zero_le _) 1
  have hh : L 0 (j+1) := by simpa [Nat.add_comm] using hj
  exact hclose (j+1) ⟨hh,(chain_sync S L hs hl hleft hright s le_rfl j).mp hh⟩

def Phase (c : Fin 3) (t : ℕ) : Prop := t % 3 = c.val

lemma phase_meets (c : Fin 3) : Meets 3 (Phase c) := by
  intro t
  refine ⟨(c.val + 3 - t % 3) % 3, Nat.mod_lt _ (by decide), ?_⟩
  unfold Phase
  omega

lemma phase_compl_meets (c : Fin 3) : Meets 2 (fun t => ¬ Phase c t) := by
  intro t
  by_cases h : Phase c t
  · refine ⟨1, by decide, ?_⟩
    unfold Phase at *
    omega
  · exact ⟨0, by decide, by simpa using h⟩

/-- The three-color constraint is sufficient. A short uses the
complement of its omitted residue; a long uses its assigned residue. -/
theorem calendar_from_colors {E : Type*} (short : E → Prop) [DecidablePred short]
    (conflict : E → E → Prop) (c : E → Fin 3)
    (hSS : ∀ a b, conflict a b → short a → short b → False)
    (hEq : ∀ a b, conflict a b → (short a ↔ ¬ short b) → c a = c b)
    (hNe : ∀ a b, conflict a b → ¬ short a → ¬ short b → c a ≠ c b) :
    ∃ X : E → ℕ → Prop, (∀ e, Meets (if short e then 2 else 3) (X e)) ∧
      (∀ a b, conflict a b → Apart (X a) (X b)) ∧
      (∀ e t, X e (t+3) ↔ X e t) := by
  refine ⟨fun e t => if short e then ¬ Phase (c e) t else Phase (c e) t, ?_, ?_, ?_⟩
  · intro e
    by_cases h : short e
    · simpa [h] using phase_compl_meets (c e)
    · simpa [h] using phase_meets (c e)
  · intro a b hab t ht
    by_cases ha : short a <;> by_cases hb : short b
    · exact hSS a b hab ha hb
    · have hc := hEq a b hab (by simp [ha,hb])
      simp [ha,hb,hc] at ht
    · have hc := hEq a b hab (by simp [ha,hb])
      simp [ha,hb,hc] at ht
    · have hne := hNe a b hab ha hb
      simp only [ha, hb, if_false, Phase] at ht
      apply hne
      exact Fin.ext (ht.1.symm.trans ht.2)
  · intro e t
    simp [Phase, Nat.add_mod]

#print axioms alternating_odd_cycle_obstruction
#print axioms calendar_from_colors
end PolyDensity23
