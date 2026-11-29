import Core
import Label

namespace RankThree
open PolyPhase PolyDensity23
open Classical

def Solvable {T : Type*} (S : T → Prop) (R : T → T → Prop) : Prop :=
  ∃ X : T → ℕ → Prop, (∀ a, Meets (if S a then 2 else 3) (X a)) ∧
     ∀ a b, R a b → Apart (X a) (X b)

def SolvableThree {T : Type*} (S : T → Prop) (R : T → T → Prop) : Prop :=
  ∃ X : T → ℕ → Prop, (∀ a, Meets (if S a then 2 else 3) (X a)) ∧
     (∀ a b, R a b → Apart (X a) (X b)) ∧ ∀ a t, X a (t+3) ↔ X a t

def SignedColors {T : Type*} (S : T → Prop) (R : T → T → Prop) : Prop :=
  ∃ c : T → C, (∀ a b, R a b → (S a ↔ ¬ S b) → c a = c b) ∧
    (∀ a b, R a b → ¬ S a → ¬ S b → c a ≠ c b)

lemma schedule_extract {T : Type*} (S : T → Prop) (R : T → T → Prop)
    (h : Solvable S R) : SignedColors S R := by
  classical
  obtain ⟨X,hM,hD⟩ := h
  let flag (a : T) (i : C) : Prop := if S a then ¬ X a (i.val+1) else X a (i.val+1)
  let color (a : T) : C := if hp : ∃ i, flag a i then Classical.choose hp else 0
  have act (a : T) (ha : ¬ S a) : flag a (color a) := by
    have hm : Meets 3 (X a) := by simpa [ha] using hM a
    obtain ⟨i,hi,hh⟩ := hm 1
    have hp : ∃ i, flag a i := ⟨⟨i,hi⟩, by simpa [flag,ha,Nat.add_comm] using hh⟩
    simpa only [color,dif_pos hp] using Classical.choose_spec hp
  refine ⟨color, ?_, ?_⟩
  · intro a b hab he
    suffices hh : flag a = flag b by simp only [color, hh]
    funext i
    apply propext
    by_cases ha : S a
    · have hb := he.mp ha
      have ha' : Meets 2 (X a) := by simpa [ha] using hM a
      have hb' : Meets 3 (X b) := by simpa [hb] using hM b
      simpa [flag,ha,hb] using (long_iff_missing_short ha' hb' (hD a b hab) i.val).symm
    · have hb : S b := by tauto
      have ha' : Meets 3 (X a) := by simpa [ha] using hM a
      have hb' : Meets 2 (X b) := by simpa [hb] using hM b
      simpa [flag,ha,hb] using long_iff_missing_short hb' ha' (hD a b hab).symm i.val
  · intro a b hab ha hb h
    have hx := act a ha
    have hy := act b hb
    rw [← h] at hy
    simp only [flag,ha,hb,if_false] at hx hy
    exact hD a b hab _ ⟨hx,hy⟩

lemma schedule_from_signed {T : Type*} (S : T → Prop) (R : T → T → Prop)
    (hSS : ∀ a b, R a b → S a → S b → False)
    (h : SignedColors S R) : SolvableThree S R := by
  classical
  obtain ⟨c,hcross,hne⟩ := h
  exact calendar_from_colors S R c hSS hcross hne

lemma schedule_three_iff {T : Type*} (S : T → Prop) (R : T → T → Prop)
    (hSS : ∀ a b, R a b → S a → S b → False) : Solvable S R ↔ SolvableThree S R :=
  ⟨fun h => schedule_from_signed S R hSS (schedule_extract S R h),
   fun ⟨X,hM,hD,_⟩ => ⟨X,hM,hD⟩⟩

#print axioms schedule_three_iff
end RankThree
