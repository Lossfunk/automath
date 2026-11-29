import Mathlib.Tactic.Tauto
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Basic

namespace PolyPhase

def Meets (p : ℕ) (X : ℕ → Prop) : Prop :=
  ∀ t, ∃ j < p, X (t + j)

def Apart (X Y : ℕ → Prop) : Prop := ∀ t, ¬ (X t ∧ Y t)

lemma Apart.symm {X Y : ℕ → Prop} (h : Apart X Y) : Apart Y X := fun t h' => h t h'.symm

noncomputable def cnt (X : Prop) : ℕ := by classical exact if X then 1 else 0

lemma cnt_le (P : Prop) : cnt P ≤ 1 := by classical by_cases h : P <;> simp [cnt, h]

lemma cnt_eq_one {P : Prop} : cnt P = 1 ↔ P := by
  classical
  by_cases h : P <;> simp [cnt, h]

lemma cnt_eq_zero {P : Prop} : cnt P = 0 ↔ ¬ P := by
  classical
  by_cases h : P <;> simp [cnt, h]

lemma cnt_three {A B C : Prop} (ab : ¬ (A ∧ B)) (ac : ¬ (A ∧ C)) (bc : ¬ (B ∧ C)) :
    cnt A + cnt B + cnt C ≤ 1 := by
  classical
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> simp_all [cnt]

lemma cnt_four {A B C D : Prop} (ab : ¬ (A ∧ B)) (ac : ¬ (A ∧ C)) (ad : ¬ (A ∧ D))
    (bc : ¬ (B ∧ C)) (bd : ¬ (B ∧ D)) (cd : ¬ (C ∧ D)) :
    cnt A + cnt B + cnt C + cnt D ≤ 1 := by
  classical
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> by_cases d : D <;> simp_all [cnt]

lemma meets_two (X : ℕ → Prop) (h : Meets 2 X) (t : ℕ) :
    1 ≤ cnt (X t) + cnt (X (t + 1)) := by
  obtain ⟨j, hj, h'⟩ := h t
  interval_cases j
  · have : cnt (X t) = 1 := cnt_eq_one.mpr h'
    omega
  · have : cnt (X (t+1)) = 1 := cnt_eq_one.mpr h'
    omega

lemma meets_four (X : ℕ → Prop) (h : Meets 4 X) (t : ℕ) :
    1 ≤ cnt (X t) + cnt (X (t + 1)) + cnt (X (t + 2)) + cnt (X (t + 3)) := by
  obtain ⟨j, hj, h'⟩ := h t
  interval_cases j <;> have z := cnt_eq_one.mpr h' <;> simp only [Nat.add_zero] at z <;> omega

lemma short_long_star_count {X Y Z : ℕ → Prop}
    (hx : Meets 2 X) (hy : Meets 4 Y) (hz : Meets 4 Z)
    (hxy : Apart X Y) (hxz : Apart X Z) (hyz : Apart Y Z) (t : ℕ) :
    cnt (X t) + cnt (X (t+1)) = 1 ∧
    cnt (Y t) + cnt (Y (t+1)) + cnt (Y (t+2)) + cnt (Y (t+3)) = 1 ∧
    cnt (Z t) + cnt (Z (t+1)) + cnt (Z (t+2)) + cnt (Z (t+3)) = 1 := by
  have h0 := meets_two X hx t
  have h2 := meets_two X hx (t+2)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h2
  have h4 := meets_four Y hy t
  have h5 := meets_four Z hz t
  have day (s : ℕ) := cnt_three (hxy s) (hxz s) (hyz s)
  have d0 := day t
  have d1 := day (t+1)
  have d2 := day (t+2)
  have d3 := day (t+3)
  constructor
  · omega
  constructor <;> omega

lemma short_long_star {X Y Z : ℕ → Prop}
    (hx : Meets 2 X) (hy : Meets 4 Y) (hz : Meets 4 Z)
    (hxy : Apart X Y) (hxz : Apart X Z) (hyz : Apart Y Z) :
    (∀ t, X (t + 1) ↔ ¬ X t) ∧
    (∀ t, Y (t+4) ↔ Y t) ∧ (∀ t, Z (t+4) ↔ Z t) := by
  let loc := short_long_star_count hx hy hz hxy hxz hyz
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have := (loc t).1
    rw [← cnt_eq_one (P := X (t+1)), ← cnt_eq_zero (P := X t)]
    omega
  · intro t
    have a := (loc t).2.1
    have b := (loc (t+1)).2.1
    simp only [Nat.add_assoc, Nat.reduceAdd] at b
    rw [← cnt_eq_one (P := Y (t+4)), ← cnt_eq_one (P := Y t)]
    omega
  · intro t
    have a := (loc t).2.2
    have b := (loc (t+1)).2.2
    simp only [Nat.add_assoc, Nat.reduceAdd] at b
    rw [← cnt_eq_one (P := Z (t+4)), ← cnt_eq_one (P := Z t)]
    omega

lemma phase_at {X : ℕ → Prop} (h : ∀ t, X (t+1) ↔ ¬ X t) (t : ℕ) :
    X t ↔ ((t % 2 = 0) ↔ X 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    change X (t+1) ↔ (((t+1) % 2 = 0) ↔ X 0)
    rw [h t, ih]
    have hs : ((t+1) % 2 = 0) ↔ ¬ (t % 2 = 0) := by omega
    rw [hs]
    tauto

lemma long_phase {X Y : ℕ → Prop} (h : ∀ t, X (t+1) ↔ ¬ X t) (hx : Apart X Y)
    (t : ℕ) (y : Y t) : (t % 2 = 0) ↔ ¬ X 0 := by
  have h' : ¬ X t := fun x => hx t ⟨x, y⟩
  rw [phase_at h t] at h'
  tauto

lemma same_phase {X Y Z : ℕ → Prop} (hx : ∀ t, X (t+1) ↔ ¬ X t)
    (hy : ∀ t, Y (t+1) ↔ ¬ Y t) (hz : Meets 4 Z)
    (a : Apart X Z) (b : Apart Y Z) : X 0 ↔ Y 0 := by
  obtain ⟨t, -, ht⟩ := hz 0
  rw [Nat.zero_add] at ht
  have u := long_phase hx a t ht
  have v := long_phase hy b t ht
  tauto

end PolyPhase
