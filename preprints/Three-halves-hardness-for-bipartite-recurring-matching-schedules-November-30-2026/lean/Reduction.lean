import Saturation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

namespace PolyPhase

def IsEven (r : Fin 4) : Bool := r.val % 2 == 0

def Balanced (b : Fin 4 → Bool) : Prop :=
  (b 0).toNat + (b 1).toNat + (b 2).toNat + (b 3).toNat = 2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma clause_slots (b : Fin 4 → Bool) :
    Balanced b ↔ ∃ r : Fin 4 → Fin 4, Function.Injective r ∧ ∀ j, IsEven (r j) = b j := by
  revert b
  unfold Balanced IsEven Function.Injective
  decide

lemma meets_four_slot {X : ℕ → Prop} (h : Meets 4 X) : ∃ r : Fin 4, X r := by
  obtain ⟨j, hj, hjX⟩ := h 0
  exact ⟨⟨j, hj⟩, by simpa using hjX⟩

def Phase (r : Fin 4) : ℕ → Prop := fun t => t % 4 = r.val

def Short (b : Bool) : ℕ → Prop := fun t => (t % 2 = 0) ↔ b = false

lemma meets_phase (r : Fin 4) : Meets 4 (Phase r) := by
  intro t
  have hr := r.isLt
  refine ⟨(r.val + 4 - t % 4) % 4, Nat.mod_lt _ (by decide), ?_⟩
  unfold Phase
  omega

lemma meets_short (b : Bool) : Meets 2 (Short b) := by
  intro t
  by_cases h : t % 2 = 0 <;> cases b <;> simp_all [Short]
  · exact ⟨0, by decide, by simp [h]⟩
  · exact ⟨1, by decide, by omega⟩
  · exact ⟨1, by decide, by omega⟩
  · exact ⟨0, by decide, by simp [h]⟩

lemma apart_phase {r s : Fin 4} (h : r ≠ s) : Apart (Phase r) (Phase s) := by
  rintro t ⟨a,b⟩
  exact h (Fin.ext (a.symm.trans b))

lemma apart_short {b : Bool} {r : Fin 4} (h : IsEven r = b) :
    Apart (Short b) (Phase r) := by
  rintro t ⟨a,c⟩
  have hr : t % 2 = r.val % 2 := by unfold Phase at c; omega
  unfold Short at a
  rw [hr] at a
  subst b
  simp [IsEven] at a
  omega

def flip (r : Fin 4) : Fin 4 := ⟨(r.val + 2) % 4, Nat.mod_lt _ (by decide)⟩
def defaultSlot (b : Bool) : Fin 4 := if b then 0 else 1

lemma flip_ne (r : Fin 4) : r ≠ flip r := by
  fin_cases r <;> decide

lemma flip_even (r : Fin 4) : IsEven (flip r) = IsEven r := by
  fin_cases r <;> decide

lemma default_even (b : Bool) : IsEven (defaultSlot b) = b := by
  cases b <;> decide

/-- Each occurrence has its own port, even if a formula repeats a variable. -/
structure Formula (V C : Type) (n : ℕ) where
  port : C × Fin 4 → V × Fin (n+1)
  injective : Function.Injective port

def Formula.variable {V C : Type} {n : ℕ} (F : Formula V C n) (c : C) (j : Fin 4) : V :=
  (F.port (c,j)).1

def Formula.Satisfied {V C : Type} {n : ℕ} (F : Formula V C n) (b : V → Bool) : Prop :=
  ∀ c, Balanced (fun j => b (F.variable c j))

structure Calendar (V : Type) (n : ℕ) where
  short : V → Fin (n+1) → ℕ → Prop
  signal : V → Fin (n+1) → ℕ → Prop
  outbound : V → Fin (n+1) → ℕ → Prop
  pad : V → Fin (n+1) → ℕ → Prop
  start : V → ℕ → Prop

def Calendar.inbound {V : Type} {n : ℕ} (S : Calendar V n) (v : V) (i : Fin (n+1)) : ℕ → Prop :=
  if h : i.val = 0 then S.start v else S.outbound v ⟨i.val-1, by omega⟩

lemma Calendar.inbound_succ {V : Type} {n : ℕ} (S : Calendar V n) (v : V)
    (i : ℕ) (h : i+1 < n+1) :
    S.inbound v ⟨i+1,h⟩ = S.outbound v ⟨i, by omega⟩ := by
  simp [Calendar.inbound]

structure Calendar.Valid {V C : Type} {n : ℕ} (S : Calendar V n) (F : Formula V C n) : Prop where
  short_met : ∀ v i, Meets 2 (S.short v i)
  signal_met : ∀ v i, Meets 4 (S.signal v i)
  outbound_met : ∀ v i, Meets 4 (S.outbound v i)
  pad_met : ∀ v i, Meets 4 (S.pad v i)
  start_met : ∀ v, Meets 4 (S.start v)
  right_signal : ∀ v i, Apart (S.short v i) (S.signal v i)
  right_out : ∀ v i, Apart (S.short v i) (S.outbound v i)
  right_long : ∀ v i, Apart (S.signal v i) (S.outbound v i)
  left_in : ∀ v i, Apart (S.short v i) (S.inbound v i)
  left_pad : ∀ v i, Apart (S.short v i) (S.pad v i)
  left_long : ∀ v i, Apart (S.inbound v i) (S.pad v i)
  clause : ∀ c j k, j ≠ k →
    Apart (S.signal (F.port (c,j)).1 (F.port (c,j)).2)
      (S.signal (F.port (c,k)).1 (F.port (c,k)).2)

lemma every_short_alternates {V C : Type} {n : ℕ} {F : Formula V C n} {S : Calendar V n}
    (h : S.Valid F) (v : V) (i : Fin (n+1)) : ∀ t, S.short v i (t+1) ↔ ¬ S.short v i t :=
  (short_long_star (h.short_met v i) (h.signal_met v i) (h.outbound_met v i)
    (h.right_signal v i) (h.right_out v i) (h.right_long v i)).1

lemma short_constant {V C : Type} {n : ℕ} {F : Formula V C n} {S : Calendar V n}
    (h : S.Valid F) (v : V) (i : ℕ) (hi : i < n+1) :
    S.short v ⟨i,hi⟩ 0 ↔ S.short v 0 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i < n+1 := by omega
    have a := h.left_in v ⟨i+1,hi⟩
    rw [S.inbound_succ v i hi] at a
    exact (same_phase (every_short_alternates h v ⟨i+1,hi⟩)
      (every_short_alternates h v ⟨i,hi'⟩) (h.outbound_met v ⟨i,hi'⟩)
      a (h.right_out v ⟨i,hi'⟩)).trans (ih hi')

theorem extract_assignment {V C : Type} {n : ℕ} {F : Formula V C n} {S : Calendar V n}
    (h : S.Valid F) : ∃ b, F.Satisfied b := by
  classical
  let b (v : V) : Bool := decide (¬ S.short v 0 0)
  refine ⟨b, fun c => (clause_slots _).mpr ?_⟩
  choose r hr using fun j : Fin 4 => meets_four_slot
    (h.signal_met (F.port (c,j)).1 (F.port (c,j)).2)
  refine ⟨r, ?_, ?_⟩
  · intro j k eq
    by_contra ne
    exact h.clause c j k ne (r j) ⟨hr j, by simpa only [eq] using hr k⟩
  · intro j
    have alt := long_phase (every_short_alternates h (F.port (c,j)).1 (F.port (c,j)).2)
      (h.right_signal _ _) (r j) (hr j)
    rw [short_constant h] at alt
    unfold IsEven Formula.variable b
    by_cases a : (r j).val % 2 = 0 <;> by_cases d : S.short (F.port (c,j)).1 0 0 <;> simp_all [IsEven]


theorem construct_calendar {V C : Type} {n : ℕ} {F : Formula V C n}
    {b : V → Bool} (h : F.Satisfied b) :
    ∃ S : Calendar V n, S.Valid F ∧
      (∀ v i t, S.short v i (t+4) ↔ S.short v i t) ∧
      (∀ v i t, S.signal v i (t+4) ↔ S.signal v i t) ∧
      (∀ v i t, S.outbound v i (t+4) ↔ S.outbound v i t) ∧
      (∀ v i t, S.pad v i (t+4) ↔ S.pad v i t) ∧
      (∀ v t, S.start v (t+4) ↔ S.start v t) := by
  classical
  choose r hri hrv using fun c => (clause_slots _).mp (h c)
  let s (v : V) (i : Fin (n+1)) :=
    if hq : ∃ q, F.port q = (v,i) then r hq.choose.1 hq.choose.2 else defaultSlot (b v)
  have ss (v : V) (i : Fin (n+1)) : IsEven (s v i) = b v := by
    unfold s
    split
    · rename_i hq
      have e := congrArg Prod.fst hq.choose_spec
      simpa only [Formula.variable, e] using hrv hq.choose.1 hq.choose.2
    · exact default_even _
  have sp (c : C) (j : Fin 4) : s (F.port (c,j)).1 (F.port (c,j)).2 = r c j := by
    unfold s
    split
    · rename_i hq
      have e : hq.choose = (c,j) := F.injective (by simpa only [Prod.eta] using hq.choose_spec)
      rw [e]
    · rename_i no
      exact False.elim (no ⟨(c,j), rfl⟩)
  let a (v : V) (i : Fin (n+1)) : Fin 4 :=
    if hi : i.val = 0 then defaultSlot (b v) else flip (s v ⟨i.val-1, by omega⟩)
  have aa (v : V) (i : Fin (n+1)) : IsEven (a v i) = b v := by
    unfold a
    split
    · exact default_even _
    · rw [flip_even, ss]
  let S : Calendar V n :=
    ⟨fun v _ => Short (b v), fun v i => Phase (s v i), fun v i => Phase (flip (s v i)),
      fun v i => Phase (flip (a v i)), fun v => Phase (defaultSlot (b v))⟩
  have ii (v : V) (i : Fin (n+1)) : S.inbound v i = Phase (a v i) := by
    simp only [Calendar.inbound, a]
    split <;> rfl
  refine ⟨S, ?_, ?_⟩
  · refine ⟨fun v _ => meets_short (b v), fun v i => meets_phase (s v i),
      fun v i => meets_phase (flip (s v i)), fun v i => meets_phase (flip (a v i)),
      fun v => meets_phase (defaultSlot (b v)), fun v i => apart_short (ss v i),
      ?_, fun v i => apart_phase (flip_ne (s v i)), ?_, ?_, ?_, ?_⟩
    · intro v i
      exact apart_short ((flip_even _).trans (ss v i))
    · intro v i
      rw [ii]
      exact apart_short (aa v i)
    · intro v i
      exact apart_short ((flip_even _).trans (aa v i))
    · intro v i
      rw [ii]
      exact apart_phase (flip_ne (a v i))
    · intro c j k ne
      change Apart (Phase (s (F.port (c,j)).1 (F.port (c,j)).2))
        (Phase (s (F.port (c,k)).1 (F.port (c,k)).2))
      rw [sp, sp]
      exact apart_phase (fun eq => ne (hri c eq))
  · dsimp [S, Phase, Short]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v i t; rw [show (t+4)%2 = t%2 by omega]
    · intro v i t; rw [show (t+4)%4 = t%4 by omega]
    · intro v i t; rw [show (t+4)%4 = t%4 by omega]
    · intro v i t; rw [show (t+4)%4 = t%4 by omega]
    · intro v t; rw [show (t+4)%4 = t%4 by omega]

theorem calendar_iff_satisfiable {V C : Type} {n : ℕ} (F : Formula V C n) :
    (∃ S : Calendar V n, S.Valid F) ↔ ∃ b, F.Satisfied b :=
  ⟨fun ⟨_, h⟩ => extract_assignment h, fun ⟨_, h⟩ =>
    let ⟨S, g, _⟩ := construct_calendar h
    ⟨S,g⟩⟩

#print axioms calendar_iff_satisfiable

end PolyPhase
