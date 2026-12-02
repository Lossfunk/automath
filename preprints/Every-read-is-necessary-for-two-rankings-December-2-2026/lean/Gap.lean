import Game
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod

namespace TwoLists.Gap

instance : Fintype (Profile 1) :=
  Fintype.ofEquiv ((Rank 1 ≃ Rank 1) × (Rank 1 ≃ Rank 1))
    ⟨fun a => ⟨a.1,a.2⟩, fun p => (p.left,p.right), by intro a; cases a; rfl,
      by intro p; cases p; rfl⟩

def wCost (p : Profile 1) (c : Rank 1) : ℕ := 2 * (p.left c).val + (p.right c).val

def wWins (p : Profile 1) (c : Rank 1) : Prop :=
  ∀ a, wCost p c ≤ wCost p a

instance (p : Profile 1) (c : Rank 1) : Decidable (wWins p c) := by
  unfold wWins; infer_instance

instance (p q : Profile 1) (k j : ℕ) : Decidable (Agree p q k j) := by
  unfold Agree; infer_instance

def wCert (p : Profile 1) (k j : ℕ) : Prop :=
  ∀ q, Agree p q k j → ∀ c, wWins q c ↔ wWins p c

instance (p : Profile 1) (k j : ℕ) : Decidable (wCert p k j) := by
  unfold wCert; infer_instance

def abc : Rank 1 ≃ Rank 1 := Equiv.refl _
def bac : Rank 1 ≃ Rank 1 := Equiv.swap 0 1
def acb : Rank 1 ≃ Rank 1 := Equiv.swap 1 2
def bca : Rank 1 ≃ Rank 1 := (Equiv.swap 0 2).trans (Equiv.swap 0 1)

def S₀ : Profile 1 := ⟨abc,abc⟩
def S₁ : Profile 1 := ⟨bac,bac⟩
def P : Profile 1 := ⟨abc,bac⟩
def Q : Profile 1 := ⟨acb,bca⟩

theorem S₀_cert : wCert S₀ 1 1 := by decide +kernel
theorem S₁_cert : wCert S₁ 1 1 := by decide +kernel
theorem P_cert : wCert P 1 2 := by decide +kernel
theorem Q_cert : wCert Q 2 1 := by decide +kernel
theorem S₀_not20 : ¬ wCert S₀ 2 0 := by decide +kernel
theorem S₁_not02 : ¬ wCert S₁ 0 2 := by decide +kernel
theorem P_not21 : ¬ wCert P 2 1 := by decide +kernel
theorem Q_not12 : ¬ wCert Q 1 2 := by decide +kernel
theorem P_not00 : ¬ wCert P 0 0 := by decide +kernel
theorem P_not10 : ¬ wCert P 1 0 := by decide +kernel
theorem P_not01 : ¬ wCert P 0 1 := by decide +kernel
theorem P_not11 : ¬ wCert P 1 1 := by decide +kernel

theorem P_S₀_10 : Agree P S₀ 1 0 := by decide +kernel
theorem P_S₁_01 : Agree P S₁ 0 1 := by decide +kernel
theorem P_Q_11 : Agree P Q 1 1 := by decide +kernel

inductive Act | stop | left | right deriving DecidableEq

abbrev Policy := Profile 1 → ℕ → ℕ → Act

inductive Reach (a : Policy) (p : Profile 1) : ℕ → ℕ → Prop
  | start : Reach a p 0 0
  | left {k j} : Reach a p k j → a p k j = .left → Reach a p (k+1) j
  | right {k j} : Reach a p k j → a p k j = .right → Reach a p k (j+1)

def Lawful (a : Policy) :=
  (∀ p q k j, Agree p q k j → a p k j = a q k j) ∧
  ∀ p k j, Reach a p k j →
    (a p k j = .stop → wCert p k j) ∧
    (a p k j = .left → k < 2) ∧ (a p k j = .right → j < 2)

theorem not_stop {a : Policy} (h : Lawful a) {p k j}
    (hr : Reach a p k j) (hn : ¬ wCert p k j) :
    a p k j ≠ .stop := fun he => hn ((h.2 p k j hr).1 he)

theorem some_next {a : Policy} {p k j} (hn : a p k j ≠ .stop) :
    a p k j = .left ∨ a p k j = .right := by
  cases hh : a p k j <;> simp_all

theorem from_20 {a : Policy} (h : Lawful a) (hr : Reach a S₀ 2 0) : Reach a S₀ 2 1 := by
  rcases some_next (not_stop h hr S₀_not20) with hl|hr'
  · have := (h.2 _ _ _ hr).2.1 hl; omega
  · exact hr.right hr'

theorem from_02 {a : Policy} (h : Lawful a) (hr : Reach a S₁ 0 2) : Reach a S₁ 1 2 := by
  rcases some_next (not_stop h hr S₁_not02) with hl|hr'
  · exact hr.left hl
  · have := (h.2 _ _ _ hr).2.2 hr'; omega

theorem first_two_gap (a : Policy) (h : Lawful a) (hr : Reach a P 1 1) :
    (Reach a P 2 2) ∨ (Reach a Q 2 2) := by
  rcases some_next (not_stop h hr P_not11) with hL|hR
  · have hl := hr.left hL
    rcases some_next (not_stop h hl P_not21) with hl'|hr'
    · have := (h.2 _ _ _ hl).2.1 hl'; omega
    · exact Or.inl (hl.right hr')
  · have hrQ : Reach a Q 1 1 := by
      cases hr with
      | left hprev hpl =>
        have hstart : a P 0 0 = .right := by cases hprev with | right _ eq => exact eq
        have req : a Q 0 0 = .right := by
          rw [←h.1 P Q 0 0 (by decide +kernel),hstart]
        have leq : a Q 0 1 = .left := by
          rw [←h.1 P Q 0 1 (by decide +kernel),hpl]
        exact (Reach.start.right req).left leq
      | right hprev hpr =>
        have hstart : a P 0 0 = .left := by cases hprev with | left _ eq => exact eq
        have req : a Q 0 0 = .left := by
          rw [←h.1 P Q 0 0 (by decide +kernel),hstart]
        have leq : a Q 1 0 = .right := by
          rw [←h.1 P Q 1 0 (by decide +kernel),hpr]
        exact (Reach.start.left req).right leq
    have rq := hrQ.right (by rw [←h.1 P Q 1 1 P_Q_11,hR])
    rcases some_next (not_stop h rq Q_not12) with hl'|hr'
    · exact Or.inr (rq.left hl')
    · have := (h.2 _ _ _ rq).2.2 hr'; omega

theorem weighted_four_thirds (a : Policy) (h : Lawful a) :
    ∃ p k j u v, Reach a p k j ∧ wCert p u v ∧ 3*(k+j) ≥ 4*(u+v) := by
  have use_p : Reach a P 1 1 → ∃ p k j u v, Reach a p k j ∧ wCert p u v ∧
      3*(k+j) ≥ 4*(u+v) := by
    intro hr
    rcases first_two_gap a h hr with hp|hq
    · exact ⟨P,2,2,1,2,hp,P_cert,by decide⟩
    · exact ⟨Q,2,2,2,1,hq,Q_cert,by decide⟩
  rcases some_next (not_stop h Reach.start P_not00) with hL|hR
  · have lp := Reach.start.left hL
    rcases some_next (not_stop h lp P_not10) with hLL|hLR
    · have l₁ : a S₀ 0 0 = .left := by
        rw [←h.1 P S₀ 0 0 (by decide +kernel),hL]
      have l₂ : a S₀ 1 0 = .left := by
        rw [←h.1 P S₀ 1 0 P_S₀_10,hLL]
      exact ⟨S₀,2,1,1,1,from_20 h ((Reach.start.left l₁).left l₂),S₀_cert,by decide⟩
    · exact use_p (lp.right hLR)
  · have rp := Reach.start.right hR
    rcases some_next (not_stop h rp P_not01) with hRL|hRR
    · exact use_p (rp.left hRL)
    · have r₁ : a S₁ 0 0 = .right := by
        rw [←h.1 P S₁ 0 0 (by decide +kernel),hR]
      have r₂ : a S₁ 0 1 = .right := by
        rw [←h.1 P S₁ 0 1 P_S₁_01,hRR]
      exact ⟨S₁,1,2,1,1,from_02 h ((Reach.start.right r₁).right r₂),S₁_cert,by decide⟩

#print axioms weighted_four_thirds
end TwoLists.Gap
