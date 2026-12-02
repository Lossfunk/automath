import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Logic.Equiv.Basic
namespace TwoLists

abbrev Rank (n : ℕ) := Fin (n+2)
structure Profile (n : ℕ) where
  left : Rank n ≃ Rank n
  right : Rank n ≃ Rank n
structure Scores (n : ℕ) where
  joint : Rank n → Rank n → ℕ
  strictLeft : ∀ r, StrictMono (fun l => joint l r)
  strictRight : ∀ l, StrictMono (joint l)
  balanced : joint (Fin.last (n+1)) 0 = joint 0 (Fin.last (n+1))

variable {n : ℕ}

def cost (s : Scores n) (p : Profile n) (c : Rank n) : ℕ :=
  s.joint (p.left c) (p.right c)

def Wins (s : Scores n) (p : Profile n) (c : Rank n) : Prop := ∀ a, cost s p c ≤ cost s p a

def known (k : ℕ) (r : Rank n) := (r : ℕ) < k ∨ n+1 ≤ k

def Agree (p q : Profile n) (k j : ℕ) : Prop :=
  (∀ c, known k (p.left c) → q.left c = p.left c) ∧
  (∀ c, known j (p.right c) → q.right c = p.right c)

def Cert (s : Scores n) (p : Profile n) (k j : ℕ) : Prop :=
  ∀ q, Agree p q k j → ∀ c, Wins s q c ↔ Wins s p c

def swapLeft (p : Profile n) (a b : Rank n) : Profile n :=
  ⟨(Equiv.swap a b).trans p.left, p.right⟩

theorem swap_left_agree (p : Profile n) (k j : ℕ) {a b : Rank n}
    (ha : ¬known k (p.left a)) (hb : ¬known k (p.left b)) :
    Agree p (swapLeft p a b) k j := by
  classical
  constructor
  · intro c hc
    have hca : c ≠ a := fun e => ha (e ▸ hc)
    have hcb : c ≠ b := fun e => hb (e ▸ hc)
    simp [swapLeft, Equiv.swap_apply_of_ne_of_ne hca hcb]
  · intro c hc
    rfl

theorem rank_max (r : Rank n) : r ≤ Fin.last (n+1) := by
  change r.val ≤ n+1
  omega

def cap (s : Scores n) : ℕ := s.joint (Fin.last (n+1)) 0

theorem unseen_winner_left (s : Scores n) (p : Profile n) (k j : ℕ) (w : Rank n)
    (hcert : Cert s p k j) (hw : Wins s p w) : known k (p.left w) := by
  classical
  by_contra h
  have hk : k < n+1 := by
    by_contra hn
    apply h
    exact Or.inr (by omega)
  let top := p.left.symm (Fin.last (n+1))
  have ht : ¬known k (p.left top) := by
    simp [top, known]
    omega
  let q := swapLeft p w top
  have hag := swap_left_agree p k j h ht
  have wq : Wins s q w := (hcert q hag w).2 hw
  have wmax : q.left w = Fin.last (n+1) := by
    simp [q, swapLeft, top]
  have wcost : cap s ≤ cost s q w := by
    unfold cap cost
    rw [wmax]
    exact (s.strictRight _).monotone (Fin.zero_le _)
  have exists_rival : ∃ a : Rank n, a ≠ w ∧ cost s q a ≤ cap s := by
    by_cases hr : q.right w = 0
    · refine ⟨q.left.symm 0, ?_, ?_⟩
      · intro e
        have he : (0 : Fin (n+2)) = Fin.last (n+1) := by
          calc
            0 = q.left (q.left.symm 0) := (q.left.apply_symm_apply 0).symm
            _ = q.left w := congrArg q.left e
            _ = _ := wmax
        have hh := congrArg Fin.val he
        simp at hh
      · simp only [cost, Equiv.apply_symm_apply, cap]
        rw [s.balanced]
        exact (s.strictRight _).monotone (rank_max _)
    · refine ⟨q.right.symm 0, ?_, ?_⟩
      · intro e
        apply hr
        simp [← e]
      · simp only [cost, Equiv.apply_symm_apply, cap]
        exact (s.strictLeft _).monotone (rank_max _)
  obtain ⟨a, haw, ha⟩ := exists_rival
  have wa : cost s q w ≤ cost s q a := wq a
  have aq : Wins s q a := fun b => le_trans (le_trans ha wcost) (wq b)
  have ap : Wins s p a := (hcert q hag a).1 aq
  have eqp : cost s p a = cost s p w := le_antisymm (ap w) (hw a)
  have eqq : cost s q a = cost s q w := le_antisymm (le_trans ha wcost) wa
  -- Both winners cannot survive a swap that actually moves w.
  by_cases he : w = top
  · let mid : Rank n := ⟨k, by omega⟩
    let b := p.left.symm mid
    have hb : ¬known k (p.left b) := by
      simp [b, mid, known]; omega
    let q' := swapLeft p w b
    have hw' := (hcert q' (swap_left_agree p k j h hb) w).2 hw
    have ha' := (hcert q' (swap_left_agree p k j h hb) a).2 ap
    have state : q'.left w = mid := by
      simp [q', swapLeft, b]
    have rstate : q'.right w = p.right w := rfl
    have hlt : mid < p.left w := by
      rw [he]
      change mid < p.left (p.left.symm _)
      rw [Equiv.apply_symm_apply]
      exact hk
    have lower : cost s q' w < cost s p w := by
      simp only [cost, state, rstate]
      exact s.strictLeft _ hlt
    have a_nondec : cost s p a ≤ cost s q' a := by
      by_cases hab : a = b
      · rw [hab]
        have cs : q'.left b = p.left w := by
          simp [q', swapLeft, b]
        have ca : p.left b = mid := by simp [b]
        have cr : q'.right b = p.right b := rfl
        simp only [cost, cs, ca, cr]
        exact (s.strictLeft _).monotone hlt.le
      · have cs : q'.left a = p.left a := by
          simp [q', swapLeft, Equiv.swap_apply_of_ne_of_ne haw hab]
        have cr : q'.right a = p.right a := rfl
        simp [cost, cs, cr]
    have ha'w := ha' w
    omega
  · have hlt : p.left w < Fin.last (n+1) := by
      apply lt_of_le_of_ne (rank_max _)
      intro e
      apply he
      change w = p.left.symm _
      rw [← e, Equiv.symm_apply_apply]
    have rstate : q.right w = p.right w := rfl
    have raised : cost s p w < cost s q w := by
      simp only [cost, wmax, rstate]
      exact s.strictLeft _ hlt
    have a_noninc : cost s q a ≤ cost s p a := by
      by_cases hat : a = top
      · have cs : q.left a = p.left w := by
          rw [hat]; simp [q, swapLeft]
        have ca : p.left a = Fin.last (n+1) := by simp [hat, top]
        have cr : q.right a = p.right a := rfl
        simp only [cost, cs, ca, cr]
        exact (s.strictLeft _).monotone (rank_max _)
      · have cs : q.left a = p.left a := by
          simp [q, swapLeft, Equiv.swap_apply_of_ne_of_ne haw hat]
        have cr : q.right a = p.right a := rfl
        simp [cost, cs, cr]
    omega

#print axioms unseen_winner_left
end TwoLists
