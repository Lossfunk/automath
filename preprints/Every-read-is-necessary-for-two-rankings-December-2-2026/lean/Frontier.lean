import TwoLists
import Mathlib.Data.Fintype.Card

namespace TwoLists

variable {n : ℕ}

def flip (s : Scores n) : Scores n :=
  ⟨fun l r => s.joint r l, s.strictRight, s.strictLeft, s.balanced.symm⟩

def rev (p : Profile n) : Profile n := ⟨p.right, p.left⟩

@[simp] theorem cost_flip (s : Scores n) (p : Profile n) (c : Rank n) :
    cost (flip s) (rev p) c = cost s p c := rfl

theorem wins_flip (s : Scores n) (p : Profile n) (c : Rank n) :
    Wins (flip s) (rev p) c ↔ Wins s p c := by simp [Wins]

theorem cert_flip {s : Scores n} {p : Profile n} {k j : ℕ} (h : Cert s p k j) :
    Cert (flip s) (rev p) j k := by
  intro q hq c
  cases q with
  | mk a b =>
    change Wins (flip s) (rev (Profile.mk b a)) c ↔ _
    rw [wins_flip, wins_flip]
    exact h ⟨b,a⟩ ⟨hq.2,hq.1⟩ c

theorem unseen_winner_right (s : Scores n) (p : Profile n) (k j : ℕ) (w : Rank n)
    (hcert : Cert s p k j) (hw : Wins s p w) : known j (p.right w) :=
  unseen_winner_left (flip s) (rev p) j k w (cert_flip hcert) ((wins_flip _ _ _).2 hw)

theorem known_mono {k j : ℕ} (h : k ≤ j) (r : Rank n) :
    known k r → known j r := by
  unfold known
  omega

theorem forced_left (s : Scores n) (p : Profile n) (k j : ℕ) (w c d : Rank n)
    (hcert : Cert s p k j) (hw : Wins s p w) (hd : (d : ℕ) < n+1)
    (hc : d ≤ p.left c)
    (score : s.joint d (p.right c) ≤ cost s p w) :
    (d : ℕ) < k := by
  classical
  by_contra hh
  have kd : k ≤ (d : ℕ) := by omega
  have hkc : ¬known k (p.left c) := by
    change (d : ℕ) ≤ (p.left c : ℕ) at hc
    unfold known
    omega
  let b := p.left.symm d
  have hb : p.left b = d := by simp [b]
  have hkb : ¬known k (p.left b) := by
    rw [hb]
    unfold known
    omega
  have wk := unseen_winner_left s p k j w hcert hw
  have cw : c ≠ w := fun e => hkc (e ▸ wk)
  have bw : b ≠ w := fun e => hkb (e ▸ wk)
  have nc : ¬Wins s p c := fun h => hkc (unseen_winner_left s p k j c hcert h)
  let q := swapLeft p c b
  have hag := swap_left_agree p k j hkc hkb
  have wq : Wins s q w := (hcert q hag w).2 hw
  have sw : cost s q w = cost s p w := by
    exact congrArg (fun l => s.joint l (p.right w)) (hag.1 w wk)
  have sc : cost s q c = s.joint d (p.right c) := by
    have hl : q.left c = d := by simp [q, swapLeft, hb]
    change s.joint (q.left c) (p.right c) = _
    rw [hl]
  have cq : Wins s q c := by
    intro a
    rw [sc]
    exact le_trans score (sw ▸ wq a)
  exact nc ((hcert q hag c).1 cq)

theorem forced_right (s : Scores n) (p : Profile n) (k j : ℕ) (w c d : Rank n)
    (hcert : Cert s p k j) (hw : Wins s p w) (hd : (d : ℕ) < n+1)
    (hc : d ≤ p.right c)
    (score : s.joint (p.left c) d ≤ cost s p w) :
    (d : ℕ) < j := by
  apply forced_left (flip s) (rev p) j k w c d (cert_flip hcert) ((wins_flip _ _ _).2 hw) hd hc
  rw [cost_flip]
  simpa [flip, rev] using score

theorem prefix_pigeon (A B : Rank n ≃ Rank n) (d : Rank n) :
    ∃ c, d ≤ A c ∧ B c ≤ d := by
  classical
  by_contra H
  push_neg at H
  let f : Fin (d.val+1) → Fin d.val := fun k =>
    let b : Rank n := ⟨k.val, by omega⟩
    ⟨(A (B.symm b)).val, by
      have hb : B (B.symm b) ≤ d := by
        rw [Equiv.apply_symm_apply]
        change k.val ≤ d.val
        have := k.isLt
        omega
      by_contra nh
      exact (not_lt_of_ge hb) (H (B.symm b) (by exact Nat.le_of_not_gt nh))⟩
  have hf : Function.Injective f := by
    intro x y e
    have h := congrArg Fin.val e
    change (A (B.symm ⟨x.val,_⟩)).val = (A (B.symm ⟨y.val,_⟩)).val at h
    have h2 := B.symm.injective (A.injective (Fin.ext h))
    exact Fin.ext (congrArg (fun a : Rank n => a.val) h2)
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hcard
  omega

theorem forced_balanced_left (s : Scores n) (p : Profile n) (k j : ℕ)
    (w d e : Rank n) (hcert : Cert s p k j) (hw : Wins s p w)
    (hd : (d : ℕ) < n+1) (hle : d ≤ e)
    (score : s.joint d e ≤ cost s p w) : d.val < k := by
  obtain ⟨c,hc,hr⟩ := prefix_pigeon p.left p.right d
  exact forced_left s p k j w c d hcert hw hd hc <|
    le_trans ((s.strictRight _).monotone (le_trans hr hle)) score

theorem forced_balanced_right (s : Scores n) (p : Profile n) (k j : ℕ)
    (w d e : Rank n) (hcert : Cert s p k j) (hw : Wins s p w)
    (he : (e : ℕ) < n+1) (hle : e ≤ d)
    (score : s.joint d e ≤ cost s p w) : e.val < j := by
  apply forced_balanced_left (flip s) (rev p) j k w e d (cert_flip hcert) ((wins_flip _ _ _).2 hw) he hle
  rw [cost_flip]
  simpa [flip] using score

#print axioms forced_balanced_left
end TwoLists
