import Gap

namespace TwoLists.Gap
set_option maxRecDepth 3000
set_option maxHeartbeats 8000000

def sameTop (p : Profile 1) : Prop := p.left.symm 0 = p.right.symm 0
instance (p : Profile 1) : Decidable (sameTop p) := inferInstanceAs
  (Decidable (p.left.symm 0 = p.right.symm 0))

theorem full_terminal : ∀ p : Profile 1, wCert p 2 2 := by decide +kernel
theorem agree_top : ∀ p q : Profile 1, Agree p q 1 1 → (sameTop p ↔ sameTop q) := by
  decide +kernel
theorem agree_cert : ∀ p q : Profile 1, Agree p q 2 1 → (wCert p 2 1 ↔ wCert q 2 1) := by
  decide +kernel
theorem same_terminal : ∀ p : Profile 1, sameTop p → wCert p 1 1 := by decide +kernel
theorem no0 : ∀ p : Profile 1, ¬wCert p 0 0 := by decide +kernel
theorem no1l : ∀ p : Profile 1, ¬wCert p 1 0 := by decide +kernel
theorem no1r : ∀ p : Profile 1, ¬wCert p 0 1 := by decide +kernel
theorem no2l : ∀ p : Profile 1, ¬wCert p 2 0 := by decide +kernel
theorem no2r : ∀ p : Profile 1, ¬wCert p 0 2 := by decide +kernel
theorem no2m : ∀ p : Profile 1, ¬sameTop p → ¬wCert p 1 1 := by decide +kernel

theorem at_least_two {p : Profile 1} {k j : ℕ} (cert : wCert p k j) : 2 ≤ k+j := by
  by_contra! h
  have hcases : (k=0 ∧ j=0) ∨ (k=1 ∧ j=0) ∨ (k=0 ∧ j=1) := by omega
  rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  exact no0 _ cert
  exact no1l _ cert
  exact no1r _ cert

theorem at_least_three {p : Profile 1} {k j : ℕ} (cert : wCert p k j)
    (h : ¬sameTop p) : 3 ≤ k+j := by
  have lo := at_least_two cert
  by_contra! hi
  have hcases : (k=2 ∧ j=0) ∨ (k=0 ∧ j=2) ∨ (k=1 ∧ j=1) := by omega
  rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  exact no2l _ cert
  exact no2r _ cert
  exact no2m _ h cert

def simple : Policy := fun p k j =>
  match k,j with
  | 0,0 => .left
  | 1,0 => .right
  | 1,1 => if sameTop p then .stop else .left
  | 2,1 => if wCert p 2 1 then .stop else .right
  | _,_ => .stop

theorem simple_reach {p : Profile 1} {k j : ℕ} (hr : Reach simple p k j) :
    (k=0 ∧ j=0) ∨ (k=1 ∧ j=0) ∨ (k=1 ∧ j=1) ∨
      (k=2 ∧ j=1 ∧ ¬sameTop p) ∨ (k=2 ∧ j=2 ∧ ¬sameTop p) := by
  induction hr with
  | start => simp
  | @left k j hr e ih =>
    rcases ih with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
    · simp
    · simp [simple] at e
    · have h : ¬sameTop p := by intro hs; simp [simple,hs] at e
      simp [h]
    · by_cases hc : wCert p 2 1 <;> simp [simple,hc] at e
    · simp [simple] at e
  | @right k j hr e ih =>
    rcases ih with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
    · simp [simple] at e
    · simp
    · by_cases hs : sameTop p <;> simp [simple,hs] at e
    · simp [h]
    · simp [simple] at e

theorem simple_lawful : Lawful simple := by
  constructor
  · intro p q k j h
    match k,j with
    | 1,1 => simp [simple,agree_top p q h]
    | 2,1 => simp [simple,agree_cert p q h]
    | 0,0 | 0,1 | 0,j+2 | 1,0 | 1,j+2 | 2,0 | 2,j+2 | k+3,j => rfl
  · intro p k j hr
    rcases simple_reach hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
    · simp [simple]
    · simp [simple]
    · by_cases hs : sameTop p <;> simp [simple, hs, same_terminal]
    · by_cases hc : wCert p 2 1 <;> simp [simple,hc]
    · simp [simple,full_terminal]

theorem weighted_matching_upper :
    ∃ a : Policy, Lawful a ∧ ∀ p k j u v, Reach a p k j →
      wCert p u v → 3*(k+j) ≤ 4*(u+v) := by
  refine ⟨simple,simple_lawful,?_⟩
  intro p k j u v hr hc
  have lo := at_least_two hc
  rcases simple_reach hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · omega
  · omega
  · omega
  · have := at_least_three hc h; omega
  · have := at_least_three hc h; omega

#print axioms weighted_matching_upper
end TwoLists.Gap
