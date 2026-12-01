import Main

open scoped BigOperators
namespace BipartiteContracts.Sparse
open Model (bit)

def wire (H t : ℚ) (a b : Bool) : ℚ :=
  4*H*bit (a || b) - t*H*(bit a+bit b)

theorem wire_bound {H t : ℚ} (hH : 0 ≤ H) (h₂ : 2 ≤ t) (h₃ : t ≤ 3)
    (a b : Bool) :
    wire H t a b ≤ (4-t)*H - if a=b then H else 0 := by
  have hlow := mul_nonneg (sub_nonneg.mpr h₂) hH
  have hhigh := mul_nonneg (sub_nonneg.mpr h₃) hH
  cases a <;> cases b <;> simp [wire,bit] <;> nlinarith only [hlow,hhigh,hH]

theorem wire_eq (H t : ℚ) (a : Bool) : wire H t a (!a) = (4-t)*H := by
  cases a <;> simp [wire,bit] <;> ring

structure Path (n : ℕ) where
  pin : Fin (n+1) → Bool
  spacer : Fin n → Bool

namespace Path

def good (p : Path n) : Prop :=
  ∀ i : Fin n, p.pin i.castSucc ≠ p.spacer i ∧ p.pin i.succ ≠ p.spacer i

def straight (n : ℕ) (b : Bool) : Path n :=
  ⟨fun _ => b, fun _ => !b⟩

def first (p : Path n) : Bool := p.pin 0

theorem good_straight (n : ℕ) (b : Bool) : (straight n b).good := by
  intro i
  cases b <;> simp [straight]

theorem pins_eq_first (p : Path n) (h : p.good) (i : Fin (n+1)) :
    p.pin i = p.first := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have hh := h j
    have he : p.pin j.succ = p.pin j.castSucc := by
      revert hh
      cases p.pin j.succ <;> cases p.pin j.castSucc <;> cases p.spacer j <;> decide
    exact he.trans ih

theorem eq_straight (p : Path n) (h : p.good) : p = straight n p.first := by
  have hp : p.pin = (straight n p.first).pin := funext (pins_eq_first p h)
  have hs : p.spacer = (straight n p.first).spacer := by
    funext i
    change p.spacer i = !p.first
    have hn := (h i).1
    rw [pins_eq_first p h] at hn
    revert hn
    cases p.spacer i <;> cases p.first <;> decide
  cases p with
  | mk pin spacer =>
    change pin = (fun _ => pin 0) at hp
    change spacer = (fun _ => !(pin 0)) at hs
    change Path.mk pin spacer = Path.mk (fun _ => pin 0) (fun _ => !(pin 0))
    exact congrArg₂ Path.mk hp hs

def weight (H t : ℚ) (p : Path n) : ℚ :=
  ∑ i, (wire H t (p.pin i.castSucc) (p.spacer i) +
    wire H t (p.pin i.succ) (p.spacer i))

def badCount (p : Path n) : ℚ :=
  ∑ i, ((if p.pin i.castSucc = p.spacer i then 1 else 0) +
    (if p.pin i.succ = p.spacer i then 1 else 0))

theorem weight_bound (p : Path n) {H t : ℚ}
    (hH : 0≤H) (h₂ : 2≤t) (h₃ : t≤3) :
    p.weight H t ≤ (n:ℚ)*(2*((4-t)*H)) - p.badCount*H := by
  unfold weight badCount
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
    add_le_add (wire_bound hH h₂ h₃ (p.pin i.castSucc) (p.spacer i))
      (wire_bound hH h₂ h₃ (p.pin i.succ) (p.spacer i)))
  apply h.trans
  apply le_of_eq
  calc
    _ = ∑ i : Fin n, (2*((4-t)*H) - ((if p.pin i.castSucc = p.spacer i then (1:ℚ) else 0) +
      (if p.pin i.succ = p.spacer i then 1 else 0))*H) := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> ring
    _ = _ := by simp [Finset.sum_sub_distrib, Finset.sum_mul,nsmul_eq_mul]

theorem badCount_nonneg (p : Path n) : 0 ≤ p.badCount := by
  unfold badCount
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> norm_num

theorem one_le_badCount (p : Path n) (hp : ¬p.good) : 1 ≤ p.badCount := by
  classical
  unfold good at hp
  push_neg at hp
  obtain ⟨i,hi⟩ := hp
  have hii : (1:ℚ) ≤ (if p.pin i.castSucc = p.spacer i then 1 else 0) +
    (if p.pin i.succ = p.spacer i then 1 else 0) := by
    by_cases h : p.pin i.castSucc = p.spacer i
    · rw [if_pos h]; split_ifs <;> norm_num
    · simp [h,hi h]
  refine hii.trans (Finset.single_le_sum (f := fun j : Fin n =>
    (if p.pin j.castSucc = p.spacer j then (1:ℚ) else 0) +
    (if p.pin j.succ = p.spacer j then 1 else 0)) ?_ (Finset.mem_univ i))
  intro j _
  dsimp only
  split_ifs <;> norm_num

theorem weight_straight (n : ℕ) (H t : ℚ) (b : Bool) :
    (straight n b).weight H t = (n:ℚ)*(2*((4-t)*H)) := by
  simp only [weight,straight,wire_eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Path
end BipartiteContracts.Sparse
