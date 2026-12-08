import BinaryDeficit
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset
open scoped BigOperators
namespace RankTransfer.NoisyOrdinal

def removedBit (b : ℕ → Bool) (j i : ℕ) : Bool := if j≤i then b (i+1) else b i

lemma deletion_count (b : ℕ → Bool) (j d : ℕ) :
    C (removedBit b j) d + (if j≤d then (if b j then 1 else 0) else 0) =
      C b (d+ (if j≤d then 1 else 0)) := by
  induction d with
  | zero =>
    by_cases h : j=0
    · subst j
      rw [if_pos (show (0:ℕ)≤0 from le_rfl), if_pos (show (0:ℕ)≤0 from le_rfl), C_succ]
      simp only [C,range_zero,sum_empty,zero_add]
    · simp [C,h]
  | succ d ih =>
    by_cases h : j≤d
    · have h' : j≤d+1 := by omega
      simp only [if_pos h, C_succ] at ih
      simp only [Nat.succ_eq_add_one,if_pos h',C_succ]
      rw [removedBit,if_pos h]
      omega
    · simp only [if_neg h,add_zero] at ih
      by_cases h' : j≤d+1
      · have he : j=d+1 := by omega
        subst j
        simp only [Nat.succ_eq_add_one,if_pos le_rfl,C_succ]
        have hh : ¬d+1≤d := by omega
        rw [removedBit,if_neg hh,ih]
      · simp only [Nat.succ_eq_add_one,if_neg h',add_zero,C_succ]
        rw [removedBit,if_neg h,ih]

theorem delete_deficit_le (b : ℕ → Bool) {n j d : ℕ} (hj : j<n) (hd : d<n) :
    D (removedBit b j) (C (removedBit b j) (n-1)) d ≤
      D b (C b n) d + D b (C b n) (d+1) := by
  have ht := deletion_count b j (n-1)
  have hh : j≤n-1 := by omega
  simp only [if_pos hh] at ht
  rw [show n-1+1=n by omega] at ht
  have hp := deletion_count b j d
  have hm := C_mono b (show d≤n by omega)
  have hm' := C_mono b (show d+1≤n by omega)
  have hc := C_le b d
  have hc' := C_le b (d+1)
  unfold D
  by_cases h : j≤d
  · simp only [if_pos h] at hp
    cases hb : b j
    · simp [hb] at hp ht
      omega
    · simp [hb] at hp ht
      have hb : min d (C (removedBit b j) (n-1)) + 1 =
        min (d+1) (C b n) := by omega
      omega
  · simp only [if_neg h,add_zero] at hp
    omega

theorem sum_fiber_cap {X : Type} (s : Finset X) (t : Finset ℕ) (f : X → ℕ) (g : ℕ → ℕ) (c : ℕ)
    (hf : ∀ x∈s, f x∈t) (hc : ∀ y∈t, (s.filter (fun x => f x=y)).card≤c) :
    (∑ x ∈ s, g (f x)) ≤ c*∑ y ∈ t, g y := by
  classical
  rw [←sum_fiberwise_of_maps_to hf, mul_sum]
  apply sum_le_sum
  intro y hy
  calc
    _ = (s.filter (fun x => f x=y)).card * g y := by
      calc
        _ = ∑ x ∈ (s.filter (fun x => f x=y)), g y := by
          apply sum_congr rfl
          intro x hx
          rw [(mem_filter.mp hx).2]
        _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (hc y hy)

lemma area_shift_le (b : ℕ → Bool) (n : ℕ) :
    (∑ d ∈ range n, D b (C b n) (d+1)) ≤ ∑ d ∈ range (n+1), D b (C b n) d := by
  rw [sum_range_succ']
  exact Nat.le_add_right _ _

theorem sum_deletion_deficit_bound (b : ℕ → Bool) (n c : ℕ) (d : ℕ → ℕ)
    (hd : ∀ j∈range n, d j<n)
    (hc : ∀ y∈range n, ((range n).filter (fun j => d j=y)).card≤c) :
    (∑ j ∈ range n, D (removedBit b j) (C (removedBit b j) (n-1)) (d j)) ≤
      (2*c)*binInv b n := by
  have h := sum_fiber_cap (range n) (range n) d
    (fun y => D b (C b n) y + D b (C b n) (y+1)) c
    (fun j hj => mem_range.mpr (hd j hj)) hc
  apply le_trans (sum_le_sum (fun j hj => delete_deficit_le b (mem_range.mp hj) (hd j hj)))
  apply h.trans
  rw [sum_add_distrib]
  have hu : (∑ d ∈ range n, D b (C b n) d) ≤ binInv b n := by
    rw [←inv_is_deficit_area,sum_range_succ]
    exact Nat.le_add_right _ _
  have hv : (∑ d ∈ range n, D b (C b n) (d+1)) ≤ binInv b n := by
    rw [←inv_is_deficit_area]
    exact area_shift_le _ _
  rw [mul_comm 2 c,mul_assoc,two_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add hu hv)

#print axioms delete_deficit_le
#print axioms sum_deletion_deficit_bound
end RankTransfer.NoisyOrdinal
