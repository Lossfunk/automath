import CohortRanks
import NoisyPairs

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.NoisyOrdinal
open RankTransfer RankTransfer.Ordinal RankTransfer.Optimal

def descValues (n : ℕ) (v : ℕ → ℝ) (d : ℕ) : ℝ := v (n+1-d)

lemma clean_mono (z : ℕ) : Monotone (clean z) := by
  intro i j h
  unfold clean
  split_ifs <;> omega

lemma clean_eq_delete {n t r : ℕ} (ht0 : 1≤t) (ht : t≤n)
    (hr0 : 1≤r) (hr : r<n) (v : ℕ → ℝ) :
    v (clean t (n-1-r)) = deleted (descValues n v) (n+1-t) r := by
  unfold deleted clean descValues
  split_ifs <;> congr 1 <;> omega

lemma nominal_eq_delete (B : ℕ) (R : ℕ → ℕ) {i j : ℕ}
    (hi : i<B) (hj : j<B+1) (v : ℕ → ℝ)
    (hR : ∀ j<B+1,1≤R j ∧ R j≤B+1)
    (hInj : ∀ i<B+1,∀ j<B+1,R i=R j → i=j) :
    v (nominal (B+1) (B+1) R (slot B) i j) =
      deleted (descValues (B+1) v) (B+2-R j) (capped (B+1) false (B-1-i)) := by
  let m := B+1
  let s := capped m false (B-1-i)
  have he : slot B i=m-s := by
    change m-descCut (B-1-i)=m-min m (descCut (B-1-i))
    omega
  have hm : s≤m := min_le_left _ _
  have hs : 1≤s := by
    have hh := RankTransfer.Ordinal.raw_ge false (B-1-i)
    change 1≤min m (descCut (B-1-i))
    change B-1-i+1≤descCut (B-1-i) at hh
    omega
  have hv1 := (hR j hj).1
  have hv2 := (hR j hj).2
  have hw : slot B i≤m-1 := (slot_geometry hi).1.trans (by omega)
  change v (nominal m m R (slot B) i j) = deleted (descValues m v) (m+1-R j) s
  rw [nominal_formula m R (slot B) hj hw hR hInj,he]
  by_cases hh : s=m
  · rw [hh]
    unfold deleted descValues
    simp [show m+1-R j≤m by omega]
  · rw [if_neg (show m-s≠0 by omega)]
    have heq : m-s-1=m-1-s := by omega
    rw [heq]
    exact clean_eq_delete hv1 hv2 hs (by omega) v

lemma ordinary_reference (B : ℕ) (R : ℕ → ℕ) {i j : ℕ}
    (hi : i<B) (hj : j<B+1) (v : ℕ → ℝ) (hv : Monotone v)
    (hR : ∀ j<B+1,1≤R j ∧ R j≤B+1)
    (hInj : ∀ i<B+1,∀ j<B+1,R i=R j → i=j) :
    min (v (nominal (B+1) (B+1) R (slot B) i j)) (v (R j)) +
      (if slot B i<R j then v (clean (R j) i) else 0) =
      upper (descValues (B+1) v) (B-i) (capped (B+1) false (B-1-i)) (B+2-R j) := by
  let m := B+1
  let r := B-i
  let s := capped m false (B-1-i)
  let t := R j
  let z := m+1-t
  have ht : 1≤t ∧ t≤m := hR j hj
  have hr : 1≤r ∧ r<m := by dsimp [r,m]; omega
  have hsr : r≤s := by
    have hh := cap_ge false (m := m) (i := B-1-i) (by omega)
    have he : B-1-i+1=r := by dsimp [r]; omega
    rwa [he] at hh
  have he : slot B i=m-s := by
    change m-descCut (B-1-i)=m-min m (descCut (B-1-i))
    omega
  have hzz : descValues m v z=v t := by
    unfold descValues
    congr 1
    dsimp [z]
    omega
  have hclean : v (clean t i)=deleted (descValues m v) z r := by
    have hf : m-1-r=i := by dsimp [m,r]; omega
    rw [←hf]
    exact clean_eq_delete ht.1 ht.2 hr.1 hr.2 v
  rw [nominal_eq_delete B R hi hj v hR hInj]
  change min (deleted (descValues m v) z s) (v t) +
    (if slot B i<t then v (clean t i) else 0)=upper (descValues m v) r s z
  rw [he,hclean,←hzz]
  have hsM : s≤m := min_le_left _ _
  have hrel : m-s<t ↔ z≤s := by dsimp [z]; omega
  simp only [hrel]
  unfold upper deleted
  by_cases hxs : z≤s
  · rw [if_pos hxs,min_eq_left (show descValues m v (s+1)≤descValues m v z by
      unfold descValues; apply hv; omega)]
    by_cases hxr : z≤r
    · simp [hxr,hxs]
      ring
    · simp [hxr,hxs]
      ring
  · rw [if_neg hxs, if_neg hxs]
    have hx : ¬z≤r := by omega
    rw [if_neg hx,if_neg hxs,min_eq_right (show descValues m v z≤descValues m v s by
      unfold descValues; apply hv; omega),add_zero]

#print axioms ordinary_reference
end RankTransfer.NoisyOrdinal
