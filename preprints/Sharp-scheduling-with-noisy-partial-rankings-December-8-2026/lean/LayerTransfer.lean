import BinaryClock
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.NoisyOrdinal

def bit (q r : ℕ) : ℝ := if q<r then 1 else 0
def val (n : ℕ) (w : ℕ → ℝ) (r : ℕ) : ℝ := ∑ q ∈ range n, w q*bit q r

lemma val_zero (n : ℕ) (w : ℕ → ℝ) : val n w 0=0 := by simp [val,bit]

lemma val_mono (n : ℕ) (w : ℕ → ℝ) (hw : ∀ i<n, 0≤w i) : Monotone (val n w) := by
  intro r s hrs
  unfold val
  apply sum_le_sum
  intro q hq
  apply mul_le_mul_of_nonneg_left _ (hw q (mem_range.mp hq))
  unfold bit
  split_ifs <;> try norm_num <;> omega

lemma val_min (n : ℕ) (w : ℕ → ℝ) (hw : ∀ i<n, 0≤w i) (r s : ℕ) :
    min (val n w r) (val n w s) = val n w (min r s) := by
  rcases le_total r s with h|h
  · rw [min_eq_left h,min_eq_left (val_mono n w hw h)]
  · rw [min_eq_right h,min_eq_right (val_mono n w hw h)]

lemma val_sub (n : ℕ) (w : ℕ → ℝ) (r s : ℕ) :
    val n w r-val n w s = ∑ q ∈ range n, w q*(bit q r-bit q s) := by
  simp only [val,mul_sub,sum_sub_distrib]

lemma dif_min (n : ℕ) (w : ℕ → ℝ) (hw : ∀ i<n,0≤w i) {r s u : ℕ} (h : s≤r) :
    min (val n w r) (val n w u) - min (val n w s) (val n w u) =
       ∑ q ∈ range n, w q*(if q<r ∧ q<u ∧ s≤q then 1 else 0) := by
  rw [val_min n w hw,val_min n w hw,val_sub]
  apply sum_congr rfl
  intro q _
  unfold bit
  simp only [lt_min_iff]
  split_ifs <;> try simp_all <;> omega

lemma pos_dif (n : ℕ) (w : ℕ → ℝ) (hw : ∀ i<n,0≤w i) (r s : ℕ) :
    max (val n w r-val n w s) 0 =
       ∑ q ∈ range n, w q*(if q<r ∧ s≤q then 1 else 0) := by
  by_cases h : s≤r
  · rw [max_eq_left (sub_nonneg.mpr (val_mono n w hw h)),val_sub]
    apply sum_congr rfl
    intro q _
    unfold bit
    split_ifs <;> try simp_all <;> omega
  · have hr : r≤s := by omega
    rw [max_eq_right (sub_nonpos.mpr (val_mono n w hw hr))]
    symm
    apply sum_eq_zero
    intro q hq
    rw [if_neg (by omega),mul_zero]

lemma val_recover {n : ℕ} (v : ℕ → ℝ) (hz : v 0=0) (r : ℕ) (hr : r≤n) :
    val n (fun i => v (i+1)-v i) r = v r := by
  have he : ((range n).filter (fun i => i<r))=range r := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  unfold val bit
  simp only [mul_ite,mul_one,mul_zero]
  rw [←sum_filter,he]
  clear he hr n
  induction r with
  | zero => simp [hz]
  | succ r ih =>
      rw [sum_range_succ,ih]
      ring

#print axioms dif_min
#print axioms pos_dif
#print axioms val_recover
end RankTransfer.NoisyOrdinal
