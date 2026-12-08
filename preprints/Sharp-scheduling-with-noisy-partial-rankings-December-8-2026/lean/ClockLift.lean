import LayerTransfer

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.NoisyOrdinal

def shorts (R : ℕ → ℕ) (q : ℕ) (j : ℕ) : Bool := decide (R j≤q)

lemma long_count_sum (b : ℕ → Bool) (j : ℕ) :
    j-C b j = ∑ i ∈ range j, if b i then 0 else 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [C_succ,sum_range_succ,←ih]
    have hc := C_le b j
    cases hb : b j <;> simp [hb] <;> omega

lemma binInv_pairs (b : ℕ → Bool) (n : ℕ) :
    binInv b n = ∑ j ∈ range n, ∑ i ∈ range j, if b j=true ∧ b i=false then 1 else 0 := by
  unfold binInv
  apply sum_congr rfl
  intro j _
  cases hb : b j with
  | false => simp [hb]
  | true =>
    simp only [hb,if_true,true_and,Bool.true_eq]
    rw [long_count_sum]
    apply sum_congr rfl
    intro i _
    cases b i <;> simp

def wInv (n L : ℕ) (w : ℕ → ℝ) (R : ℕ → ℕ) : ℝ :=
  ∑ j ∈ range n, ∑ i ∈ range j, max (val L w (R i)-val L w (R j)) 0

theorem inv_layers (n L : ℕ) (w : ℕ → ℝ) (hw : ∀ i<L,0≤w i) (R : ℕ → ℕ) :
    wInv n L w R = ∑ q ∈ range L, w q*(binInv (shorts R q) n:ℝ) := by
  unfold wInv
  simp only [pos_dif _ _ hw,binInv_pairs,Nat.cast_sum,mul_sum]
  calc
    _ = ∑ q ∈ range L, ∑ j ∈ range n, ∑ i ∈ range j,
      w q*(if q<R i ∧ R j≤q then (1:ℝ) else 0) := by
       rw [←sum_comm]
       apply sum_congr rfl
       intro j _
       rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      unfold shorts
      by_cases hi : R i≤q
      · simp [hi,not_lt_of_ge hi]
      · simp [hi,lt_of_not_ge hi]

theorem clock_overshoot_total (n K L : ℕ) (w : ℕ → ℝ) (hw : ∀ i<L,0≤w i)
    (R h : ℕ → ℕ) (p q : ℕ → ℕ → ℕ)
    (hK : K≤n)
    (hstep : ∀ i j, i≤j → j<K → 0<h i → h i+(j-i)≤h j)
    (hd : ∀ i<K, h i≤i ∧ (0<h i → n-h i≤6*(i+1-h i)))
    (hle : ∀ i<K, ∀ j<n, q i j≤p i j)
    (hclock : ∀ i<K, ∀ j<n, ∀ x<L, x<p i j → x<R j → q i j≤x →
      badClock (shorts R x) n h i j) :
    (∑ i ∈ range K, ∑ j ∈ range n, (min (val L w (p i j)) (val L w (R j))-
      min (val L w (q i j)) (val L w (R j)))) ≤ 6*wInv n L w R := by
  have hh : (∑ i ∈ range K, ∑ j ∈ range n, (min (val L w (p i j)) (val L w (R j))-
      min (val L w (q i j)) (val L w (R j)))) =
      ∑ x ∈ range L, w x*(∑ i ∈ range K, ∑ j ∈ range n,
        if x<p i j ∧ x<R j ∧ q i j≤x then (1:ℝ) else 0) := by
    simp only [mul_sum]
    calc
      _ = ∑ i ∈ range K, ∑ j ∈ range n, ∑ x ∈ range L,
        w x*(if x<p i j ∧ x<R j ∧ q i j≤x then 1 else 0) := by
          apply sum_congr rfl
          intro i hi
          apply sum_congr rfl
          intro j hj
          exact dif_min L w hw (hle i (mem_range.mp hi) j (mem_range.mp hj))
      _ = ∑ i ∈ range K, ∑ x ∈ range L, ∑ j ∈ range n,
        w x*(if x<p i j ∧ x<R j ∧ q i j≤x then 1 else 0) := by
          apply sum_congr rfl
          intro i _
          exact sum_comm
      _ = _ := sum_comm
  rw [hh,inv_layers n L w hw,mul_sum]
  apply sum_le_sum
  intro x hx
  have hxx := mem_range.mp hx
  rw [mul_comm 6,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw x hxx)
  apply le_trans _ (show ((∑ i ∈ range K, ∑ j ∈ range n,
       if badClock (shorts R x) n h i j then (1:ℕ) else 0):ℝ) ≤
        (binInv (shorts R x) n:ℝ)*6 by rw [mul_comm]; exact_mod_cast bad_clock_count (shorts R x) n K h hK hstep hd)
  push_cast
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  by_cases hb : x<p i j ∧ x<R j ∧ q i j≤x
  · have hproof := hclock i (mem_range.mp hi) j (mem_range.mp hj) x hxx hb.1 hb.2.1 hb.2.2
    simp [hb,hproof]
  · rw [if_neg hb]
    split_ifs <;> norm_num

#print axioms inv_layers
#print axioms clock_overshoot_total
end RankTransfer.NoisyOrdinal
