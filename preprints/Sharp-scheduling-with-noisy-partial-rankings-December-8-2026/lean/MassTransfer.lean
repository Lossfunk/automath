import ActualClock

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.NoisyOrdinal

def clean (z i : ℕ) : ℕ := if i+1<z then i+1 else i+2

lemma C_clean (z q d : ℕ) :
    C (shorts (clean z) q) d = min d (q-(if z≤q then 1 else 0)) := by
  let a := q-(if z≤q then 1 else 0)
  have h (i : ℕ) : clean z i≤q ↔ i<a := by
    unfold a clean
    split_ifs <;> omega
  unfold C shorts
  simp only [decide_eq_true_eq,h]
  rw [←sum_filter]
  have he : ((range d).filter (fun i => i<a))=range (min d a) := by
    ext i
    simp only [mem_range,mem_filter]
    omega
  rw [he,sum_const,nsmul_eq_mul,card_range,mul_one]
  rfl

lemma d_total {R : ℕ → ℕ} {n j q : ℕ} (hj : j<n)
    (hR : C (shorts R q) n=q) :
    C (removedBit (shorts R q) j) (n-1) = q-(if R j≤q then 1 else 0) := by
  have he := deletion_count (shorts R q) j (n-1)
  have hjN : j≤n-1 := by omega
  simp only [if_pos hjN,show n-1+1=n by omega,hR] at he
  have hshort : shorts R q j=true ↔ R j≤q := by simp [shorts]
  simp only [hshort] at he
  omega

lemma sum_bit_eq_short (R : ℕ → ℕ) (q d : ℕ) :
    (∑ i ∈ range d, bit q (R i)) = ((d-C (shorts R q) d:ℕ):ℝ) := by
  rw [long_count_sum]
  push_cast
  apply sum_congr rfl
  intro i _
  unfold bit shorts
  by_cases hi : R i≤q
  · simp [hi,not_lt.mpr hi]
  · simp [hi,lt_of_not_ge hi]

def prefixTime (v : ℕ → ℝ) (R : ℕ → ℕ) (d : ℕ) := ∑ i ∈ range d, v (R i)

lemma prefix_diff_layer {n j d q : ℕ} (hj : j<n) (hd : d<n) (R : ℕ → ℕ)
    (hR : C (shorts R q) n=q) :
    (∑ i ∈ range d, (bit q (gone R j i)-bit q (clean (R j) i))) =
      (D (removedBit (shorts R q) j) (C (removedBit (shorts R q) j) (n-1)) d:ℝ) := by
  rw [sum_sub_distrib,sum_bit_eq_short,sum_bit_eq_short,gone_shorts,C_clean,←d_total hj hR]
  have hle1 := C_le (removedBit (shorts R q) j) d
  have hle2 := C_mono (removedBit (shorts R q) j) (show d≤n-1 by omega)
  have hle3 := min_le_left d (C (removedBit (shorts R q) j) (n-1))
  have hle4 := le_min hle1 hle2
  unfold D
  push_cast [Nat.cast_sub hle1,Nat.cast_sub hle3,Nat.cast_sub hle4]
  ring

theorem prefix_mass_overestimate (n : ℕ) (v : ℕ → ℝ)
    (hv0 : v 0=0) (hv : Monotone v) (R d : ℕ → ℕ) (hR : ∀ j<n, R j≤n)
    (hTotal : ∀ q<n, C (shorts R q) n=q)
    (hd : ∀ j∈range n,d j<n)
    (hc : ∀ y∈range n, ((range n).filter (fun j => d j=y)).card≤3) :
    (∑ j ∈ range n, (prefixTime v (gone R j) (d j)-prefixTime v (clean (R j)) (d j))) ≤
      6*(∑ j ∈ range n, ∑ i ∈ range j, max (v (R i)-v (R j)) 0) := by
  let w := fun i => v (i+1)-v i
  have hw : ∀ i<n,0≤w i := fun i _ => sub_nonneg.mpr (hv (by omega))
  have hleft (j : ℕ) (hj : j<n) :
      prefixTime v (gone R j) (d j)-prefixTime v (clean (R j)) (d j) =
      ∑ q ∈ range n, w q*(D (removedBit (shorts R q) j) (C (removedBit (shorts R q) j) (n-1)) (d j):ℝ) := by
    have hjd := hd j (mem_range.mpr hj)
    have hA (i : ℕ) (hi : i<d j) : gone R j i≤n :=
      gone_cap hR j i (by
        by_cases hh : d j = n-1
        · omega
        · omega)
    have hS (i : ℕ) (hi : i<d j) : clean (R j) i≤n := by
       have ht : d j≤n-1 := by omega
       unfold clean
       split_ifs <;> omega
    unfold prefixTime
    rw [←sum_sub_distrib]
    calc
      _ = ∑ i ∈ range (d j), ∑ q ∈ range n,
         w q*(bit q (gone R j i)-bit q (clean (R j) i)) := by
         apply sum_congr rfl
         intro i hi
         rw [←val_recover v hv0 _ (hA i (mem_range.mp hi)),←val_recover v hv0 _ (hS i (mem_range.mp hi))]
         exact val_sub n w _ _
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro q hq
        rw [←mul_sum,prefix_diff_layer hj hjd R (hTotal q (mem_range.mp hq))]
  have hr : wInv n n w R = ∑ j ∈ range n, ∑ i ∈ range j, max (v (R i)-v (R j)) 0 := by
    unfold wInv
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro i hi
    rw [val_recover v hv0 _ (hR j (mem_range.mp hj)),
      val_recover v hv0 _ (hR i ((mem_range.mp hi).trans (mem_range.mp hj)))]
  rw [←hr,inv_layers n n w hw]
  have he : (∑ j ∈ range n, (prefixTime v (gone R j) (d j)-prefixTime v (clean (R j)) (d j))) =
      ∑ q ∈ range n, w q*(∑ j ∈ range n,
        (D (removedBit (shorts R q) j) (C (removedBit (shorts R q) j) (n-1)) (d j):ℝ)) := by
    simp only [mul_sum]
    rw [←sum_comm]
    apply sum_congr rfl
    intro j hj
    exact hleft j (mem_range.mp hj)
  rw [he,mul_sum]
  apply sum_le_sum
  intro q hq
  rw [show (6:ℝ)*(w q*(binInv (shorts R q) n:ℝ)) = w q*(6*(binInv (shorts R q) n:ℝ)) by ring]
  apply mul_le_mul_of_nonneg_left _ (hw q (mem_range.mp hq))
  have h := sum_deletion_deficit_bound (shorts R q) n 3 d hd hc
  norm_num at h
  exact_mod_cast h

#print axioms prefix_mass_overestimate
end RankTransfer.NoisyOrdinal
