import OrdinaryCohort
import Mathlib.Algebra.BigOperators.Intervals

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.NoisyOrdinal
open RankTransfer RankTransfer.Ordinal RankTransfer.Optimal

lemma sum_desc_reindex {n : ℕ} (R : ℕ → ℕ)
    (hR : ∀ j<n,1≤R j ∧ R j≤n)
    (hInj : ∀ i<n,∀ j<n,R i=R j → i=j) (f : ℕ → ℝ) :
    (∑ j ∈ range n, f (n+1-R j)) = ∑ j ∈ range n, f (j+1) := by
  classical
  let I := fun j => n-R j
  have hi : Set.InjOn I (↑(range n) : Set ℕ) := by
    intro j hj k hk he
    have hj' := mem_range.mp hj
    have hk' := mem_range.mp hk
    apply hInj j hj' k hk'
    dsimp [I] at he
    have h1 := (hR j hj').2
    have h2 := (hR k hk').2
    omega
  have he : (range n).image I=range n := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      have hh := hR k (mem_range.mp hk)
      exact mem_range.mpr (by dsimp [I]; omega)
    · rw [card_image_of_injOn hi]
  calc
    _ = ∑ j ∈ range n, f (I j+1) := by
      apply sum_congr rfl
      intro j hj
      congr 1
      have hh := (hR j (mem_range.mp hj)).2
      dsimp [I]
      omega
    _ = _ := by
      have hh := sum_image (f := fun y => f (y+1)) hi
      rw [he] at hh
      exact hh.symm

def finalNoisy (B : ℕ) (R : ℕ → ℕ) (v : ℕ → ℝ) (j : ℕ) :=
  noisyRR (v (gone R j (B-1))) (v (R j)) (v (observed (B+1) (B+1) R (slot B) (B-2) j))

lemma finalPoint (B : ℕ) (hB : 3≤B) (R : ℕ → ℕ) (v : ℕ → ℝ) {j : ℕ}
    (hj : j<B+1) (h0 : v 0=0) (hv : Monotone v)
    (hR : ∀ j<B+1,1≤R j ∧ R j≤B+1)
    (hInj : ∀ i<B+1,∀ j<B+1,R i=R j → i=j) :
    finalNoisy B R v j ≤
      upper (descValues (B+1) v) 1 1 (B+2-R j) +
      (if 1<B+2-R j ∧ B+2-R j≤3 then v (R j) else 0) + clockErr B R v (B-2) j := by
  let m := B+1
  let z := m+1-R j
  let a := v (gone R j (B-1))
  let A := v (clean (R j) (B-1))
  let b := v (R j)
  let p := v (nominal m m R (slot B) (B-2) j)
  let q := v (observed m m R (slot B) (B-2) j)
  have hn : 0≤a := by simpa [a,h0] using hv (Nat.zero_le (gone R j (B-1)))
  have hp : 0≤p := by simpa [p,h0] using hv (Nat.zero_le (nominal m m R (slot B) (B-2) j))
  have hpq : p≤q := hv (clock_q_le B R (by omega) (fun i hi => (hR i hi).2))
  have hA : a≤A := by
    apply hv
    unfold gone clean
    by_cases hh : j≤B-1
    · have he : B-1+1=B := by omega
      rw [if_pos hh,he]
      have hx := hR B (by omega)
      have ha := (hR j hj).2
      split_ifs with ht
      · have hne : R B≠R j := by
          intro h
          have he := hInj B (by omega) j hj h
          omega
        omega
      · omega
    · rw [if_neg hh]
      have hx := hR (B-1) (by omega)
      have ht := (hR j hj).2
      have hne : R (B-1)≠R j := by
        intro h
        have he := hInj (B-1) (by omega) j hj h
        omega
      split_ifs <;> omega
  have hsl : slot B (B-2)=B-2 := by
    have h := slot_final B (B-1) hB (Or.inr rfl)
    convert h using 1 <;> omega
  have hpA : p≤A := by
    have hep : p=v (clean (R j) (B-3)) := by
      unfold p
      rw [nominal_formula m R (slot B) hj (by dsimp [m]; rw [hsl]; omega) hR hInj,
          hsl,if_neg (show B-2≠0 by omega)]
      congr 2
    rw [hep]
    exact hv (clean_mono _ (by omega))
  have hdA : A=deleted (descValues m v) z 1 := by
    unfold A z
    have he : m-1-1=B-1 := by dsimp [m] <;> omega
    rw [←he]
    exact clean_eq_delete (n := m) (hR j hj).1 (hR j hj).2 (by omega) (by change _ < B+1; omega) v
  have hdp : p=deleted (descValues m v) z 3 := by
    unfold p z
    rw [nominal_formula m R (slot B) hj (by dsimp [m]; rw [hsl]; omega) hR hInj,
        hsl,if_neg (show B-2≠0 by omega)]
    have he : B-2-1=m-1-3 := by dsimp [m] <;> omega
    rw [he]
    exact clean_eq_delete (n := m) (hR j hj).1 (hR j hj).2 (by omega) (by change _ < B+1; omega) v
  have hb : (descValues m v) z=b := by
    unfold descValues z b
    congr 1
    have ht := (hR j hj).2
    dsimp [m]
    omega
  have hb0 : ∀ i : ℕ, 1 ≤ i → i ≤ B+2 → 0 ≤ descValues m v i := by
    intro i h1 h2
    unfold descValues
    rw [←h0]
    exact hv (by omega)
  have hbmono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ B+2 → descValues m v j ≤ descValues m v i := by
    intro x y hx hxy hy
    unfold descValues
    exact hv (by omega)
  have hlast := rr_pair_bound hB (j := z) (by
     dsimp [z,m]; have ht := (hR j hj).2; omega)
     (by dsimp [z,m]; have ht := (hR j hj).1; omega) (descValues m v) hbmono hb0
  rw [←hdA,←hdp,hb] at hlast
  have hm := noisyRR_duration_mono b p hA
  have he := noisyRR_clock_le (b := b) hpq hn hp
  change noisyRR a b p≤noisyRR A b p at hm
  rw [noisyRR_exact hpA] at hm
  change noisyRR a b q ≤ upper (descValues m v) 1 1 z +
     (if 1<z ∧ z≤3 then b else 0)+(min q b-min p b)
  linarith

lemma extra_sum {B : ℕ} (hB : 3≤B) (v : ℕ → ℝ) :
    (∑ j ∈ range (B+1), if 1<j+1 ∧ j+1≤3 then (descValues (B+1) v) (j+1) else 0) =
     ordExtra (descValues (B+1) v) := by
  rw [←sum_filter]
  have he : ((range (B+1)).filter (fun j => 1<j+1 ∧ j+1≤3))={1,2} := by
    ext i
    simp only [mem_range,mem_filter,mem_insert,mem_singleton]
    omega
  rw [he]
  norm_num [ordExtra]

theorem final_cohort_error (B : ℕ) (hB : 3≤B) (R : ℕ → ℕ) (v : ℕ → ℝ)
    (h0 : v 0=0) (hv : Monotone v)
    (hR : ∀ j<B+1,1≤R j ∧ R j≤B+1)
    (hInj : ∀ i<B+1,∀ j<B+1,R i=R j → i=j) :
    (∑ j ∈ range (B+1), finalNoisy B R v j) ≤
      (∑ j ∈ range (B+1), upper (descValues (B+1) v) 1 1 (j+1))+
       ordExtra (descValues (B+1) v)+6*cohortW B R v := by
  have H : (∑ j ∈ range (B+1), finalNoisy B R v j) ≤
      ∑ j ∈ range (B+1), (upper (descValues (B+1) v) 1 1 (B+2-R j) +
       (if 1<B+2-R j ∧ B+2-R j≤3 then v (R j) else 0) + clockErr B R v (B-2) j) := by
    apply sum_le_sum
    intro j hj
    exact finalPoint B hB R v (mem_range.mp hj) h0 hv hR hInj
  have he : (∑ j ∈ range (B+1), if 1<B+2-R j ∧ B+2-R j≤3 then v (R j) else 0) =
    ∑ j ∈ range (B+1), (if 1<B+2-R j ∧ B+2-R j≤3 then descValues (B+1) v (B+2-R j) else 0) := by
    apply sum_congr rfl
    intro j hj
    have h := (hR j (mem_range.mp hj)).2
    unfold descValues
    rw [show B+1+1-(B+2-R j)=R j by omega]
  have hz := sum_desc_reindex R hR hInj (fun j => upper (descValues (B+1) v) 1 1 j)
  have hx := sum_desc_reindex R hR hInj (fun j => if 1<j ∧ j≤3 then descValues (B+1) v j else 0)
  simp only [sum_add_distrib] at H
  rw [he,hz,hx,extra_sum hB] at H
  have ha : (∑ j ∈ range (B+1), clockErr B R v (B-2) j) ≤
    ∑ i ∈ range B, ∑ j ∈ range (B+1), clockErr B R v i j := by
    apply single_le_sum (f := fun i => ∑ j ∈ range (B+1), clockErr B R v i j)
    · intro i hi
      exact sum_nonneg fun j hj => clockErr_nonneg B R v hv (mem_range.mp hi) (fun k hk => (hR k hk).2)
    · exact mem_range.mpr (by omega)
  have hc := clockErr_total B B le_rfl R v h0 hv (fun j hj => (hR j hj).2)
  linarith [ha.trans hc]

#print axioms final_cohort_error
end RankTransfer.NoisyOrdinal
