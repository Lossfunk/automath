import PredictedChart

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.NoisyOrdinal
open RankTransfer RankTransfer.Ordinal RankTransfer.Optimal

lemma encodes_inv {T : Finset ℕ} {B : ℕ} (hT : T.card=B+1) (o : Equiv.Perm ℕ)
    (x : ℕ → ℝ) :
    cohortW B (chartRank hT o) (chartVal T (B+1) x) = orderedTotal T (invPred o x) := by
  have hinv (i j : ℕ) : invPred o x i j = if o i<o j then max (x i-x j) 0 else 0 := rfl
  have hm : orderedTotal T (invPred o x) =
       ∑ i ∈ T, ∑ j ∈ T, invPred o x i j := by
    unfold orderedTotal
    apply sum_congr rfl
    intro i hi
    rw [←sum_erase_add T (fun j => invPred o x i j) hi]
    simp [invPred]
  rw [hm,sum_comm,sum_pred hT o]
  simp_rw [sum_pred hT o]
  unfold cohortW
  let m := B+1
  let f := fun i j : ℕ => max (chartVal T m x (chartRank hT o i)-chartVal T m x (chartRank hT o j)) 0
  have hh (i j : Fin m) : invPred o x (predID hT o i) (predID hT o j) =
        if i.val<j.val then f i.val j.val else 0 := by
    unfold invPred f
    have hpred := pred_order hT o (i := i) (j := j)
    change o (predID hT o i)<o (predID hT o j) ↔ i.val<j.val at hpred
    simp only [hpred,chart_val]
  simp_rw [hh]
  have hsum (j : Fin m) : (∑ i : Fin m, if i.val<j.val then f i.val j.val else 0) =
      ∑ i ∈ range j.val, f i j.val := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i<j.val then f i j.val else 0),←sum_filter]
    have he : ((range m).filter (fun i => i<j.val))=range j.val := by
      ext i
      simp only [mem_filter,mem_range]
      have h := j.isLt
      omega
    rw [he]
  change (∑ j ∈ range m, ∑ i ∈ range j, f i j) =
    ∑ j : Fin m, ∑ i : Fin m, if i.val<j.val then f i.val j.val else 0
  rw [←Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ range j, f i j) m]
  exact sum_congr rfl (fun j _ => (hsum j).symm)

theorem encodes_mixed {T : Finset ℕ} {B : ℕ} (hT : T.card=B+1) (hB : 3≤B)
    (o : Equiv.Perm ℕ) (x : ℕ → ℝ) (hx : ∀ i∈T,0≤x i) (ha : Antitone x) :
    (∑ j ∈ T, mixFor o x (T.erase j) j) =
    smoothedMixed B (chartRank hT o) (chartVal T (B+1) x) := by
  let R := chartRank hT o
  let v := chartVal T (B+1) x
  have h0 := chartV_zero hT x
  have hv := chartV_mono hT x hx ha
  have hR : ∀ j<B+1,R j≤B+1 := fun j hj => (chartR_range hT o hj).2
  have hh (j : Fin (B+1)) :
      mixFor o x (T.erase (predID hT o j)) (predID hT o j) =
        (3*((∑ i ∈ range (B-1), ordinaryNoisy B R v i j.val)+finalNoisy B R v j.val)+
          13*(∑ i ∈ range B, ordinaryNoisy B R v i j.val))/16 := by
    let I := T.erase (predID hT o j)
    have hI : I.card=B := by simp [I,card_erase_of_mem (pred_mem hT o j),hT]
    have ht : x (predID hT o j)=v (R j.val) := (chart_val hT o x j).symm
    have hc : ∀ i<B, predTime I o x i=v (gone R j.val i) :=
      fun i hi => chart_after_deletion hT o x j hi
    unfold mixFor
    change realMixed I.card (predTime I o x) (x (predID hT o j)) = _
    rw [hI,ht]
    unfold realMixed
    have h1 (i : ℕ) (hi : i<B) : realOrdinary B (predTime I o x) (v (R j.val)) i =
        ordinaryNoisy B R v i j.val := real_ordinary_chart B R v _ _ h0 hv hR hc hi
    have h2 := real_final_chart B hB R v (predTime I o x) j.val h0 hv hR hc
    rw [h2,sum_congr rfl (fun i hi => h1 i (by have hh := mem_range.mp hi; omega)),
      sum_congr rfl (fun i hi => h1 i (mem_range.mp hi))]
  rw [sum_pred hT o]
  simp_rw [hh]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    (3*((∑ i ∈ range (B-1), ordinaryNoisy B R v i j)+finalNoisy B R v j)+
       13*(∑ i ∈ range B, ordinaryNoisy B R v i j))/16)]
  unfold smoothedMixed
  change _ = (3*((∑ i ∈ range (B-1), ∑ j ∈ range (B+1), ordinaryNoisy B R v i j)+
     ∑ j ∈ range (B+1), finalNoisy B R v j)+
     13*(∑ i ∈ range B, ∑ j ∈ range (B+1), ordinaryNoisy B R v i j))/16
  simp only [div_eq_mul_inv,←sum_mul,sum_add_distrib,←mul_sum]
  rw [sum_comm (s := range (B+1)) (t := range (B-1)),sum_comm (s := range (B+1)) (t := range B)]

theorem realized_mixed_cohort {T : Finset ℕ} {B : ℕ} (hT : T.card=B+1) (hB : 3≤B)
    (o : Equiv.Perm ℕ) (x : ℕ → ℝ) (hx : ∀ i∈T,0≤x i) (ha : Antitone x) :
    (∑ j ∈ T, mixFor o x (T.erase j) j) ≤ k*orderedTotal T (fun i j => min (x i) (x j)) +
      (2*k-2)*singletonTotal T x+18*orderedTotal T (invPred o x) := by
  rw [encodes_mixed hT hB o x hx ha]
  have hh := noisy_mixed_cohort B hB (chartRank hT o) (chartVal T (B+1) x) (chartV_zero hT x)
    (chartV_mono hT x hx ha) (fun i hi => chartR_range hT o hi)
    (fun i hi j hj => chartR_inj hT o hi hj)
  have he : RankTransfer.Optimal.envelope (B+1) (descValues (B+1) (chartVal T (B+1) x)) =
      RankTransfer.Optimal.envelope (B+1) (listSizes T x) := by
    unfold RankTransfer.Optimal.envelope
    apply sum_congr rfl
    intro i hi
    unfold descValues chartVal
    have ih := mem_range.mp hi
    have hidx : max 1 (B+1+1-(B+1+1-(i+1)))=i+1 := by omega
    rw [hidx]
  rw [he,encodes_inv hT o x,envelope_eq',ordered_realize hT x hx ha,diagonal_realize hT x] at hh
  exact hh

theorem smooth_ordinal_expected {s : Finset ℕ} {n B : ℕ} (hs : s.card=n+2) (hB : B≤n)
    (hThree : 3≤B+1) (o : Equiv.Perm ℕ) (x : ℕ → ℝ) (hx : ∀ i∈s, 0≤x i) (ha : Antitone x) :
    (∑ I ∈ s.powersetCard (B+1), costWithMixed s I x (invPred o x) (mixFor o x)) /
       ((n+2).choose (B+1):ℝ) ≤
      sharpTarget ((n+2:ℕ):ℝ) ((B+1:ℕ):ℝ) *
      (singletonTotal s x + (1/2)*orderedTotal s (fun i j => min (x i) (x j))) +
      ((((B+1:ℕ):ℝ)*B+18*((B+1:ℕ):ℝ)*((n+1-B:ℕ):ℝ))/
      (((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)))*orderedTotal s (invPred o x) := by
  apply noisy_expected_of_cohort hs hB x hx
  intro T hT
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hT
  exact realized_mixed_cohort hcard hThree o x (fun i hi => hx i (hsub hi)) ha

#print axioms smooth_ordinal_expected
end RankTransfer.NoisyOrdinal
