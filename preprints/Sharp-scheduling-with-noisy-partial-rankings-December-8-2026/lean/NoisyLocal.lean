import FinishCohort

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.NoisyOrdinal
open RankTransfer RankTransfer.Ordinal RankTransfer.Optimal

def smoothedMixed (B : ℕ) (R : ℕ → ℕ) (v : ℕ → ℝ) : ℝ :=
    (3*((∑ i ∈ range (B-1), ∑ j ∈ range (B+1), ordinaryNoisy B R v i j) +
        ∑ j ∈ range (B+1), finalNoisy B R v j) +
     13*(∑ i ∈ range B, ∑ j ∈ range (B+1), ordinaryNoisy B R v i j))/16

lemma ref_reindex (B K : ℕ) (hK : K≤B) (R : ℕ → ℕ) (v : ℕ → ℝ)
    (hR : ∀ j<B+1,1≤R j ∧ R j≤B+1)
    (hInj : ∀ i<B+1,∀ j<B+1,R i=R j → i=j) :
    (∑ i ∈ range K, ∑ j ∈ range (B+1), ordinaryRef B R v i j) =
      ∑ i ∈ range K, ∑ j ∈ range (B+1),
        upper (descValues (B+1) v) (B-K+i+1) (capped (B+1) false (B-K+i)) (j+1) := by
  let F := fun i => ∑ j ∈ range (B+1), upper (descValues (B+1) v) (i+1) (capped (B+1) false i) (j+1)
  calc
    _ = ∑ i ∈ range K, F (B-1-i) := by
      apply sum_congr rfl
      intro i hi
      unfold ordinaryRef F
      have hh : B-1-i+1=B-i := by have hh := mem_range.mp hi; omega
      rw [hh]
      exact sum_desc_reindex R hR hInj _
    _ = ∑ i ∈ range K, F (B-K+((K-1)-i)) := by
      apply sum_congr rfl
      intro i hi
      congr 1
      have hh := mem_range.mp hi
      omega
    _ = _ := sum_range_reflect (fun i => F (B-K+i)) K

lemma true_cut_eq (i : ℕ) (hi : 0 < i) : rawCut true i=rawCut false i := by
  match i with
  | 0 => omega
  | 1 => rfl
  | 2 => rfl
  | i+3 => rfl

lemma rr_reindex (B : ℕ) (hB : 3≤B) (R : ℕ → ℕ) (v : ℕ → ℝ)
    (hR : ∀ j<B+1,1≤R j ∧ R j≤B+1)
    (hInj : ∀ i<B+1,∀ j<B+1,R i=R j → i=j) :
    (∑ i ∈ range (B-1), ∑ j ∈ range (B+1), ordinaryRef B R v i j) +
       (∑ j ∈ range (B+1), upper (descValues (B+1) v) 1 1 (j+1)) =
     ∑ i ∈ range B, ∑ j ∈ range (B+1),
       upper (descValues (B+1) v) (i+1) (capped (B+1) true i) (j+1) := by
  rw [ref_reindex B (B-1) (by omega) R v hR hInj]
  have h1 : B-(B-1)=1 := by omega
  have h2 : B=(B-1)+1 := by omega
  let F := fun i => ∑ j ∈ range (B+1), upper (descValues (B+1) v) (i+1) (capped (B+1) true i) (j+1)
  have he : (∑ i ∈ range B, F i) = (∑ i ∈ range (B-1), F (i+1))+F 0 := by
    conv_lhs => rw [h2,sum_range_succ']
  change _ = ∑ i ∈ range B, F i
  rw [he,h1]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have hk : 1+i=i+1 := by omega
    rw [hk]
    unfold F capped
    rw [true_cut_eq (i+1) (by omega)]
  · unfold F capped
    simp [rawCut,min_eq_right (show 1≤B+1 by omega)]

theorem noisy_mixed_cohort (B : ℕ) (hB : 3≤B) (R : ℕ → ℕ) (v : ℕ → ℝ)
    (h0 : v 0=0) (hv : Monotone v)
    (hR : ∀ j<B+1,1≤R j ∧ R j≤B+1)
    (hInj : ∀ i<B+1,∀ j<B+1,R i=R j → i=j) :
    smoothedMixed B R v ≤ RankTransfer.Optimal.envelope (B+1) (descValues (B+1) v) +
      18*cohortW B R v := by
  have ha := ordinary_cohort_error B B hB (Or.inl rfl) R v h0 hv hR hInj
  rw [ref_reindex B B le_rfl R v hR hInj,Nat.sub_self] at ha
  simp only [zero_add] at ha
  have hb := ordinary_cohort_error B (B-1) hB (Or.inr rfl) R v h0 hv hR hInj
  have hc := final_cohort_error B hB R v h0 hv hR hInj
  have hrr := rr_reindex B hB R v hR hInj
  have hz : descValues (B+1) v (B+2)=0 := by
    unfold descValues
    rw [show B+1+1-(B+2)=0 by omega,h0]
  have hmono : ∀ i : ℕ, 1 ≤ i → i ≤ B+1 → descValues (B+1) v (i+1) ≤ descValues (B+1) v i := by
    intro i hi hin
    unfold descValues
    exact hv (by omega)
  have hh := cert_bound hB (descValues (B+1) v) hz hmono
  unfold smoothedMixed DeletionCert at *
  have hw : 0≤cohortW B R v := by
    unfold cohortW
    exact sum_nonneg (fun j hj => sum_nonneg (fun i hi => le_max_right _ _))
  linarith

#print axioms noisy_mixed_cohort
end RankTransfer.NoisyOrdinal
