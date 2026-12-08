import CompletedNoisy

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.NoisyOrdinal
open RankTransfer RankTransfer.Ordinal RankTransfer.Optimal

lemma known_pair_accounting (o : Equiv.Perm ℕ) (x : ℕ → ℝ) {i j : ℕ} (hij : i≠j) :
    (if o i<o j then x i else x j) = min (x i) (x j) + invPred o x i j + invPred o x j i := by
  unfold invPred
  have he : o i≠o j := fun h => hij (o.injective h)
  rcases lt_or_gt_of_ne he with h|h
  · rw [if_pos h,if_pos h,if_neg (not_lt_of_ge h.le)]
    by_cases hh : x i≤x j
    · rw [min_eq_left hh,max_eq_right (sub_nonpos.mpr hh)]
      ring
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hh)),max_eq_left (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hh)))]
      ring
  · rw [if_neg (not_lt_of_ge h.le),if_neg (not_lt_of_ge h.le),if_pos h]
    by_cases hh : x j≤x i
    · rw [min_eq_right hh,max_eq_right (sub_nonpos.mpr hh)]
      ring
    · rw [min_eq_left (le_of_lt (lt_of_not_ge hh)),max_eq_left (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hh)))]
      ring

lemma final_pair_accounting (a b p : ℝ) :
    min (max a p) b+(if b≤p then 0 else min a b)=noisyRR a b p := by
  unfold noisyRR
  by_cases hb : b≤p
  · simp [hb,min_eq_right (hb.trans (le_max_right a p))]
  · rw [if_neg hb,if_neg hb]
    by_cases ha : a≤p
    · rw [if_pos ha,max_eq_right ha,min_eq_left (le_of_lt (lt_of_not_ge hb)),
        min_eq_left (ha.trans (le_of_lt (lt_of_not_ge hb)))]
      ring
    · rw [if_neg ha,max_eq_left (le_of_lt (lt_of_not_ge ha))]
      ring

theorem smooth_ordinal_sample_error {s : Finset ℕ} {n B : ℕ} (hs : s.card=n+2) (hB : B≤n)
    (hThree : 3≤B+1) (o : Equiv.Perm ℕ) (x : ℕ → ℝ) (hx : ∀ i∈s,0≤x i) (ha : Antitone x) :
    (∑ I ∈ s.powersetCard (B+1), costWithMixed s I x (invPred o x) (mixFor o x)) /
       ((n+2).choose (B+1):ℝ) ≤
      sharpTarget ((n+2:ℕ):ℝ) ((B+1:ℕ):ℝ) *
      (singletonTotal s x + (1/2)*orderedTotal s (fun i j => min (x i) (x j))) +
      (1+18*((n+1-B:ℕ):ℝ)/(B:ℝ)) *
       ((∑ I ∈ s.powersetCard (B+1), orderedTotal I (invPred o x))/((n+2).choose (B+1):ℝ)) := by
  have H := smooth_ordinal_expected hs hB hThree o x hx ha
  have h := ordered_sample_average (s := s) (m := B+1) (invPred o x) (by omega) (by omega)
  rw [hs] at h
  rw [h]
  apply H.trans_eq
  have hBp : (0:ℝ)<B := by exact_mod_cast (show 0<B by omega)
  have hK : (((B+1:ℕ):ℝ)-1)=(B:ℝ) := by push_cast; ring
  have hN : (((n+2:ℕ):ℝ)-1)=((n+1:ℕ):ℝ) := by push_cast; ring
  rw [hK,hN,←mul_assoc,←mul_div_assoc]
  have hh : (1+18*((n+1-B:ℕ):ℝ)/(B:ℝ))*(((B+1:ℕ):ℝ)*(B:ℝ)) =
      ((B+1:ℕ):ℝ)*(B:ℝ)+18*((B+1:ℕ):ℝ)*((n+1-B:ℕ):ℝ) := by
    field_simp [hBp.ne']
    ring
  rw [hh]


#print axioms smooth_ordinal_sample_error
#print axioms known_pair_accounting
#print axioms final_pair_accounting
end RankTransfer.NoisyOrdinal
