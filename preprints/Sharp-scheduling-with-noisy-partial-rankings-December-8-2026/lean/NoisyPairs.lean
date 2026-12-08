import ActualClock
import OrdinalOnline

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.NoisyOrdinal
open RankTransfer RankTransfer.Ordinal

def noisyRR (a b p : ℝ) : ℝ := if b≤p then b else if a≤p then a+p else 2*min a b

lemma noisyRR_exact {a b p : ℝ} (ha : p≤a) :
    noisyRR a b p = finalRR a b p := by
  unfold noisyRR finalRR
  split_ifs with h1 h2 <;> try rfl
  have he : a=p := le_antisymm h2 ha
  subst a
  rw [min_eq_left (le_of_lt (lt_of_not_ge h1))]
  ring

lemma noisyRR_duration_mono (b p : ℝ) : Monotone (fun a => noisyRR a b p) := by
  intro a a' ha
  unfold noisyRR
  by_cases hb : b≤p
  · simp [hb]
  · simp only [hb,if_false]
    by_cases hc : a'≤p
    · rw [if_pos hc,if_pos (ha.trans hc)]
      linarith
    · rw [if_neg hc]
      by_cases hd : a≤p
      · rw [if_pos hd]
        have hh : p≤min a' b := le_min (le_of_lt (lt_of_not_ge hc)) (le_of_lt (lt_of_not_ge hb))
        linarith
      · rw [if_neg hd]
        have hh := min_le_min_right b ha
        linarith

lemma noisyRR_clock_le {a b p q : ℝ} (h : p≤q) (ha0 : 0≤a) (hp0 : 0≤p) :
    noisyRR a b q ≤ noisyRR a b p + (min q b-min p b) := by
  unfold noisyRR
  by_cases hp : b≤p
  · simp [hp,hp.trans h,min_eq_right hp,min_eq_right (hp.trans h)]
  · rw [if_neg hp,min_eq_left (le_of_lt (lt_of_not_ge hp))]
    by_cases hq : b≤q
    · rw [if_pos hq,min_eq_right hq]
      split_ifs with ha
      · linarith
      · have hmin : p≤min a b := le_min (le_of_lt (lt_of_not_ge ha)) (le_of_lt (lt_of_not_ge hp))
        linarith
    · rw [if_neg hq,min_eq_left (le_of_lt (lt_of_not_ge hq))]
      by_cases haq : a≤q
      · rw [if_pos haq]
        split_ifs with hap
        · linarith
        · rw [min_eq_left (haq.trans (le_of_lt (lt_of_not_ge hq)))]
          linarith [le_of_lt (lt_of_not_ge hap)]
      · rw [if_neg haq,if_neg (not_le.mpr ((lt_of_not_ge haq).trans_le' h))]
        linarith

lemma block_with_rank_indicator {a u p q : ℝ} {J : Prop} [Decidable J]
    (h : q≤p) (ha : 0≤a) (hJ : q<u → J) :
    mixed a u p ≤ min q u+(if J then a else 0)+(min p u-min q u) := by
  unfold mixed
  split_ifs with h1 h2
  · linarith
  · exact False.elim (h2 (hJ (h.trans_lt h1)))
  · linarith
  · linarith

#print axioms noisyRR_clock_le
#print axioms noisyRR_duration_mono
end RankTransfer.NoisyOrdinal
