import CanonicalCohort

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.NoisyOrdinal
open RankTransfer RankTransfer.Ordinal RankTransfer.Optimal

def cohortW (B : ℕ) (R : ℕ → ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (B+1), ∑ i ∈ range j, max (v (R i)-v (R j)) 0

def clockErr (B : ℕ) (R : ℕ → ℕ) (v : ℕ → ℝ) (i j : ℕ) : ℝ :=
  min (v (observed (B+1) (B+1) R (slot B) i j)) (v (R j)) -
  min (v (nominal (B+1) (B+1) R (slot B) i j)) (v (R j))
def ordinaryRef (B : ℕ) (R : ℕ → ℕ) (v : ℕ → ℝ) (i j : ℕ) :=
  upper (descValues (B+1) v) (B-i) (capped (B+1) false (B-1-i)) (B+2-R j)

def ordinaryNoisy (B : ℕ) (R : ℕ → ℕ) (v : ℕ → ℝ) (i j : ℕ) :=
  mixed (v (gone R j i)) (v (R j)) (v (observed (B+1) (B+1) R (slot B) i j))

lemma clock_q_le (B : ℕ) (R : ℕ → ℕ) {i j : ℕ}
    (hi : i<B) (hr : ∀ j<B+1,R j≤B+1) :
    nominal (B+1) (B+1) R (slot B) i j≤observed (B+1) (B+1) R (slot B) i j := by
  unfold nominal observed
  apply observed_over_full (by omega) (slot_geometry hi).1
  exact gone_cap hr j

lemma clockErr_nonneg (B : ℕ) (R : ℕ → ℕ) (v : ℕ → ℝ) (hv : Monotone v) {i j : ℕ}
    (hi : i<B) (hr : ∀ j<B+1,R j≤B+1) : 0≤clockErr B R v i j := by
  apply sub_nonneg.mpr
  exact min_le_min_right _ (hv (clock_q_le B R hi hr))

lemma clockErr_total (B K : ℕ) (hK : K≤B) (R : ℕ → ℕ) (v : ℕ → ℝ)
    (h0 : v 0=0) (hv : Monotone v) (hR : ∀ j<B+1,R j≤B+1) :
    (∑ i ∈ range K, ∑ j ∈ range (B+1), clockErr B R v i j) ≤ 6*cohortW B R v := by
  unfold clockErr cohortW
  exact actual_clock_overshoot (B+1) K v h0 hv R (slot B) hR (by omega)
    (fun _ _ hi hj => slot_step hi (hj.trans_le hK)) (fun _ hi => slot_geometry (hi.trans_le hK))

lemma ordinary_point (B : ℕ) (R : ℕ → ℕ) (v : ℕ → ℝ) {i j : ℕ}
    (hi : i<B) (hj : j<B+1) (h0 : v 0=0) (hv : Monotone v)
    (hR : ∀ j<B+1,1≤R j ∧ R j≤B+1)
    (hInj : ∀ i<B+1,∀ j<B+1,R i=R j → i=j) :
    ordinaryNoisy B R v i j ≤ ordinaryRef B R v i j +
      (if slot B i<R j then v (gone R j i)-v (clean (R j) i) else 0) + clockErr B R v i j := by
  unfold ordinaryNoisy
  have hw : 0≤v (gone R j i) := by simpa [h0] using hv (Nat.zero_le (gone R j i))
  have hc := hv (clock_q_le B R (j := j) hi (fun k hk => (hR k hk).2))
  have hJ (h : v (nominal (B+1) (B+1) R (slot B) i j)<v (R j)) : slot B i<R j := by
    by_contra! hn
    have hs := (slot_geometry hi).1
    have hh := (hR j hj).1
    have hp : R j≤nominal (B+1) (B+1) R (slot B) i j := by
      rw [nominal_formula _ _ _ hj (by omega) hR hInj,if_neg (show slot B i≠0 by omega)]
      unfold clean
      split_ifs <;> omega
    exact (not_lt_of_ge (hv hp)) h
  have hh := block_with_rank_indicator hc hw hJ
  have hnom := ordinary_reference B R hi hj v hv hR hInj
  unfold ordinaryRef clockErr
  rw [←hnom]
  by_cases hd : slot B i<R j
  · simp only [hd,if_true] at hh ⊢
    linarith
  · simp only [hd,if_false,add_zero] at hh ⊢
    linarith

theorem ordinary_cohort_error (B K : ℕ) (hB : 3≤B) (hK : K=B ∨ K=B-1)
    (R : ℕ → ℕ) (v : ℕ → ℝ) (h0 : v 0=0) (hv : Monotone v)
    (hR : ∀ j<B+1,1≤R j ∧ R j≤B+1)
    (hInj : ∀ i<B+1,∀ j<B+1,R i=R j → i=j) :
    (∑ i ∈ range K, ∑ j ∈ range (B+1), ordinaryNoisy B R v i j) ≤
      (∑ i ∈ range K, ∑ j ∈ range (B+1), ordinaryRef B R v i j) + 12*cohortW B R v := by
  let d := fun j => numberOrd B K (R j)
  have hBK : K≤B := by omega
  have hm := prefix_mass_overestimate (B+1) v h0 hv R d (fun j hj => (hR j hj).2)
    (fun _ h => full_threshold_count R hR hInj h.le)
    (fun j hj => (number_le B K (R j)).trans_lt (by omega))
    (fun y hy => by
      have hs := rank_fibers (n := B+1) (K := K) (by omega) (by omega) R hR hInj y
      simp only [Nat.add_sub_cancel] at hs
      exact hs)
  change _ ≤ 6*cohortW B R v at hm
  have hide : (∑ i ∈ range K, ∑ j ∈ range (B+1),
      if slot B i<R j then v (gone R j i)-v (clean (R j) i) else 0) =
      ∑ j ∈ range (B+1), (prefixTime v (gone R j) (d j)-prefixTime v (clean (R j)) (d j)) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [←sum_filter,ordinary_filter]
    simp [prefixTime,d,sum_sub_distrib]
  have hc := clockErr_total B K hBK R v h0 hv (fun j hj => (hR j hj).2)
  have H : (∑ i ∈ range K, ∑ j ∈ range (B+1), ordinaryNoisy B R v i j) ≤
    ∑ i ∈ range K, ∑ j ∈ range (B+1), (ordinaryRef B R v i j +
     (if slot B i<R j then v (gone R j i)-v (clean (R j) i) else 0) + clockErr B R v i j) := by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    exact ordinary_point B R v ((mem_range.mp hi).trans_le hBK) (mem_range.mp hj) h0 hv hR hInj
  simp only [sum_add_distrib] at H
  rw [hide] at H
  linarith

#print axioms ordinary_cohort_error
end RankTransfer.NoisyOrdinal
