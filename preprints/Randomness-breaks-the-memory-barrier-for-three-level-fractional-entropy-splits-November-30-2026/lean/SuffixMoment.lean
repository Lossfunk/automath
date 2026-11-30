import SuffixVariance
import RankBudget
import Mathlib.Data.Fintype.BigOperators

namespace FractionalSplits.Randomized
open Real
open scoped BigOperators
noncomputable section

def suffixSample (m r : ℕ) : ℝ :=
  m * (score (1/2) ((r+1:ℕ)/(m:ℝ)) - score (1/2) (r/(m:ℝ)))

theorem suffix_uniform_expectation {I : Type*} [Fintype I]
    (f : I → ℕ) (m : ℕ) (hm : 0 < m) :
    (∑ i, ∑ r ∈ Finset.range (f i), suffixSample m r)/(m:ℝ) =
      ∑ i, score (1/2) (f i/(m:ℝ)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  simp only [suffixSample, ← Finset.mul_sum]
  rw [mul_div_cancel_left₀ _ hm'.ne']
  exact suffix_expectation f _ (by simp [score]) _

lemma suffixSample_bound {m r : ℕ} (hr : r < m) :
    suffixSample m r ^ 2 ≤ log m + m * rankWeight m r := by
  have hm : (0:ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt hr)
  have hR : (r:ℝ) < m := by exact_mod_cast hr
  have hR' : (r:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hr
  let p : ℝ := (r+1:ℕ)/(m:ℝ)
  let q : ℝ := r/(m:ℝ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have ht : p-q = 1/(m:ℝ) := by
    simp [p,q, Nat.cast_succ]; ring
  have hqp : q < p := sub_pos.mp (ht ▸ (one_div_pos.mpr hm))
  have hp : p ≤ 1 := by
    apply (div_le_one hm).mpr
    simp only [Nat.cast_succ]
    exact hR'
  have hrec : 1/(1-q) = m*rankWeight m r := by
    unfold rankWeight
    rw [max_eq_right (by omega), Nat.cast_sub hr.le]
    dsimp [q]
    field_simp [hm.ne', (sub_pos.mpr hR).ne']
  have hlog : log (1/p) ≤ log m := by
    apply Real.log_le_log (one_div_pos.mpr (hq.trans_lt hqp))
    apply (div_le_iff₀ (hq.trans_lt hqp)).mpr
    dsimp [p]
    field_simp [hm.ne']
  change ((m:ℝ) * (score (1/2) p - score (1/2) q))^2 ≤ _
  rw [mul_pow]
  calc
    _ ≤ (m:ℝ)^2*((p-q)^2*(log (1/p)+1/(1-q))) :=
      mul_le_mul_of_nonneg_left (sqrt_score_squared_secant p q hq hqp hp) (sq_nonneg _)
    _ = log (1/p) + 1/(1-q) := by
      rw [ht]
      field_simp [hm.ne']
    _ ≤ _ := by rw [hrec]; exact add_le_add_right hlog _

/-- Raw second moment under uniform choice of an occurrence. The variance is
at most this quantity, so a plain suffix counter and median-of-means suffice. -/
theorem suffix_uniform_second_moment {I : Type*} [Fintype I]
    (f : I → ℕ) (m : ℕ) (hm : 0 < m) (hf : ∑ i, f i = m) :
    (∑ i, ∑ r ∈ Finset.range (f i), suffixSample m r ^ 2)/(m:ℝ) ≤
      1+2*log m := by
  classical
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hf' (i : I) : f i ≤ m := by
    rw [← hf]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (f i)) (Finset.mem_univ i)
  have hsum : (∑ i, ∑ r ∈ Finset.range (f i), suffixSample m r ^ 2) ≤
      ∑ i, ∑ r ∈ Finset.range (f i), (log m + m*rankWeight m r) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro r hr
    exact suffixSample_bound ((Finset.mem_range.mp hr).trans_le (hf' i))
  have hex : (∑ i, ∑ r ∈ Finset.range (f i), (log m + m*rankWeight m r)) =
      m * (log m + ∑ i, ∑ r ∈ Finset.range (f i), rankWeight m r) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum, hf]
    ring
  rw [hex] at hsum
  have hpre := prefix_label_budget Finset.univ f (rankWeight m) (rankWeight_monotone m)
  rw [hf] at hpre
  have hb := hpre.trans (rankWeight_full_budget m)
  refine ((div_le_iff₀ hm').2 ?_)
  rw [mul_comm (1 + 2 * log (m:ℝ))]
  apply hsum.trans
  apply mul_le_mul_of_nonneg_left _ hm'.le
  linarith only [hb]

#print axioms suffix_uniform_expectation
#print axioms suffix_uniform_second_moment
end
end FractionalSplits.Randomized
