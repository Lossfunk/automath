import OptimalExact

noncomputable section
namespace RankTransfer.Optimal

def limitingRatio (w : ℝ) := 2-w-gap*w*(1-w)

theorem gap_to_limit {n B : ℝ} (hn : 1<n) (hb : 0≤B) (hu : B≤n) :
    0 ≤ limitingRatio (B/n)-sharpTarget n B ∧
      limitingRatio (B/n)-sharpTarget n B ≤ gap/(4*(n-1)) := by
  have hn0 : 0<n := by linarith
  have hn1 : 0<n-1 := by linarith
  have h0 : 0≤B/n := div_nonneg hb hn0.le
  have h1 : B/n≤1 := (div_le_iff₀ hn0).mpr (by simpa using hu)
  have he : limitingRatio (B/n)-sharpTarget n B =
      gap*((B/n)*(1-B/n))/(n-1) := by
    unfold limitingRatio sharpTarget
    field_simp [hn0.ne',hn1.ne']
    ring
  rw [he]
  constructor
  · exact div_nonneg (mul_nonneg gap_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1))) hn1.le
  · have hc : (B/n)*(1-B/n)≤1/4 := by nlinarith [sq_nonneg (B/n-1/2)]
    have hp := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc gap_nonneg) hn1.le
    exact hp.trans_eq (by field_simp [hn1.ne'])

#print axioms gap_to_limit
end RankTransfer.Optimal
