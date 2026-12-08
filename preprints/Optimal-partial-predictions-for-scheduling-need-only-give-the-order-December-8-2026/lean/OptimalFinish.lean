import Finish
import OptimalPrefix

noncomputable section
namespace RankTransfer.Optimal

def gap : ℝ := 3-2*k
def sharpTarget (n B : ℝ) := 2-B/n-gap*B*(n-B)/(n*(n-1))

lemma gap_nonneg : 0≤gap := by unfold gap; linarith [k_hi]

theorem sharp_aggregate {n B D P : ℝ} (hn : 1<n) (hB : 0≤B) (hU : B≤n-1)
    (hD : 0≤D) :
    aggregate n B D P k (2*k-2) ≤ sharpTarget n B*(D+P) := by
  have hnp : 0<n := by linarith
  have hnp' : 0<n-1 := by linarith
  have hp : 0<n*(n-1) := mul_pos hnp hnp'
  have hu : 0≤n-B := by linarith
  have hpair : (B*(B-1)+2*(n-B)*(n-B-1)+2*k*B*(n-B))/(n*(n-1)) =
      sharpTarget n B := by
    unfold sharpTarget gap
    rw [← pair_factor (B := B) hn]
    ring
  have hd : D+(2*k-2)*(n-B)/n*D ≤ sharpTarget n B*D := by
    have hratio : gap*B*(n-B)/(n*(n-1)) ≤ gap*((n-B)/n) := by
      have hbcut : B/(n-1)≤1 := (div_le_iff₀ hnp').2 (by simpa using hU)
      have hpp : 0≤gap*((n-B)/n) := mul_nonneg gap_nonneg (div_nonneg hu hnp.le)
      have he := mul_le_mul_of_nonneg_left hbcut hpp
      rw [mul_one] at he
      have hleft : (gap*((n-B)/n))*(B/(n-1)) = gap*B*(n-B)/(n*(n-1)) := by
        field_simp [hnp.ne', hnp'.ne']
        ring
      rwa [hleft] at he
    have hb : 1+(2*k-2)*(n-B)/n ≤ sharpTarget n B := by
      unfold sharpTarget
      have he : (2-B/n)-gap*((n-B)/n) = 1+(2*k-2)*(n-B)/n := by
        unfold gap
        field_simp [hnp.ne']
        ring
      rw [←he]
      linarith
    have hh := mul_le_mul_of_nonneg_right hb hD
    linarith [show (1+(2*k-2)*(n-B)/n)*D = D+(2*k-2)*(n-B)/n*D by ring]
  unfold aggregate
  rw [hpair]
  linarith [show sharpTarget n B*(D+P) = sharpTarget n B*D+sharpTarget n B*P by ring]

#print axioms sharp_aggregate
end RankTransfer.Optimal
