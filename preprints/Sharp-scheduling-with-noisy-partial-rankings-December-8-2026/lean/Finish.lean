import Delete
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace RankTransfer

def ideal (n B D P : ℝ) := (2-B/n)*(D+P)

def aggregate (n B D P alpha beta : ℝ) :=
    D + (B*(B-1)+2*(n-B)*(n-B-1)+2*alpha*B*(n-B))/(n*(n-1))*P
      + beta*(n-B)/n*D

lemma pair_factor {n B : ℝ} (hn : 1 < n) :
    (B*(B-1)+2*(n-B)*(n-B-1)+3*B*(n-B))/(n*(n-1))=2-B/n := by
  field_simp [show n ≠ 0 by linarith, show n-1 ≠ 0 by linarith]
  ring

theorem consistency_arithmetic {n B D P alpha beta : ℝ}
    (hn : 1 < n) (hB : 0 ≤ B) (hBn : B ≤ n) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (ha : alpha ≤ 3/2) (hb : beta ≤ 1) :
    aggregate n B D P alpha beta ≤ ideal n B D P := by
  have hu : 0 ≤ n-B := sub_nonneg.mpr hBn
  have hd : 0 < n*(n-1) := mul_pos (by linarith) (by linarith)
  have hbeta : beta*(n-B)/n*D ≤ (n-B)/n*D := by
    have h := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb hu) (by linarith : 0 ≤ n)) hD
    simpa using h
  have halpha :
      (B*(B-1)+2*(n-B)*(n-B-1)+2*alpha*B*(n-B))/(n*(n-1))*P ≤
      (B*(B-1)+2*(n-B)*(n-B-1)+3*B*(n-B))/(n*(n-1))*P := by
    apply mul_le_mul_of_nonneg_right _ hP
    apply div_le_div_of_nonneg_right _ hd.le
    have hh := mul_nonneg (show 0 ≤ 3-2*alpha by linarith) (mul_nonneg hB hu)
    linarith [show (3-2*alpha)*(B*(n-B)) = 3*B*(n-B)-2*alpha*B*(n-B) by ring]
  have he : D+(n-B)/n*D = (2-B/n)*D := by
    field_simp [show n ≠ 0 by linarith]
    ring
  rw [pair_factor hn] at halpha
  unfold aggregate ideal
  linarith [show (2-B/n)*(D+P) = (2-B/n)*D+(2-B/n)*P by ring]

theorem alpha_beta (P D Mixed Extra : ℝ)
    (hM : Mixed ≤ (17/12)*P+(5/6)*D)
    (hE : Extra ≤ (P+D)/20) :
    (51/50)*(Mixed+Extra) ≤ (187/125)*P+(901/1000)*D :=
  constants P D Mixed Extra hM (by linarith)

#print axioms consistency_arithmetic
#print axioms alpha_beta
end RankTransfer
