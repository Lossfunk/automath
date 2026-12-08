import Expect

noncomputable section
namespace RankTransfer

theorem choose_single_ratio (n B : ℕ) (h : B ≤ n+1) :
    (((n+1).choose B:ℕ):ℝ) / ((n+2).choose B:ℕ) =
      (((n+2:ℕ):ℝ)-(B:ℝ)) / ((n+2:ℕ):ℝ) := by
  have hp : 0 < ((n+2).choose B:ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : B ≤ n+2)
  have hn : 0 < ((n+2:ℕ):ℝ) := by positivity
  have hc := Nat.choose_mul_succ_eq (n+1) B
  have hh : (((n+1).choose B:ℕ):ℝ)*((n+2:ℕ):ℝ) =
      (((n+2).choose B:ℕ):ℝ)*(((n+2-B:ℕ):ℝ)) := by exact_mod_cast hc
  rw [Nat.cast_sub (by omega : B≤n+2)] at hh
  apply (div_eq_div_iff hp.ne' hn.ne').2
  linarith [mul_comm (((n+2).choose B:ℕ):ℝ) (((n+2:ℕ):ℝ)-(B:ℝ))]

theorem choose_mixed_ratio (n B : ℕ) (h : B ≤ n) :
    (((n.choose B:ℕ):ℝ) / ((n+2).choose (B+1):ℕ)) =
      (((B+1:ℕ):ℝ)*(((n+2:ℕ):ℝ)-((B+1:ℕ):ℝ))) /
        (((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)) := by
  have h₁ := Nat.succ_mul_choose_eq n B
  have h₁' : ((n+1:ℕ):ℝ)*((n.choose B:ℕ):ℝ) =
      (((n+1).choose (B+1):ℕ):ℝ)*((B+1:ℕ):ℝ) := by exact_mod_cast h₁
  have h₂ := Nat.choose_mul_succ_eq (n+1) (B+1)
  have h₂' : (((n+1).choose (B+1):ℕ):ℝ)*((n+2:ℕ):ℝ) =
      (((n+2).choose (B+1):ℕ):ℝ)*(((n+2-(B+1):ℕ):ℝ)) := by exact_mod_cast h₂
  rw [Nat.cast_sub (by omega : B+1≤n+2)] at h₂'
  apply (div_eq_div_iff (by exact_mod_cast (Nat.choose_pos (by omega : B+1≤n+2)).ne')
      (by positivity)).2
  calc
    _ = ((n+2:ℕ):ℝ)*(((n+1:ℕ):ℝ)*((n.choose B:ℕ):ℝ)) := by ring
    _ = _ := by
      rw [h₁', show ((n+2:ℕ):ℝ)*((((n+1).choose (B+1):ℕ):ℝ)*((B+1:ℕ):ℝ)) =
        ((((n+1).choose (B+1):ℕ):ℝ)*((n+2:ℕ):ℝ))*((B+1:ℕ):ℝ) by ring, h₂']
      ring

#print axioms choose_single_ratio
#print axioms choose_mixed_ratio
end RankTransfer
