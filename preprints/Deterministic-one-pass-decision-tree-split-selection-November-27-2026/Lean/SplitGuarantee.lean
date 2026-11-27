import SplitScore
namespace MergeableSplit

/-- Suffix estimates are the complements with respect to exact totals. -/
noncomputable def twoScore (M m total n s : ℝ) : ℝ :=
  score M n s + score M (m-n) (total-s)

theorem twoScore_delta {M m total n s n' s' : ℝ} (hM : 0≤M)
    (hn : 0≤n) (hnm : n≤m) (hs : 0≤s) (hst : s≤total)
    (hn' : 0≤n') (hnm' : n'≤m) (hs' : 0≤s') (hst' : s'≤total) :
    |twoScore M m total n s-twoScore M m total n' s'|
      ≤ 4*M*|s-s'| + 2*M^2*|n-n'| := by
  have hleft := score_delta_bound hM hn hn' hs hs'
  have hright := score_delta_bound hM (sub_nonneg.mpr hnm) (sub_nonneg.mpr hnm')
    (sub_nonneg.mpr hst) (sub_nonneg.mpr hst')
  have he₁ : (m-n)-(m-n')=n'-n := by ring
  have he₂ : (total-s)-(total-s')=s'-s := by ring
  rw [he₁,he₂,abs_sub_comm n' n,abs_sub_comm s' s] at hright
  unfold twoScore
  rw [show ∀ a b c d : ℝ, a+b-(c+d)=(a-c)+(b-d) by intros; ring]
  exact (abs_add_le _ _).trans (by linarith only [hleft,hright])

/-- Uniform errors in two prefix counts imply uniform objective error, and an
exact maximizer of the surrogate incurs at most twice that error. -/
theorem approx_max_regret {J : Type*}
    (M m total δn δs : ℝ) (hM : 0≤M) (hm : 0<m)
    (n s nh sh : J→ℝ) (hn : ∀ j, 0≤n j ∧ n j≤m)
    (hs : ∀ j, 0≤s j ∧ s j≤total)
    (hn' : ∀ j, 0≤nh j ∧ nh j≤m)
    (hs' : ∀ j, 0≤sh j ∧ sh j≤total)
    (herr : ∀ j, |n j-nh j|≤δn ∧ |s j-sh j|≤δs)
    (jhat : J)
    (hmax : ∀ j, twoScore M m total (nh j) (sh j) ≤ twoScore M m total (nh jhat) (sh jhat))
    (j : J) :
    (twoScore M m total (n j) (s j)-twoScore M m total (n jhat) (s jhat))/m
      ≤ (8*M*δs+4*M^2*δn)/m := by
  have he (i : J) : |twoScore M m total (n i) (s i)-twoScore M m total (nh i) (sh i)|
      ≤ 4*M*δs+2*M^2*δn := by
    apply (twoScore_delta hM (hn i).1 (hn i).2 (hs i).1 (hs i).2 (hn' i).1 (hn' i).2
      (hs' i).1 (hs' i).2).trans
    exact add_le_add (mul_le_mul_of_nonneg_left (herr i).2 (by positivity))
      (mul_le_mul_of_nonneg_left (herr i).1 (by positivity))
  apply (div_le_div_iff_of_pos_right hm).mpr
  linarith only [(abs_le.mp (he j)).2,(abs_le.mp (he jhat)).1,hmax j]

#print axioms approx_max_regret
end MergeableSplit
