import OneLevel

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

def levelWeight (j : ℕ) : ℝ := (2/3)*(1/3:ℝ)^j

theorem levelWeight_pos (j : ℕ) : 0 < levelWeight j := by unfold levelWeight; positivity

theorem geom_cap (a : ℝ) (ha : 0 ≤ a) (hb : a < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, a^j) ≤ 1/(1-a) := by
  apply (le_div_iff₀ (sub_pos.mpr hb)).mpr
  have h := geom_sum_mul_add (a-1) n
  simp only [sub_add_cancel] at h
  have H := pow_nonneg ha n
  linarith only [h,H]

theorem levelWeights_total_le (n : ℕ) :
    (∑ j ∈ Finset.range n, levelWeight j) ≤ 1 := by
  unfold levelWeight
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (geom_cap (1/3) (by norm_num) (by norm_num) n)
    (by norm_num : (0:ℝ)≤2/3)).trans (by norm_num)

theorem levelWeights_run_le (n : ℕ) :
    (∑ j ∈ Finset.range n, levelWeight j * (2:ℝ)^j) ≤ 2 := by
  unfold levelWeight
  simp only [mul_assoc,← mul_pow,show (1/3:ℝ)*2=2/3 by norm_num,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (geom_cap (2/3) (by norm_num) (by norm_num) n)
    (by norm_num : (0:ℝ)≤2/3)).trans (by norm_num)

theorem level_square_bound (j : ℕ) :
    (32/(4:ℝ)^j)/levelWeight (j+1) = 144*(3/4:ℝ)^j := by
  unfold levelWeight
  rw [pow_succ,div_mul_eq_div_div,div_mul_eq_div_div,div_eq_mul_inv _ ((1/3:ℝ)^j),
    ← inv_pow,show (1/3:ℝ)⁻¹=3 by norm_num]
  simp only [div_eq_mul_inv,← inv_pow,div_eq_mul_inv (3:ℝ) 4]
  rw [mul_pow]
  ring

variable {T Y : Type*}

theorem PairTree.expect_smul (P : OutcomeLaw T) (a : ℝ) (f : Y → ℝ) (t : PairTree T Y) :
    t.expect P (fun y => a*f y)=a*t.expect P f := by
  induction t with
  | stop y => rfl
  | sample i next ih =>
    simp only [PairTree.expect,ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    ring

def oneLevelMean (P : OutcomeLaw T) (i : T) (origin Δ : ℝ) (m J : ℕ) :=
  ∑ j ∈ Finset.range (J+1), levelWeight j *
    (rawLevel i origin Δ m j).expect P (fun x => x.1/levelWeight j)

def oneLevelSquare (P : OutcomeLaw T) (i : T) (origin Δ : ℝ) (m J : ℕ) :=
  ∑ j ∈ Finset.range (J+1), levelWeight j *
    (rawLevel i origin Δ m j).expect P (fun x => (x.1/levelWeight j)^2)

def oneLevelCost (P : OutcomeLaw T) (i : T) (origin Δ : ℝ) (m J : ℕ) :=
  ∑ j ∈ Finset.range (J+1), levelWeight j *
    (rawLevel i origin Δ m j).expect P (fun x => (x.2:ℝ))

theorem oneLevel_mean (P : OutcomeLaw T) (i : T) (origin Δ : ℝ) (m J : ℕ) :
    oneLevelMean P i origin Δ m J = pilotMean P i origin Δ m J := by
  have h (j : ℕ) :
      levelWeight j * (rawLevel i origin Δ m j).expect P (fun x => x.1/levelWeight j) =
      (rawLevel i origin Δ m j).expect P Prod.fst := by
    simp_rw [div_eq_mul_inv,mul_comm _ ((levelWeight j)⁻¹),PairTree.expect_smul,← mul_assoc,
      mul_inv_cancel₀ (levelWeight_pos j).ne',one_mul]
  unfold oneLevelMean
  simp only [h]
  induction J with
  | zero => simpa using rawLevel_mean_zero P i origin Δ m
  | succ J ih =>
    rw [Finset.sum_range_succ,ih,rawLevel_mean_succ]
    ring

theorem oneLevel_bias (P : OutcomeLaw T) (i : T) (origin Δ : ℝ) (hd : 0 < Δ)
    (m J : ℕ) (hm : 0 < m) (hscale : 1 ≤ (m:ℝ)*Δ) :
    |oneLevelMean P i origin Δ m J - smoothed origin Δ (pairedMean P i)| ≤ 4/(2:ℝ)^J := by
  rw [oneLevel_mean]
  exact pilot_average_bias P i origin Δ hd m J hm hscale

theorem oneLevel_second (P : OutcomeLaw T) (i : T) (origin Δ : ℝ) (hd : 0 < Δ)
    (m J : ℕ) (hm : 0 < m) (hscale : 1 ≤ (m:ℝ)*Δ) :
    oneLevelSquare P i origin Δ m J ≤ 578 := by
  have h (j : ℕ) :
      levelWeight j * (rawLevel i origin Δ m j).expect P (fun x => (x.1/levelWeight j)^2) =
      ((rawLevel i origin Δ m j).expect P (fun x => x.1^2))/levelWeight j := by
    simp_rw [div_pow,div_eq_mul_inv,mul_comm _ ((levelWeight j)^2)⁻¹,
      PairTree.expect_smul]
    field_simp [(levelWeight_pos j).ne']
    ring
  unfold oneLevelSquare
  simp only [h]
  rw [Finset.sum_range_succ']
  have h0 := div_le_div_of_nonneg_right (rawLevel_second_zero P i origin Δ m) (levelWeight_pos 0).le
  have hr (j : ℕ) :
      ((rawLevel i origin Δ m (j+1)).expect P (fun x => x.1^2))/levelWeight (j+1)
        ≤ 144*(3/4:ℝ)^j := by
    rw [← level_square_bound]
    exact div_le_div_of_nonneg_right (rawLevel_second_succ P i origin Δ hd m j hm hscale)
      (levelWeight_pos (j+1)).le
  have H := (Finset.sum_le_sum (fun j (_ : j ∈ Finset.range J) => hr j))
  rw [← Finset.mul_sum] at H
  have hs := mul_le_mul_of_nonneg_left (geom_cap (3/4) (by norm_num) (by norm_num) J) (by norm_num : (0:ℝ)≤144)
  norm_num [levelWeight] at h0 hs
  rw [show levelWeight 0=(2/3:ℝ) by norm_num [levelWeight]]
  linarith only [h0,H,hs]

theorem oneLevel_cost_le (P : OutcomeLaw T) (i : T) (origin Δ : ℝ) (m J : ℕ) :
    oneLevelCost P i origin Δ m J ≤ 3*(m:ℝ)+2*(m:ℝ)^2*discordance P i := by
  let c := (m:ℝ)+(m:ℝ)^2*discordance P i
  have hh := (discordance_bounds P i).1
  have hc : 0 ≤ c := by dsimp [c]; positivity
  unfold oneLevelCost
  simp only [rawLevel_cost]
  change (∑ j ∈ Finset.range (J+1), levelWeight j * ((m:ℝ)+(2:ℝ)^j*c)) ≤ _
  simp only [mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul]
  have h1 := mul_le_mul_of_nonneg_right (levelWeights_total_le (J+1)) (Nat.cast_nonneg (α:=ℝ) m)
  have h2 := mul_le_mul_of_nonneg_right (levelWeights_run_le (J+1)) hc
  have H := add_le_add h1 h2
  dsimp only [c] at H ⊢
  nlinarith only [H]

end PairedDiscordance
#print axioms PairedDiscordance.oneLevel_bias
#print axioms PairedDiscordance.oneLevel_second
#print axioms PairedDiscordance.oneLevel_cost_le
