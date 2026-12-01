import PolicyBias
import SeedLevel

noncomputable section
open scoped BigOperators
namespace UniformPolicy
open PairedDiscordance

variable {T : Type} {M : ℕ}

theorem gridVarSq_smul (g : Fin (M+1)→ℝ) (c : ℝ) (hc : 0≤c) (F : ℝ→ℝ) :
    gridVarSq g (fun t => c*F t) = c^2*gridVarSq g F := by
  have e (j : Fin (M+1)) :
      gridIncrements (fun j => c*F (g j)) j = c*gridIncrements (fun j => F (g j)) j := by
    unfold gridIncrements
    split <;> ring
  simp only [gridVarSq,totalVariation,e,abs_mul,abs_of_nonneg hc,← Finset.mul_sum,mul_pow]

@[simp] theorem gridVarSq_zero (g : Fin (M+1)→ℝ) : gridVarSq g (fun _ => 0)=0 := by
  simpa using (gridVarSq_smul g 0 le_rfl (fun _ => 0))

def vectorSeedTree (i : T) (origin Δ : ℝ) (m J : ℕ) :
    Option (Fin (J+1)) → Query T SignedPair (ℝ→ℝ)
  | none => .pure (fun _ => 0)
  | some j => (vectorLevel i origin Δ m j).bind (fun F => .pure (fun t => F t/levelWeight j))

def vectorSeedEval (L : QueryLaw T SignedPair) (i : T) (origin Δ : ℝ) (m J : ℕ) (G : (ℝ→ℝ)→ℝ) :=
  ∑ j,levelSeedWeight J j * (vectorSeedTree i origin Δ m J j).expect L G

def vectorSeedCost (L : QueryLaw T SignedPair) (i : T) (origin Δ : ℝ) (m J : ℕ) :=
  ∑ j,levelSeedWeight J j * (vectorSeedTree i origin Δ m J j).expectDepth L (fun d _ => (d:ℝ))

theorem vectorSeedEval_eq (L : QueryLaw T SignedPair) (i : T) (origin Δ : ℝ) (m J : ℕ)
    (G : (ℝ→ℝ)→ℝ) :
    vectorSeedEval L i origin Δ m J G =
      levelSeedWeight J none * G (fun _ => 0) +
      ∑ j ∈ Finset.range (J+1),levelWeight j *
        (vectorLevel i origin Δ m j).expect L (fun F => G (fun t => F t/levelWeight j)) := by
  simp only [vectorSeedEval,Fintype.sum_option,vectorSeedTree,Query.expect,Query.expect_bind,levelSeedWeight]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun j => levelWeight j * (vectorLevel i origin Δ m j).expect L (fun F => G (fun t => F t/levelWeight j))) (J+1)

theorem vectorSeed_mean (L : QueryLaw T SignedPair) (i : T) (origin Δ : ℝ)
    (m J : ℕ) (t : ℝ) :
    vectorSeedEval L i origin Δ m J (fun F => F t) = mixtureBias L i origin Δ m J t := by
  rw [vectorSeedEval_eq]
  have h (j : ℕ) :
      levelWeight j * (vectorLevel i origin Δ m j).expect L (fun F => F t/levelWeight j) =
      (vectorLevel i origin Δ m j).expect L (fun F => F t) := by
    simp_rw [div_eq_mul_inv,mul_comm _ ((levelWeight j)⁻¹),Query.eval_smul,← mul_assoc,
      mul_inv_cancel₀ (levelWeight_pos j).ne',one_mul]
  simp only [mul_zero,zero_add,h]
  induction J with
  | zero => simpa using vectorLevel_mean_base L i origin Δ m t
  | succ J ih =>
    rw [Finset.sum_range_succ,ih,vectorLevel_mean_succ]
    ring

theorem vectorSeed_cost_bound (L : QueryLaw T SignedPair) (i : T) (origin Δ : ℝ) (m J : ℕ) :
    vectorSeedCost L i origin Δ m J ≤ 3*(m:ℝ)+2*(m:ℝ)^2*jointDiscord L i := by
  let c := (m:ℝ)+(m:ℝ)^2*jointDiscord L i
  have hh := (jointDiscord_bounds L i).1
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsum :
      vectorSeedCost L i origin Δ m J =
          ∑ j ∈ Finset.range (J+1), levelWeight j * ((m:ℝ)+(2:ℝ)^j*c) := by
    simp only [vectorSeedCost,Fintype.sum_option,vectorSeedTree,Query.expectDepth,Query.expectDepth_bind,
      add_zero,Nat.cast_zero,mul_zero,zero_add,levelSeedWeight,vectorLevel_cost]
    exact Fin.sum_univ_eq_sum_range (fun j => levelWeight j * ((m:ℝ)+(2:ℝ)^j*c)) (J+1)
  rw [hsum]
  simp only [mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul]
  have h1 := mul_le_mul_of_nonneg_right (levelWeights_total_le (J+1)) (Nat.cast_nonneg (α:=ℝ) m)
  have h2 := mul_le_mul_of_nonneg_right (levelWeights_run_le (J+1)) hc
  have H := add_le_add h1 h2
  dsimp only [c] at H ⊢
  nlinarith only [H]

theorem vectorSeed_var_bound (L : QueryLaw T SignedPair) (i : T) (origin Δ : ℝ)
    (m J : ℕ) (hd : 0<Δ) (hm : 0<m) (hscale : 1≤(m:ℝ)*Δ)
    (g : Fin (M+1)→ℝ) (hmon : Monotone g) (hg : ∀ j,0≤g j ∧ g j≤1) :
    vectorSeedEval L i origin Δ m J (gridVarSq g) ≤ 1936518 := by
  rw [vectorSeedEval_eq]
  have h (j : ℕ) :
      levelWeight j * (vectorLevel i origin Δ m j).expect L
        (fun F => gridVarSq g (fun t => F t/levelWeight j)) =
      ((vectorLevel i origin Δ m j).expect L (gridVarSq g))/levelWeight j := by
    simp_rw [div_eq_mul_inv,mul_comm _ ((levelWeight j)⁻¹),
      gridVarSq_smul g _ (inv_nonneg.mpr (levelWeight_pos j).le),Query.eval_smul]
    field_simp [(levelWeight_pos j).ne']
    ring
  simp only [gridVarSq_zero,mul_zero,zero_add,h]
  rw [Finset.sum_range_succ']
  have h0 := div_le_div_of_nonneg_right (vectorLevel_base_variance L i origin Δ m hd g hmon) (levelWeight_pos 0).le
  have hr (j : ℕ) :
      ((vectorLevel i origin Δ m (j+1)).expect L (gridVarSq g))/levelWeight (j+1)
        ≤ 484128*(3/4:ℝ)^j := by
    have e : (1681*64/(4:ℝ)^j)/levelWeight (j+1) = 484128*(3/4:ℝ)^j := by
      rw [show 1681*64/(4:ℝ)^j = (3362:ℝ)*(32/(4:ℝ)^j) by ring, mul_div_assoc,level_square_bound]
      ring
    rw [← e]
    exact div_le_div_of_nonneg_right (vectorLevel_correction_variance L i origin Δ m j hd hm hscale g hmon hg)
      (levelWeight_pos (j+1)).le
  have H := (Finset.sum_le_sum (fun j (_ : j ∈ Finset.range J) => hr j))
  rw [← Finset.mul_sum] at H
  have hs := mul_le_mul_of_nonneg_left (geom_cap (3/4) (by norm_num) (by norm_num) J)
    (by norm_num : (0:ℝ)≤484128)
  rw [show levelWeight 0=(2/3:ℝ) by norm_num [levelWeight]] at h0 ⊢
  norm_num at hs
  linarith only [h0,H,hs]

end UniformPolicy
#print axioms UniformPolicy.vectorSeed_cost_bound
#print axioms UniformPolicy.vectorSeed_var_bound
