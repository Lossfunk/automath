import Seeded
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open scoped BigOperators
set_option linter.unusedSectionVars false
namespace PairedDiscordance

variable {T : Type}

def levelSeedWeight (J : ℕ) : Option (Fin (J+1)) → ℝ
  | some j => levelWeight j
  | none => 1-∑ j ∈ Finset.range (J+1),levelWeight j

def seedLevel (i : T) (origin Δ : ℝ) (m J : ℕ) : Seeded T ℝ where
  Seed := Option (Fin (J+1))
  finite := inferInstance
  weight := levelSeedWeight J
  nonneg s := by
    cases s with
    | some j => exact (levelWeight_pos j).le
    | none => exact sub_nonneg.mpr (levelWeights_total_le _)
  total := by rw [Fintype.sum_option]; simp [levelSeedWeight,Fin.sum_univ_eq_sum_range]
  tree s := match s with
    | none => .stop 0
    | some j => (rawLevel i origin Δ m j).bind (fun x => .stop (x.1/levelWeight j))

theorem seedLevel_eval (P : OutcomeLaw T) (i : T) (origin Δ : ℝ) (m J : ℕ)
    (f : ℝ → ℝ) :
    (seedLevel i origin Δ m J).eval P f =
      levelSeedWeight J none * f 0 +
      ∑ j ∈ Finset.range (J+1), levelWeight j *
        (rawLevel i origin Δ m j).expect P (fun x => f (x.1/levelWeight j)) := by
  simp [Seeded.eval,seedLevel,Fintype.sum_option,levelSeedWeight,PairTree.expect,
    PairTree.expect_bind]
  exact Fin.sum_univ_eq_sum_range (fun j => levelWeight j *
    (rawLevel i origin Δ m j).expect P (fun x => f (x.1/levelWeight j))) (J+1)

theorem seedLevel_depth (P : OutcomeLaw T) (i : T) (origin Δ : ℝ) (m J : ℕ) :
    (seedLevel i origin Δ m J).depth P = oneLevelCost P i origin Δ m J := by
  simp [Seeded.depth,seedLevel,Fintype.sum_option,levelSeedWeight,PairTree.atDepth,
    PairTree.atDepth_bind,rawLevel_actual_cost,oneLevelCost]
  exact Fin.sum_univ_eq_sum_range (fun j => levelWeight j *
    (rawLevel i origin Δ m j).expect P (fun x => (x.2:ℝ))) (J+1)

variable [Fintype T] [Nonempty T]

def panelMean (f : T → ℝ) : ℝ := (∑ i,f i)/(Fintype.card T:ℝ)

def panelLevel (origin Δ : ℝ) (m J : ℕ) : Seeded T ℝ where
  Seed := T × Option (Fin (J+1))
  finite := inferInstance
  weight s := (Fintype.card T:ℝ)⁻¹ * levelSeedWeight J s.2
  nonneg s := mul_nonneg (by positivity) ((seedLevel s.1 origin Δ m J).nonneg s.2)
  total := by
    have h := (seedLevel (Classical.arbitrary T) origin Δ m J).total
    change (∑ s : Option (Fin (J+1)),levelSeedWeight J s) = 1 at h
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,h,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  tree s := (seedLevel s.1 origin Δ m J).tree s.2

theorem panelLevel_eval (P : OutcomeLaw T) (origin Δ : ℝ) (m J : ℕ) (f : ℝ → ℝ) :
    (panelLevel (T:=T) origin Δ m J).eval P f =
      panelMean (fun i => (seedLevel i origin Δ m J).eval P f) := by
  simp only [Seeded.eval,panelLevel,Fintype.sum_prod_type,mul_assoc,← Finset.mul_sum,
    panelMean,div_eq_mul_inv,← Finset.sum_mul]
  rw [mul_comm]
  rfl

theorem panelLevel_depth (P : OutcomeLaw T) (origin Δ : ℝ) (m J : ℕ) :
    (panelLevel (T:=T) origin Δ m J).depth P =
      panelMean (fun i => oneLevelCost P i origin Δ m J) := by
  simp_rw [← seedLevel_depth P _ origin Δ m J]
  simp only [Seeded.depth,panelLevel,Fintype.sum_prod_type,mul_assoc,← Finset.mul_sum,
    panelMean,div_eq_mul_inv,← Finset.sum_mul]
  rw [mul_comm]
  rfl

theorem panelMean_mono (f g : T → ℝ) (h : ∀ i, f i ≤ g i) :
    panelMean f ≤ panelMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem panelMean_const (c : ℝ) : panelMean (T:=T) (fun _ => c)=c := by
  simp only [panelMean,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm _ c]
  exact mul_div_cancel_right₀ c (by exact_mod_cast Fintype.card_ne_zero)

theorem panelMean_add (f g : T → ℝ) : panelMean (fun i => f i+g i) = panelMean f+panelMean g := by
  simp only [panelMean,Finset.sum_add_distrib,add_div]

theorem panelMean_smul (c : ℝ) (f : T → ℝ) :
    panelMean (fun i => c*f i) = c*panelMean f := by
  simp only [panelMean,← Finset.mul_sum,mul_div_assoc]

theorem panelLevel_bias (P : OutcomeLaw T) (origin Δ : ℝ) (hd : 0 < Δ)
    (m J : ℕ) (hm : 0 < m) (hscale : 1 ≤ (m:ℝ)*Δ) :
    |(panelLevel (T:=T) origin Δ m J).eval P id -
      panelMean (fun i => smoothed origin Δ (pairedMean P i))| ≤ 4/(2:ℝ)^J := by
  rw [panelLevel_eval]
  simp only [seedLevel_eval,id, mul_zero,zero_add]
  change |panelMean (fun i => oneLevelMean P i origin Δ m J) - _| ≤ _
  have h := fun i => abs_le.mp (oneLevel_bias P i origin Δ hd m J hm hscale)
  have hp := panelMean_mono (fun i => oneLevelMean P i origin Δ m J)
    (fun i => smoothed origin Δ (pairedMean P i)+4/(2:ℝ)^J) (fun i => by linarith [(h i).2])
  have hn := panelMean_mono (fun i => smoothed origin Δ (pairedMean P i)+ -(4/(2:ℝ)^J))
    (fun i => oneLevelMean P i origin Δ m J) (fun i => by linarith [(h i).1])
  rw [panelMean_add,panelMean_const] at hp hn
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem panelLevel_second (P : OutcomeLaw T) (origin Δ : ℝ) (hd : 0 < Δ)
    (m J : ℕ) (hm : 0 < m) (hscale : 1 ≤ (m:ℝ)*Δ) :
    (panelLevel (T:=T) origin Δ m J).eval P (fun y => y^2) ≤ 578 := by
  rw [panelLevel_eval]
  simp only [seedLevel_eval,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
  change panelMean (fun i => oneLevelSquare P i origin Δ m J) ≤ _
  rw [← panelMean_const (T:=T) (578:ℝ)]
  exact panelMean_mono _ _ fun i => oneLevel_second P i origin Δ hd m J hm hscale

theorem panelLevel_cost (P : OutcomeLaw T) (origin Δ : ℝ)
    (m J : ℕ) (q : ℝ) (hq : panelMean (discordance P) ≤ q) :
    (panelLevel (T:=T) origin Δ m J).depth P ≤ 3*(m:ℝ)+2*(m:ℝ)^2*q := by
  rw [panelLevel_depth]
  calc
    _ ≤ panelMean (fun i => 3*(m:ℝ)+2*(m:ℝ)^2*discordance P i) :=
      panelMean_mono _ _ fun i => oneLevel_cost_le P i origin Δ m J
    _ = 3*(m:ℝ)+2*(m:ℝ)^2*panelMean (discordance P) := by
      rw [panelMean_add,panelMean_const,panelMean_smul]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hq (by positivity)) _

end PairedDiscordance
