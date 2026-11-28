import PosteriorGap
import AdaptiveComparison
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

def cell (q μ : ℝ) (o : Outcome) : ℝ :=
  if o=0 then (q+μ)/2 else if o=1 then (q-μ)/2 else (1-q)/2

@[simp] theorem cell_zero (q μ : ℝ) : cell q μ 0 = (q+μ)/2 := by simp [cell]
@[simp] theorem cell_one (q μ : ℝ) : cell q μ 1 = (q-μ)/2 := by norm_num [cell]
@[simp] theorem cell_two (q μ : ℝ) : cell q μ 2 = (1-q)/2 := by simp [cell,show (2:Outcome) ≠ 0 by decide,show (2:Outcome) ≠ 1 by decide]
@[simp] theorem cell_three (q μ : ℝ) : cell q μ 3 = (1-q)/2 := by simp [cell,show (3:Outcome) ≠ 0 by decide,show (3:Outcome) ≠ 1 by decide]

theorem cell_total (q μ : ℝ) : ∑ o, cell q μ o=1 := by
  rw [Fin.sum_univ_four]
  simp only [cell_zero,cell_one,cell_two,cell_three]
  ring

theorem cell_nonneg (q μ : ℝ) (h : |μ| ≤ q) (hq : q ≤ 1) (o : Outcome) :
    0 ≤ cell q μ o := by
  rcases abs_le.mp h with ⟨hl,hr⟩
  by_cases h₀ : o=0
  · simp [h₀]; linarith
  by_cases h₁ : o=1
  · simp [h₁]; linarith
  · simp [cell,h₀,h₁]; linarith

theorem cell_support (q μ ν : ℝ) (hq : 0 < q) (hn : |ν| ≤ 7*q/8)
    (o : Outcome) (h : cell q ν o=0) : cell q μ o=0 := by
  rcases abs_le.mp hn with ⟨hl,hr⟩
  by_cases h₀ : o=0
  · simp only [h₀,cell_zero] at h
    linarith
  by_cases h₁ : o=1
  · simp only [h₁,cell_one] at h
    linarith
  · simpa only [cell,h₀,h₁,if_false] using h

theorem cell_ratio (q μ ν K : ℝ) (hq : 0 < q) (hn : |ν| ≤ 7*q/8)
    (hd : |μ-ν| ≤ 2*K) :
    (∑ o, (cell q μ o)^2 / cell q ν o) ≤ 1 + 32*K^2/q := by
  have hsupport := cell_support q μ ν hq hn
  have expansion (o : Outcome) :
      (cell q μ o)^2/cell q ν o =
        cell q ν o + 2*(cell q μ o-cell q ν o)+(cell q μ o-cell q ν o)^2/cell q ν o := by
    by_cases ho : cell q ν o=0
    · simp [ho,hsupport o ho]
    · field_simp [ho]
      ring
  simp_rw [expansion,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,cell_total,sub_self,
    mul_zero,add_zero]
  apply add_le_add_left
  rw [Fin.sum_univ_four]
  simp only [cell_zero,cell_one,cell_two,cell_three,sub_self,zero_pow,one_ne_zero,
    Nat.succ_ne_zero,zero_div,add_zero]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), zero_div, add_zero]
  rcases abs_le.mp hn with ⟨hnl,hnr⟩
  rcases abs_le.mp hd with ⟨hdl,hdr⟩
  have hK : 0 ≤ K := by linarith
  have h₁ : ((q+μ)/2-(q+ν)/2)^2 ≤ K^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg hK]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h₂ : ((q-μ)/2-(q-ν)/2)^2 ≤ K^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg hK]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have b₁ : q/16 ≤ (q+ν)/2 := by linarith
  have b₂ : q/16 ≤ (q-ν)/2 := by linarith
  have hqp : 0 < q/16 := by positivity
  have B₁ := (div_le_div_of_nonneg_right h₁ (hqp.le.trans b₁)).trans
    (div_le_div_of_nonneg_left (sq_nonneg K) hqp b₁)
  have B₂ := (div_le_div_of_nonneg_right h₂ (hqp.le.trans b₂)).trans
    (div_le_div_of_nonneg_left (sq_nonneg K) hqp b₂)
  refine (add_le_add B₁ B₂).trans_eq ?_
  field_simp [hq.ne']
  ring

def mixtureMean (τ Δ w : ℝ) : ℝ := τ+ (3/2)*Δ*(2*w-1)

theorem mixtureMean_bound (q τ Δ w : ℝ) (_hq : 0 ≤ q) (hτ : |τ| ≤ q/2)
    (hΔ : 0 ≤ Δ) (hd : Δ ≤ q/4) (hw : 0 ≤ w ∧ w ≤ 1) :
    |mixtureMean τ Δ w| ≤ 7*q/8 := by
  have H : |2*w-1| ≤ 1 := abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
  unfold mixtureMean
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (3/2)*Δ by positivity)]
  have h := mul_le_mul_of_nonneg_left H (show 0 ≤ (3/2)*Δ by positivity)
  linarith

theorem predictive_ratio (q τ Δ ε x y : ℝ) (hq : 0 < q) (hτ : |τ| ≤ q/2)
    (hΔ : 0 ≤ Δ) (hd : Δ ≤ q/4) (hε : 0 ≤ ε) (he : ε ≤ 1/16) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let μ := mixtureMean τ Δ (posterior (1/2+2*ε) x y)
    let ν := mixtureMean τ Δ (posterior (1-(1/2+2*ε)) x y)
    (∀ o, cell q ν o=0 → cell q μ o=0) ∧
      (∑ o, (cell q μ o)^2/cell q ν o) ≤ 1+1152*ε^2*Δ^2/q := by
  dsimp only
  let a := (1/2:ℝ)+2*ε
  let μ := mixtureMean τ Δ (posterior a x y)
  let ν := mixtureMean τ Δ (posterior (1-a) x y)
  have ha : 1/2 ≤ a := by dsimp [a]; linarith
  have ha' : a < 1 := by dsimp [a]; linarith
  have hapos : 0 < a := (by norm_num : (0:ℝ)<1/2).trans_le ha
  have hn : |ν| ≤ 7*q/8 := mixtureMean_bound q τ Δ _ hq.le hτ hΔ hd
    (posterior_interval (1-a) x y (sub_pos.mpr ha') (sub_lt_self _ hapos) hx hy)
  have hg := symmetric_posterior_gap a x y ha ha' hx hy
  have heq : μ-ν=3*Δ*(posterior a x y-posterior (1-a) x y) := by
    dsimp only [μ,ν,mixtureMean]; ring
  have hdiff : |μ-ν| ≤ 2*(6*ε*Δ) := by
    rw [heq, abs_of_nonneg (mul_nonneg (by positivity) hg.1)]
    have hh := mul_le_mul_of_nonneg_left hg.2 (show 0 ≤ 3*Δ by positivity)
    dsimp only [a] at hh
    nlinarith only [hh]
  refine ⟨cell_support q μ ν hq hn, (cell_ratio q μ ν _ hq hn hdiff).trans_eq ?_⟩
  congr 1
  ring

end PairedDiscordance
#print axioms PairedDiscordance.predictive_ratio
