import Floor

open Set MeasureTheory Finset
open scoped BigOperators Interval
noncomputable section
namespace RankTransfer

lemma unit_near {a b t : ℝ} : |unit a t-unit b t| =
    unit a t + unit b t - 2*unit (min a b) t := by
  unfold unit
  by_cases h₁ : t ≤ a <;> by_cases h₂ : t ≤ b <;>
    simp [Set.indicator,h₁,h₂,le_min_iff] <;> norm_num

lemma unit_anti (b : ℝ) : Antitone (unit b) := by
  intro t u h
  unfold unit Set.indicator
  by_cases hu : u ∈ Iic b
  · have ht : t ∈ Iic b := h.trans hu
    simp [hu,ht]
  · split_ifs <;> norm_num

lemma unit_size_mono (t : ℝ) : Monotone (fun b => unit b t) := by
  intro a b h
  unfold unit Set.indicator
  by_cases ha : t ∈ Iic a
  · have hb : t ∈ Iic b := ha.trans h
    simp [ha,hb]
  · by_cases hbb : t ∈ Iic b <;> simp [ha,hbb]

lemma unit_dist_integrable (a b M : ℝ) :
    IntervalIntegrable (fun t => |unit a t-unit b t|) volume 0 M := by
  simp only [unit_near]
  exact ((unit_integrable a M).add (unit_integrable b M)).sub
    ((unit_integrable (min a b) M).const_mul 2)

lemma unit_dist_integral {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hMa : a ≤ M) (hMb : b ≤ M) :
    (∫ t in (0:ℝ)..M, |unit a t-unit b t|) = |a-b| := by
  simp only [unit_near]
  rw [intervalIntegral.integral_sub
    ((unit_integrable a M).add (unit_integrable b M))
    ((unit_integrable (min a b) M).const_mul 2),
    intervalIntegral.integral_add (unit_integrable a M) (unit_integrable b M),
    intervalIntegral.integral_const_mul, unit_integral ha hMa, unit_integral hb hMb,
    unit_integral (le_min ha hb) ((min_le_left _ _).trans hMa)]
  rcases le_total a b with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

lemma sorted_discrepancy {n : ℕ} (a b : Fin n → ℝ)
    (ha : Antitone a) (hb : Antitone b) (t : ℝ) :
    (∑ i, |unit (a i) t-unit (b i) t|) = |surv a t-surv b t| := by
  classical
  have hu (c : Fin n → ℝ) (hc : Antitone c) : Antitone (fun i => unit (c i) t) :=
    fun _ _ hh => unit_size_mono t (hc hh)
  have hbin (c : ℝ) : unit c t = 0 ∨ unit c t = 1 := by
    unfold unit Set.indicator
    split_ifs <;> simp
  have he (i j : Fin n) (hi : unit (b i) t < unit (a i) t)
      (hj : unit (a j) t < unit (b j) t) : False := by
    rcases le_total i j with hh|hh
    · have ht := hu b hb hh
      rcases hbin (b i) with h₁|h₁ <;> rcases hbin (a i) with h₂|h₂ <;>
        rcases hbin (b j) with h₃|h₃ <;> rcases hbin (a j) with h₄|h₄ <;> linarith
    · have ht := hu a ha hh
      rcases hbin (b i) with h₁|h₁ <;> rcases hbin (a i) with h₂|h₂ <;>
        rcases hbin (b j) with h₃|h₃ <;> rcases hbin (a j) with h₄|h₄ <;> linarith
  unfold surv
  rw [← sum_sub_distrib]
  by_cases h : ∀ i, unit (a i) t ≤ unit (b i) t
  · have hh : (∑ i, (unit (a i) t-unit (b i) t)) ≤ 0 :=
      Finset.sum_nonpos (fun i _ => sub_nonpos.mpr (h i))
    rw [abs_of_nonpos hh, ← sum_neg_distrib]
    exact sum_congr rfl (fun i _ => abs_of_nonpos (sub_nonpos.mpr (h i)))
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have hy (j : Fin n) : unit (b j) t ≤ unit (a j) t :=
      le_of_not_gt (he i j hi)
    have hh : 0 ≤ (∑ i, (unit (a i) t-unit (b i) t)) :=
      Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hy i))
    rw [abs_of_nonneg hh]
    exact sum_congr rfl (fun i _ => abs_of_nonneg (sub_nonneg.mpr (hy i)))

theorem sorted_l1 {n : ℕ} (a b a' b' : Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (ha : Antitone a) (hb : Antitone b)
    (h₁ : ∀ i, 0 ≤ a i ∧ a i ≤ M) (h₂ : ∀ i, 0 ≤ b i ∧ b i ≤ M)
    (h₃ : ∀ i, 0 ≤ a' i ∧ a' i ≤ M) (h₄ : ∀ i, 0 ≤ b' i ∧ b' i ≤ M)
    (hap : ∀ t, surv a t = surv a' t) (hbp : ∀ t, surv b t = surv b' t) :
    (∑ i, |a i-b i|) ≤ ∑ i, |a' i-b' i| := by
  have int (c d : Fin n → ℝ) := pointsum_integrable Finset.univ
    (fun i t => |unit (c i) t-unit (d i) t|) M
    (fun i _ => unit_dist_integrable (c i) (d i) M)
  have hp (t : ℝ) : (∑ i, |unit (a i) t-unit (b i) t|) ≤
      ∑ i, |unit (a' i) t-unit (b' i) t| := by
    rw [sorted_discrepancy a b ha hb, hap, hbp, surv, surv, ← sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hm := intervalIntegral.integral_mono_on hM (int a b) (int a' b')
    (fun t _ => hp t)
  rw [intervalIntegral.integral_finset_sum (fun i _ => unit_dist_integrable (a i) (b i) M),
      intervalIntegral.integral_finset_sum (fun i _ => unit_dist_integrable (a' i) (b' i) M)] at hm
  have hl : (∑ i, ∫ t in (0:ℝ)..M, |unit (a i) t-unit (b i) t|) =
      ∑ i, |a i-b i| := sum_congr rfl (fun i _ =>
        unit_dist_integral (h₁ i).1 (h₂ i).1 (h₁ i).2 (h₂ i).2)
  have hr : (∑ i, ∫ t in (0:ℝ)..M, |unit (a' i) t-unit (b' i) t|) =
      ∑ i, |a' i-b' i| := sum_congr rfl (fun i _ =>
        unit_dist_integral (h₃ i).1 (h₄ i).1 (h₃ i).2 (h₄ i).2)
  rwa [hl,hr] at hm

#print axioms sorted_l1
end RankTransfer
