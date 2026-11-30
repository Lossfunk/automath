import Scalar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.BigOperators

namespace FractionalSplits
open Real
open scoped BigOperators

lemma sum_div_fin {T : Type*} (K : Finset T) (f : T → ℝ) (c : ℝ) :
    (∑ i ∈ K, f i)/c = ∑ i ∈ K, f i/c := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

/-- Each label's actual gain is nonnegative. The proof uses Jensen
first for log under the conditional distribution of the side given
the label, and then for the fractional power. -/
lemma nonnegative_atom {J : Type*} [Fintype J] {α p : ℝ}
    (hα : 0 < α) (hα' : α ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (w a : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hwa : ∀ j, 0 ≤ a j ∧ a j ≤ w j)
    (hws : (∑ j, w j) = 1) (has : (∑ j, a j) = p) :
    (∑ j, leaf α (w j) (a j)) ≤ score α p := by
  classical
  by_cases hz : p = 0
  · have h0 : ∀ j, a j = 0 := by
      intro j
      have hl := Finset.single_le_sum (fun j _ => (hwa j).1) (Finset.mem_univ j)
      rw [has,hz] at hl
      exact le_antisymm hl (hwa j).1
    simp [leaf,score,h0,hz]
  have hp0 := lt_of_le_of_ne hp (Ne.symm hz)
  let Jp := Finset.univ.filter fun j => 0 < a j
  let r (j : J) := a j / p
  let u (j : J) := w j / a j
  have positive (j : J) (hj : j ∈ Jp) : 0 < a j := (Finset.mem_filter.mp hj).2
  have rd (j : J) (_ : j ∈ Jp) : 0 ≤ r j := div_nonneg (hwa j).1 hp
  have rsum : ∑ j ∈ Jp, r j = 1 := by
    dsimp only [Jp,r]
    rw [← sum_div_fin, Finset.sum_filter]
    have elim (j : J) : (if 0 < a j then a j else 0) = a j := by
      by_cases h : 0 < a j
      · simp [h]
      · have ha : a j = 0 := le_antisymm (le_of_not_gt h) (hwa j).1
        simp [ha]
    simp only [elim,has,div_self hz]
  have uw1 (j : J) (hj : j ∈ Jp) : 1 ≤ u j :=
    (le_div_iff₀ (positive j hj)).mpr (by simpa using (hwa j).2)
  have hu (j : J) (hj : j ∈ Jp) : u j ∈ Set.Ioi 0 := lt_of_lt_of_le zero_lt_one (uw1 j hj)
  have hlog := Real.log_le_log
    (show 0 < ∑ j ∈ Jp, r j * u j by
      have hh : ∑ j ∈ Jp, r j ≤ ∑ j ∈ Jp, r j * u j :=
        Finset.sum_le_sum fun j hj => le_mul_of_one_le_right (rd j hj) (uw1 j hj)
      rw [rsum] at hh
      linarith)
    (show ∑ j ∈ Jp, r j * u j ≤ 1/p by
      have hs : ∑ j ∈ Jp, r j * u j = (∑ j ∈ Jp, w j) / p := by
        rw [sum_div_fin]
        apply Finset.sum_congr rfl
        intro j hj
        dsimp only [r,u]
        field_simp [hz, (positive j hj).ne']; ring
      rw [hs]
      apply (div_le_div_iff_of_pos_right hp0).mpr
      calc
        ∑ j ∈ Jp, w j ≤ ∑ j, w j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hw j)
        _ = 1 := hws)
  have hL := strictConcaveOn_log_Ioi.concaveOn.le_map_sum rd rsum hu
  simp only [smul_eq_mul] at hL
  have hn (j : J) (hj : j ∈ Jp) : log (u j) ∈ Set.Ici 0 := Real.log_nonneg (uw1 j hj)
  have hpw := (Real.concaveOn_rpow hα.le hα').le_map_sum rd rsum hn
  simp only [smul_eq_mul] at hpw
  have hsum : 0 ≤ ∑ j ∈ Jp, r j * log (u j) :=
    Finset.sum_nonneg fun j hj => mul_nonneg (rd j hj) (hn j hj)
  have all := hpw.trans (Real.rpow_le_rpow hsum (hL.trans hlog) hα.le)
  have hx := mul_le_mul_of_nonneg_left all hp
  have he : (∑ j, leaf α (w j) (a j)) =
      p * ∑ j ∈ Jp, r j * (log (u j))^α := by
    rw [Finset.mul_sum]
    have ht : (∑ j, leaf α (w j) (a j)) = ∑ j ∈ Jp, leaf α (w j) (a j) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hj' : ¬ 0 < a j := by simpa [Jp] using hj
      have hj0 : a j = 0 := le_antisymm (le_of_not_gt hj') (hwa j).1
      simp [leaf,hj0]
    rw [ht]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [r,u,leaf]
    field_simp
  exact he ▸ hx

lemma cut_max_regret {J : Type*} (gain est : J → ℝ) (tBerr tSerr δ : ℝ)
    (h : ∀ j, est j - tSerr ≤ gain j ∧ gain j ≤ est j + tBerr)
    (choice : J) (hchoice : ∀ j, est j ≤ est choice + δ) (opt : J) :
    gain opt - gain choice ≤ tSerr + tBerr + δ := by
  linarith only [(h opt).2,(h choice).1,hchoice opt]

/-- At log-mass L, the exact doubling penalty lies between α log 2
and log 2 times L^(α-1). -/
theorem doubling_band {α L : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (hL : log 2 ≤ L) :
    α * log 2 * L^(α-1) ≤ L^α - (L-log 2)^α ∧
    L^α - (L-log 2)^α ≤ log 2 * L^(α-1) :=
  chord_bound hα.le hα' ((log_pos (by norm_num)).trans_le hL) (log_nonneg (by norm_num)) hL

#print axioms nonnegative_atom
#print axioms doubling_band
end FractionalSplits
