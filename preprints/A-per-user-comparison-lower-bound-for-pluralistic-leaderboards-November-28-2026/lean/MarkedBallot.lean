import PermutationRows
import Density
import IndependentRows

noncomputable section
open scoped BigOperators Polynomial
namespace Leaderboard

abbrev BallotData (n : ℕ) := (Fin (n+1) → Bool) ×
  (Equiv.Perm (Fin (n+1)) × Equiv.Perm (Fin (n+1)))

def markedScore {n : ℕ} (v : BallotData n) (a : Fin (n+1)) : ℕ :=
  if v.1 a then n+1+(v.2.1 a).val else (v.2.2 a).val

theorem markedScore_injective {n : ℕ} (v : BallotData n) :
    Function.Injective (markedScore v) := by
  intro a b h
  have ha := (v.2.2 a).isLt
  have hb := (v.2.2 b).isLt
  cases ea : v.1 a <;> cases eb : v.1 b <;> simp [markedScore, ea, eb] at h
  · exact v.2.2.injective (Fin.ext h)
  · omega
  · omega
  · exact v.2.1.injective (Fin.ext h)

def markedWeight (L : ℝ) (μ : ℝ[X] →ₗ[ℝ] ℝ) (n : ℕ) (a : Fin (n+1))
    (v : BallotData n) : ℝ :=
  flagWeight L v.1 * (rowMass (if v.1 a then μ else uniformWeight) n a v.2.1 *
    rowMass uniformWeight n a v.2.2)

theorem uniformWeight_one : uniformWeight (1 : ℝ[X]) = 1 := by
  change (∫ x in (0 : ℝ)..1, (1 : ℝ[X]).eval x * (1 : ℝ[X]).eval x) = 1
  simp

theorem rowMass_uniform (n : ℕ) (a : Fin (n+1)) (p : Equiv.Perm (Fin (n+1))) :
    rowMass uniformWeight n a p = 1 / (((n+1).factorial : ℕ) : ℝ) := by
  rw [rowMass, uniformWeight_rank _ _ (Nat.lt_succ_iff.mp (p a).isLt)]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_div]

theorem markedWeight_null_common (L : ℝ) (n : ℕ) (a b : Fin (n+1)) (v : BallotData n) :
    markedWeight L uniformWeight n a v = markedWeight L uniformWeight n b v := by
  simp [markedWeight, rowMass_uniform]

theorem markedWeight_nonneg (L : ℝ) (hL : 0 ≤ L) (h1 : L ≤ 1)
    (μ : ℝ[X] →ₗ[ℝ] ℝ) (hμ : ∀ n j, 0 ≤ rankWeight μ n j)
    (n : ℕ) (a : Fin (n+1)) (v : BallotData n) :
    0 ≤ markedWeight L μ n a v := by
  unfold markedWeight
  refine mul_nonneg (flagWeight_nonneg hL h1 _) (mul_nonneg ?_ ?_)
  · cases he : v.1 a
    · simp [he, rowMass_uniform]
    · simp only [he, if_true, rowMass]
      exact div_nonneg (hμ _ _) (Nat.cast_nonneg _)
  · rw [rowMass_uniform]
    positivity

theorem sum_separable {U V : Type*} [Fintype U] [Fintype V] (u : U → ℝ) (v : V → ℝ) :
    (∑ a, ∑ b, u a * v b) = (∑ a, u a) * (∑ b, v b) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]

theorem markedWeight_total (L : ℝ) (μ : ℝ[X] →ₗ[ℝ] ℝ) (hμ : μ 1 = 1)
    (n : ℕ) (a : Fin (n+1)) :
    (∑ v, markedWeight L μ n a v) = 1 := by
  classical
  have h (f : Fin (n+1) → Bool) : (if f a then μ else uniformWeight) 1 = 1 := by
    cases he : f a <;> simp [he, hμ, uniformWeight_one]
  rw [Fintype.sum_prod_type, ← flagWeight_sum (U := Fin (n+1)) L]
  apply Finset.sum_congr rfl
  intro f _
  simp only [markedWeight, ← Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  simp only [Prod.fst, Prod.snd]
  rw [sum_separable (rowMass (if f a then μ else uniformWeight) n a) (rowMass uniformWeight n a),
    rowMass_total, rowMass_total, uniformWeight_one, h, mul_one, mul_one]

theorem marked_top_sufficient {n : ℕ} (v : BallotData n) (a b : Fin (n+1)) (hab : a ≠ b)
    (hf : v.1 a = true) (hp : v.2.1 a = Fin.last n) :
    markedScore v b < markedScore v a := by
  have hqb := (v.2.2 b).isLt
  have hn : v.2.1 b ≠ Fin.last n := fun h => hab (v.2.1.injective (hp.trans h.symm))
  have hh := (Fin.lt_last_iff_ne_last.mpr hn)
  cases hg : v.1 b <;> simp [markedScore, hf, hp, hg] <;> omega

theorem rowMass_last (μ : ℝ[X] →ₗ[ℝ] ℝ) (n : ℕ) (a : Fin (n+1)) :
    eventMass (rowMass μ n a) (fun p => p a = Fin.last n) = rankWeight μ n n := by
  classical
  have h := rowRank_marginal μ n a (fun j => if j = Fin.last n then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Fin.val_last] at h
  unfold eventMass
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro p _
  by_cases hp : p a = Fin.last n <;> simp [hp]

theorem flagged_top_mass (L : ℝ) (μ : ℝ[X] →ₗ[ℝ] ℝ) (n : ℕ) (a : Fin (n+1)) :
    eventMass (markedWeight L μ n a) (fun v => v.1 a = true ∧ v.2.1 a = Fin.last n) =
      L * rankWeight μ n n := by
  classical
  unfold eventMass
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ f : Fin (n+1) → Bool, (if f a = true then flagWeight L f else 0) * rankWeight μ n n := by
      apply Finset.sum_congr rfl
      intro f _
      cases ha : f a
      · simp [ha]
      · rw [if_pos rfl, Fintype.sum_prod_type]
        have h (p q : Equiv.Perm (Fin (n+1))) :
            (if f a = true ∧ p a = Fin.last n then markedWeight L μ n a (f,(p,q)) else 0) =
              flagWeight L f *
                ((if p a = Fin.last n then rowMass μ n a p else 0) *
                  rowMass uniformWeight n a q) := by
          by_cases hp : p a = Fin.last n <;> simp [markedWeight, ha, hp]
        have hh : (∑ p : Equiv.Perm (Fin (n+1)), ∑ q : Equiv.Perm (Fin (n+1)),
            if f a = true ∧ p a = Fin.last n then markedWeight L μ n a (f,(p,q)) else 0) =
            ∑ p : Equiv.Perm (Fin (n+1)), ∑ q : Equiv.Perm (Fin (n+1)),
              (flagWeight L f * (if p a = Fin.last n then rowMass μ n a p else 0)) *
                rowMass uniformWeight n a q := by
          apply Finset.sum_congr rfl
          intro p _
          apply Finset.sum_congr rfl
          intro q _
          exact (h p q).trans (mul_assoc _ _ _).symm
        calc
          _ = (∑ p : Equiv.Perm (Fin (n+1)), ∑ q : Equiv.Perm (Fin (n+1)),
              if f a = true ∧ p a = Fin.last n then markedWeight L μ n a (f,(p,q)) else 0) := by
            apply Finset.sum_congr rfl
            intro p _
            apply Finset.sum_congr rfl
            intro q _
            by_cases ep : p a = Fin.last n <;> simp [ha, ep]
          _ = _ := by
            rw [hh, sum_separable (fun p : Equiv.Perm (Fin (n+1)) =>
                flagWeight L f * (if p a = Fin.last n then rowMass μ n a p else 0))
                (rowMass uniformWeight n a), rowMass_total, uniformWeight_one, mul_one, ← Finset.mul_sum]
            rw [show (∑ p : Equiv.Perm (Fin (n+1)), if p a = Fin.last n then rowMass μ n a p else 0) =
              rankWeight μ n n by
                rw [← rowMass_last μ n a]
                unfold eventMass
                apply Finset.sum_congr rfl
                intro p _
                by_cases ep : p a = Fin.last n <;> simp [ep]]
    _ = _ := by
      rw [← Finset.sum_mul]
      have hf := all_true_mass L ({a} : Finset (Fin (n+1)))
      have hff : (∑ f : Fin (n+1) → Bool, if f a = true then flagWeight L f else 0) = L := by
        simpa [eventMass] using hf
      rw [hff]

theorem marked_top_mass_lower (L : ℝ) (hL : 0 ≤ L) (h1 : L ≤ 1) (μ : ℝ[X] →ₗ[ℝ] ℝ)
    (hμ : ∀ n j, 0 ≤ rankWeight μ n j) (n : ℕ) (a : Fin (n+1)) :
    L * rankWeight μ n n ≤
      eventMass (markedWeight L μ n a) (fun v => ∀ b ≠ a, markedScore v b < markedScore v a) := by
  rw [← flagged_top_mass]
  apply eventMass_mono _ (markedWeight_nonneg L hL h1 μ hμ n a)
  intro v hv b hb
  exact marked_top_sufficient v a b hb.symm hv.1 hv.2

def relabelMarked {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : BallotData n ≃ BallotData n :=
  (Equiv.piCongrLeft' (fun _ : Fin (n+1) => Bool) σ.symm).prodCongr
    ((relabelRow σ).prodCongr (relabelRow σ))

theorem relabelMarked_flag {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (v : BallotData n) (a : Fin (n+1)) :
    (relabelMarked σ v).1 a = v.1 (σ a) := by
  simp [relabelMarked, Equiv.piCongrLeft'_apply]

theorem relabelMarked_score {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (v : BallotData n) (a : Fin (n+1)) :
    markedScore (relabelMarked σ v) a = markedScore v (σ a) := by
  simp [markedScore, relabelMarked_flag, relabelMarked, relabelRow, Equiv.piCongrLeft'_apply]

theorem markedWeight_relabel (L : ℝ) (μ : ℝ[X] →ₗ[ℝ] ℝ) {n : ℕ}
    (σ : Equiv.Perm (Fin (n+1))) (v : BallotData n) (a : Fin (n+1)) :
    markedWeight L μ n a (relabelMarked σ v) = markedWeight L μ n (σ a) v := by
  have hf : flagWeight L (relabelMarked σ v).1 = flagWeight L v.1 := by
    unfold flagWeight
    simp only [relabelMarked_flag]
    exact Equiv.prod_comp σ (fun u => coin L (v.1 u))
  simp only [markedWeight, hf, relabelMarked_flag]
  rfl

end Leaderboard

#print axioms Leaderboard.markedWeight_total
#print axioms Leaderboard.marked_top_sufficient
#print axioms Leaderboard.marked_top_mass_lower
#print axioms Leaderboard.markedWeight_relabel
