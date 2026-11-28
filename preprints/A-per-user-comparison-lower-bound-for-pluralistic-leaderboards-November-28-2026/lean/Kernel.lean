import Moments

noncomputable section
open Polynomial
open scoped Polynomial BigOperators Interval
namespace Leaderboard

def massCoeff (j i : ℕ) : ℝ :=
  if i ≤ j then (j.factorial : ℝ)^2 / (((j-i).factorial : ℝ) * ((j+i).factorial : ℝ)) else 0

theorem moment_telescopes (j i : ℕ) :
    (2*(i:ℝ)+1) * integrateAgainst (shifted i) (X^j) = massCoeff j i - massCoeff j (i+1) := by
  by_cases hij : i ≤ j
  · rw [moment_below i j hij]
    let M : ℝ := (j.factorial : ℝ)^2 / (((j-i).factorial : ℝ) * ((j+i+1).factorial : ℝ))
    change (2*(i:ℝ)+1)*M = massCoeff j i - massCoeff j (i+1)
    have hf (n : ℕ) : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfac (n : ℕ) : ((n+1).factorial : ℝ) = ((n:ℝ)+1) * (n.factorial : ℝ) := by
      simp [Nat.factorial_succ]
    have hA : massCoeff j i = ((j:ℝ)+(i:ℝ)+1) * M := by
      simp only [massCoeff, if_pos hij, M, hfac, Nat.cast_add]
      field_simp [hf, (by positivity : (j:ℝ)+(i:ℝ)+1 ≠ 0)]
      ring
    have hB : massCoeff j (i+1) = ((j:ℝ)-(i:ℝ)) * M := by
      by_cases hlt : i+1 ≤ j
      · have idx : j - i = (j - (i+1)) + 1 := by omega
        have hsub : (((j-i : ℕ):ℝ)) = (j:ℝ)-(i:ℝ) := Nat.cast_sub hij
        have hsub1 : (((j-(i+1) : ℕ):ℝ))+1 = (j:ℝ)-(i:ℝ) := by
          rw [idx, Nat.cast_add, Nat.cast_one] at hsub
          exact hsub
        have hz : (j:ℝ)-(i:ℝ) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast (show j ≠ i by omega))
        simp only [massCoeff, if_pos hlt, M, ← Nat.add_assoc j i 1]
        rw [idx, hfac (j - (i+1)), hsub1]
        field_simp [hf, hz]
        ring
      · have he : i = j := by omega
        subst j
        simp [massCoeff]
    rw [hA, hB]
    ring
  · rw [moment_above i j (by omega)]
    simp [massCoeff, hij, show ¬ i + 1 ≤ j by omega]

theorem sum_telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f i - f (i+1))) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

def kernel (s : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (s+1), C (2 * (i:ℝ) + 1) * shifted i

theorem integrateAgainst_sum {ι : Type*} (t : Finset ι) (p : ℝ[X]) (f : ι → ℝ[X]) :
    integrateAgainst (∑ i ∈ t, f i) p = ∑ i ∈ t, integrateAgainst (f i) p := by
  simp only [integrateAgainst_comm p, map_sum]

theorem kernel_power (s j : ℕ) (hj : j ≤ s) : integrateAgainst (kernel s) (X ^ j) = 1 := by
  simp only [kernel, integrateAgainst_sum, integrateAgainst_C_mul, moment_telescopes]
  rw [sum_telescope]
  have hnf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  simp only [massCoeff, Nat.zero_le, if_pos, Nat.sub_zero, Nat.add_zero,
    if_neg (show ¬ s+1 ≤ j by omega), sub_zero, ← sq]
  exact div_self (pow_ne_zero 2 hnf)

theorem kernel_reproduce (s : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ s) :
    integrateAgainst (kernel s) p = p.eval 1 := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [map_sum, eval_finset_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjs : j ≤ s := by have := Finset.mem_range.mp hj; omega
  rw [integrateAgainst_comm, integrateAgainst_C_mul, integrateAgainst_comm, kernel_power s j hjs]
  simp

theorem sum_odd_real (s : ℕ) :
    (∑ i ∈ Finset.range s, (2*(i:ℝ)+1)) = (s:ℝ)^2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

theorem kernel_le (s : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (kernel s).eval x ≤ ((s:ℝ)+1)^2 := by
  unfold kernel
  simp only [eval_finset_sum, eval_mul, eval_C]
  have hsum := sum_odd_real (s+1)
  rw [Nat.cast_add, Nat.cast_one] at hsum
  rw [← hsum]
  apply Finset.sum_le_sum
  intro i hi
  have h := (abs_le.mp (shifted_abs_le_one i x hx)).2
  simpa using mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(i:ℝ)+1 by positivity)

theorem rank_hard_model (s : ℕ) :
    ∃ μ : ℝ[X] →ₗ[ℝ] ℝ,
      (∀ n j, 0 ≤ rankWeight μ n j) ∧
      (∀ n, (∑ j ∈ Finset.range (n+1), rankWeight μ n j) = 1) ∧
      (∀ n j, n ≤ s → j ≤ n → rankWeight μ n j = 1 / ((n:ℝ)+1)) ∧
      (∀ n, 1 / (((s:ℝ)+1)^2) ≤ rankWeight μ n n) := by
  let c := 1 / (((s:ℝ)+1)^2)
  refine ⟨hardWeight (kernel s) c, hardRank_table (kernel s) c (by positivity)
    s (kernel_reproduce s) ?_⟩
  intro x hx
  dsimp only [c]
  rw [one_div_mul_eq_div]
  exact (div_le_one (by positivity)).mpr (kernel_le s x hx)

end Leaderboard
#print axioms Leaderboard.rank_hard_model
