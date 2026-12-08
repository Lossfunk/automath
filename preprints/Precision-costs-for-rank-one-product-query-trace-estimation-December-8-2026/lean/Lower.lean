import Oracle

open scoped BigOperators
open Finset
namespace NoisyProduct

def amplitude (b : Bool) : ℝ := if b then 2 else 1

def correct (z a : ℝ) : Prop := |z-a| ≤ a/4

noncomputable def score {q L m : ℕ} (rho : ℝ) (p : Procedure q m)
    (u : Fin q → Fin L) (b : Bool) : ℕ := by
  classical
  exact if correct (eval (noisyOracle rho (amplitude b) u) p) (amplitude b) then 1 else 0

theorem score_le_one {q L m : ℕ} (rho : ℝ) (p : Procedure q m)
    (u : Fin q → Fin L) (b : Bool) : score rho p u b ≤ 1 := by
  unfold score
  split <;> omega

theorem one_amplitude_if_miss {q L m : ℕ} (rho : ℝ) (p : Procedure q m)
    (u : Fin q → Fin L) (h : u ∉ everHit (rho^2) p) :
    (∑ b : Bool, score rho p u b) ≤ 1 := by
  classical
  have hdisj (z : ℝ) : ¬ (correct z 1 ∧ correct z 2) := by
    rintro ⟨h1, h2⟩
    have h1b := (abs_le.mp h1).2
    have h2b := (abs_le.mp h2).1
    linarith
  let z := eval (fun _ => 0) p
  have hs (b : Bool) : score rho p u b = (if correct z (amplitude b) then 1 else 0) := by
    unfold score z
    rw [eval_eq_zero_if_miss rho _ u p h]
  rw [Fintype.sum_bool, hs, hs, show amplitude true = 2 from rfl, show amplitude false = 1 from rfl]
  by_cases h1 : correct z 1 <;> by_cases h2 : correct z 2
  · exact (hdisj z ⟨h1,h2⟩).elim
  all_goals simp [h1,h2]

theorem tape_total {q L D m : ℕ} (rho : ℝ) (hrho : 0 < rho) (hD : -Real.log (rho^2) ≤ D)
    (hL : 0<L) (hgrid : 16*D*L^2≤q) (p : Procedure q m) :
    (∑ u : Fin q → Fin L, ∑ b : Bool, score rho p u b) ≤ L^q+m*6^q := by
  classical
  let H : Finset (Fin q → Fin L) := everHit (rho^2) p
  have hcap := everHit_count (rho^2) (by positivity) hD hL hgrid p
  calc
    _ ≤ ∑ u : Fin q → Fin L, (1 + if u ∈ H then 1 else 0) := by
      apply Finset.sum_le_sum
      intro u _
      by_cases h : u ∈ H
      · simp only [if_pos h, Fintype.sum_bool]
        have h1 := score_le_one rho p u true
        have h2 := score_le_one rho p u false
        omega
      · simpa [h] using one_amplitude_if_miss rho p u h
    _ = L^q + H.card := by simp [Finset.sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_left hcap _

theorem some_input_below_two_thirds {q L D m n : ℕ} (rho : ℝ) (hrho : 0 < rho)
    (hD : -Real.log (rho^2) ≤ D) (hL : 0<L) (hgrid : 16*D*L^2≤q)
    (hbudget : 3*(m*6^q)<L^q) (hn : 0<n) (p : Fin n → Procedure q m) :
    ∃ (u : Fin q → Fin L) (b : Bool),
      3*(∑ k, score rho (p k) u b) < 2*n := by
  classical
  by_contra hx
  push_neg at hx
  have hlo :
      4*n*L^q ≤ ∑ u : Fin q → Fin L, ∑ b : Bool, 3*(∑ k, score rho (p k) u b) := by
    have he : (∑ _u : Fin q → Fin L, ∑ _b : Bool, 2*n) = 4*n*L^q := by
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, show (4:ℕ)=2*2 by decide]
    rw [← he]
    exact Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun b _ => hx u b))
  have hhi : (∑ k : Fin n, ∑ u : Fin q → Fin L, ∑ b : Bool, score rho (p k) u b)
      ≤ n*(L^q+m*6^q) := by
    calc
      _ ≤ ∑ _k : Fin n, (L^q+m*6^q) := Finset.sum_le_sum
        fun k _ => tape_total rho hrho hD hL hgrid (p k)
      _ = _ := by simp
  have hswap :
      (∑ u : Fin q → Fin L, ∑ b : Bool, ∑ k, score rho (p k) u b) =
        ∑ k : Fin n, ∑ u : Fin q → Fin L, ∑ b : Bool, score rho (p k) u b := by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Bool)) (t := (Finset.univ : Finset (Fin n)))]
    exact Finset.sum_comm
  simp_rw [← Finset.mul_sum] at hlo
  rw [hswap] at hlo
  have hbound := hlo.trans (Nat.mul_le_mul_left 3 hhi)
  have hcontra := Nat.mul_lt_mul_of_pos_left hbudget hn
  nlinarith

noncomputable def precision (b : ℕ) : ℝ := (1/2:ℝ)^b

theorem precision_log (b : ℕ) : -Real.log ((precision b)^2) ≤ (2*b:ℕ) := by
  have he := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  unfold precision
  rw [Real.log_pow, Real.log_pow, Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  push_cast
  norm_num at *
  nlinarith

theorem precision_lower {q L m n : ℕ} (b : ℕ) (hL : 0<L) (hgrid : 32*b*L^2≤q)
    (hbudget : 3*(m*6^q)<L^q) (hn : 0<n) (p : Fin n → Procedure q m) :
    ∃ (u : Fin q → Fin L) (a : Bool),
      3*(∑ k, score (precision b) (p k) u a) < 2*n := by
  exact some_input_below_two_thirds (precision b) (by unfold precision; positivity)
    (precision_log b) hL (by simpa [← Nat.mul_assoc] using hgrid) hbudget hn p

#print axioms precision_lower
end NoisyProduct
