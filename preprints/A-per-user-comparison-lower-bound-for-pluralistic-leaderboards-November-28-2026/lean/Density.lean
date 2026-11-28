import RankWeights
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Polynomial
open scoped Polynomial BigOperators Interval

namespace Leaderboard

def integrateAgainst (q : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x in (0 : ℝ)..1, p.eval x * q.eval x
  map_add' p r := by
    simp only [eval_add, add_mul]
    exact intervalIntegral.integral_add ((p.continuous.mul q.continuous).intervalIntegrable 0 1)
      ((r.continuous.mul q.continuous).intervalIntegrable 0 1)
  map_smul' c p := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact intervalIntegral.integral_const_mul _ _

def uniformWeight : ℝ[X] →ₗ[ℝ] ℝ := integrateAgainst 1

def endpointWeight : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := p.eval 1
  map_add' p q := eval_add
  map_smul' c p := by simp

def hardWeight (K : ℝ[X]) (c : ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  integrateAgainst (1 - C c * K) + c • endpointWeight

theorem integrateAgainst_nonneg (q : ℝ[X])
    (hq : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval x) :
    ∀ p : ℝ[X], (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x) → 0 ≤ integrateAgainst q p := by
  intro p hp
  exact intervalIntegral.integral_nonneg zero_le_one fun x hx => mul_nonneg (hp x hx) (hq x hx)

theorem hardWeight_agree (K : ℝ[X]) (c : ℝ) {s : ℕ}
    (h : ∀ p : ℝ[X], p.natDegree ≤ s → integrateAgainst K p = p.eval 1) :
    ∀ p : ℝ[X], p.natDegree ≤ s → hardWeight K c p = uniformWeight p := by
  intro p hp
  have hr : integrateAgainst (1 - C c * K) p =
      uniformWeight p - c * integrateAgainst K p := by
    simp only [integrateAgainst, uniformWeight, LinearMap.coe_mk, AddHom.coe_mk,
      eval_sub, eval_one, eval_mul, eval_C, mul_sub, mul_one]
    simp_rw [mul_left_comm _ c]
    rw [intervalIntegral.integral_sub (p.continuous.intervalIntegrable 0 1)
      ((p.continuous.mul K.continuous).intervalIntegrable 0 1 |>.const_mul c)]
    rw [intervalIntegral.integral_const_mul]
  change integrateAgainst (1 - C c * K) p + c * p.eval 1 = uniformWeight p
  rw [hr, h p hp]
  ring

theorem uniformWeight_top (n : ℕ) : rankWeight uniformWeight n n = 1 / ((n : ℝ) + 1) := by
  unfold rankWeight uniformWeight
  simp only [bernsteinPolynomial, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    pow_zero, mul_one, integrateAgainst, LinearMap.coe_mk, AddHom.coe_mk,
    eval_pow, eval_X, eval_one]
  rw [integral_pow]
  simp

theorem uniformWeight_rank (n j : ℕ) (hj : j ≤ n) :
    rankWeight uniformWeight n j = 1 / ((n : ℝ) + 1) := by
  induction n generalizing j with
  | zero =>
      have : j = 0 := by omega
      subst j
      exact uniformWeight_top 0
  | succ n ih =>
      -- Descend within the new row, starting at its explicit top mass.
      induction d : (n + 1 - j) generalizing j with
      | zero =>
          have : j = n + 1 := by omega
          subst j
          exact uniformWeight_top (n + 1)
      | succ d0 ihd =>
          have hjn : j ≤ n := by omega
          have hj1 : j + 1 ≤ n + 1 := by omega
          have hd1 : n + 1 - (j + 1) = d0 := by omega
          have ht := rankWeight_deletion uniformWeight hjn
          rw [ih j hjn, ihd (j + 1) hj1 hd1] at ht
          push_cast [Nat.cast_sub hj] at ht ⊢
          have hnpos : 0 < (n : ℝ) + 1 := by positivity
          have hh : (n : ℝ) + 1 - (j : ℝ) ≠ 0 := by
            have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
            linarith
          have hlin : ((n : ℝ) + 1 - (j : ℝ)) *
              rankWeight uniformWeight (n + 1) j =
            ((n : ℝ) + 1 - (j : ℝ)) *
              (1 / ((n : ℝ) + 1 + 1)) := by
            calc
              _ = 1 - ((j : ℝ) + 1) * (1 / ((n : ℝ) + 1 + 1)) := by
                have hcancel : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 := by
                  field_simp
                rw [hcancel] at ht
                linarith only [ht]
              _ = _ := by
                have : 0 < (n : ℝ) + 1 + 1 := by positivity
                field_simp
          exact mul_left_cancel₀ hh hlin

/-- Once the reproducing kernel and its bound are supplied, all insertion rows
are probabilities, agree with the uniform row at the matched degrees, and
give at least the prescribed top probability without assuming a measure model. -/
theorem hardRank_table (K : ℝ[X]) (c : ℝ) (hc : 0 ≤ c) (s : ℕ)
    (hrepro : ∀ p : ℝ[X], p.natDegree ≤ s → integrateAgainst K p = p.eval 1)
    (hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, c * K.eval x ≤ 1) :
    (∀ n j, 0 ≤ rankWeight (hardWeight K c) n j) ∧
    (∀ n, (∑ j ∈ Finset.range (n + 1), rankWeight (hardWeight K c) n j) = 1) ∧
    (∀ n j, n ≤ s → j ≤ n →
      rankWeight (hardWeight K c) n j = 1 / ((n : ℝ) + 1)) ∧
    (∀ n, c ≤ rankWeight (hardWeight K c) n n) := by
  have hρ := integrateAgainst_nonneg (1 - C c * K) (by
    intro x hx
    simpa only [eval_sub, eval_mul, eval_one, eval_C, sub_nonneg] using hbd x hx)
  have hsplit (p : ℝ[X]) : hardWeight K c p =
      integrateAgainst (1 - C c * K) p + c * endpointWeight p := rfl
  have hmatch := hardWeight_agree K c hrepro
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n j
    apply rankWeight_nonneg
    intro p hp
    rw [hsplit]
    exact add_nonneg (hρ p hp)
      (mul_nonneg hc (hp 1 ⟨zero_le_one, le_rfl⟩))
  · intro n
    rw [rankWeight_sum, hmatch 1 (by simp)]
    change (∫ x in (0 : ℝ)..1, (1 : ℝ[X]).eval x * (1 : ℝ[X]).eval x) = 1
    simp
  · intro n j hn hj
    rw [rankWeight_agree _ _ hmatch hn j, uniformWeight_rank n j hj]
  · exact rankWeight_top _ _ _ _ hsplit hρ (fun _ => rfl)

end Leaderboard

#print axioms Leaderboard.hardWeight_agree
#print axioms Leaderboard.uniformWeight_rank
#print axioms Leaderboard.hardRank_table
