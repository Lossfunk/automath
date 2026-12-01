import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import PilotMoments
import TieWidth

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

def mismatch (o : Outcome) : ℕ := if o=0 ∨ o=1 then 1 else 0

theorem bin_succ_coeff (v : ℝ) (m k : ℕ) (hk : k ≤ m) :
    bin v (m+1) (k+1) = (1-v)*bin v m (k+1)+v*bin v m k := by
  by_cases h : k=m
  · subst k
    simp [bin,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m),pow_succ,mul_comm]
  · have hh : k < m := lt_of_le_of_ne hk h
    unfold bin
    rw [Nat.choose_succ_succ,Nat.cast_add,
      show (m+1)-(k+1)=m-k by omega,
      show m-k=(m-(k+1))+1 by omega,
      pow_succ v]
    simp only [pow_succ (1-v)]
    ring

theorem bin_convolution (v : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (m+2), bin v (m+1) k*f k) =
      (1-v)*(∑ k ∈ Finset.range (m+1),bin v m k*f k) +
      v*(∑ k ∈ Finset.range (m+1), bin v m k*f (k+1)) := by
  rw [Finset.sum_range_succ',Finset.sum_range_succ' (fun k => bin v m k*f k)]
  have shift (k : ℕ) (hk : k ∈ Finset.range (m+1)) :
      bin v (m+1) (k+1)*f (k+1) =
        (1-v)*(bin v m (k+1)*f (k+1))+v*(bin v m k*f (k+1)) := by
    rw [bin_succ_coeff v m k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    ring
  rw [Finset.sum_congr rfl shift,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hz : bin v (m+1) 0 = (1-v)*bin v m 0 := by
    simp [bin,pow_succ]
    ring
  rw [hz]
  have ht : (∑ k ∈ Finset.range (m+1), bin v m (k+1)*f (k+1)) =
      ∑ k ∈ Finset.range m, bin v m (k+1)*f (k+1) := by
    rw [Finset.sum_range_succ]
    have h : m.choose (m+1)=0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)
    simp [bin,h]
  rw [ht]
  ring

def pilotTree {T Y : Type*} (i : T) : ℕ → (ℕ → PairTree T Y) → PairTree T Y
  | 0, after => after 0
  | m+1, after => .sample i (fun o => pilotTree i m (fun k => after (k+mismatch o)))

theorem pilot_count_law {T Y : Type*} (P : OutcomeLaw T) (i : T) (m : ℕ)
    (after : ℕ → PairTree T Y) (F : Y → ℝ) :
    (pilotTree i m after).expect P F =
      ∑ k ∈ Finset.range (m+1), bin (discordance P i) m k * (after k).expect P F := by
  induction m generalizing after with
  | zero => simp [pilotTree,bin]
  | succ m ih =>
    let f (k : ℕ) := (after k).expect P F
    change (∑ o, P.mass i o * (pilotTree i m (fun k => after (k+mismatch o))).expect P F) =
      ∑ k ∈ Finset.range ((m+1)+1), bin (discordance P i) (m+1) k*f k
    simp only [ih,Fin.sum_univ_four]
    change P.mass i 0*(∑ k ∈ Finset.range (m+1),bin (discordance P i) m k*f (k+mismatch 0))+
      P.mass i 1*(∑ k ∈ Finset.range (m+1),bin (discordance P i) m k*f (k+mismatch 1))+
      P.mass i 2*(∑ k ∈ Finset.range (m+1),bin (discordance P i) m k*f (k+mismatch 2))+
      P.mass i 3*(∑ k ∈ Finset.range (m+1),bin (discordance P i) m k*f (k+mismatch 3)) = _
    have h₀ : mismatch 0=1 := by decide
    have h₁ : mismatch 1=1 := by decide
    have h₂ : mismatch 2=0 := by decide
    have h₃ : mismatch 3=0 := by decide
    simp only [h₀,h₁,h₂,h₃,Nat.add_zero]
    rw [bin_convolution]
    have ht := P.total i
    rw [Fin.sum_univ_four] at ht
    have H : P.mass i 2+P.mass i 3=1-discordance P i := by unfold discordance; linarith
    unfold discordance at *
    linear_combination (∑ k ∈ Finset.range (m+1), bin (P.mass i 0+P.mass i 1) m k*f k) * H

end PairedDiscordance
#print axioms PairedDiscordance.pilot_count_law
