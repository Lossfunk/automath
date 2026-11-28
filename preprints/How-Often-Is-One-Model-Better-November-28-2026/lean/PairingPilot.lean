import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

def bit (a : Bool) : ℝ := if a then 1 else 0
def discrepancy (a b : Bool) : ℝ := if a = b then 0 else 1

def aligned (a₁ a₂ b₁ b₂ : Bool) : ℝ :=
  (discrepancy a₁ b₁ + discrepancy a₂ b₂)/2
def crossed (a₁ a₂ b₁ b₂ : Bool) : ℝ :=
  (discrepancy a₁ b₂ + discrepancy a₂ b₁)/2

theorem reuse_four_calls (a₁ a₂ b₁ b₂ : Bool) :
    crossed a₁ a₂ b₁ b₂ - aligned a₁ a₂ b₁ b₂ =
      (bit a₁-bit a₂)*(bit b₁-bit b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp [crossed,aligned,discrepancy,bit]

variable {S : Type*} [Fintype S]
def avg (w u : S → ℝ) : ℝ := ∑ s, w s * u s
def xorChance (a b : ℝ) : ℝ := a*(1-b)+(1-a)*b

def shared (w p q : S → ℝ) : ℝ := avg w (fun s => xorChance (p s) (q s))
def unshared (w p q : S → ℝ) : ℝ := xorChance (avg w p) (avg w q)
def covariance (w p q : S → ℝ) : ℝ := avg w (fun s => p s*q s) - avg w p * avg w q

theorem pairing_gain (w p q : S → ℝ) :
    unshared w p q - shared w p q = 2 * covariance w p q := by
  unfold unshared shared covariance avg xorChance
  have h (s : S) : w s * (p s * (1-q s) + (1-p s) * q s) =
      w s*p s + w s*q s - 2*(w s*(p s*q s)) := by ring
  simp only [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

end PairedDiscordance
#print axioms PairedDiscordance.reuse_four_calls
#print axioms PairedDiscordance.pairing_gain
