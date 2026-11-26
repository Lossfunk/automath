import ModularKernel
import Mathlib.Data.Nat.Choose.Lucas

open Finset
open scoped BigOperators
namespace ModularToeplitz
variable {F : Type*} [Field F]

theorem choose_cast_split {p : ℕ} [Fact p.Prime] [CharP F p] (n j a : ℕ) :
    (n.choose j : F) =
      ((n / p^a).choose (j / p^a) : F) * ((n % p^a).choose (j % p^a) : F) := by
  have hp : 0<p^a := pow_pos (Fact.out : p.Prime).pos _
  have hdigit (i : ℕ) (hi : i∈range a) (u : ℕ) :
      u % p^a / p^i % p = u / p^i % p := by
    have h := Finset.mem_range.mp hi
    have h1 : p^a = p^i*p^(a-i) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have h2 : p^(a-i) = p*p^(a-i-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [h1,Nat.mod_mul_right_div_self,h2,Nat.mod_mul_right_mod]
  have h₁ := Choose.choose_modEq_choose_mul_prod_range_choose (n:=n) (k:=j) (p:=p) a
  have h₂ := Choose.lucas_theorem (p:=p) (Nat.mod_lt n hp) (Nat.mod_lt j hp)
  have hg : (∏ i ∈ range a, (n % p^a / p^i % p).choose (j % p^a / p^i % p)) =
      ∏ i ∈ range a, (n / p^i % p).choose (j / p^i % p) := by
    exact Finset.prod_congr rfl (fun i hi => by rw [hdigit i hi n, hdigit i hi j])
  rw [← Nat.cast_prod, hg] at h₂
  have hc : Nat.choose n j ≡ (n / p^a).choose (j / p^a) *
      (n % p^a).choose (j % p^a) [MOD p] := by
    rw [← Int.natCast_modEq_iff]
    push_cast
    exact h₁.trans (Int.ModEq.mul (Int.ModEq.refl _) h₂.symm)
  simpa only [Nat.cast_mul] using CharP.natCast_eq_natCast' F p hc

#print axioms choose_cast_split
end ModularToeplitz
