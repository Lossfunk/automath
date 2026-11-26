import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

namespace CompatibleCompactor

/-- Balanced list of M child demands with total S. Front-loading the remainders
makes the demand allocation deterministic. -/
def demands (M S : ℕ) : List ℕ :=
  List.replicate (S % M) (S / M + 1) ++ List.replicate (M - S % M) (S / M)

theorem demands_length {M S : ℕ} (hM : 0 < M) :
    (demands M S).length = M := by
  simp only [demands,List.length_append,List.length_replicate]
  have := Nat.mod_lt S hM
  omega

theorem demands_sum {M S : ℕ} (hM : 0 < M) : (demands M S).sum = S := by
  have hR := (Nat.mod_lt S hM).le
  simp only [demands,List.sum_append,List.sum_replicate,Nat.nsmul_eq_mul]
  rw [Nat.mul_add,Nat.mul_one, Nat.sub_mul]
  have h := Nat.mul_le_mul_right (S/M) hR
  have h' := Nat.div_add_mod S M
  omega

theorem demands_mul_le {M S x : ℕ} (hM : 0 < M)
    (hx : x ∈ demands M S) : M*x ≤ S+M-1 := by
  rw [demands,List.mem_append] at hx
  have hm := Nat.mod_lt S hM
  have hd := Nat.div_add_mod S M
  rcases hx with h | h
  · obtain ⟨hp,hx⟩ := List.mem_replicate.mp h
    subst x
    rw [Nat.mul_succ]
    omega
  · obtain ⟨_,hx⟩ := List.mem_replicate.mp h
    subst x
    omega

theorem demands_capacity {M S B x : ℕ} (hM : 0 < M)
    (hs : S ≤ M*B) (hx : x ∈ demands M S) : x ≤ B := by
  have hk := demands_mul_le hM hx
  by_contra h
  have hb : B+1 ≤ x := by omega
  have H := Nat.mul_le_mul_left M hb
  rw [Nat.mul_succ] at H
  omega

#print axioms demands_length
#print axioms demands_sum
#print axioms demands_mul_le
#print axioms demands_capacity
end CompatibleCompactor
