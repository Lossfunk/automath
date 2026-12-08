import Relative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

open scoped BigOperators
open Polynomial
namespace RelativeProbe

variable {F : Type*} [Field F]
variable {I : Type*} [Fintype I]

def moment (c : I → ℕ) (t : F) : I → F := fun i => t ^ c i

noncomputable def momentPoly (c : I → ℕ) (a : I → F) : F[X] :=
  ∑ i, Polynomial.monomial (c i) (a i)

theorem coeff_momentPoly (c : I → ℕ) (hc : Function.Injective c) (a : I → F) (i : I) :
    (momentPoly c a).coeff (c i) = a i := by
  classical
  rw [momentPoly, Polynomial.finset_sum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Polynomial.coeff_monomial, show c j ≠ c i from fun he => hj (hc he)]
  · simp

theorem bad_parameter_count (c : I → ℕ) (hc : Function.Injective c)
    (a : I → F) (ha : ∃ i, a i ≠ 0) (d : ℕ) (hd : ∀ i, c i ≤ d)
    (T : Finset F) : by classical exact
    (T.filter (fun t => ∑ i, a i * moment c t i = 0)).card ≤ d := by
  classical
  let p := momentPoly c a
  have hp : p ≠ 0 := by
    obtain ⟨i, hi⟩ := ha
    intro hn
    apply hi
    rw [← coeff_momentPoly c hc a i]
    exact congrArg (fun q : F[X] => q.coeff (c i)) hn
  have hdeg : p.natDegree ≤ d := by
    unfold p momentPoly
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact (Polynomial.natDegree_monomial_le _).trans (hd i)
  refine (Polynomial.card_le_degree_of_subset_roots (p := p) ?_).trans hdeg
  intro t ht
  have hmem : ∑ i, a i * moment c t i = 0 := (Finset.mem_filter.mp (Finset.mem_def.mpr ht)).2
  apply (Polynomial.mem_roots hp).mpr
  simpa [Polynomial.IsRoot, p, momentPoly, moment, Polynomial.eval_finset_sum,
    Polynomial.eval_monomial] using hmem



def Bits : ℕ → Type
  | 0 => Unit
  | q+1 => Bool × Bits q

instance bitsFintype : (q : ℕ) → Fintype (Bits q)
  | 0 => inferInstanceAs (Fintype Unit)
  | q+1 => @instFintypeProd Bool (Bits q) inferInstance (bitsFintype q)

instance bitsDecidableEq : (q : ℕ) → DecidableEq (Bits q)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | q+1 => @instDecidableEqProd Bool (Bits q) inferInstance (bitsDecidableEq q)

def code : (q : ℕ) → Bits q → ℕ
  | 0, _ => 0
  | q+1, (false, a) => code q a
  | q+1, (true, a) => 2^q + code q a

theorem cardinal_bits (q : ℕ) : Fintype.card (Bits q) = 2^q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change Fintype.card (Bool × Bits q) = 2^(q+1)
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ, Nat.mul_comm]

theorem code_lt (q : ℕ) (a : Bits q) : code q a < 2^q := by
  induction q with
  | zero => simp [code]
  | succ q ih =>
    change Bool × Bits q at a
    obtain ⟨e, a⟩ := a
    have hb := ih a
    cases e <;> simp only [code, pow_succ] <;> omega

theorem code_injective (q : ℕ) : Function.Injective (code q) := by
  induction q with
  | zero =>
    intro a b _
    exact Subsingleton.elim (α := Unit) a b
  | succ q ih =>
    intro a b h
    change Bool × Bits q at a b
    obtain ⟨e, a⟩ := a
    obtain ⟨c, d⟩ := b
    have ha := code_lt q a
    have hd := code_lt q d
    cases e <;> cases c <;> simp only [code] at h
    · rw [ih h]
    · omega
    · omega
    · rw [ih (Nat.add_left_cancel h)]

universe u

def Factors (F : Type u) : ℕ → Type u
  | 0 => PUnit
  | q+1 => (Bool → F) × Factors F q

def prodVec {F : Type*} [Monoid F] : (q : ℕ) → Factors F q → Bits q → F
  | 0, _, _ => 1
  | q+1, (v, r), (b, a) => v b * prodVec q r a

def powers {F : Type*} [Monoid F] : (q : ℕ) → F → Factors F q
  | 0, _ => PUnit.unit
  | q+1, t => ((fun b => match b with | true => t^(2^q : ℕ) | false => 1), powers q t)

theorem product_moment {F : Type*} [Field F] (q : ℕ) (t : F) (i : Bits q) :
    prodVec q (powers q t) i = moment (code q) t i := by
  induction q with
  | zero => simp [prodVec, code, moment]
  | succ q ih =>
    change Bool × Bits q at i
    obtain ⟨b, i⟩ := i
    have he : prodVec q (powers q t) i = t ^ code q i := ih i
    cases b <;> simp [prodVec, powers, code, moment, he, pow_add]


end RelativeProbe
