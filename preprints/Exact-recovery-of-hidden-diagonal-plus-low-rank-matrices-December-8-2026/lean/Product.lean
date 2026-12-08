import Algorithm

open scoped BigOperators
open Matrix
namespace CommProbe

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

theorem trajectory_is_product {F : Type*} [Field F] (q m : ℕ) (β t : F) (b : Fin m)
    (i : Bits q) :
    trajectory (code q) (moment (code q) β) m t i b =
      prodVec q (powers q (β^b.val * t)) i := by
  rw [product_moment]
  simp only [trajectory, Matrix.of_apply, moment, mul_pow, ← pow_mul]
  rw [Nat.mul_comm (code q i) b.val]

theorem exact_binary_recovery {F : Type*} [Field F] (q r : ℕ)
    (A : Matrix (Bits q) (Bits q) F) (hA : Aᵀ = A)
    (d : Bits q → F) (U : Matrix (Bits q) (Fin r) F) (V : Matrix (Fin r) (Bits q) F)
    (hrep : A = diagonal d + U*V)
    (β : F) (hβ : Function.Injective (moment (code q) β))
    (T : Finset F) (hzero : 0 ∉ T) : by classical exact
    (T.filter (fun t => recover (code q) (moment (code q) β) t
      (A * trajectory (code q) (moment (code q) β) (2*r+1) t) ≠ A)).card ≤
      (2*r)*(2^q-1) := by
  classical
  refine recovery_bad_seeds A hA (code q) (code_injective q) _ hβ (2*r) (2^q-1)
    (fun i => Nat.le_sub_one_of_lt (code_lt q i)) ?_ T hzero
  rw [hrep]
  simpa using image_dim_le d (moment (code q) β) U V

#print axioms trajectory_is_product
#print axioms exact_binary_recovery
end CommProbe
