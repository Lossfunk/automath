import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Gadget

open scoped BigOperators
namespace ObliviousChores

universe u
def Input (D : Type u) : ℕ → Type u
  | 0 => PUnit
  | n+1 => D × Input D n

instance inputFintype (D : Type*) [Fintype D] (n : ℕ) : Fintype (Input D n) := by
  induction n with
  | zero => exact PUnit.fintype
  | succ n ih =>
    change Fintype (D × Input D n)
    letI := ih
    infer_instance

theorem cardInput (D : Type*) [Fintype D] (n : ℕ) :
    Fintype.card (Input D n) = (Fintype.card D)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (D × Input D n) = (Fintype.card D)^(n+1)
    rw [Fintype.card_prod,ih,pow_succ,mul_comm]

variable {D : Type*} [Fintype D]
def passes (ok : List D → D → Bool) : (n : ℕ) → List D → Input D n → Bool
  | 0, _, _ => true
  | n+1, h, a => ok h a.1 && passes ok n (a.1::h) a.2

def success (ok : List D → D → Bool) (n : ℕ) (h : List D) : ℕ :=
  ∑ a : Input D n, if passes ok n h a then 1 else 0

theorem success_succ (ok : List D → D → Bool) (n : ℕ) (h : List D) :
    success ok (n+1) h = ∑ d : D, if ok h d then success ok n (d::h) else 0 := by
  unfold success
  change (∑ a : D × Input D n, if ok h a.1 && passes ok n (a.1::h) a.2 then 1 else 0) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  cases h₀ : ok h d <;> simp [h₀]

theorem success_le (ok : List D → D → Bool) (blocked : ∀ h, ∃ d, ok h d = false)
    (n : ℕ) (h : List D) :
    success ok n h ≤ (Fintype.card D-1)^n := by
  classical
  induction n generalizing h with
  | zero => simp [success,passes,Input]
  | succ n ih =>
    rw [success_succ,pow_succ]
    obtain ⟨a,ha⟩ := blocked h
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    simp only [ha,Bool.false_eq_true,if_false,add_zero]
    calc
      _ ≤ ∑ d ∈ Finset.univ.erase a, (Fintype.card D-1)^n := by
        apply Finset.sum_le_sum
        intro d _
        by_cases hd : ok h d
        · simpa [hd] using ih (d::h)
        · simp [hd]
      _ = _ := by simp [Finset.card_erase_of_mem,Finset.mem_univ,nsmul_eq_mul,mul_comm]

theorem success_frac_bound (ok : List D → D → Bool) (blocked : ∀ h, ∃ d, ok h d=false)
    (n : ℕ) (h : List D) :
    (success ok n h : ℝ) ≤ ((Fintype.card D:ℝ)-1)^n := by
  have hpos : 0<Fintype.card D := Fintype.card_pos_iff.mpr (by obtain ⟨d,_⟩ := blocked h; exact ⟨d⟩)
  have hh : (success ok n h : ℝ) ≤ (((Fintype.card D-1)^n : ℕ) : ℝ) :=
    Nat.cast_le.mpr (success_le ok blocked n h)
  simpa [Nat.cast_sub (by omega : 1≤Fintype.card D)] using hh

end ObliviousChores
#print axioms ObliviousChores.success_le
