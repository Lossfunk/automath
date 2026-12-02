import MixedLower

open scoped BigOperators
namespace ObliviousChores
variable {D : Type*} [Fintype D] [DecidableEq D]

def hits (select : List D → D) : (n : ℕ) → List D → Input D n → ℕ
  | 0, _, _ => 0
  | n+1, h, a => (if a.1=select h then 1 else 0)+hits select n (a.1::h) a.2

def tolerance (N : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, 0 => (N-1)*tolerance N n 0
  | n+1, r+1 => (N-1)*tolerance N n (r+1) + tolerance N n r

theorem count_tolerated (select : List D → D) (n : ℕ) (h : List D) (r : ℕ) :
    (∑ a : Input D n, if hits select n h a ≤ r then 1 else 0) =
      tolerance (Fintype.card D) n r := by
  classical
  induction n generalizing h r with
  | zero => simp [Input,hits,tolerance]
  | succ n ih =>
    change (∑ a : D × Input D n,
      if (if a.1=select h then 1 else 0)+hits select n (a.1::h) a.2≤r then 1 else 0) = _
    rw [Fintype.sum_prod_type,← Finset.sum_erase_add _ _ (Finset.mem_univ (select h))]
    have eq₀ : (∑ d ∈ Finset.univ.erase (select h), ∑ a : Input D n,
        if (if d=select h then 1 else 0)+hits select n (d::h) a≤r then 1 else 0) =
        (Fintype.card D-1)*tolerance (Fintype.card D) n r := by
      calc
        _ = ∑ d ∈ Finset.univ.erase (select h), tolerance (Fintype.card D) n r := by
          apply Finset.sum_congr rfl
          intro d hd
          simpa only [if_neg (Finset.ne_of_mem_erase hd),zero_add] using ih (d::h) r
        _ = _ := by simp [Finset.card_erase_of_mem,Finset.mem_univ,nsmul_eq_mul]
    rw [eq₀]
    simp only [if_pos rfl]
    cases r with
    | zero => simp [tolerance]
    | succ r =>
      have hh (j : ℕ) : 1+j≤r+1 ↔ j≤r := by omega
      simp only [if_true,hh,ih,tolerance]

theorem tolerance_zero (N n : ℕ) : tolerance N n 0 = (N-1)^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tolerance,ih,pow_succ,mul_comm]

end ObliviousChores
#print axioms ObliviousChores.count_tolerated
