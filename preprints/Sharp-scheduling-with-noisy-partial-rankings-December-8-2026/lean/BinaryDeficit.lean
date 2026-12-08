import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open Finset
open scoped BigOperators
namespace RankTransfer.NoisyOrdinal

-- One bit per job: true means below the threshold.
def C (b : ℕ → Bool) (n : ℕ) : ℕ := ∑ j ∈ range n, if b j then 1 else 0

lemma C_succ (b : ℕ → Bool) (n : ℕ) : C b (n+1) = C b n + (if b n then 1 else 0) := by
  exact sum_range_succ _ _

lemma C_le (b : ℕ → Bool) (n : ℕ) : C b n≤n := by
  induction n with
  | zero => simp [C]
  | succ n ih =>
    rw [C_succ]
    split_ifs <;> omega

lemma C_mono (b : ℕ → Bool) : Monotone (C b) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [C_succ]
  omega

def D (b : ℕ → Bool) (total d : ℕ) := min d total - C b d

def binInv (b : ℕ → Bool) (n : ℕ) : ℕ :=
  ∑ j ∈ range n, if b j then j-C b j else 0

lemma binInv_succ (b : ℕ → Bool) (n : ℕ) :
    binInv b (n+1) = binInv b n + (if b n then n-C b n else 0) :=
  sum_range_succ _ _

lemma D_succ_total (b : ℕ → Bool) {n d : ℕ} (h : d≤n) :
    D b (C b n+1) d = D b (C b n) d + (if C b n<d then 1 else 0) := by
  unfold D
  have h1 := C_mono b h
  have h2 := C_le b d
  split_ifs <;> omega

lemma count_deficit {n L : ℕ} (h : L≤n) :
    (∑ d ∈ range (n+1), if L<d then (1:ℕ) else 0) = n-L := by
  rw [←sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  let f := fun i : ℕ => L+1+i
  have he : ((range (n-L)).map (⟨f,by intro i j hij; dsimp [f] at hij; omega⟩ : ℕ ↪ ℕ)) =
      (range (n+1)).filter (fun d => L<d) := by
    ext i
    simp only [mem_map,mem_range,mem_filter]
    constructor
    · rintro ⟨j,hj,rfl⟩
      dsimp [f]
      omega
    · rintro ⟨hi,hi2⟩
      refine ⟨i-(L+1),by omega,?_⟩
      dsimp [f]
      omega
  rw [←he,card_map,card_range]
  rfl

theorem inv_is_deficit_area (b : ℕ → Bool) (n : ℕ) :
    (∑ d ∈ range (n+1), D b (C b n) d) = binInv b n := by
  induction n with
  | zero => simp [C,D,binInv]
  | succ n ih =>
    rw [binInv_succ, C_succ, sum_range_succ]
    have hnew : D b (C b (n+1)) (n+1)=0 := by
      unfold D
      rw [min_eq_right (C_le b (n+1)),Nat.sub_self]
    rw [C_succ] at hnew
    rw [hnew,add_zero]
    cases hb : b n with
    | false => simpa [hb] using ih
    | true =>
      simp only [hb,if_true]
      have hh : (∑ d ∈ range (n+1), D b (C b n+1) d) =
          ∑ d ∈ range (n+1), (D b (C b n) d + if C b n<d then 1 else 0) := by
        apply sum_congr rfl
        intro d hd
        exact D_succ_total b (Nat.le_of_lt_succ (mem_range.mp hd))
      rw [hh,sum_add_distrib,ih,count_deficit (C_le b n)]

#print axioms inv_is_deficit_area
end RankTransfer.NoisyOrdinal
