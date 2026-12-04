import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Basic

open scoped BigOperators
namespace TiedRanks

abbrev Table := ℤ → ℤ → ℕ
def step (w : ℤ) (F : Table) : Table :=
  fun k s => F k s + F (k-1) (s-w)

def rows (w : ℤ) : ℕ → Table → Table
  | 0, F => F
  | m+1, F => step w (rows w m F)

def grouped (w : ℤ) (m : ℕ) (F : Table) (k s : ℤ) : ℕ :=
  ∑ j ∈ Finset.range (m+1), m.choose j * F (k-j) (s-j*w)

/-- A run of m identical rank scores can be processed in one binomial step. -/
theorem rows_grouped (w : ℤ) (m : ℕ) (F : Table) (k s : ℤ) :
    rows w m F k s = grouped w m F k s := by
  induction m generalizing k s with
  | zero => simp [rows, grouped]
  | succ m ih =>
    simp only [rows, step, ih, grouped]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Int.natCast_zero, sub_zero, zero_mul, one_mul]
    conv_lhs => lhs; rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Int.natCast_zero, sub_zero, zero_mul, one_mul]
    have split : (∑ x ∈ Finset.range (m + 1),
      (m+1).choose (x+1) * F (k - ↑(x+1 : ℕ)) (s - ↑(x+1 : ℕ) * w))
        = (∑ x ∈ Finset.range (m + 1),
          m.choose x * F (k - 1 - x) (s - w - x*w)) +
          ∑ x ∈ Finset.range (m + 1),
          m.choose (x+1) * F (k - ↑(x+1 : ℕ)) (s - ↑(x+1 : ℕ) * w) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Nat.choose_succ_succ, Nat.add_mul]
      have hk : k - (↑(j+1 : ℕ) : ℤ) = k - 1 - j := by simp only [Nat.cast_succ]; omega
      have hs : s - (↑(j+1 : ℕ) : ℤ)*w = s - w - j*w := by simp only [Nat.cast_succ, add_mul, one_mul]; omega
      nth_rw 1 [hk, hs]
    rw [split]
    have last : (∑ x ∈ Finset.range (m+1),
        m.choose (x+1) * F (k - ↑(x+1 : ℕ)) (s - ↑(x+1 : ℕ) * w)) =
        ∑ x ∈ Finset.range m,
        m.choose (x+1) * F (k - ↑(x+1 : ℕ)) (s - ↑(x+1 : ℕ) * w) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), zero_mul, add_zero]
    rw [last]
    omega

def allocations : List ℤ → List (ℤ × ℤ)
  | [] => [(0,0)]
  | w::ws => let a := allocations ws
             a ++ a.map (fun (k,s) => (k+1,s+w))

def ordinary (ws : List ℤ) (k s : ℤ) :=
  (allocations ws).countP (fun p => decide (p.1=k ∧ p.2=s))

theorem ordinary_step (w : ℤ) (ws : List ℤ) (k s : ℤ) :
    ordinary (w::ws) k s = step w (ordinary ws) k s := by
  simp only [ordinary, allocations, List.countP_append, List.countP_map, step]
  congr 1
  apply congrArg (fun p => (allocations ws).countP p)
  funext ⟨a,b⟩
  simp only [Function.comp_apply, decide_eq_decide]
  omega

def expand : List (ℤ × ℕ) → List ℤ
  | [] => []
  | (w,m)::bs => List.replicate m w ++ expand bs

def compress : List (ℤ × ℕ) → Table
  | [] => ordinary []
  | (w,m)::bs => grouped w m (compress bs)

theorem repeat_row (w : ℤ) (m : ℕ) (ws : List ℤ) :
    ordinary (List.replicate m w ++ ws) = rows w m (ordinary ws) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext k s
    simp only [List.replicate_succ, List.cons_append, ordinary_step, ih, rows]

/-- Correct conditional allocation counts for every size and every rank sum. -/
theorem compress_exact (bs : List (ℤ × ℕ)) :
    compress bs = ordinary (expand bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨w,m⟩ := b
    simp only [compress, expand, repeat_row, ih]
    funext k s
    exact (rows_grouped w m _ k s).symm

#print axioms rows_grouped
#print axioms compress_exact
end TiedRanks

namespace TiedRanks
/-- With two blocks left, fixing the final sample size leaves a single free
    selection count. When the first score is smaller, increasing that count
    can only lower the final score. -/
theorem last_two_cutoff (a b j t s : ℤ) (h : a ≤ b) :
    s + j*a + (t-j)*b = s + t*b - j*(b-a) ∧
    s + (j+1)*a + (t-(j+1))*b ≤ s+j*a+(t-j)*b := by
  constructor
  · simp only [sub_mul, mul_sub]; omega
  · simp only [sub_mul, add_mul, one_mul]; omega

theorem inclusive_cutoffs (s a b t j obs : ℤ) (h : a < b) :
    (s+j*a+(t-j)*b ≤ obs ↔ -(-(s+t*b-obs)/(b-a)) ≤ j) ∧
    (obs ≤ s+j*a+(t-j)*b ↔ j ≤ (s+t*b-obs)/(b-a)) := by
  have hd : 0 < b-a := by omega
  rw [(last_two_cutoff a b j t s (le_of_lt h)).1]
  have lower := Int.le_ediv_iff_mul_le (a := -j) (b := -(s+t*b-obs)) hd
  have upper := Int.le_ediv_iff_mul_le (a := j) (b := s+t*b-obs) hd
  rw [Int.neg_mul] at lower
  constructor <;> omega

#print axioms inclusive_cutoffs
#print axioms last_two_cutoff
end TiedRanks
