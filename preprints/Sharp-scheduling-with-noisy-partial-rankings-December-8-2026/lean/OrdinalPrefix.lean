import OptimalPrefix
import Mathlib.Data.Nat.Sqrt

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.Ordinal
open RankTransfer.Optimal

def sNat (i : ℕ) := 1 + Nat.sqrt (2*i*i)
def baseRow (l i : ℕ) := sNat i - 1 + (if sNat i < l then l else 0)
def basePrefix (l : ℕ) := ∑ i ∈ range l, baseRow l i
def rawCut (rr : Bool) (i : ℕ) : ℕ :=
  match i with
  | 0 => if rr then 1 else 2
  | 1 => 3
  | 2 => 4
  | i+3 => sNat (i+3)
def rawRow (rr : Bool) (l i : ℕ) : ℕ :=
  rawCut rr i - 1 + (if rawCut rr i < l then l else 0)
def extra (l : ℕ) := min l 3 - 1
def prefix16 (l : ℕ) :=
  (∑ i ∈ range l, (3*rawRow true l i+13*rawRow false l i))+3*extra l

lemma sNat_eq (i : ℕ) : sNat i = shift i := by
  unfold sNat shift
  congr 1
  symm
  apply Nat.eq_sqrt.mpr
  constructor
  · have h : (↑⌊k*(i:ℝ)⌋₊ : ℝ) ≤ k*i :=
      Nat.floor_le (mul_nonneg k_nonneg (Nat.cast_nonneg i))
    have h2 := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (mul_nonneg k_nonneg (Nat.cast_nonneg i)) (Nat.cast_nonneg (α := ℝ) ⌊k*(i:ℝ)⌋₊))
    have hi : (k*(i:ℝ))*(k*(i:ℝ)) = 2*i*i := by
      linear_combination ((i:ℝ)*(i:ℝ))*k_sq
    exact_mod_cast (show (↑⌊k*(i:ℝ)⌋₊ : ℝ)*↑⌊k*(i:ℝ)⌋₊ ≤ 2*i*i by nlinarith)
  · have h := Nat.lt_floor_add_one (k*(i:ℝ))
    have h2 := mul_pos (sub_pos.mpr h)
      (show 0 < (↑⌊k*(i:ℝ)⌋₊ : ℝ)+1 + k*i by
        have hz : 0≤k*i := mul_nonneg k_nonneg (Nat.cast_nonneg i)
        linarith [Nat.cast_nonneg (α := ℝ) ⌊k*(i:ℝ)⌋₊])
    have hi : (k*(i:ℝ))*(k*(i:ℝ)) = 2*i*i := by
      linear_combination ((i:ℝ)*(i:ℝ))*k_sq
    have hz : (2*(i:ℝ))*i < (↑⌊k*(i:ℝ)⌋₊+1)*(↑⌊k*(i:ℝ)⌋₊+1) := by nlinarith
    exact_mod_cast hz

lemma prefix16_large_eq {l : ℕ} (hl : 5 ≤ l) :
    prefix16 l = 16*basePrefix l+51 := by
  obtain ⟨j,rfl⟩ : ∃ j, l=3+j := ⟨l-3, by omega⟩
  unfold prefix16 basePrefix
  rw [sum_range_add, sum_range_add]
  have he : extra (3+j) = 2 := by unfold extra; omega
  have ht : (∑ i ∈ range j, (3*rawRow true (3+j) (3+i)+13*rawRow false (3+j) (3+i))) =
       16*∑ i ∈ range j, baseRow (3+j) (3+i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [Nat.add_comm 3 i]
    simp only [rawRow, rawCut, baseRow]
    omega
  rw [he,ht]
  have h1 : 1 < 3+j := by omega
  have h2 : 2 < 3+j := by omega
  have h3 : 3 < 3+j := by omega
  have h4 : 4 < 3+j := by omega
  simp only [sum_range_succ, sum_range_zero, zero_add]
  unfold rawRow baseRow
  norm_num [rawCut,sNat,show Nat.sqrt 2=1 by decide,show Nat.sqrt 8=2 by decide,h1,h2,h3,h4]
  omega

lemma k_tight : (1393:ℝ)/985 ≤ k := by
  by_contra! hh
  have hh' := mul_pos (sub_pos.mpr hh) (show 0 < (1393:ℝ)/985+k by linarith [k_nonneg])
  nlinarith [k_sq]

def rows (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => rows l n + (3*rawRow true l n+13*rawRow false l n)

lemma rows_eq (l n : ℕ) : rows l n = ∑ i ∈ range n, (3*rawRow true l i+13*rawRow false l i) := by
  induction n with
  | zero => simp [rows]
  | succ n ih => rw [rows,sum_range_succ,ih]

private def tableClaim (l : ℕ) :=
    985*(rows l l+3*extra l+32*l) ≤ 16*1393*l*(l+1)
private lemma tiny0 : tableClaim 0 := by unfold tableClaim; decide +kernel
private lemma tiny1 : tableClaim 1 := by unfold tableClaim; decide +kernel
private lemma tiny2 : tableClaim 2 := by unfold tableClaim; decide +kernel
private lemma tiny3 : tableClaim 3 := by unfold tableClaim; decide +kernel
private lemma tiny4 : tableClaim 4 := by unfold tableClaim; decide +kernel
private lemma tiny5 : tableClaim 5 := by unfold tableClaim; decide +kernel
private lemma tiny6 : tableClaim 6 := by unfold tableClaim; decide +kernel
private lemma tiny7 : tableClaim 7 := by unfold tableClaim; decide +kernel
private lemma tiny8 : tableClaim 8 := by unfold tableClaim; decide +kernel
private lemma tiny9 : tableClaim 9 := by unfold tableClaim; decide +kernel
private lemma tiny10 : tableClaim 10 := by unfold tableClaim; decide +kernel
private lemma tiny11 : tableClaim 11 := by unfold tableClaim; decide +kernel
private lemma tiny12 : tableClaim 12 := by unfold tableClaim; decide +kernel
private lemma tiny_table (l : ℕ) (hl : l<13) : tableClaim l := by
  interval_cases l
  · exact tiny0
  · exact tiny1
  · exact tiny2
  · exact tiny3
  · exact tiny4
  · exact tiny5
  · exact tiny6
  · exact tiny7
  · exact tiny8
  · exact tiny9
  · exact tiny10
  · exact tiny11
  · exact tiny12

private lemma small_table (l : ℕ) (hl : l<13) :
    985*(prefix16 l+32*l) ≤ 16*1393*l*(l+1) := by
  simpa only [tableClaim,rows_eq,prefix16] using tiny_table l hl

lemma base_eq_sum {l : ℕ} :
    (basePrefix l : ℝ) =
      (∑ i ∈ range l, (sNat i:ℝ)) - l +
      (l:ℝ)*(((range l).filter (fun i => sNat i<l)).card:ℕ) := by
  unfold basePrefix
  push_cast
  simp only [baseRow]
  push_cast [show ∀ i, 1≤sNat i by intro i; unfold sNat; omega]
  rw [sum_add_distrib,sum_sub_distrib,← sum_filter]
  simp [mul_comm]

lemma frac_tail (a l : ℕ) : (k-1)*((l/2:ℕ):ℝ) ≤ ∑ i ∈ range l, frac (a+i) := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    rcases l with _|l
    · simp
    rcases l with _|l
    · simpa using frac_nonneg a
    have hh : (l+1+1)/2 = l/2+1 := by omega
    rw [hh, Nat.cast_add, Nat.cast_one, sum_range_succ,sum_range_succ]
    have h := two_frac (a+l)
    rw [Nat.add_assoc] at h
    linarith [ih l (by omega)]

lemma frac_init : (∑ i ∈ range 13, frac i) = 78*k-104 := by
  have he (i : ℕ) : frac i = k*i-(Nat.sqrt (2*i*i):ℝ) := by
    unfold frac
    congr 2
    have h := sNat_eq i
    unfold sNat shift at h
    omega
  simp only [sum_range_succ, sum_range_zero, he]
  norm_num [show Nat.sqrt 0 = 0 by decide, show Nat.sqrt 2 = 1 by decide, show Nat.sqrt 8 = 2 by decide, show Nat.sqrt 18 = 4 by decide, show Nat.sqrt 32 = 5 by decide, show Nat.sqrt 50 = 7 by decide, show Nat.sqrt 72 = 8 by decide, show Nat.sqrt 98 = 9 by decide, show Nat.sqrt 128 = 11 by decide, show Nat.sqrt 162 = 12 by decide, show Nat.sqrt 200 = 14 by decide, show Nat.sqrt 242 = 15 by decide, show Nat.sqrt 288 = 16 by decide]
  ring

lemma frac_extra {l : ℕ} (hl : 13≤l) :
    (3-2*k)*(l:ℝ)+51/16 ≤ ∑ i ∈ range l, frac i := by
  obtain ⟨j,rfl⟩ : ∃ j, l=13+j := ⟨l-13, by omega⟩
  rw [sum_range_add,frac_init]
  have ht := frac_tail 13 j
  have hnat : j≤2*(j/2)+1 := by omega
  have hc : (j:ℝ)≤2*((j/2:ℕ):ℝ)+1 := by exact_mod_cast hnat
  have hm := mul_nonneg (sub_nonneg.mpr k_one)
    (show 0≤((j/2:ℕ):ℝ)-((j:ℝ)-1)/2 by linarith)
  have hg := mul_nonneg (show 0≤5*k-7 by linarith [k_lo]) (Nat.cast_nonneg (α:=ℝ) j)
  push_cast
  nlinarith [k_lo]

theorem ordinal_prefix (l : ℕ) :
    (prefix16 l:ℝ)/16 ≤ k*(l:ℝ)*((l:ℝ)-1)+(2*k-2)*(l:ℝ) := by
  by_cases hl : l<13
  · have hi := small_table l hl
    have hi' : (985:ℝ)*((prefix16 l:ℝ)+32*l) ≤ 16*1393*l*(l+1) := by exact_mod_cast hi
    have hh := mul_nonneg (sub_nonneg.mpr k_tight) (show 0≤(l:ℝ)*(l+1) by positivity)
    nlinarith
  · rw [prefix16_large_eq (by omega), Nat.cast_add,Nat.cast_mul]
    norm_num
    have hc : (∑ i ∈ range l, (sNat i:ℝ)) =
        (l:ℝ)+k*(l:ℝ)*((l:ℝ)-1)/2-(∑ i ∈ range l, frac i) := by
      rw [←sum_linear,←sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      rw [sNat_eq]
      unfold shift frac
      push_cast
      ring
    have hcount := count_mul_bound (B := l) (show l≤l+1 by omega) (show 0<l by omega)
    have hfilter : ((range l).filter (fun i => optCut (l+1) i<l)) =
      ((range l).filter (fun i => sNat i<l)) := by
      ext i
      simp [sNat_eq,optCut,min_lt_iff,show ¬ l+1<l by omega]
    rw [hfilter] at hcount
    rw [base_eq_sum,hc]
    linarith [frac_extra (by omega : 13≤l)]
    
#print axioms ordinal_prefix
end RankTransfer.Ordinal
