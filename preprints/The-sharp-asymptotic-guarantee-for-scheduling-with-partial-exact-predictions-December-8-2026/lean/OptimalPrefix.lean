import Prefix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Real.Sqrt

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.Optimal

def k : ℝ := Real.sqrt 2
lemma k_nonneg : 0 ≤ k := Real.sqrt_nonneg _
lemma k_sq : k*k=2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  unfold k
  nlinarith
lemma k_lo : 41/29 < k := by
  by_contra! h
  have h' := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (by norm_num : 0≤(41/29:ℝ)) k_nonneg)
  nlinarith [k_sq]
lemma k_hi : k < 10/7 := by
  by_contra! h
  have h' := mul_nonneg (sub_nonneg.mpr h) (add_nonneg k_nonneg (by norm_num : 0≤(10/7:ℝ)))
  nlinarith [k_sq]
lemma k_one : 1 ≤ k := by linarith [k_lo]
lemma k_pos : 0 < k := by linarith [k_lo]

def shift (i : ℕ) : ℕ := 1+⌊k*i⌋₊
def optCut (m i : ℕ) := min m (shift i)
def frac (i : ℕ) : ℝ := k*i-(⌊k*i⌋₊ : ℕ)

lemma shift_ge (i : ℕ) : i+1 ≤ shift i := by
  have h : (i:ℝ) ≤ k*i := by nlinarith [k_one, Nat.cast_nonneg (α := ℝ) i]
  have hh := Nat.le_floor h
  unfold shift
  omega

lemma frac_nonneg (i : ℕ) : 0≤frac i := by
  unfold frac
  exact sub_nonneg.mpr (Nat.floor_le (mul_nonneg k_nonneg (Nat.cast_nonneg _)))

lemma two_frac (i : ℕ) : k-1≤frac i+frac (i+1) := by
  let a : ℕ := ⌊k*(i:ℝ)⌋₊
  let b : ℕ := ⌊k*((i+1:ℕ):ℝ)⌋₊
  have ha : (a:ℝ) ≤ k*i := Nat.floor_le (mul_nonneg k_nonneg (Nat.cast_nonneg _))
  have hb : (b:ℝ) ≤ k*((i+1:ℕ):ℝ) := Nat.floor_le (mul_nonneg k_nonneg (Nat.cast_nonneg _))
  change k-1 ≤ k*i-(a:ℝ)+(k*((i+1:ℕ):ℝ)-(b:ℝ))
  push_cast at *
  by_cases h : b≤a+1
  · have h' : (b:ℝ)≤(a:ℝ)+1 := by exact_mod_cast h
    linarith
  · have h' : (a:ℝ)+2≤(b:ℝ) := by exact_mod_cast (show a+2≤b by omega)
    linarith [k_hi]

lemma sum_frac (l : ℕ) : (k-1)*((l/2:ℕ):ℝ) ≤ ∑ i ∈ range l, frac i := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    rcases l with _|l
    · simp
    rcases l with _|l
    · simpa using frac_nonneg 0
    have hh : (l+1+1)/2 = l/2+1 := by omega
    rw [hh, Nat.cast_add, Nat.cast_one, sum_range_succ,sum_range_succ]
    linarith [ih l (by omega),two_frac l]

lemma sum_linear (l : ℕ) : (∑ i ∈ range l, (1+k*(i:ℝ))) =
    (l:ℝ)+k*(l:ℝ)*((l:ℝ)-1)/2 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

lemma cutoff_sum (m l : ℕ) :
    (∑ i ∈ range l, (optCut m i:ℝ)) ≤
    (l:ℝ)+k*(l:ℝ)*((l:ℝ)-1)/2-(∑ i ∈ range l, frac i) := by
  rw [← sum_linear,← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  have h : optCut m i ≤ shift i := min_le_right _ _
  have hh : (optCut m i:ℝ) ≤ (shift i:ℝ) := by exact_mod_cast h
  unfold shift frac at *
  push_cast at hh
  linarith

lemma cutoff_count {m B l : ℕ} (hl : l≤m) (hpos : 0<l) :
    k*((((range B).filter (fun i => optCut m i<l)).card:ℕ):ℝ) ≤ (l:ℝ)-1+k := by
  let S := (range B).filter (fun i => optCut m i<l)
  have hl1 : (1:ℝ)≤l := by exact_mod_cast (show 1≤l by omega)
  have hnon : 0≤((l:ℝ)-1)/k := div_nonneg (sub_nonneg.mpr hl1) k_nonneg
  have hsub : S ⊆ range (⌊((l:ℝ)-1)/k⌋₊+1) := by
    intro i hi
    have hc := (mem_filter.mp hi).2
    have ht : ⌊k*(i:ℝ)⌋₊<l-1 := by unfold optCut shift at hc; omega
    have hh := (Nat.floor_lt (show 0≤k*(i:ℝ) from mul_nonneg k_nonneg (Nat.cast_nonneg _))).mp ht
    have hl1 : ((l-1:ℕ):ℝ) = (l:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤l), Nat.cast_one]
    rw [hl1] at hh
    apply mem_range.mpr
    have hhi : (i:ℝ) ≤ ((l:ℝ)-1)/k := (le_div_iff₀ k_pos).mpr (by linarith [mul_comm k (i:ℝ)])
    have hfl := Nat.le_floor hhi
    omega
  have hc := card_le_card hsub
  rw [card_range] at hc
  have hh : (S.card:ℝ) ≤ (⌊((l:ℝ)-1)/k⌋₊ : ℕ)+1 := by exact_mod_cast hc
  have hh' := Nat.floor_le hnon
  have h := mul_le_mul_of_nonneg_left (show (S.card:ℝ) ≤ ((l:ℝ)-1)/k+1 by linarith) k_nonneg
  have he : k*(((l:ℝ)-1)/k+1) = (l:ℝ)-1+k := by field_simp [k_pos.ne']
  exact h.trans_eq he

def optCert (B l : ℕ) : ℝ :=
  (∑ i ∈ range (min B l), (optCut (B+1) i:ℝ)) -
    (if l≤B then (l:ℝ) else 0) +
      (l:ℝ)*((range B).filter (fun i => optCut (B+1) i<l)).card

lemma count_mul_bound {B l : ℕ} (hl : l≤B+1) (hpos : 0<l) :
    (l:ℝ)*((range B).filter (fun i => optCut (B+1) i<l)).card ≤
      k*(l:ℝ)*((l:ℝ)-1)/2+l := by
  have hh := cutoff_count (B := B) hl hpos
  have hg := mul_le_mul_of_nonneg_right hh (show 0≤k*(l:ℝ)/2 from div_nonneg (mul_nonneg k_nonneg (Nat.cast_nonneg _)) (by norm_num))
  have he := k_sq
  calc
    _ = (k*((((range B).filter (fun i => optCut (B+1) i<l)).card:ℕ):ℝ))*(k*(l:ℝ)/2) := by
      linear_combination -(l:ℝ)*((range B).filter (fun i => optCut (B+1) i<l)).card/2*he
    _ ≤ _ := hg
    _ = _ := by linear_combination (l:ℝ)/2*he

lemma large_frac {l : ℕ} (hl : 6≤l) :
    (3-2*k)*(l:ℝ) ≤ ∑ i ∈ range l, frac i := by
  apply le_trans _ (sum_frac l)
  have hnat : l≤2*(l/2)+1 := by omega
  have hc : (l:ℝ)≤2*((l/2:ℕ):ℝ)+1 := by exact_mod_cast hnat
  have hm := mul_nonneg (sub_nonneg.mpr k_one)
    (show 0≤((l/2:ℕ):ℝ)-((l:ℝ)-1)/2 by linarith)
  have hs : (6:ℝ)≤l := by exact_mod_cast hl
  have hg := mul_nonneg (show 0≤5*k-7 by linarith [k_lo]) (sub_nonneg.mpr hs)
  nlinarith [k_lo]

lemma prefix_large {B l : ℕ} (hl : 6≤l) (hB : l≤B) :
    optCert B l ≤ k*(l:ℝ)*((l:ℝ)-1)+(2*k-2)*(l:ℝ) := by
  unfold optCert
  rw [min_eq_right hB,if_pos hB]
  have hc := cutoff_sum (B+1) l
  have hcnt := count_mul_bound (B := B) (l := l) (by omega) (by omega)
  have hf := large_frac hl
  linarith

lemma prefix_last {B : ℕ} (hB : 1≤B) :
    optCert B (B+1) ≤ k*((B+1:ℕ):ℝ)*(((B+1:ℕ):ℝ)-1)+(2*k-2)*((B+1:ℕ):ℝ) := by
  unfold optCert
  rw [min_eq_left (by omega),if_neg (by omega),sub_zero]
  have hc := cutoff_sum (B+1) B
  have hz : 0≤∑ i ∈ range B, frac i := sum_nonneg (fun i _ => frac_nonneg i)
  have hcnt := count_mul_bound (B := B) (l := B+1) le_rfl (by omega)
  push_cast at *
  have hh : (1:ℝ)≤B := by exact_mod_cast hB
  have hpos := mul_nonneg (show 0≤3*k-4 by linarith [k_lo]) (sub_nonneg.mpr hh)
  nlinarith [k_lo]


lemma shift_0 : shift 0 = 1 := by norm_num [shift]

lemma shift_1 : shift 1 = 2 := by
  have hl : (1:ℕ) ≤ ⌊k*(1:ℝ)⌋₊ := Nat.le_floor (by norm_num; linarith [k_lo])
  have hh : ⌊k*(1:ℝ)⌋₊ < (2:ℕ) :=
    (Nat.floor_lt (mul_nonneg k_nonneg (by norm_num))).mpr (by norm_num; linarith [k_hi])
  unfold shift
  rw [Nat.cast_one]
  omega

lemma shift_2 : shift 2 = 3 := by
  have hl : (2:ℕ) ≤ ⌊k*(2:ℝ)⌋₊ := Nat.le_floor (by norm_num; linarith [k_lo])
  have hh : ⌊k*(2:ℝ)⌋₊ < (3:ℕ) :=
    (Nat.floor_lt (mul_nonneg k_nonneg (by norm_num))).mpr (by norm_num; linarith [k_hi])
  change 1+⌊k*(2:ℝ)⌋₊=3
  omega

lemma shift_3 : shift 3 = 5 := by
  have hl : (4:ℕ) ≤ ⌊k*(3:ℝ)⌋₊ := Nat.le_floor (by norm_num; linarith [k_lo])
  have hh : ⌊k*(3:ℝ)⌋₊ < (5:ℕ) :=
    (Nat.floor_lt (mul_nonneg k_nonneg (by norm_num))).mpr (by norm_num; linarith [k_hi])
  change 1+⌊k*(3:ℝ)⌋₊=5
  omega

lemma shift_4 : shift 4 = 6 := by
  have hl : (5:ℕ) ≤ ⌊k*(4:ℝ)⌋₊ := Nat.le_floor (by norm_num; linarith [k_lo])
  have hh : ⌊k*(4:ℝ)⌋₊ < (6:ℕ) :=
    (Nat.floor_lt (mul_nonneg k_nonneg (by norm_num))).mpr (by norm_num; linarith [k_hi])
  change 1+⌊k*(4:ℝ)⌋₊=6
  omega

lemma opt_small_1 {B : ℕ} (hB : 1≤B) :
    optCert B 1 ≤ k*(1:ℝ)*((1:ℝ)-1)+(2*k-2)*(1:ℝ) := by
  have hf : ((range B).filter (fun i => optCut (B+1) i<1)) = range 0 := by
    ext i
    simp only [mem_filter,mem_range]
    have he : optCut (B+1) i < 1 ↔ shift i < 1 := by unfold optCut; omega
    rw [he]
    have hg := shift_ge i
    by_cases hi : i<5
    · interval_cases i <;> simp [shift_0,shift_1,shift_2,shift_3,shift_4] <;> omega
    · omega
  have hs : (∑ i ∈ range 1, (optCut (B+1) i:ℝ)) ≤ 1 := by
    calc
      _ ≤ ∑ i ∈ range 1, (shift i:ℝ) :=
        sum_le_sum (fun i _ => by exact_mod_cast (min_le_right (B+1) (shift i)))
      _ = _ := by norm_num [sum_range_succ,shift_0,shift_1,shift_2,shift_3,shift_4]
  unfold optCert
  rw [min_eq_right hB,if_pos hB,hf,card_range]
  norm_num at *
  have hreal : (optCut (B+1) 0:ℝ) ≤ 1 := by exact_mod_cast hs
  linarith [k_lo]

lemma opt_small_2 {B : ℕ} (hB : 2≤B) :
    optCert B 2 ≤ k*(2:ℝ)*((2:ℝ)-1)+(2*k-2)*(2:ℝ) := by
  have hf : ((range B).filter (fun i => optCut (B+1) i<2)) = range 1 := by
    ext i
    simp only [mem_filter,mem_range]
    have he : optCut (B+1) i < 2 ↔ shift i < 2 := by unfold optCut; omega
    rw [he]
    have hg := shift_ge i
    by_cases hi : i<5
    · interval_cases i <;> simp [shift_0,shift_1,shift_2,shift_3,shift_4] <;> omega
    · omega
  have hs : (∑ i ∈ range 2, (optCut (B+1) i:ℝ)) ≤ 3 := by
    calc
      _ ≤ ∑ i ∈ range 2, (shift i:ℝ) :=
        sum_le_sum (fun i _ => by exact_mod_cast (min_le_right (B+1) (shift i)))
      _ = _ := by norm_num [sum_range_succ,shift_0,shift_1,shift_2,shift_3,shift_4]
  unfold optCert
  rw [min_eq_right hB,if_pos hB,hf,card_range]
  norm_num at *
  linarith [k_lo]

lemma opt_small_3 {B : ℕ} (hB : 3≤B) :
    optCert B 3 ≤ k*(3:ℝ)*((3:ℝ)-1)+(2*k-2)*(3:ℝ) := by
  have hf : ((range B).filter (fun i => optCut (B+1) i<3)) = range 2 := by
    ext i
    simp only [mem_filter,mem_range]
    have he : optCut (B+1) i < 3 ↔ shift i < 3 := by unfold optCut; omega
    rw [he]
    have hg := shift_ge i
    by_cases hi : i<5
    · interval_cases i <;> simp [shift_0,shift_1,shift_2,shift_3,shift_4] <;> omega
    · omega
  have hs : (∑ i ∈ range 3, (optCut (B+1) i:ℝ)) ≤ 6 := by
    calc
      _ ≤ ∑ i ∈ range 3, (shift i:ℝ) :=
        sum_le_sum (fun i _ => by exact_mod_cast (min_le_right (B+1) (shift i)))
      _ = _ := by norm_num [sum_range_succ,shift_0,shift_1,shift_2,shift_3,shift_4]
  unfold optCert
  rw [min_eq_right hB,if_pos hB,hf,card_range]
  norm_num at *
  linarith [k_lo]

lemma opt_small_4 {B : ℕ} (hB : 4≤B) :
    optCert B 4 ≤ k*(4:ℝ)*((4:ℝ)-1)+(2*k-2)*(4:ℝ) := by
  have hf : ((range B).filter (fun i => optCut (B+1) i<4)) = range 3 := by
    ext i
    simp only [mem_filter,mem_range]
    have he : optCut (B+1) i < 4 ↔ shift i < 4 := by unfold optCut; omega
    rw [he]
    have hg := shift_ge i
    by_cases hi : i<5
    · interval_cases i <;> simp [shift_0,shift_1,shift_2,shift_3,shift_4] <;> omega
    · omega
  have hs : (∑ i ∈ range 4, (optCut (B+1) i:ℝ)) ≤ 11 := by
    calc
      _ ≤ ∑ i ∈ range 4, (shift i:ℝ) :=
        sum_le_sum (fun i _ => by exact_mod_cast (min_le_right (B+1) (shift i)))
      _ = _ := by norm_num [sum_range_succ,shift_0,shift_1,shift_2,shift_3,shift_4]
  unfold optCert
  rw [min_eq_right hB,if_pos hB,hf,card_range]
  norm_num at *
  linarith [k_lo]

lemma opt_small_5 {B : ℕ} (hB : 5≤B) :
    optCert B 5 ≤ k*(5:ℝ)*((5:ℝ)-1)+(2*k-2)*(5:ℝ) := by
  have hf : ((range B).filter (fun i => optCut (B+1) i<5)) = range 3 := by
    ext i
    simp only [mem_filter,mem_range]
    have he : optCut (B+1) i < 5 ↔ shift i < 5 := by unfold optCut; omega
    rw [he]
    have hg := shift_ge i
    by_cases hi : i<5
    · interval_cases i <;> simp [shift_0,shift_1,shift_2,shift_3,shift_4] <;> omega
    · omega
  have hs : (∑ i ∈ range 5, (optCut (B+1) i:ℝ)) ≤ 17 := by
    calc
      _ ≤ ∑ i ∈ range 5, (shift i:ℝ) :=
        sum_le_sum (fun i _ => by exact_mod_cast (min_le_right (B+1) (shift i)))
      _ = _ := by norm_num [sum_range_succ,shift_0,shift_1,shift_2,shift_3,shift_4]
  unfold optCert
  rw [min_eq_right hB,if_pos hB,hf,card_range]
  norm_num at *
  linarith [k_lo]

theorem opt_prefix_bound {B l : ℕ} (h : l ≤ B+1) :
    optCert B l ≤ k*(l:ℝ)*((l:ℝ)-1)+(2*k-2)*(l:ℝ) := by
  by_cases h0 : l=0
  · simp [h0,optCert]
  by_cases hsmall : l≤B
  · by_cases hl : 6≤l
    · exact prefix_large hl hsmall
    · have hlt : l≤5 := by omega
      interval_cases l
      · contradiction
      · simpa only [Nat.cast_ofNat,Nat.cast_one] using opt_small_1 hsmall
      · simpa only [Nat.cast_ofNat,Nat.cast_one] using opt_small_2 hsmall
      · simpa only [Nat.cast_ofNat,Nat.cast_one] using opt_small_3 hsmall
      · simpa only [Nat.cast_ofNat,Nat.cast_one] using opt_small_4 hsmall
      · simpa only [Nat.cast_ofNat,Nat.cast_one] using opt_small_5 hsmall
  · have he : l=B+1 := by omega
    rw [he]
    by_cases hh : 1≤B
    · exact prefix_last hh
    · have hB : B=0 := by omega
      subst B
      simp [optCert]
      linarith [k_one]

#print axioms opt_prefix_bound
#print axioms sum_frac
#print axioms cutoff_sum
#print axioms cutoff_count
end RankTransfer.Optimal
