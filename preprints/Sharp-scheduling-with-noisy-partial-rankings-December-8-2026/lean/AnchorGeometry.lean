import OrdinalOnline
import ActualClock

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.NoisyOrdinal
open RankTransfer.Optimal RankTransfer.Ordinal

abbrev descCut := rawCut false
def slot (B i : ℕ) := B+1-descCut (B-1-i)

lemma shift_step_lower (i : ℕ) : shift i+1≤shift (i+1) := by
  let a : ℕ := ⌊k*(i:ℝ)⌋₊
  have ha : (a:ℝ)≤k*i := Nat.floor_le (mul_nonneg k_nonneg (Nat.cast_nonneg _))
  have h : ((a+1:ℕ):ℝ)≤k*((i+1:ℕ):ℝ) := by push_cast; linarith [k_one]
  have hf := Nat.le_floor h
  unfold shift
  change 1+a+1≤1+⌊k*((i+1:ℕ):ℝ)⌋₊
  omega

lemma shift_step_upper (i : ℕ) : shift (i+1)≤shift i+2 := by
  let a : ℕ := ⌊k*(i:ℝ)⌋₊
  let b : ℕ := ⌊k*((i+1:ℕ):ℝ)⌋₊
  have ha : k*(i:ℝ)<(a:ℝ)+1 := Nat.lt_floor_add_one _
  have hb : (b:ℝ)≤k*((i+1:ℕ):ℝ) := Nat.floor_le (mul_nonneg k_nonneg (Nat.cast_nonneg _))
  have hh : (b:ℝ)<(a:ℝ)+3 := by push_cast at hb; linarith [k_hi]
  have hnat : b<a+3 := by exact_mod_cast hh
  unfold shift
  change 1+b≤1+a+2
  omega

lemma cut_step_lower (i : ℕ) : descCut i+1≤descCut (i+1) := by
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | i+3 =>
    change sNat (i+3)+1≤sNat (i+3+1)
    rw [sNat_eq,sNat_eq]
    exact shift_step_lower _

lemma cut_step_upper (i : ℕ) : descCut (i+1)≤descCut i+2 := by
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | i+3 =>
    change sNat (i+3+1)≤sNat (i+3)+2
    rw [sNat_eq,sNat_eq]
    exact shift_step_upper _

lemma cut_separation {i j : ℕ} (h : i≤j) : descCut i+(j-i)≤descCut j := by
  obtain ⟨d,rfl⟩ : ∃ d, j=i+d := ⟨j-i,by omega⟩
  have he : i+d-i=d := by omega
  rw [he]
  clear h he
  induction d with
  | zero => simp
  | succ d ih =>
    have hh := cut_step_lower (i+d)
    rw [show i+(d+1)=(i+d)+1 by omega]
    omega

lemma cut_large_gap (i : ℕ) : descCut i≤6*(descCut i-(i+1)) := by
  by_cases h : i<6
  · interval_cases i <;> decide
  · have hiN : 6 ≤ i := by omega
    have hi : (6:ℝ) ≤ i := by exact_mod_cast hiN
    have hs : k*(i:ℝ)≤(descCut i:ℝ) := by
      have he : descCut i=sNat i := by
        match i with
        | 0 => omega
        | 1 => omega
        | 2 => omega
        | i+3 => rfl
      rw [he,sNat_eq]
      unfold shift
      push_cast
      linarith [Nat.lt_floor_add_one (k*(i:ℝ))]
    have hd := cut_is_prior false i (Or.inl rfl)
    have hu := mul_nonneg (show 0≤5*k-6 by linarith [k_lo]) (sub_nonneg.mpr hi)
    have hh : (descCut i:ℝ)≤6*((descCut i:ℝ)-(i+1)) := by nlinarith [k_lo]
    rw [←Nat.cast_one (R := ℝ),←Nat.cast_add,
      ←Nat.cast_sub (Nat.le_of_lt hd)] at hh
    exact_mod_cast hh

lemma slot_step {B i j : ℕ} (hij : i≤j) (hj : j<B)
    (hi : 0<slot B i) : slot B i+(j-i)≤slot B j := by
  have hc := cut_separation (i := B-1-j) (j := B-1-i) (by omega)
  unfold slot at *
  omega

lemma slot_geometry {B i : ℕ} (hi : i<B) :
    slot B i ≤ i ∧ (0 < slot B i → B+1-slot B i ≤ 6*(i+1-slot B i)) := by
  have hd := cut_is_prior false (B-1-i) (Or.inl rfl)
  have hg := cut_large_gap (B-1-i)
  change B-1-i+1 < descCut (B-1-i) at hd
  unfold slot
  constructor
  · omega
  · intro hp
    omega

#print axioms slot_geometry
#print axioms slot_step
end RankTransfer.NoisyOrdinal
