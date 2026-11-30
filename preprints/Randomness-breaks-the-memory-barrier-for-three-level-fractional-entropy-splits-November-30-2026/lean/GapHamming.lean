import Gain
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.InformationTheory.Hamming

namespace FractionalSplits.Randomized
open FractionalSplits
open Real
open scoped BigOperators
noncomputable section
open Classical
variable (d : ℕ)

abbrev Bits (d : ℕ) := Fin (2*d) → Bool
abbrev Labels (d : ℕ) := (Fin (2*d) × Bool) ⊕ (Fin (1*d) ⊕ (Fin (2*d) ⊕ Fin (1*d)))

def indicator (x y : Bool) : ℕ := if x=y then 1 else 0
def block0 (x : Bits d) (y : Labels d) : ℕ :=
  match y with
  | .inl (i,b) => indicator (x i) b
  | .inr (.inr (.inr _)) => 1
  | _ => 0
def block1 (x : Bits d) (y : Labels d) : ℕ :=
  match y with
  | .inl (i,b) => indicator (x i) b
  | .inr (.inl _) => 1
  | _ => 0
def block2 (y : Labels d) : ℕ :=
  match y with
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 1
  | _ => 0

lemma sum_indicator (f : ℕ → ℝ) (hf : f 0 = 0) (b : Bool) :
    (∑ t : Bool, f (indicator b t)) = f 1 := by
  cases b <;> simp [Fintype.sum_bool,indicator,hf]

lemma sum_pair (f : ℕ → ℝ) (hf : f 0 = 0) (b c : Bool) :
    (∑ t : Bool, f (indicator b t + indicator c t)) =
      if b = c then f 2 else 2 * f 1 := by
  cases b <;> cases c <;> simp [Fintype.sum_bool,indicator,hf,two_mul]

lemma sum0 (f : ℕ → ℝ) (hf : f 0 = 0) (x : Bits d) :
    (∑ k : Labels d, f (block0 d x k)) = (3 * (d:ℝ))*f 1 := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,block0,sum_indicator f hf,hf]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_ofNat, mul_zero,add_zero,zero_add]
  ring

lemma sum2 (f : ℕ → ℝ) (hf : f 0 = 0) :
    (∑ k : Labels d, f (block2 d k)) = (3 * (d:ℝ))*f 1 := by
  simp only [Fintype.sum_sum_type,block2,hf,Finset.sum_const_zero]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_ofNat,add_zero,zero_add]
  ring

lemma sum12 (f : ℕ → ℝ) (hf : f 0 = 0) (x : Bits d) :
    (∑ k : Labels d, f (block1 d x k + block2 d k)) =
      (4*(d:ℝ))*f 1 + (1*(d:ℝ))*f 2 := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,block1,block2,Nat.add_zero,
    zero_add,sum_indicator f hf,hf,Finset.sum_const_zero]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_ofNat,add_zero,zero_add]
  ring

lemma sum01 (f : ℕ → ℝ) (hf : f 0 = 0) (x y : Bits d) :
    (∑ k : Labels d, f (block0 d x k + block1 d y k)) =
      (6*(d:ℝ))*f 1 + ((2*(d:ℝ)) - (hammingDist x y:ℝ))*(f 2-2*f 1) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,block0,block1,Nat.add_zero,
    zero_add,sum_pair f hf,hf,Finset.sum_const_zero]
  have ht : ∀ i, (if x i = y i then f 2 else 2*f 1) =
      f 2 - (if x i ≠ y i then f 2 - 2*f 1 else 0) := by
    intro i
    by_cases he : x i = y i <;> simp [he]
  simp_rw [ht]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_ofNat,add_zero,zero_add,hammingDist]
  ring

lemma label_count : Fintype.card (Labels d) = 8*d := by
  simp only [Labels,Fintype.card_prod,Fintype.card_bool,Fintype.card_sum,Fintype.card_fin]
  omega

lemma block_sizes (x : Bits d) :
    (∑ k : Labels d, (block0 d x k:ℝ)) = 3*d ∧
    (∑ k : Labels d, (block1 d x k:ℝ)) = 3*d ∧
    (∑ k : Labels d, (block2 d k:ℝ)) = 3*d := by
  have h0 := sum0 d (fun k => (k:ℝ)) (by simp) x
  have h2 := sum2 d (fun k => (k:ℝ)) (by simp)
  have h12 := sum12 d (fun k => (k : ℝ)) (by simp) x
  simp only [Nat.cast_one,Nat.cast_ofNat,Nat.cast_add,mul_one,Finset.sum_add_distrib] at h0 h2 h12
  exact ⟨h0,by linarith, h2⟩

def term (α : ℝ) (s k : ℕ) : ℝ := ((k:ℝ)/(9*(d:ℝ)))*(log ((s:ℝ)/(k:ℝ)))^α

def leftCut (α : ℝ) (x y : Bits d) : ℝ :=
  ∑ k : Labels d, (term d α (3*d) (block0 d x k) +
    term d α (6*d) (block1 d y k + block2 d k))

def rightCut (α : ℝ) (x y : Bits d) : ℝ :=
  ∑ k : Labels d, (term d α (6*d) (block0 d x k + block1 d y k) +
    term d α (3*d) (block2 d k))

def penalty (α : ℝ) : ℝ := (log (6*(d:ℝ)))^α - (log (6*(d:ℝ))-log 2)^α

lemma exact_loss_gap (hd : 0 < d) (α : ℝ) (x y : Bits d) :
    leftCut d α x y - rightCut d α x y =
      (2/(9*(d:ℝ)))*((d:ℝ)-(hammingDist x y:ℝ))*penalty d α := by
  unfold leftCut rightCut
  simp only [Finset.sum_add_distrib]
  rw [sum0 d _ (by simp [term]),sum12 d _ (by simp [term]),
    sum01 d _ (by simp [term]),sum2 d _ (by simp [term])]
  have hdn : (0:ℝ) < d := by exact_mod_cast hd
  unfold term penalty
  simp only [Nat.cast_one,Nat.cast_ofNat,Nat.cast_mul,div_one]
  rw [Real.log_div (by positivity : (0:ℝ) < 6 * d).ne' (by norm_num : (2:ℝ) ≠ 0)]
  ring

def loss (α : ℝ) (x y : Bits d) (cut : Bool) : ℝ :=
  if cut then rightCut d α x y else leftCut d α x y

/-- Retuning the deterministic gadget places the boundary at half the
Hamming dimension. Any sufficiently accurate cut reveals its promised side. -/
theorem promised_gap_cut {α ε r : ℝ} (hd : 0 < d) (hα : 0 < α) (hα' : α ≤ 1)
    (hr : 0 < r)
    (hε : ε < ((2/(9*(d:ℝ)))*r) * (α*(log 2)*(log (6*(d:ℝ)))^(α-1)))
    (x y : Bits d) (cut : Bool)
    (good : ∀ c, loss d α x y cut ≤ loss d α x y c + ε) :
    ((hammingDist x y : ℝ) ≤ (d : ℝ) - r → cut = true) ∧
    ((d : ℝ) + r ≤ (hammingDist x y : ℝ) → cut = false) := by
  have hdc : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by positivity
  have hL : log 2 ≤ log (6*(d:ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hP := (doubling_band hα hα' hL).1
  have hpen : 0 < penalty d α :=
    (mul_pos (mul_pos hα (Real.log_pos (by norm_num))) (Real.rpow_pos_of_pos
      ((Real.log_pos (by norm_num)).trans_le hL) _)).trans_le hP
  have hc : 0 < 2/(9*(d:ℝ)) := by positivity
  have hthreshold : ε < (2/(9*(d:ℝ)))*r*penalty d α :=
    hε.trans_le (mul_le_mul_of_nonneg_left hP (mul_pos hc hr).le)
  have he := exact_loss_gap d hd α x y
  constructor
  · intro hlo
    have hs := mul_le_mul_of_nonneg_left
      (show r ≤ (d:ℝ) - (hammingDist x y:ℝ) by linarith) hc.le
    have hs' := mul_le_mul_of_nonneg_right hs hpen.le
    cases cut
    · have h := good true
      simp [loss] at h
      linarith
    · rfl
  · intro hhi
    have hs := mul_le_mul_of_nonneg_left
      (show (d:ℝ) - (hammingDist x y:ℝ) ≤ -r by linarith) hc.le
    have hs' := mul_le_mul_of_nonneg_right hs hpen.le
    rw [mul_neg, neg_mul] at hs'
    cases cut
    · rfl
    · have h := good false
      simp [loss] at h
      linarith

#print axioms exact_loss_gap
#print axioms block_sizes
#print axioms label_count
#print axioms promised_gap_cut
end
end FractionalSplits.Randomized
