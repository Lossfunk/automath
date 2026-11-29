import Gain
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.InformationTheory.Hamming

namespace FractionalSplits
open Real
open scoped BigOperators
noncomputable section
open Classical
variable (d : ℕ)

abbrev Bits (d : ℕ) := Fin (8*d) → Bool
abbrev Labels (d : ℕ) := (Fin (8*d) × Bool) ⊕ (Fin (7*d) ⊕ (Fin (8*d) ⊕ Fin (7*d)))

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
    (∑ k : Labels d, f (block0 d x k)) = (15 * (d:ℝ))*f 1 := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,block0,sum_indicator f hf,hf]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_ofNat, mul_zero,add_zero,zero_add]
  ring

lemma sum2 (f : ℕ → ℝ) (hf : f 0 = 0) :
    (∑ k : Labels d, f (block2 d k)) = (15 * (d:ℝ))*f 1 := by
  simp only [Fintype.sum_sum_type,block2,hf,Finset.sum_const_zero]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_ofNat,add_zero,zero_add]
  ring

lemma sum12 (f : ℕ → ℝ) (hf : f 0 = 0) (x : Bits d) :
    (∑ k : Labels d, f (block1 d x k + block2 d k)) =
      (16*(d:ℝ))*f 1 + (7*(d:ℝ))*f 2 := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,block1,block2,Nat.add_zero,
    zero_add,sum_indicator f hf,hf,Finset.sum_const_zero]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_ofNat,add_zero,zero_add]
  ring

lemma sum01 (f : ℕ → ℝ) (hf : f 0 = 0) (x y : Bits d) :
    (∑ k : Labels d, f (block0 d x k + block1 d y k)) =
      (30*(d:ℝ))*f 1 + ((8*(d:ℝ)) - (hammingDist x y:ℝ))*(f 2-2*f 1) := by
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

lemma label_count : Fintype.card (Labels d) = 38*d := by
  simp only [Labels,Fintype.card_prod,Fintype.card_bool,Fintype.card_sum,Fintype.card_fin]
  omega

lemma block_sizes (x : Bits d) :
    (∑ k : Labels d, (block0 d x k:ℝ)) = 15*d ∧
    (∑ k : Labels d, (block1 d x k:ℝ)) = 15*d ∧
    (∑ k : Labels d, (block2 d k:ℝ)) = 15*d := by
  have h0 := sum0 d (fun k => (k:ℝ)) (by simp) x
  have h2 := sum2 d (fun k => (k:ℝ)) (by simp)
  have h12 := sum12 d (fun k => (k : ℝ)) (by simp) x
  simp only [Nat.cast_one,Nat.cast_ofNat,Nat.cast_add,mul_one,Finset.sum_add_distrib] at h0 h2 h12
  exact ⟨h0,by linarith, h2⟩

def term (α : ℝ) (s k : ℕ) : ℝ := ((k:ℝ)/(45*(d:ℝ)))*(log ((s:ℝ)/(k:ℝ)))^α

def leftCut (α : ℝ) (x y : Bits d) : ℝ :=
  ∑ k : Labels d, (term d α (15*d) (block0 d x k) +
    term d α (30*d) (block1 d y k + block2 d k))

def rightCut (α : ℝ) (x y : Bits d) : ℝ :=
  ∑ k : Labels d, (term d α (30*d) (block0 d x k + block1 d y k) +
    term d α (15*d) (block2 d k))

def penalty (α : ℝ) : ℝ := (log (30*(d:ℝ)))^α - (log (30*(d:ℝ))-log 2)^α

lemma exact_loss_gap (hd : 0 < d) (α : ℝ) (x y : Bits d) :
    leftCut d α x y - rightCut d α x y =
      (2/(45*(d:ℝ)))*((d:ℝ)-(hammingDist x y:ℝ))*penalty d α := by
  unfold leftCut rightCut
  simp only [Finset.sum_add_distrib]
  rw [sum0 d _ (by simp [term]),sum12 d _ (by simp [term]),
    sum01 d _ (by simp [term]),sum2 d _ (by simp [term])]
  have hdn : (0:ℝ) < d := by exact_mod_cast hd
  unfold term penalty
  simp only [Nat.cast_one,Nat.cast_ofNat,Nat.cast_mul,div_one]
  rw [Real.log_div (by positivity : (0:ℝ) < 30 * d).ne' (by norm_num : (2:ℝ) ≠ 0)]
  ring

def loss (α : ℝ) (x y : Bits d) (cut : Bool) : ℝ :=
  if cut then rightCut d α x y else leftCut d α x y

theorem separation {α ε : ℝ} (hd : 0 < d) (hα : 0 < α) (hα' : α ≤ 1)
    (hε : ε < (2/45)*α*(log 2)*(log (30*(d:ℝ)))^(α-1))
    (x y : Bits d) (cut : Bool)
    (good : ∀ c, loss d α x y cut ≤ loss d α x y c + ε) :
    (x = y → cut = true) ∧ (2*d ≤ hammingDist x y → cut = false) := by
  have hdc : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by positivity
  have hL : log 2 ≤ log (30*(d:ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hP := (doubling_band hα hα' hL).1
  have hpen : 0 < penalty d α :=
    (mul_pos (mul_pos hα (Real.log_pos (by norm_num))) (Real.rpow_pos_of_pos
      ((Real.log_pos (by norm_num)).trans_le hL) _)).trans_le hP
  have hthreshold : ε < (2/45)*penalty d α := by
    refine hε.trans_le ?_
    have hh := mul_le_mul_of_nonneg_left hP (by norm_num : (0:ℝ) ≤ 2/45)
    simpa only [mul_assoc] using hh
  constructor
  · rintro rfl
    have hgap := exact_loss_gap d hd α x x
    rw [hammingDist_self,Nat.cast_zero,sub_zero] at hgap
    have he : 2/(45*(d:ℝ))*(d:ℝ) = 2/45 := by field_simp; ring
    rw [he] at hgap
    cases cut
    · have h := good true
      simp [loss] at h
      linarith
    · rfl
  · intro far
    have hfar : (2:ℝ)*(d:ℝ) ≤ (hammingDist x y:ℝ) := by exact_mod_cast far
    have hmul := mul_le_mul_of_nonneg_left (show (d:ℝ)-(hammingDist x y:ℝ) ≤ -d by linarith)
      (by positivity : 0 ≤ (2:ℝ)/(45*d))
    have he : 2/(45*(d:ℝ))*(-(d:ℝ)) = -(2/45) := by field_simp; ring
    rw [he] at hmul
    have hb := mul_le_mul_of_nonneg_right hmul hpen.le
    have hgap := exact_loss_gap d hd α x y
    cases cut
    · rfl
    · have h := good false
      simp [loss] at h
      linarith

theorem state_injection {State : Type*} {α ε : ℝ} (hd : 0 < d)
    (hα : 0 < α) (hα' : α ≤ 1)
    (hε : ε < (2/45)*α*(log 2)*(log (30*(d:ℝ)))^(α-1))
    (code : Finset (Bits d)) (far : ∀ x ∈ code, ∀ y ∈ code, x ≠ y → 2*d ≤ hammingDist x y)
    (preState : Bits d → State) (finish : State → Bits d → Bool)
    (good : ∀ x ∈ code, ∀ y ∈ code, ∀ c,
      loss d α x y (finish (preState x) y) ≤ loss d α x y c + ε) :
    Set.InjOn preState ↑code := by
  intro x hx y hy hs
  by_contra! hn
  have hxx := (separation d hd hα hα' hε x x (finish (preState x) x) (good x hx x hx)).1 rfl
  have hyx := (separation d hd hα hα' hε y x (finish (preState y) x) (good y hy x hx)).2
    (far y hy x hx hn.symm)
  rw [← hs,hxx] at hyx
  contradiction

#print axioms exact_loss_gap
#print axioms state_injection
end
end FractionalSplits
