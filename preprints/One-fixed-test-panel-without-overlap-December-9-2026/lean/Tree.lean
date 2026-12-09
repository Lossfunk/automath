import Lift
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

open scoped BigOperators
namespace RiskModulus
noncomputable section

inductive Plan (I : Type*) : ℕ → Type _
  | done : Plan I 0
  | ask {n} (z : I) (on : Bool → Plan I n) : Plan I (n+1)

def Path : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Path n

instance (n : ℕ) : Fintype (Path n) := by
  induction n with
  | zero => change Fintype Unit; infer_instance
  | succ n ih => change Fintype (Bool × Path n); infer_instance

def mean {n : ℕ} (f : Path n → ℝ) : ℝ :=
  (∑ x, f x) / (2:ℝ)^n

lemma mean_zero (f : Path 0 → ℝ) : mean f = f () := by
  unfold mean
  simp
  change (∑ x : Unit, f x) = f ()
  simp

lemma mean_succ (n : ℕ) (f : Path (n+1) → ℝ) :
    mean f = (mean (fun w : Path n => f (false,w)) + mean (fun w : Path n => f (true,w))) / 2 := by
  unfold mean
  change (∑ x : Bool × Path n, f x) / 2^(n+1) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
  ring

lemma mean_sum_const {n : ℕ} (c : ℝ) : mean (n:=n) (fun _ => c) = c := by
  induction n with
  | zero => exact mean_zero _
  | succ n ih => rw [mean_succ, ih]; ring

lemma mean_smul {n : ℕ} (c : ℝ) (f : Path n → ℝ) :
    mean (fun x => c * f x) = c * mean f := by
  unfold mean
  rw [← Finset.mul_sum]
  ring

lemma mean_add {n : ℕ} (f g : Path n → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  unfold mean
  rw [Finset.sum_add_distrib, add_div]

lemma mean_le {n : ℕ} (f g : Path n → ℝ) (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x)
    (pow_nonneg (by norm_num) _)

variable {I : Type*}

def Lr {n : ℕ} (a : I → ℝ) (t : Plan I n) : Path n → ℝ :=
  match t with
  | .done => fun _ => 1
  | .ask z on => fun w =>
      (if w.1 then 1 + a z else 1 - a z) * Lr a (on w.1) w.2

def effort {n : ℕ} (a : I → ℝ) (t : Plan I n) : Path n → ℝ :=
  match t with
  | .done => fun _ => 0
  | .ask z on => fun w => (a z)^2 + effort a (on w.1) w.2

lemma Lr_pos {n : ℕ} (a : I → ℝ) (t : Plan I n)
    (ha : ∀ z, |a z| ≤ 1/2) (w : Path n) : 0 < Lr a t w := by
  induction t with
  | done => simp [Lr]
  | ask z on ih =>
    have hb := abs_le.mp (ha z)
    exact mul_pos (by split <;> linarith) (ih w.1 w.2)

lemma Lr_mean {n : ℕ} (a : I → ℝ) (t : Plan I n) : mean (Lr a t) = 1 := by
  induction t with
  | done => simp [Lr,mean_zero]
  | @ask n z on ih =>
    rw [mean_succ]
    simp only [Lr, Bool.false_eq_true, if_false, if_true, mean_smul, ih, mul_one]
    ring

lemma Bern_bound (a : ℝ) (ha : |a| ≤ 1/2) :
    (-Real.log (1-a) + -Real.log (1+a))/2 ≤ a^2 := by
  have H := abs_le.mp ha
  have h0 : 0 < 1-a := by linarith
  have h1 : 0 < 1+a := by linarith
  have hb : 0 < 1-a^2 := by nlinarith [mul_pos h0 h1]
  have hb2 : a^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr H.2) (show 0 ≤ 1/2 + a by linarith [H.1])]
  have hv := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
  rw [Real.log_inv] at hv
  have hsub : (1 - a^2)⁻¹ - 1 ≤ 2*a^2 := by
    rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hb]
    nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ 1-2*a^2 by linarith)]
  have hform : (1-a)*(1+a)=1-a^2 := by ring
  rw [← hform, Real.log_mul h0.ne' h1.ne'] at hv
  rw [hform] at hv
  linarith

lemma entropy_effort {n : ℕ} (a : I → ℝ) (t : Plan I n)
    (ha : ∀ z, |a z| ≤ 1/2) :
    mean (fun w => -Real.log (Lr a t w)) ≤ mean (effort a t) := by
  induction t with
  | done => simp [Lr,effort,mean_zero]
  | @ask n z on ih =>
    rw [mean_succ, mean_succ]
    have h0 : 0 < 1-a z := by linarith [(abs_le.mp (ha z)).2]
    have h1 : 0 < 1+a z := by linarith [(abs_le.mp (ha z)).1]
    simp only [Lr, effort, Bool.false_eq_true, if_false, if_true]
    simp only [Real.log_mul h0.ne' (Lr_pos a (on false) ha _).ne',
      Real.log_mul h1.ne' (Lr_pos a (on true) ha _).ne', neg_add, mean_add, mean_sum_const]
    linarith [Bern_bound (a z) (ha z), ih true, ih false]

end
end RiskModulus
