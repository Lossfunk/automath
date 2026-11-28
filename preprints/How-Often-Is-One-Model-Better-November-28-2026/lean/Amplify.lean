import Block
import Mathlib.Data.List.Sort

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

def median (xs : List ℝ) : ℝ := ((xs.mergeSort (· ≤ ·))[xs.length/2]?).getD 0

theorem countP_window {A : Type*} (xs : List A) (p : A → Bool) (d k : ℕ)
    (h : d+k ≤ xs.length)
    (hp : ∀ j (hj : j < xs.length), d ≤ j → j < d+k → p xs[j] = true) :
    k ≤ xs.countP p := by
  induction xs generalizing d k with
  | nil => simp at h; omega
  | cons x xs ih =>
    cases d with
    | zero =>
      cases k with
      | zero => exact Nat.zero_le _
      | succ k =>
        have hx := hp 0 (by simp) (by omega) (by omega)
        simp only [List.getElem_cons_zero] at hx
        have hy := ih 0 k (by simp at h ⊢; omega)
          (fun j hj _ hjk => hp (j+1) (by simp; omega) (by omega) (by omega))
        simp [List.countP_cons,hx]
        omega
    | succ d =>
      have hy := ih d k (by simp at h; omega)
        (fun j hj hd hjk => hp (j+1) (by simp; omega) (by omega) (by omega))
      simp only [List.countP_cons]
      split <;> omega

theorem median_bad_count (xs : List ℝ) (c s : ℝ) (hxs : 0 < xs.length)
    (h : ¬ |median xs-c| ≤ s) :
    xs.length ≤ 2 * xs.countP (fun x => decide (¬ |x-c| ≤ s)) := by
  classical
  let ys := xs.mergeSort (· ≤ ·)
  let n := xs.length
  let j := n/2
  have hperm : ys.Perm xs := List.mergeSort_perm _ _
  have hlen : ys.length=n := hperm.length_eq
  have hj : j < ys.length := by dsimp [j,n] at *; omega
  have hsort : ys.Pairwise (· ≤ ·) := List.sorted_mergeSort' _ _
  have hget : median xs = ys[j] := by
    unfold median
    change (ys[j]?).getD 0=ys[j]
    simp [hj]
  rw [hget] at h
  have hb : ys[j]-c < -s ∨ s < ys[j]-c := by
    by_contra! H
    exact h (abs_le.mpr ⟨H.1,H.2⟩)
  let p : ℝ → Bool := fun x => decide (¬ |x-c| ≤ s)
  change n ≤ 2*xs.countP p
  rw [← hperm.countP_eq p]
  rcases hb with hl|hr
  · have q := countP_window ys p 0 (j+1) (by omega) (fun k hk _ hk' => by
      have hk'': k ≤ j := by omega
      have H : ys[k] ≤ ys[j] := by
        rcases lt_or_eq_of_le hk'' with hlt|he
        · exact List.pairwise_iff_getElem.mp hsort k j hk hj hlt
        · subst k; rfl
      apply decide_eq_true
      intro h0
      have := (abs_le.mp h0).1
      linarith)
    dsimp [j] at q
    omega
  · have q := countP_window ys p j (n-j) (by omega) (fun k hk hkj _ => by
      have H : ys[j] ≤ ys[k] := by
        rcases lt_or_eq_of_le hkj with hlt|he
        · exact List.pairwise_iff_getElem.mp hsort j k hj hk hlt
        · subst k; rfl
      apply decide_eq_true
      intro h0
      have := (abs_le.mp h0).2
      linarith)
    dsimp [j] at q
    omega

namespace Seeded
variable {T : Type}

def copies (a : Seeded T ℝ) : ℕ → Seeded T (List ℝ)
  | 0 => pure T []
  | n+1 => a.zip (copies a n) List.cons

theorem copies_capped (a : Seeded T ℝ) (b n : ℕ) (h : a.capped b) :
    (a.copies n).capped (n*b) := by
  induction n with
  | zero => intro s; trivial
  | succ n ih => simpa [copies,Nat.succ_mul,add_comm] using
      (capped_zip a (a.copies n) List.cons b (n*b) h ih)

theorem copies_eval_fixed_length (P : OutcomeLaw T) (a : Seeded T ℝ) (n : ℕ)
    (f g : List ℝ → ℝ) (h : ∀ xs, xs.length=n → f xs ≤ g xs) :
    (a.copies n).eval P f ≤ (a.copies n).eval P g := by
  induction n generalizing f g with
  | zero => simpa [copies,eval_pure] using h [] rfl
  | succ n ih =>
    simp only [copies,eval_zip]
    apply eval_mono
    intro y
    exact ih _ _ fun ys hy => h (y::ys) (by simp [hy])

theorem copies_expfail (P : OutcomeLaw T) (a : Seeded T ℝ) (p : ℝ → Bool) (n : ℕ) :
    (a.copies n).eval P (fun xs => (4:ℝ)^xs.countP p) =
      (1+3*a.eval P (ind fun x => p x = true))^n := by
  have h (x : ℝ) (xs : List ℝ) :
      (4:ℝ)^(xs.cons x).countP p = (1+3*ind (fun y => p y=true) x)*4^xs.countP p := by
    cases hp : p x with
    | false => simp [List.countP_cons,hp,ind]
    | true => simp [List.countP_cons,hp,ind,pow_succ]; ring
  induction n with
  | zero => simp [copies,eval_pure]
  | succ n ih =>
    simp only [copies,eval_zip,h,eval_smul,ih]
    rw [pow_succ]
    simp only [add_mul,one_mul,eval_add,eval_const]
    rw [show (fun y => 3 * ind (fun x => p x=true) y *
      (1+3*a.eval P (ind fun x => p x=true))^n) =
        (fun y => (3*(1+3*a.eval P (ind fun x => p x=true))^n)*ind (fun x => p x=true) y)
        from funext (fun _ => by ring),eval_smul]
    ring

theorem median_failure (P : OutcomeLaw T) (a : Seeded T ℝ) (n : ℕ) (hn : 0 < n)
    (c s : ℝ) (ha : a.eval P (ind (fun y => ¬ |y-c| ≤ s)) ≤ 1/4) :
    ((a.copies n).map median).eval P (ind (fun y => ¬ |y-c| ≤ s)) ≤ (7/8:ℝ)^n := by
  classical
  let p : ℝ → Bool := fun x => decide (¬ |x-c| ≤ s)
  have hp : ind (fun x => p x=true) = ind (fun x => ¬ |x-c| ≤ s) := by
    funext x
    by_cases h : |x-c| ≤ s <;> simp [ind,p,h]
  rw [eval_map]
  calc
    _ ≤ (a.copies n).eval P (fun xs => ((2:ℝ)^n)⁻¹*(4:ℝ)^xs.countP p) := by
      apply copies_eval_fixed_length
      intro xs hlen
      by_cases h : |median xs-c| ≤ s
      · simp only [ind,h,not_true_eq_false,if_false]
        positivity
      · simp only [ind,h,not_false_eq_true,if_true]
        rw [mul_comm,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
        have H := median_bad_count xs c s (by omega) h
        rw [hlen] at H
        have H2 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) H
        rw [pow_mul,show (2:ℝ)^2=4 by norm_num] at H2
        exact H2
    _ = ((2:ℝ)^n)⁻¹*(1+3*a.eval P (ind (fun x => ¬ |x-c| ≤ s)))^n := by
      rw [eval_smul,copies_expfail,hp]
    _ ≤ _ := by
      rw [← inv_pow,← mul_pow]
      have hh : 0 ≤ a.eval P (ind (fun y => ¬ |y-c| ≤ s)) := by
        rw [← eval_const P a 0]
        exact eval_mono _ _ _ _ fun y => by simp only [ind]; split <;> norm_num
      exact pow_le_pow_left₀ (by positivity) (by linarith) _

end Seeded
end PairedDiscordance
#print axioms PairedDiscordance.Seeded.median_failure
