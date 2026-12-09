import Upper
open scoped BigOperators
namespace RiskModulus
noncomputable section
open Classical
variable {X : Type*} [Fintype X]

universe u
def Draws (X : Type u) : ℕ → Type u
  | 0 => ULift Unit
  | k+1 => X × Draws X k

def integrate (a : X → ℝ) : {k : ℕ} → (Draws X k → ℝ) → ℝ
  | 0, f => f ⟨()⟩
  | k+1, f => ∑ x, a x * integrate a (fun w : Draws X k => f (x,w))

lemma integrate_const (a : X → ℝ) (ha : ∑ x, a x = 1) (k : ℕ) (c : ℝ) :
    integrate a (k:=k) (fun _ => c) = c := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [integrate, ih, ← Finset.sum_mul, ha, one_mul]

lemma integrate_add (a : X → ℝ) {k : ℕ} (f g : Draws X k → ℝ) :
    integrate a (fun w => f w + g w) = integrate a f + integrate a g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [integrate, ih, mul_add, Finset.sum_add_distrib]

lemma integrate_mul (a : X → ℝ) {k : ℕ} (c : ℝ) (f : Draws X k → ℝ) :
    integrate a (fun w => f w * c) = integrate a f * c := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [integrate, ih, ← mul_assoc, Finset.sum_mul]

lemma integrate_le (a : X → ℝ) (ha : ∀ x, 0 ≤ a x) {k : ℕ} (f g : Draws X k → ℝ)
    (h : ∀ w, f w ≤ g w) : integrate a f ≤ integrate a g := by
  induction k with
  | zero => exact h ⟨()⟩
  | succ k ih =>
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (ha x)
    apply ih
    intro w
    exact h (x,w)

def total (f : X → ℝ) : {k : ℕ} → Draws X k → ℝ
  | 0, _ => 0
  | k+1, w => f w.1 + total f w.2

lemma center_total (a f : X → ℝ) (ha : ∑ x, a x = 1) (hf : avg a f = 0) (k : ℕ) :
    integrate a (k:=k) (total f) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [integrate,total,integrate_add,integrate_const a ha,ih,add_zero]
    exact hf

lemma center_total_sq (a f : X → ℝ) (ha : ∑ x, a x = 1) (hf : avg a f = 0) (k : ℕ) :
    integrate a (k:=k) (fun w => (total f w)^2) = k * avg a (fun x => (f x)^2) := by
  induction k with
  | zero => simp [integrate,total]
  | succ k ih =>
    unfold integrate
    have he (x : X) : (fun w : Draws X k => (total f (k:=k+1) (x,w))^2) =
        (fun w : Draws X k => (f x)^2 + (total f w)*(2*f x) + (total f w)^2) := by
      funext w
      change (f x + total f w)^2 = _
      ring
    simp_rw [he, integrate_add, integrate_mul, integrate_const a ha, center_total a f ha hf k, zero_mul, add_zero, ih]
    rw [Nat.cast_succ]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ha, one_mul]
    unfold avg
    ring

lemma center_avg (a f : X → ℝ) (ha : ∑ x, a x = 1) :
    avg a (fun x => f x - avg a f) = 0 := by
  unfold avg
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have he : (∑ x, a x * ∑ x_1, a x_1 * f x_1) = (∑ x, a x) * ∑ x, a x * f x := by
    rw [Finset.sum_mul]
  rw [he,ha,one_mul,sub_self]

lemma center_sq_le (a f : X → ℝ) (ha : ∑ x, a x = 1) :
    avg a (fun x => (f x - avg a f)^2) ≤ avg a (fun x => (f x)^2) := by
  let m := avg a f
  have he : avg a (fun x => (f x - m)^2) =
      avg a (fun x => (f x)^2) - m^2 := by
    have hh : avg a (fun x => (f x - m)^2) =
        (∑ x, a x * (f x)^2) - (∑ x, (a x*f x)*(2*m)) + (∑ x, a x*m^2) := by
      unfold avg
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hh, ← Finset.sum_mul, ← Finset.sum_mul, ha]
    change avg a (fun x => (f x)^2) - m*(2*m) + 1*m^2 = _
    ring
  rw [show avg a (fun x => (f x - avg a f)^2) = avg a (fun x => (f x - m)^2) from rfl, he]
  exact sub_le_self _ (sq_nonneg _)

lemma centered_readout {k : ℕ} (f : X → ℝ) (μ : ℝ) (w : Draws X k) :
    total (fun x => f x - μ) w = total f w - (k:ℝ)*μ := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    change f w.1 - μ + total (fun x => f x - μ) w.2 =
        f w.1 + total f w.2 - ((k+1:ℕ):ℝ)*μ
    rw [ih w.2, Nat.cast_succ]
    ring

theorem sample_bound (a f : X → ℝ) (ha : ∑ x, a x = 1) (h0 : ∀ x, 0 ≤ a x)
    (k : ℕ) (hk : 0 < k) (b : ℝ) (hb : 0 < b) :
    integrate a (k:=k) (fun w => if b < |total f w / k - avg a f| then 1 else 0) ≤
      avg a (fun x => (f x)^2) / ((k:ℝ)*b^2) := by
  let m := avg a f
  let g : X → ℝ := fun x => f x - m
  let K : ℝ := k
  have hK : 0 < K := by change (0:ℝ) < k; exact_mod_cast hk
  have hden : 0 < K*b := mul_pos hK hb
  have hg := center_avg a f ha
  have hpoint (w : Draws X k) : (if b < |total f w / k - avg a f| then (1:ℝ) else 0)
      ≤ (total g w)^2 * ((K*b)^2)⁻¹ := by
    by_cases hw : b < |total f w / k - avg a f|
    · have hEq : total f w / k - avg a f = total g w / K := by
        rw [centered_readout f m w]
        dsimp [m,K]
        field_simp
      rw [hEq, abs_div, abs_of_pos hK, lt_div_iff₀ hK] at hw
      have hb2 := mul_self_le_mul_self hden.le (by simpa [mul_comm] using hw.le)
      rw [← pow_two, ← pow_two, sq_abs] at hb2
      rw [if_pos (by rw [hEq, abs_div, abs_of_pos hK, lt_div_iff₀ hK]; exact hw), ← div_eq_mul_inv]
      exact (le_div_iff₀ (sq_pos_of_pos hden)).mpr (by simpa using hb2)
    · rw [if_neg hw]
      exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (sq_nonneg _))
  calc
    _ ≤ integrate a (fun w => (total g w)^2 * ((K*b)^2)⁻¹) := integrate_le a h0 _ _ hpoint
    _ = (K * avg a (fun x => (g x)^2)) * ((K*b)^2)⁻¹ := by
      rw [integrate_mul, center_total_sq a g ha hg]
    _ = avg a (fun x => (g x)^2)/(K*b^2) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (center_sq_le a f ha) (mul_nonneg hK.le (sq_nonneg _))

end
end RiskModulus
