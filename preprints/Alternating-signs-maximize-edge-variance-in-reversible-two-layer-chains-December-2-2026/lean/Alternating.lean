import Moments

open scoped BigOperators
namespace EdgeVariance
variable {V : Type*} [Fintype V]

def alternating (a : ℝ) (i : ℕ) : ℝ := if i % 2 = 0 then a else -a

theorem shift_alternating (a : ℝ) : shift (alternating a) = alternating (-a) := by
  funext i
  have h : (i+1)%2=0 ↔ ¬i%2=0 := by omega
  simp [shift,alternating,h]
  split <;> simp_all

theorem bound_pair (w : ℕ → ℝ) (h : ∀ i, |w i| ≤ 1) (i j : ℕ) :
    -1 ≤ w i * w j := by
  have hm : |w i| * |w j| ≤ 1 := by
    simpa using mul_le_mul (h i) (h j) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  rw [← abs_mul] at hm
  exact (abs_le.mp hm).1

theorem alternating_first (a : ℝ) : alternating a 0 = a := rfl

theorem product_negative_at_odd (a : ℝ) (ha : a^2=1) (k : ℕ)
    (h : k%2=0) : alternating a 0 * alternating a (k+1) = -1 := by
  have hn : ¬(k+1)%2=0 := by omega
  simp [alternating_first,alternating,hn,← pow_two,ha]

theorem max_alternating (π : V → ℝ) (P A : V → V → ℝ)
    (hb : balance π P) (ha : ∀ x y, A x y = -(A y x))
    (hπ : ∀ x, 0 ≤ π x) (hK : isKernel P)
    (side : V → Bool) (hP : switches P side)
    (s : Bool) (hg : ∀ x, side x = s → drift P A x = 0)
    (n : ℕ) (w : ℕ → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (a : ℝ) (h : a^2=1) :
    moment π P A n w ≤ moment π P A n (alternating a) := by
  have hs := stationary_of_balance π P hb hK
  induction n generalizing w a with
  | zero => simp [moment_zero]
  | succ n ih =>
    rw [moment_succ π P A hs,moment_succ π P A hs,shift_alternating,alternating_first,h]
    apply add_le_add _ (ih (shift w) (fun i => hw (i+1)) (-a) (by simpa using h))
    apply add_le_add
    · have h₀ : w 0 ^ 2 ≤ 1 := by
        simpa [pow_two] using (show (w 0*w 0) ≤ 1 from by
          have hh := abs_le.mp (hw 0)
          nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (by linarith : 0 ≤ 1+w 0)])
      exact mul_le_mul_of_nonneg_right h₀ (diag_ge_zero π P A hπ hK)
    · apply Finset.sum_le_sum
      intro k _
      by_cases he : k%2=0
      · have hk : k = k/2+k/2 := by omega
        have hl : edgeLag π P A k ≤ 0 := by
          rw [hk]
          exact (lag_offdiagonal π P A hb ha hπ side hP s hg _).1
        have hle : 2 * alternating a 0 * alternating a (k+1) ≤ 2 * w 0 * w (k+1) := by
          rw [mul_assoc,product_negative_at_odd _ h _ he,mul_assoc]
          linarith [bound_pair w hw 0 (k+1)]
        exact mul_le_mul_of_nonpos_right hle hl
      · have hk : k = k/2+k/2+1 := by omega
        have hz : edgeLag π P A k = 0 := by
          rw [hk]
          exact (lag_offdiagonal π P A hb ha hπ side hP s hg _).2
        simp [hz]

theorem alternating_identity (π : V → ℝ) (P A : V → V → ℝ)
    (hb : balance π P) (ha : ∀ x y, A x y = -(A y x))
    (hπ : ∀ x, 0 ≤ π x) (hK : isKernel P)
    (side : V → Bool) (hP : switches P side)
    (s : Bool) (hg : ∀ x, side x = s → drift P A x = 0)
    (n : ℕ) (a : ℝ) (h : a^2=1) :
    moment π P A n (alternating a) + moment π P A n (fun _ => 1) =
      2 * (n : ℝ) * oneStepSecond π P A := by
  have hs := stationary_of_balance π P hb hK
  induction n generalizing a with
  | zero => simp [moment_zero]
  | succ n ih =>
    rw [moment_succ π P A hs,moment_succ π P A hs,shift_alternating]
    have hh := ih (-a) (by simpa using h)
    have hs' : shift (fun _ : ℕ => (1:ℝ)) = (fun _ => 1) := rfl
    rw [hs',alternating_first,h]
    have z : (∑ k ∈ Finset.range n, 2 * a * alternating a (k+1) * edgeLag π P A k) +
        (∑ k ∈ Finset.range n, 2 * (1:ℝ) * 1 * edgeLag π P A k) = 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro k _
      by_cases he : k%2=0
      · have hn : ¬(k+1)%2=0 := by omega
        have hq : a*a=1 := by simpa [pow_two] using h
        simp only [alternating,if_neg hn]
        calc
          _ = (2-2*(a*a)) * edgeLag π P A k := by ring
          _ = 0 := by rw [hq]; ring
      · have hk : k = k/2+k/2+1 := by omega
        have hz : edgeLag π P A k = 0 := by
          rw [hk]
          exact (lag_offdiagonal π P A hb ha hπ side hP s hg _).2
        simp [hz]
    push_cast
    linarith

end EdgeVariance
#print axioms EdgeVariance.max_alternating
#print axioms EdgeVariance.alternating_identity
