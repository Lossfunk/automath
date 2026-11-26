import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace PrimeCyclic

def momentDefect (n : ℕ) (a : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range n, a i) * (∑ i ∈ Finset.range n, a i ^ 3) -
    (∑ i ∈ Finset.range n, a i ^ 2) ^ 2

theorem two_momentDefect_eq (n : ℕ) (a : ℕ → ℝ) :
    2 * momentDefect n a =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, a i * a j * (a i - a j)^2 := by
  have h (i j : ℕ) :
      a i * a j * (a i - a j)^2 = a i ^ 3 * a j + a i * a j ^ 3 - 2 * (a i ^ 2 * a j ^ 2) := by ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [← Finset.sum_mul]
  unfold momentDefect
  ring

theorem momentDefect_pos {n : ℕ} {a : ℕ → ℝ}
    (ha : ∀ k < n, 0 ≤ a k) (hi : 0 < n) (hj : 1 < n)
    (h0 : 0 < a 0) (h1 : 0 < a 1) (hd : a 0 ≠ a 1) : 0 < momentDefect n a := by
  let T (i j : ℕ) := a i * a j * (a i - a j)^2
  have hT (i j : ℕ) (hi : i ∈ Finset.range n) (hj : j ∈ Finset.range n) : 0 ≤ T i j :=
    mul_nonneg (mul_nonneg (ha i (Finset.mem_range.mp hi)) (ha j (Finset.mem_range.mp hj))) (sq_nonneg _)
  have h01 : 0 < T 0 1 := mul_pos (mul_pos h0 h1) (sq_pos_of_ne_zero (sub_ne_zero.mpr hd))
  have hr : T 0 1 ≤ ∑ j ∈ Finset.range n, T 0 j :=
    Finset.single_le_sum (fun j hj => hT 0 j (Finset.mem_range.mpr hi) hj) (Finset.mem_range.mpr hj)
  have hs : (∑ j ∈ Finset.range n, T 0 j) ≤
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, T i j :=
    Finset.single_le_sum (fun i hi => Finset.sum_nonneg (fun j hj => hT i j hi hj)) (Finset.mem_range.mpr hi)
  have h := h01.trans_le (hr.trans hs)
  change 0 < (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, a i * a j * (a i - a j)^2) at h
  rw [← two_momentDefect_eq] at h
  linarith

theorem momentDefect_constant (n : ℕ) (c : ℝ) :
    momentDefect n (fun _ => c) = 0 := by
  have h := two_momentDefect_eq n (fun _ => c)
  simp only [sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, Finset.sum_const_zero] at h
  linarith

noncomputable def kernel (theta : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 1 else if i = 1 then -2 * Real.cos theta else if i = 2 then 1 else 0

noncomputable def wave (theta : ℝ) (j : ℤ) : ℝ := 2 + Real.cos ((j : ℝ) * theta)

def convolution (n : ℕ) (x : ℕ → ℝ) (y : ℤ → ℝ) (j : ℤ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), x i * y (j - (i:ℤ))

theorem convolution_constant (n : ℕ) (hn : 2 ≤ n) (theta : ℝ) (j : ℤ) :
    convolution n (kernel theta) (wave theta) j = 4 - 4 * Real.cos theta := by
  have hl : n+1 = 3 + (n-2) := by omega
  unfold convolution
  rw [hl, Finset.sum_range_add]
  have hz : (∑ i ∈ Finset.range (n-2), kernel theta (3+i) * wave theta (j - ((3+i : ℕ):ℤ))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have a : 3+i ≠ 0 := by omega
    have b : 3+i ≠ 1 := by omega
    have c : 3+i ≠ 2 := by omega
    simp [kernel, a,b,c]
  rw [hz, add_zero]
  norm_num [Finset.sum_range_succ, kernel, wave] 
  let t : ℝ := ((j : ℝ)-1) * theta
  have ha : (j : ℝ)*theta = t+theta := by dsimp [t]; ring
  have hb : ((j : ℝ)-2)*theta = t-theta := by dsimp [t]; ring
  rw [ha, hb, Real.cos_add, Real.cos_sub]
  ring

theorem wave_periodic (theta : ℝ) (N m : ℕ)
    (hm : (N : ℝ) * theta = (m : ℝ) * (2 * Real.pi)) :
    Function.Periodic (wave theta) (N : ℤ) := by
  intro j
  unfold wave
  rw [Int.cast_add, Int.cast_natCast, add_mul, hm, Real.cos_add_nat_mul_two_pi]

theorem wave_no_short_period (theta : ℝ) (m : ℕ)
    (hm : ((2*m+1:ℕ):ℝ) * theta = (m : ℝ) * (2 * Real.pi))
    (s : ℤ) (hs : 0 < s) (hsN : s < ((2*m+1:ℕ):ℤ)) :
    ¬ Function.Periodic (wave theta) s := by
  intro hp
  have he := hp (0:ℤ)
  have hc : Real.cos ((s:ℝ)*theta) = 1 := by
    unfold wave at he
    simpa using he
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp hc
  have hreal : (s:ℝ)*(m:ℝ) = (k:ℝ)*((2*m+1:ℕ):ℝ) := by
    have hp' : (2:ℝ)*Real.pi ≠ 0 := by positivity
    apply mul_right_cancel₀ hp'
    calc
      _ = (s:ℝ)*(((2*m+1:ℕ):ℝ)*theta) := by rw [hm]; ring
      _ = ((2*m+1:ℕ):ℝ)*((s:ℝ)*theta) := by ring
      _ = _ := by rw [← hk]; ring
  have hint : s*(m:ℤ) = k*((2*m+1:ℕ):ℤ) := by exact_mod_cast hreal
  have hdiv : ((2*m+1:ℕ):ℤ) ∣ s := by
    use s-2*k
    calc
      s = s*((2*m+1:ℕ):ℤ) - 2*(s*(m:ℤ)) := by push_cast; ring
      _ = _ := by rw [hint]; ring
  exact (not_le_of_gt hsN) (Int.le_of_dvd hs hdiv)

theorem witness {n m : ℕ} (hn : 2 ≤ n) (hm : 2*n+1 < 2*m+1) :
    let N := 2*m+1
    ∃ (x : ℕ → ℝ) (y : ℤ → ℝ),
      (∀ i, 0 ≤ x i) ∧ (∀ j, 0 < y j) ∧ Function.Periodic y (N:ℤ) ∧
      (∀ s : ℤ, 0 < s → s < (N:ℤ) → ¬ Function.Periodic y s) ∧
      0 < momentDefect (n+1) x ∧
      0 < momentDefect N (fun k : ℕ => y (k:ℤ)) ∧
      momentDefect N (fun k : ℕ => convolution n x y (k:ℤ)) = 0 := by
  dsimp
  let N : ℕ := 2*m+1
  let theta : ℝ := Real.pi - Real.pi/(N:ℝ)
  have hN : 3 < N := by dsimp [N]; omega
  have hN' : (3:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < Real.pi := Real.pi_pos
  have hNp : 0 < (N:ℝ) := by linarith
  have hsmall : Real.pi/(N:ℝ) < Real.pi/3 := by
    apply div_lt_div_of_pos_left hp (by norm_num) hN'
  have hlarge : 2*Real.pi/3 < theta := by dsimp [theta]; linarith
  have htheta : theta ≤ Real.pi := by dsimp [theta]; linarith [div_pos hp hNp]
  have hcos : Real.cos theta < -(1/2:ℝ) := by
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ 2*Real.pi/3 by positivity) htheta hlarge
    have hk : Real.cos (2*Real.pi/3) = -(1/2:ℝ) := by
      rw [show 2*Real.pi/3 = -(Real.pi/3)+Real.pi by ring, Real.cos_add_pi, Real.cos_neg, Real.cos_pi_div_three]
    rwa [hk] at hc
  have hx (i : ℕ) : 0 ≤ kernel theta i := by
    unfold kernel
    split
    · norm_num
    split
    · linarith
    split <;> norm_num
  have hy (j : ℤ) : 0 < wave theta j := by
    unfold wave
    linarith [Real.neg_one_le_cos ((j:ℝ)*theta)]
  have hfreq : (N:ℝ)*theta = (m:ℝ)*(2*Real.pi) := by
    dsimp [theta]
    rw [mul_sub]
    have h : (N:ℝ)*(Real.pi/(N:ℝ)) = Real.pi := by field_simp
    rw [h]
    dsimp [N]
    push_cast
    ring
  refine ⟨kernel theta, wave theta, hx, hy, wave_periodic theta N m hfreq,
    wave_no_short_period theta m hfreq, ?_, ?_, ?_⟩
  · apply momentDefect_pos (fun i _ => hx i) (by omega) (by omega)
    · norm_num [kernel]
    · norm_num [kernel]; linarith
    · norm_num [kernel]; linarith
  · apply momentDefect_pos (fun k _ => (hy (k:ℤ)).le)
      (by omega) (by omega) (hy (0:ℤ)) (hy (1:ℤ))
    norm_num [wave]
    linarith
  · have h : (fun k : ℕ => convolution n (kernel theta) (wave theta) (k:ℤ)) =
        fun _ => 4-4*Real.cos theta := funext (fun k => convolution_constant n hn theta (k:ℤ))
    rw [h, momentDefect_constant]

/-- The cyclic lower bound fails at every admissible odd modulus and
every kernel length at least three, even with a strictly positive cyclic
input whose least positive period is the full modulus. -/
theorem no_odd_cyclic_lower_bound {n N : ℕ} (hn : 2 ≤ n) (ho : Odd N)
    (hsize : 2*n+1 < N) (C : ℝ) (hC : 0 < C) :
    ∃ (x : ℕ → ℝ) (y : ℤ → ℝ),
      (∀ i, 0 ≤ x i) ∧ (∀ j, 0 < y j) ∧ Function.Periodic y (N:ℤ) ∧
      (∀ s : ℤ, 0 < s → s < (N:ℤ) → ¬ Function.Periodic y s) ∧
      momentDefect N (fun k : ℕ => convolution n x y (k:ℤ)) <
        C * momentDefect (n+1) x * momentDefect N (fun k : ℕ => y (k:ℤ)) := by
  obtain ⟨m,hm⟩ := ho
  have he : N = 2*m+1 := by omega
  subst N
  obtain ⟨x,y,hx,hy,hper,hmin,hxpos,hypos,hzero⟩ := witness hn hsize
  refine ⟨x,y,hx,hy,hper,hmin,?_⟩
  rw [hzero]
  exact mul_pos (mul_pos hC hxpos) hypos

/-- In particular, restricting Phan's cyclic lower bound to prime moduli
does not make it true. -/
theorem no_prime_cyclic_lower_bound {n p : ℕ} (hn : 2 ≤ n) (hp : Nat.Prime p)
    (hsize : 2*n+1 < p) (C : ℝ) (hC : 0 < C) :
    ∃ (x : ℕ → ℝ) (y : ℤ → ℝ),
      (∀ i, 0 ≤ x i) ∧ (∀ j, 0 < y j) ∧ Function.Periodic y (p:ℤ) ∧
      (∀ s : ℤ, 0 < s → s < (p:ℤ) → ¬ Function.Periodic y s) ∧
      momentDefect p (fun k : ℕ => convolution n x y (k:ℤ)) <
        C * momentDefect (n+1) x * momentDefect p (fun k : ℕ => y (k:ℤ)) :=
  no_odd_cyclic_lower_bound hn (hp.odd_of_ne_two (by omega)) hsize C hC

#print axioms witness
#print axioms no_odd_cyclic_lower_bound
#print axioms no_prime_cyclic_lower_bound
end PrimeCyclic
