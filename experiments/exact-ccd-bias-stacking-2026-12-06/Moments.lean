import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped BigOperators

theorem moment_expand {I : Type} (s : Finset I) (v : I → ℝ) (c : ℝ) :
    (∑ i ∈ s,(v i-c)^2) =
      (∑ i ∈ s,(v i)^2) - (2*c)*(∑ i ∈ s,v i) + (s.card:ℝ)*c^2 := by
  calc
    _ = ∑ i ∈ s, ((v i)^2 - (2*c)*v i + c^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      simp

theorem centered_spread {I : Type} (s : Finset I) (v : I → ℝ)
    (h : (s.card : ℝ) ≠ 0) :
    let n : ℝ := s.card
    let m := ∑ i ∈ s,v i
    let q := ∑ i ∈ s,(v i)^2
    n * (∑ i ∈ s, (v i-m/n)^2) = n*q-m^2 := by
  dsimp
  rw [moment_expand]
  field_simp
  ring

theorem threshold_square (n x s q k : ℝ) (hn : n ≠ 0) :
    (x-s/n)^2 > k^2*(n*q-s^2)/n^2 ↔ (n*x-s)^2 > k^2*(n*q-s^2) := by
  have hp : 0 < n^2 := sq_pos_of_ne_zero hn
  have e : (x-s/n)^2 * n^2 = (n*x-s)^2 := by
    field_simp
    ring
  rw [gt_iff_lt,div_lt_iff₀ hp,e]

theorem moment_guard (n v m q k : Int)
    (hn : 0 ≤ n ∧ n ≤ 512) (hv : 0 ≤ v ∧ v ≤ 65535)
    (hm : 0 ≤ m ∧ m ≤ 33553920) (hq : 0 ≤ q ∧ q ≤ 2198956147200)
    (hk : 0 ≤ k ∧ k ≤ 8)
    (hd : 0 ≤ n*q-m*m) :
    0 ≤ (n*v-m)^2 ∧ (n*v-m)^2 < 9223372036854775808 ∧
    0 ≤ k*k*(n*q-m*m) ∧ k*k*(n*q-m*m) < 9223372036854775808 := by
  have p : 0 ≤ n*v := mul_nonneg hn.1 hv.1
  have u : n*v ≤ 33553920 := by
    have h := mul_le_mul hn.2 hv.2 hv.1 (by omega : 0 ≤ (512:Int))
    omega
  have a : -33553920 ≤ n*v-m := by omega
  have b : n*v-m ≤ 33553920 := by omega
  have s : (n*v-m)^2 ≤ 33553920^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ n*v-m+33553920 by omega)]
  have z : 0 ≤ k*k := mul_nonneg hk.1 hk.1
  have kz : k*k ≤ 64 := by nlinarith [mul_nonneg (show 0 ≤ 8-k by omega) hk.1]
  have nq : n*q ≤ 1125865547366400 := by
    have h := mul_le_mul hn.2 hq.2 hq.1 (by omega : 0 ≤ (512:Int))
    omega
  have f : n*q-m*m ≤ 1125865547366400 := by nlinarith [sq_nonneg m]
  have g := mul_le_mul kz f hd (by omega : 0 ≤ (64:Int))
  exact ⟨sq_nonneg _, by omega, mul_nonneg z hd, by omega⟩

#print axioms moment_expand
#print axioms centered_spread
#print axioms threshold_square
#print axioms moment_guard

theorem pixel_stack_bounds (xs : List Int)
    (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 65535) :
    (0 ≤ xs.sum ∧ xs.sum ≤ (xs.length : Int)*65535) ∧
    (0 ≤ (xs.map (fun x => x*x)).sum ∧
         (xs.map (fun x => x*x)).sum ≤ (xs.length : Int)*4294836225) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs : ∀ v ∈ xs, 0 ≤ v ∧ v ≤ 65535 :=
      fun v hv => h v (by simp [hv])
    have hi := ih hxs
    have hsq : 0 ≤ x*x := mul_nonneg hx.1 hx.1
    have hsq2 : x*x ≤ 4294836225 := by
      have hx' := mul_le_mul hx.2 hx.2 hx.1 (by omega : 0 ≤ (65535 : Int))
      omega
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons]
    omega

#print axioms pixel_stack_bounds

/-- In n exposures with exactly one differing value, that value is at
sqrt(n-1) standard deviations, exactly. When n=k²+1, the boundary is kσ. -/
theorem lone_deviation_on_boundary (n x y : ℝ) :
    (n*x - (x+(n-1)*y))^2 =
      (n-1)*(n*(x^2+(n-1)*y^2) - (x+(n-1)*y)^2) := by ring

#print axioms lone_deviation_on_boundary

theorem moments_shift (n x s q c : ℝ) :
    (n*(x+c)-(s+n*c), n*(q+2*c*s+n*c*c)-(s+n*c)^2) =
      (n*x-s, n*q-s^2) := by
  congr 1 <;> ring

#print axioms moments_shift
