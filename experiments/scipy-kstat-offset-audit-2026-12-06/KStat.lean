import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace KStat

def mean {ι : Type*} (s : Finset ι) (x : ι → ℚ) : ℚ :=
  (∑ i ∈ s, x i)/(s.card : ℚ)

theorem mean_translate {ι : Type*} (s : Finset ι) (x : ι → ℚ) (a : ℚ)
    (hne : s.card ≠ 0) :
    mean s (fun i => x i + a) = mean s x + a := by
  have hs : (s.card : ℚ) ≠ 0 := by exact_mod_cast hne
  unfold mean
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

theorem central_sums_translate {ι : Type*} (s : Finset ι) (x : ι → ℚ) (a : ℚ)
    (p : ℕ) (hne : s.card ≠ 0) :
    (∑ i ∈ s, ((x i+a) - mean s (fun i => x i+a))^p) =
      (∑ i ∈ s, (x i - mean s x)^p) := by
  rw [mean_translate s x a hne]
  apply Finset.sum_congr rfl
  intro i hi
  have h : x i + a - (mean s x+a) = x i - mean s x := by ring
  rw [h]

theorem rebase_4 {ι : Type*} (s : Finset ι) (x : ι → ℚ) (a b : ℚ) :
    (∑ i ∈ s, (x i - a)^4) =
      (∑ i ∈ s, (x i-b)^4) + 4*(b-a)*(∑ i ∈ s, (x i-b)^3) +
        6*(b-a)^2*(∑ i ∈ s, (x i-b)^2) +
        4*(b-a)^3*(∑ i ∈ s, (x i-b)) + (s.card : ℚ)*(b-a)^4 := by
  calc
    _ = ∑ i ∈ s, ((x i-b)^4 + 4*(b-a)*(x i-b)^3 +
        6*(b-a)^2*(x i-b)^2 + 4*(b-a)^3*(x i-b) + (b-a)^4) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]

theorem int64_span (a b : ℤ) (la : -(2^63 : ℤ) ≤ a) (ua : a < 2^63)
    (lb : -(2^63 : ℤ) ≤ b) (ub : b < 2^63) :
    -(2^64 : ℤ) < a-b ∧ a-b < 2^64 := by omega

/-- The integer sample [0,1,2,4,8], before adding its large exact offset. -/
theorem int_fixture :
    let x : List ℚ := [0,1,2,4,8]
    let m (p : ℕ) := (x.map (fun i => (i-x.sum/5)^p)).sum/5
    (5*m 2)/4=10 ∧ (25*m 3)/12=75/2 ∧ (25*(6*m 4-12*(m 2)^2))/24=105 := by norm_num [List.sum_cons]

#print axioms mean_translate
#print axioms central_sums_translate
#print axioms rebase_4
#print axioms int64_span
#print axioms int_fixture

/-- General binomial translation; the checker's additive summaries use this
    through order four, on an exact integer grid. -/
theorem rebase_power (x a b : ℚ) (p : ℕ) :
    (x-a)^p = ∑ j ∈ Finset.range (p+1), (p.choose j : ℚ) * (b-a)^(p-j)*(x-b)^j := by
  rw [show x-a = (x-b)+(b-a) by ring, add_pow]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem float_mean_control :
    let ys : List ℚ := [0,4,8,16,36]
    let m (center : ℚ) (p : ℕ) := (ys.map (fun y => (y-center)^p)).sum/5
    let k4 (c : ℚ) := 25*(6*m c 4 - 12*(m c 2)^2)/24
    k4 12 = 113472 ∧ k4 (64/5) = 368256/5 := by
  norm_num [List.sum_cons]

#print axioms rebase_power
#print axioms float_mean_control
end KStat
