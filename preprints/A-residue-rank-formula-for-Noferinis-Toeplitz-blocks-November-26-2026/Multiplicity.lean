import Residues
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

open Polynomial
open scoped Polynomial
namespace ToeplitzResidues
variable {F : Type*} [Field F] [CharZero F]

lemma geom_derivative_bezout {D : ℕ} (hD : 0 < D) :
    ∃ a b : F[X], a * geom D + b * derivative (geom D) = 1 := by
  let n : F := (D:F)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have he := congrArg (derivative : F[X] → F[X]) (geom_mul (F:=F) D)
  rw [derivative_mul,derivative_sub,derivative_X,derivative_one,sub_zero,mul_one,derivative_sub,derivative_one,sub_zero,derivative_pow] at he
  have hD' : D-1+1 = D := by omega
  have hprod : X*(X-1)*derivative (geom D : F[X]) =
      C n * X^D - X*geom D := by
    calc
      _ = X * (derivative (geom D : F[X])*(X-1) + geom D) - X*geom D := by ring
      _ = X * (C n * X^(D-1) * 1) - X*geom D := by rw [he,derivative_X]
      _ = _ := by
        have hX : (X:F[X])^D = X^(D-1)*X :=
          hD' ▸ (pow_succ (X:F[X]) (D-1))
        rw [hX]
        ring
  set b := C n⁻¹ * X*(X-1)
  have hb : b * derivative (geom D : F[X]) = X^D - C n⁻¹ *X*geom D := by
    calc
      _ = C n⁻¹ * (X*(X-1)*derivative (geom D : F[X])) := by dsimp [b]; ring
      _ = _ := by
        rw [hprod,mul_sub,← mul_assoc,← C_mul,inv_mul_cancel₀ hn,C_1,one_mul,← mul_assoc]
  refine ⟨C n⁻¹ * X - (X-1), b,?_⟩
  rw [hb,← sub_add_cancel (X^D : F[X]) 1,← geom_mul]
  ring

lemma lift_power {p q : F[X]} (hp : p ≠ 0) (cop : ∃ a b, a*p+b*derivative p=1)
    (k : ℕ) (hd : p^(k+1) ∣ derivative (p^(k+1)*q)) : p ∣ q := by
  have hd₂ : p^(k+1) ∣ p^(k+1)*derivative q := dvd_mul_right _ _
  rw [derivative_mul] at hd
  have hm : p^(k+1) ∣ derivative (p^(k+1))*q := by simpa using dvd_sub hd hd₂
  have hmul : p^k*p ∣ p^k*(C (k+1:F)*derivative p*q) := by
    have eq : derivative (p^(k+1))*q = p^k*(C (k+1:F)*derivative p*q) := by
      rw [derivative_pow_succ]
      ring
    rw [eq,pow_succ] at hm
    exact hm
  obtain ⟨z,hz⟩ := hmul
  have hcut : C (k+1:F)*derivative p*q = p*z := by
    apply mul_left_cancel₀ (pow_ne_zero k hp)
    calc
      _ = (p^k*p)*z := hz
      _ = _ := by ring
  have hunit : (k+1:F) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero k
  have hdp : p ∣ derivative p*q := by
    refine ⟨C ((k+1:F)⁻¹)*z,?_⟩
    calc
      _ = C ((k+1:F)⁻¹)*(C (k+1:F)*derivative p*q) := by
        rw [← mul_assoc _ _ q,← mul_assoc,← C_mul,inv_mul_cancel₀ hunit,C_1,one_mul]
      _ = _ := by rw [hcut]; ring
  obtain ⟨a,b,h⟩ := cop
  have h₁ : p ∣ a*p*q := by
    refine ⟨a*q,?_⟩
    ring
  have h₂ : p ∣ b*derivative p*q := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right hdp _
  have he : a*p*q + b*derivative p*q = q := by rw [← add_mul,h,one_mul]
  rw [← he]
  exact dvd_add h₁ h₂

theorem power_dvd_iff_derivatives {p U : F[X]} (hp : p ≠ 0)
    (cop : ∃ a b, a*p+b*derivative p=1) (L : ℕ) :
    p^L ∣ U ↔ ∀ j < L, p ∣ derivative^[j] U := by
  constructor
  · intro h j hj
    have hh := pow_sub_dvd_iterate_derivative_of_pow_dvd j h
    exact (dvd_pow_self _ (by omega : L-j ≠ 0)).trans hh
  · induction L generalizing U with
    | zero => intro _; simp
    | succ L ih =>
      intro h
      cases L with
      | zero =>
        simpa using h 0 (by decide)
      | succ k =>
        obtain ⟨q,hq⟩ := ih (fun j hj => h j (by omega))
        have hd : p^(k+1) ∣ derivative U := by
          apply ih
          intro j hj
          rw [← Function.iterate_succ_apply]
          exact h (j+1) (by omega)
        rw [hq] at hd
        obtain ⟨t,ht⟩ := lift_power hp cop k hd
        refine ⟨t,?_⟩
        rw [hq,ht,pow_succ]
        ring

theorem geometric_power_dvd_iff_derivatives {D : ℕ} (hD : 0 < D) (L : ℕ) (U : F[X]) :
    (geom D)^L ∣ U ↔ ∀ j < L, geom D ∣ derivative^[j] U :=
  power_dvd_iff_derivatives (monic_geom_sum_X hD.ne').ne_zero (geom_derivative_bezout hD) L

#print axioms geometric_power_dvd_iff_derivatives
end ToeplitzResidues
