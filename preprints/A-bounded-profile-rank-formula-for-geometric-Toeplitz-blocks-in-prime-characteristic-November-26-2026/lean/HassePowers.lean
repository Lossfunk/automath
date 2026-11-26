import Residues
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor

open Polynomial Finset
open scoped Polynomial BigOperators
namespace ModularToeplitz
variable {F : Type*} [Field F]

open ToeplitzResidues

lemma geometric_dvd_mul_X_pow_iff {D : ℕ} (hD : 0 < D) (j : ℕ) (V : F[X]) :
    geom D ∣ X^j * V ↔ geom D ∣ V := by
  constructor
  · intro h
    have hd := geom_dvd_pow_sub_mod (F:=F) hD (D*j)
    rw [Nat.mul_mod_right, pow_zero] at hd
    have ha := dvd_mul_of_dvd_right h ((X:F[X])^((D-1)*j))
    have he : (D-1)*j+j = D*j := by
      have hD' : D-1+1=D := by omega
      calc
        _ = (D-1+1)*j := by rw [Nat.add_mul,one_mul]
        _ = _ := by rw [hD']
    rw [← mul_assoc,← pow_add,he] at ha
    have hb := dvd_mul_of_dvd_left hd V
    rw [sub_mul,one_mul] at hb
    simpa using dvd_sub ha hb
  · intro h
    exact dvd_mul_of_dvd_right h _

lemma geometricBezout {e : ℕ} (he : 0 < e) (hn : (e : F) ≠ 0) :
    ∃ a b : F[X], a * ToeplitzResidues.geom e + b * derivative (ToeplitzResidues.geom e) = 1 := by
  let n : F := (e:F)
  have hd := congrArg (derivative : F[X] → F[X]) (ToeplitzResidues.geom_mul (F:=F) e)
  rw [derivative_mul,derivative_sub,derivative_X,derivative_one,sub_zero,mul_one,derivative_sub,
    derivative_one,sub_zero,derivative_pow] at hd
  have he' : e-1+1 = e := by omega
  have hprod : X*(X-1)*derivative (ToeplitzResidues.geom e : F[X]) =
      C n * X^e - X*ToeplitzResidues.geom e := by
    calc
      _ = X * (derivative (ToeplitzResidues.geom e : F[X])*(X-1) + ToeplitzResidues.geom e) -
          X*ToeplitzResidues.geom e := by ring
      _ = X * (C n * X^(e-1) * 1) - X*ToeplitzResidues.geom e := by rw [hd,derivative_X]
      _ = _ := by
        have hX : (X:F[X])^e = X^(e-1)*X := he' ▸ (pow_succ (X:F[X]) (e-1))
        rw [hX]
        ring
  let b := C n⁻¹ * X*(X-1)
  have hb : b * derivative (ToeplitzResidues.geom e : F[X]) =
      X^e - C n⁻¹ *X*ToeplitzResidues.geom e := by
    calc
      _ = C n⁻¹ * (X*(X-1)*derivative (ToeplitzResidues.geom e : F[X])) := by dsimp [b]; ring
      _ = _ := by
        rw [hprod,mul_sub,← mul_assoc,← C_mul,inv_mul_cancel₀ hn,C_1,one_mul,← mul_assoc]
  refine ⟨C n⁻¹ * X - (X-1), b,?_⟩
  rw [hb,← sub_add_cancel (X^e : F[X]) 1,← ToeplitzResidues.geom_mul]
  ring

lemma topHasse (f q : F[X]) (k j : ℕ) (hj : j ≤ k) :
    f ∣ hasseDeriv j (f^k*q) - (if j = k then f.derivative^k*q else 0) := by
  induction k generalizing j q with
  | zero =>
    have : j = 0 := by omega
    subst j
    simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, hasseDeriv_mul]
    let z : ℕ × ℕ := if j = 0 then (0,0) else (1,j-1)
    have hz : z ∈ antidiagonal j := by
      dsimp [z]
      split <;> rename_i h <;> simp_all [mem_antidiagonal] <;> omega
    rw [← Finset.add_sum_erase _ _ hz, add_sub_right_comm]
    apply dvd_add
    · by_cases hzero : j = 0
      · subst j
        simp only [z, if_pos rfl, Prod.fst, Prod.snd, hasseDeriv_zero', Nat.zero_ne_add_one, if_false, sub_zero]
        exact dvd_mul_right _ _
      · have hpred : j-1 ≤ k := by omega
        have he : j-1 = k ↔ j = k+1 := by omega
        have hm := dvd_mul_of_dvd_right (ih q (j-1) hpred) f.derivative
        rw [mul_sub] at hm
        simp only [z, if_neg hzero, hasseDeriv_one'] 
        convert hm using 1
        split <;> rename_i h <;> simp_all [pow_succ', mul_assoc]
    · apply Finset.dvd_sum
      intro i hi
      have ha := mem_antidiagonal.mp (Finset.mem_erase.mp hi).2
      have hb := (Finset.mem_erase.mp hi).1
      have hi1 : i.1 ≠ 1 := by
        intro h
        have hz : j ≠ 0 := by omega
        have hh : i.2 = j-1 := by omega
        exact hb (by dsimp [z]; rw [if_neg hz]; exact Prod.ext h hh)
      by_cases hi0 : i.1 = 0
      · rw [hi0, hasseDeriv_zero']
        exact dvd_mul_right _ _
      · have hj' : i.2 < k := by omega
        have hh := ih q i.2 (by omega)
        rw [if_neg (by omega),sub_zero] at hh
        exact dvd_mul_of_dvd_right hh _

theorem power_dvd_iff_hasse {f V : F[X]} (cop : ∃ a b : F[X], a*f+b*f.derivative=1)
    (N : ℕ) : f^N ∣ V ↔ ∀ j<N, f ∣ hasseDeriv j V := by
  induction N with
  | zero => simp
  | succ N ih =>
    constructor
    · rintro ⟨q,rfl⟩ j hj
      simpa only [if_neg (show j ≠ N+1 by omega), sub_zero] using topHasse f q (N+1) j (by omega)
    · intro h
      obtain ⟨q,rfl⟩ := ih.mpr (fun j hj => h j (by omega))
      have hq : f ∣ f.derivative^N*q := by
        have hh := topHasse f q N N le_rfl
        rw [if_pos rfl] at hh
        simpa using dvd_sub (h N (by omega)) hh
      have hc : IsCoprime f (f.derivative^N) := (show IsCoprime f f.derivative from cop).pow_right
      obtain ⟨z,rfl⟩ := hc.dvd_of_dvd_mul_left hq
      exact ⟨z,by rw [pow_succ, mul_assoc]⟩

#print axioms power_dvd_iff_hasse
end ModularToeplitz
