import EvalMinor
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Eval.Degree

open scoped BigOperators Matrix
open Polynomial
namespace Coverage
variable {R : Type*} [CommRing R]
abbrev Sq (R : Type*) := TrivSqZeroExt R R

theorem sq_compatible : Compatible (semiringOps (Sq R)) (dualOps R)
    (fun a b => (TrivSqZeroExt.fst a,TrivSqZeroExt.snd a)=b) := by
  constructor
  · rfl
  · rfl
  · rintro a b _ _ rfl rfl
    rfl
  · rintro a b _ _ rfl rfl
    apply Prod.ext
    · rfl
    · change (a*b).snd = a.fst*b.snd+a.snd*b.fst
      simp [TrivSqZeroExt.snd_mul,smul_eq_mul,mul_comm]

theorem snd_const_pow (r : R) (n : ℕ) :
    (TrivSqZeroExt.inl r ^ n : Sq R) = TrivSqZeroExt.inl (r^n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ,pow_succ,ih]
    apply TrivSqZeroExt.ext <;> simp [smul_eq_mul]

theorem image_of_evaluation (P : Program k) (f : Form k) (D : ℕ)
    (x : Fin k → R) (indices : Fin (D+1) → Fin k) (hD : bound P f ≤ D) :
    sampleMinor P f D x indices =
      Matrix.vandermonde (fun i : Fin (D+1) => (i.val:R)) * minor P f D x indices := by
  ext i j
  let τ : Fin k → Sq R := fun u => (x u,oneAt (indices j) u)
  let v : Sq R := TrivSqZeroExt.inl (i.val:R)
  let Q : (Sq R)[X] := polynomial τ P f
  have he : (Q.eval v).snd = sampleMinor P f D x indices i j := by
    rw [eval_output]
    have h := scRun_rel (sq_compatible (R:=R)) (θ:=τ)
      (φ:=fun u => (x u,oneAt (indices j) u))
      (fun _ => rfl) (t:=v) (u:=(i.val,0)) rfl P f
    exact congrArg Prod.snd h
  have hcoeff (l : Fin (D+1)) : (Q.coeff l.val).snd = minor P f D x indices l j := by
    have hl : l.val≤D := Nat.le_of_lt_succ l.isLt
    change (Q.coeff l.val).snd = entry (column P f D x (indices j)) l.val
    rw [entry_column,← run_poly P f D τ l.val hl]
    have h := run_rel (sq_compatible (R:=R)) D (θ:=τ)
      (φ:=fun u => (x u,oneAt (indices j) u)) (fun _ => rfl) P f l.val hl
    exact congrArg Prod.snd h
  have hd : Q.natDegree < D+1 := by
    exact Nat.lt_succ_of_le ((degree_bound P f τ).trans hD)
  rw [← he,Polynomial.eval_eq_sum_range' hd,← Fin.sum_univ_eq_sum_range,Matrix.mul_apply]
  simp only [TrivSqZeroExt.snd_sum,TrivSqZeroExt.snd_mul,v,snd_const_pow,TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.fst_inl,smul_zero,zero_add,op_smul_eq_smul,smul_eq_mul,zero_mul,zero_add,Matrix.vandermonde_apply,hcoeff]
  apply Finset.sum_congr rfl
  intro l _
  simp [mul_comm]

theorem det_from_samples (P : Program k) (f : Form k) (D : ℕ)
    (x : Fin k → R) (indices : Fin (D+1) → Fin k) (hD : bound P f ≤ D)
    (h : (sampleMinor P f D x indices).det ≠ 0) : (minor P f D x indices).det ≠ 0 := by
  intro h₀
  rw [image_of_evaluation P f D x indices hD,Matrix.det_mul,h₀,mul_zero] at h
  contradiction

end Coverage
#print axioms Coverage.det_from_samples
