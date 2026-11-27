import Invariants
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.Coprime.Lemmas

open Polynomial
namespace MatrixSign.Optimality
noncomputable section

def Endpoints (p : RP) (a b : ℕ) : Prop :=
  p.eval 0 = 0 ∧ p.eval 1 ≠ 0 ∧ X^a ∣ p ∧ (X-1)^b ∣ (p-C (p.eval 1))

lemma derivative_dvd {p : RP} {a b : ℕ} (h : Endpoints p a b) :
    ((X : RP)^(a-1)*(X-1)^(b-1)) ∣ p.derivative := by
  have h0 := pow_sub_one_dvd_derivative_of_pow_dvd h.2.2.1
  have h1 := pow_sub_one_dvd_derivative_of_pow_dvd h.2.2.2
  rw [derivative_sub,derivative_C,sub_zero] at h1
  have hc : IsCoprime (X : RP) (X-1) := ⟨1,-1,by ring⟩
  exact (hc.pow (m := a-1) (n := b-1)).mul_dvd h0 h1

lemma XsubOne_monic : (X-1 : RP).Monic := by simpa using monic_X_sub_C (1:ℝ)
lemma XsubOne_degree : (X-1 : RP).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ℝ)

lemma endpoint_degree {p : RP} {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Endpoints p a b) :
    a + b ≤ p.natDegree + 1 := by
  have hp : p.derivative ≠ 0 := by
    intro hd
    have hp := eq_C_of_derivative_eq_zero hd
    have h0 := h.1
    have h1 := h.2.1
    rw [hp,eval_C] at h0 h1
    exact h1 h0
  have hbase : (((X : RP)^(a-1)*(X-1)^(b-1))).natDegree = a-1+(b-1) := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ XsubOne_monic.ne_zero), natDegree_pow, natDegree_pow,natDegree_X,XsubOne_degree]; simp
  have hdeg := natDegree_le_of_dvd (derivative_dvd h) hp
  rw [hbase] at hdeg
  have hder := natDegree_derivative_le p
  have hn : p.natDegree ≠ 0 := by intro H; exact hp (derivative_of_natDegree_zero H)
  omega

lemma momentFamily_shape {p : RP} {a b : ℕ} (h : Endpoints p a b)
    (hd : p.natDegree ≤ 16) (hlead : p.coeff 16 = 1) (ha : 0 < a) (hb : 0 < b) (hs : 16 ≤ a+b) :
    (a+b = 17 ∧ p.derivative = C (16:ℝ)*X^(a-1)*(X-1)^(b-1)) ∨
      (a+b = 16 ∧ ∃ t : ℝ, p.derivative = C (16:ℝ)*X^(a-1)*(X-1)^(b-1)*(X+C t)) := by
  let Q : RP := X^(a-1)*(X-1)^(b-1)
  have hc : Q.Monic := (monic_X.pow _).mul (XsubOne_monic.pow _)
  have hq : Q.natDegree = a+b-2 := by
    unfold Q
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ XsubOne_monic.ne_zero), natDegree_pow,natDegree_pow,natDegree_X,XsubOne_degree]
    omega
  have h16 : p.derivative.coeff 15 = 16 := by norm_num [coeff_derivative, hlead]
  have hn : p.derivative ≠ 0 := by intro hz; rw [hz,coeff_zero] at h16; norm_num at h16
  have hp : p.derivative.natDegree = 15 := by
    apply le_antisymm ((natDegree_derivative_le p).trans (by omega))
    apply le_of_not_gt
    intro hh
    rw [coeff_eq_zero_of_natDegree_lt hh] at h16
    norm_num at h16
  have hlead' : p.derivative.leadingCoeff = 16 := by unfold leadingCoeff; rw [hp,h16]
  obtain ⟨A,hA⟩ := derivative_dvd h
  change p.derivative = Q * A at hA
  have hne : A ≠ 0 := by
    intro hZ
    simp [hZ] at hA
    exact hn hA
  have hpA := hp
  rw [hA, natDegree_mul hc.ne_zero hne,hq] at hpA
  have hLA := hlead'
  rw [hA,leadingCoeff_mul,hc.leadingCoeff,one_mul] at hLA
  by_cases ht : a+b = 17
  · left
    have hA0 : A.natDegree = 0 := by omega
    have hAeq : A = C 16 := by
      rw [eq_C_of_natDegree_le_zero hA0.le]
      have he := hLA
      unfold leadingCoeff at he
      rw [hA0] at he
      rw [he]
    refine ⟨ht,?_⟩
    rw [hA,hAeq]
    unfold Q
    ring
  · right
    have hA1 : A.natDegree = 1 := by omega
    have hAcoeff : A.coeff 1 = 16 := by simpa [leadingCoeff,hA1] using hLA
    refine ⟨by omega,A.coeff 0/16,?_⟩
    conv_lhs => rw [hA, eq_X_add_C_of_natDegree_le_one hA1.le, hAcoeff]
    unfold Q
    have he : C (16:ℝ)*(X+C (A.coeff 0/16)) = C 16*X+C (A.coeff 0) := by
      rw [mul_add, ← C_mul]
      congr 1
      congr 1
      ring
    conv_lhs => rw [← he]
    ring

end
end MatrixSign.Optimality
