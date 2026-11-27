import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open Polynomial
namespace MatrixSign.Optimality
noncomputable section
set_option maxHeartbeats 1500000

abbrev RP := Polynomial ℝ

structure NormalForm (p : RP) where
  U : RP
  V : RP
  L : RP
  u_degree : U.natDegree ≤ 8
  u_monic : U.coeff 8 = 1
  v_degree : V.natDegree ≤ 4
  l_degree : L.natDegree ≤ 4
  v_relation : V.coeff 3 = (U.coeff 7 / 2) * V.coeff 4
  l_relation : L.coeff 3 = (U.coeff 7 / 2) * L.coeff 4
  identity : p = U * U - V * V + L

private lemma sq8_3 {q : RP} (hq : q.natDegree ≤ 8) :
    (q*q).coeff 3 = 2*(q.coeff 0)*(q.coeff 3) + 2*(q.coeff 1)*(q.coeff 2) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  clear hq
  skip
  <;> ring

private lemma sq8_4 {q : RP} (hq : q.natDegree ≤ 8) :
    (q*q).coeff 4 = 2*(q.coeff 0)*(q.coeff 4) + 2*(q.coeff 1)*(q.coeff 3) + (q.coeff 2)*(q.coeff 2) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  clear hq
  skip
  <;> ring

private lemma sq8_5 {q : RP} (hq : q.natDegree ≤ 8) :
    (q*q).coeff 5 = 2*(q.coeff 0)*(q.coeff 5) + 2*(q.coeff 1)*(q.coeff 4) + 2*(q.coeff 2)*(q.coeff 3) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  clear hq
  skip
  <;> ring

private lemma sq8_6 {q : RP} (hq : q.natDegree ≤ 8) :
    (q*q).coeff 6 = 2*(q.coeff 0)*(q.coeff 6) + 2*(q.coeff 1)*(q.coeff 5) + 2*(q.coeff 2)*(q.coeff 4) + (q.coeff 3)*(q.coeff 3) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  clear hq
  skip
  <;> ring

private lemma sq8_7 {q : RP} (hq : q.natDegree ≤ 8) :
    (q*q).coeff 7 = 2*(q.coeff 0)*(q.coeff 7) + 2*(q.coeff 1)*(q.coeff 6) + 2*(q.coeff 2)*(q.coeff 5) + 2*(q.coeff 3)*(q.coeff 4) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  clear hq
  skip
  <;> ring

private lemma sq8_8 {q : RP} (hq : q.natDegree ≤ 8) :
    (q*q).coeff 8 = 2*(q.coeff 0)*(q.coeff 8) + 2*(q.coeff 1)*(q.coeff 7) + 2*(q.coeff 2)*(q.coeff 6) + 2*(q.coeff 3)*(q.coeff 5) + (q.coeff 4)*(q.coeff 4) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  clear hq
  skip
  <;> ring

private lemma sq8_9 {q : RP} (hq : q.natDegree ≤ 8) :
    (q*q).coeff 9 = 2*(q.coeff 1)*(q.coeff 8) + 2*(q.coeff 2)*(q.coeff 7) + 2*(q.coeff 3)*(q.coeff 6) + 2*(q.coeff 4)*(q.coeff 5) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  have hz (n : ℕ) (hn : 8 < n) : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn)
  norm_num [hz]
  <;> ring

private lemma sq8_10 {q : RP} (hq : q.natDegree ≤ 8) :
    (q*q).coeff 10 = 2*(q.coeff 2)*(q.coeff 8) + 2*(q.coeff 3)*(q.coeff 7) + 2*(q.coeff 4)*(q.coeff 6) + (q.coeff 5)*(q.coeff 5) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  have hz (n : ℕ) (hn : 8 < n) : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn)
  norm_num [hz]
  <;> ring

private lemma sq8_11 {q : RP} (hq : q.natDegree ≤ 8) :
    (q*q).coeff 11 = 2*(q.coeff 3)*(q.coeff 8) + 2*(q.coeff 4)*(q.coeff 7) + 2*(q.coeff 5)*(q.coeff 6) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  have hz (n : ℕ) (hn : 8 < n) : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn)
  norm_num [hz]
  <;> ring

private lemma sq8_12 {q : RP} (hq : q.natDegree ≤ 8) :
    (q*q).coeff 12 = 2*(q.coeff 4)*(q.coeff 8) + 2*(q.coeff 5)*(q.coeff 7) + (q.coeff 6)*(q.coeff 6) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  have hz (n : ℕ) (hn : 8 < n) : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn)
  norm_num [hz]
  <;> ring

private lemma sq8_13 {q : RP} (hq : q.natDegree ≤ 8) :
    (q*q).coeff 13 = 2*(q.coeff 5)*(q.coeff 8) + 2*(q.coeff 6)*(q.coeff 7) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  have hz (n : ℕ) (hn : 8 < n) : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn)
  norm_num [hz]
  <;> ring

private lemma sq8_14 {q : RP} (hq : q.natDegree ≤ 8) :
    (q*q).coeff 14 = 2*(q.coeff 6)*(q.coeff 8) + (q.coeff 7)*(q.coeff 7) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  have hz (n : ℕ) (hn : 8 < n) : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn)
  norm_num [hz]
  <;> ring

private lemma sq8_15 {q : RP} (hq : q.natDegree ≤ 8) :
    (q*q).coeff 15 = 2*(q.coeff 7)*(q.coeff 8) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  have hz (n : ℕ) (hn : 8 < n) : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn)
  norm_num [hz]
  <;> ring

private lemma sq8_16 {q : RP} (hq : q.natDegree ≤ 8) :
    (q*q).coeff 16 = (q.coeff 8)*(q.coeff 8) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  have hz (n : ℕ) (hn : 8 < n) : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn)
  norm_num [hz]
  <;> ring

private lemma sq4_3 {q : RP} (hq : q.natDegree ≤ 4) :
    (q*q).coeff 3 = 2*(q.coeff 0)*(q.coeff 3) + 2*(q.coeff 1)*(q.coeff 2) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  clear hq
  skip
  <;> ring

private lemma sq4_4 {q : RP} (hq : q.natDegree ≤ 4) :
    (q*q).coeff 4 = 2*(q.coeff 0)*(q.coeff 4) + 2*(q.coeff 1)*(q.coeff 3) + (q.coeff 2)*(q.coeff 2) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  clear hq
  skip
  <;> ring

private lemma sq4_5 {q : RP} (hq : q.natDegree ≤ 4) :
    (q*q).coeff 5 = 2*(q.coeff 1)*(q.coeff 4) + 2*(q.coeff 2)*(q.coeff 3) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  have hz (n : ℕ) (hn : 4 < n) : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn)
  norm_num [hz]
  <;> ring

private lemma sq4_6 {q : RP} (hq : q.natDegree ≤ 4) :
    (q*q).coeff 6 = 2*(q.coeff 2)*(q.coeff 4) + (q.coeff 3)*(q.coeff 3) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  have hz (n : ℕ) (hn : 4 < n) : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn)
  norm_num [hz]
  <;> ring

private lemma sq4_7 {q : RP} (hq : q.natDegree ≤ 4) :
    (q*q).coeff 7 = 2*(q.coeff 3)*(q.coeff 4) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  have hz (n : ℕ) (hn : 4 < n) : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn)
  norm_num [hz]
  <;> ring

private lemma sq4_8 {q : RP} (hq : q.natDegree ≤ 4) :
    (q*q).coeff 8 = (q.coeff 4)*(q.coeff 4) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  have hz (n : ℕ) (hn : 4 < n) : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn)
  norm_num [hz]
  <;> ring

private lemma sq4_9 {q : RP} (hq : q.natDegree ≤ 4) :
    (q*q).coeff 9 = 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  have hz (n : ℕ) (hn : 4 < n) : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn)
  norm_num [hz]
  <;> ring

private lemma sq4_10 {q : RP} (hq : q.natDegree ≤ 4) :
    (q*q).coeff 10 = 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  have hz (n : ℕ) (hn : 4 < n) : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn)
  norm_num [hz]
  <;> ring

private lemma sq4_11 {q : RP} (hq : q.natDegree ≤ 4) :
    (q*q).coeff 11 = 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  have hz (n : ℕ) (hn : 4 < n) : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn)
  norm_num [hz]
  <;> ring

private lemma sq4_12 {q : RP} (hq : q.natDegree ≤ 4) :
    (q*q).coeff 12 = 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  have hz (n : ℕ) (hn : 4 < n) : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn)
  norm_num [hz]
  <;> ring

private lemma sq4_13 {q : RP} (hq : q.natDegree ≤ 4) :
    (q*q).coeff 13 = 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  have hz (n : ℕ) (hn : 4 < n) : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn)
  norm_num [hz]
  <;> ring

private lemma sq4_14 {q : RP} (hq : q.natDegree ≤ 4) :
    (q*q).coeff 14 = 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  have hz (n : ℕ) (hn : 4 < n) : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn)
  norm_num [hz]
  <;> ring

private lemma sq4_15 {q : RP} (hq : q.natDegree ≤ 4) :
    (q*q).coeff 15 = 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  have hz (n : ℕ) (hn : 4 < n) : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn)
  norm_num [hz]
  <;> ring

private lemma sq4_16 {q : RP} (hq : q.natDegree ≤ 4) :
    (q*q).coeff 16 = 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add]
  have hz (n : ℕ) (hn : 4 < n) : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hn)
  norm_num [hz]
  <;> ring

def u7 (p : RP) : ℝ := (p.coeff 15 - (2*0*1))/2
def u6 (p : RP) : ℝ := (p.coeff 14 - (2*0*1 + u7 p*u7 p))/2
def u5 (p : RP) : ℝ := (p.coeff 13 - (2*0*1 + 2*u6 p*u7 p))/2
def u4 (p : RP) : ℝ := (p.coeff 12 - (2*0*1 + 2*u5 p*u7 p + u6 p*u6 p))/2
def u3 (p : RP) : ℝ := (p.coeff 11 - (2*0*1 + 2*u4 p*u7 p + 2*u5 p*u6 p))/2
def u2 (p : RP) : ℝ := (p.coeff 10 - (2*0*1 + 2*u3 p*u7 p + 2*u4 p*u6 p + u5 p*u5 p))/2
def u1 (p : RP) : ℝ := (p.coeff 9 - (2*0*1 + 2*u2 p*u7 p + 2*u3 p*u6 p + 2*u4 p*u5 p))/2
def c7 (p : RP) : ℝ := 2*0*u7 p + 2*u1 p*u6 p + 2*u2 p*u5 p + 2*u3 p*u4 p
def c8 (p : RP) : ℝ := 2*0*1 + 2*u1 p*u7 p + 2*u2 p*u6 p + 2*u3 p*u5 p + u4 p*u4 p
def InvI (p : RP) : ℝ := c7 p - p.coeff 7 - u7 p*(c8 p - p.coeff 8)
def u0 (p : RP) (H : ℝ) : ℝ := (p.coeff 8 + H - c8 p)/2
def ww (p : RP) : ℝ := u7 p / 2
def D3 (p : RP) (H : ℝ) : ℝ := (2*u0 p H*u3 p + 2*u1 p*u2 p) - p.coeff 3
def D4 (p : RP) (H : ℝ) : ℝ := (2*u0 p H*u4 p + 2*u1 p*u3 p + u2 p*u2 p) - p.coeff 4
def D5 (p : RP) (H : ℝ) : ℝ := (2*u0 p H*u5 p + 2*u1 p*u4 p + 2*u2 p*u3 p) - p.coeff 5
def D6 (p : RP) (H : ℝ) : ℝ := (2*u0 p H*u6 p + 2*u1 p*u5 p + 2*u2 p*u4 p + u3 p*u3 p) - p.coeff 6
def aa (p : RP) (H : ℝ) : ℝ := (D6 p H - ww p^2*H)/2
def bb (p : RP) (H : ℝ) : ℝ := (D5 p H - 2*ww p*aa p H)/2
def InvJ (p : RP) (H : ℝ) : ℝ := H*(-D3 p H + ww p*D4 p H - 2*ww p^2*bb p H) + 2*aa p H*bb p H - ww p*(aa p H)^2

theorem invariants_necessary {p : RP} (h : NormalForm p) :
    InvI p = 0 ∧ ∃ H ≥ 0, InvJ p H = 0 := by
  obtain ⟨U,V,L,hU,hU8,hV,hL,hV3,hL3,hid⟩ := h
  let z := V.coeff 4
  let a := V.coeff 2
  let b := V.coeff 1
  let H := z^2
  have hh (n : ℕ) : p.coeff n = (U*U).coeff n - (V*V).coeff n + L.coeff n := by
    conv_lhs => rw [hid, coeff_add, coeff_sub]
  have hzV (n : ℕ) (h : 8 < n) : (V*V).coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le.trans (by omega)) h)
  have hzL (n : ℕ) (h : 4 < n) : L.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hL h)

  have h7 : U.coeff 7 = u7 p := by
    have hs := hh 15
    rw [hzV _ (by decide), hzL _ (by decide), sq8_15 hU, hU8] at hs
    unfold u7
    linarith only [hs]

  have h6 : U.coeff 6 = u6 p := by
    have hs := hh 14
    rw [hzV _ (by decide), hzL _ (by decide), sq8_14 hU, hU8, h7] at hs
    unfold u6
    linarith only [hs]

  have h5 : U.coeff 5 = u5 p := by
    have hs := hh 13
    rw [hzV _ (by decide), hzL _ (by decide), sq8_13 hU, hU8, h7, h6] at hs
    unfold u5
    linarith only [hs]

  have h4 : U.coeff 4 = u4 p := by
    have hs := hh 12
    rw [hzV _ (by decide), hzL _ (by decide), sq8_12 hU, hU8, h7, h6, h5] at hs
    unfold u4
    linarith only [hs]

  have h3 : U.coeff 3 = u3 p := by
    have hs := hh 11
    rw [hzV _ (by decide), hzL _ (by decide), sq8_11 hU, hU8, h7, h6, h5, h4] at hs
    unfold u3
    linarith only [hs]

  have h2 : U.coeff 2 = u2 p := by
    have hs := hh 10
    rw [hzV _ (by decide), hzL _ (by decide), sq8_10 hU, hU8, h7, h6, h5, h4, h3] at hs
    unfold u2
    linarith only [hs]

  have h1 : U.coeff 1 = u1 p := by
    have hs := hh 9
    rw [hzV _ (by decide), hzL _ (by decide), sq8_9 hU, hU8, h7, h6, h5, h4, h3, h2] at hs
    unfold u1
    linarith only [hs]


  have hv3 : V.coeff 3 = ww p*z := by simpa [ww,z,h7] using hV3
  have hl3 : L.coeff 3 = ww p*L.coeff 4 := by simpa [ww,h7] using hL3
  have hC8 := hh 8
  rw [sq8_8 hU, sq4_8 hV, hzL _ (by decide),hU8,h7,h6,h5,h4,h3,h2,h1] at hC8
  change _ = _ - z*z + _ at hC8
  have hU0 : U.coeff 0 = u0 p H := by
    unfold u0 c8
    dsimp [H]
    linarith only [hC8, show z^2 = z*z by ring]
  have hC7 := hh 7
  rw [sq8_7 hU, sq4_7 hV, hzL _ (by decide),hv3,hU0,h7,h6,h5,h4,h3,h2,h1] at hC7
  change _ = _ - (2*(ww p*z))*z + _ at hC7
  refine ⟨?_, H, sq_nonneg _, ?_⟩
  · unfold InvI c7 u0 ww at *
    dsimp [H] at hC7
    linear_combination -hC7

  have d6 := hh 6
  rw [sq8_6 hU, sq4_6 hV, hU0,h6,h5,h4,h3,h2,h1, hv3, hzL _ (by decide)] at d6
  have d5 := hh 5
  rw [sq8_5 hU, sq4_5 hV, hU0,h5,h4,h3,h2,h1, hv3, hzL _ (by decide)] at d5
  have d4 := hh 4
  rw [sq8_4 hU, sq4_4 hV, hU0,h4,h3,h2,h1, hv3] at d4
  have d3 := hh 3
  rw [sq8_3 hU, sq4_3 hV, hU0,h3,h2,h1, hv3, hl3] at d3

  change _ = _ - (2*a*z+(ww p*z)*(ww p*z)) + _ at d6
  change _ = _ - (2*b*z+2*a*(ww p*z)) + _ at d5
  have hA : aa p H = a*z := by
    unfold aa D6
    dsimp [H]
    linear_combination -d6/2
  have hB : bb p H = b*z := by
    unfold bb D5
    rw [hA]
    linear_combination -d5/2
  change _ = _ - (2*(V.coeff 0)*z+2*b*(ww p*z)+a*a) + L.coeff 4 at d4
  change _ = _ - (2*(V.coeff 0)*(ww p*z)+2*b*a) + ww p*L.coeff 4 at d3
  unfold InvJ D3 D4
  rw [hA,hB]
  dsimp [H]
  linear_combination z^2*d3 - z^2*ww p*d4

#print axioms invariants_necessary
end
end MatrixSign.Optimality
