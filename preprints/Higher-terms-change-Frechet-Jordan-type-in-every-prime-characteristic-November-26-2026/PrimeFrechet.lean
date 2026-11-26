import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace PrimeFrechet
open MvPolynomial Finset
open scoped BigOperators

abbrev P := MvPolynomial Bool (ZMod 2)
noncomputable abbrev Xp : P := X false
noncomputable abbrev Yp : P := X true

noncomputable def rectIdeal (m n : ℕ) : Ideal P := Ideal.span ({Xp^m,Yp^n} : Set P)
abbrev Rect (m n : ℕ) := P ⧸ rectIdeal m n

noncomputable def mon (i j : ℕ) : P := Xp^i * Yp^j
noncomputable def degAt (i j : ℕ) : Bool →₀ ℕ := Finsupp.single false i + Finsupp.single true j

lemma mon_eq (i j : ℕ) : mon i j = monomial (degAt i j) (1 : ZMod 2) := by
  rw [mon,degAt,X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul,mul_one]

lemma degAt_false (i j : ℕ) : degAt i j false = i := by simp [degAt]
lemma degAt_true (i j : ℕ) : degAt i j true = j := by simp [degAt]

theorem coeff_vanish_ideal {m n i j : ℕ} (him : i<m) (hjn : j<n)
    {f : P} (hf : f ∈ rectIdeal m n) : coeff (degAt i j) f = 0 := by
  obtain ⟨c,d,he⟩ := Ideal.mem_span_pair.mp hf
  rw [←he,coeff_add]
  have hl : ¬ Finsupp.single false m ≤ degAt i j := by
    intro h
    have t := h false
    simp [degAt] at t
    omega
  have hr : ¬ Finsupp.single true n ≤ degAt i j := by
    intro h
    have t := h true
    simp [degAt] at t
    omega
  rw [X_pow_eq_monomial,X_pow_eq_monomial,coeff_mul_monomial',coeff_mul_monomial',if_neg hl,if_neg hr,zero_add]

noncomputable def q (m n : ℕ) : P →+* Rect m n := Ideal.Quotient.mk _

lemma q_xpow (m n : ℕ) : q m n (Xp^m)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
  (Ideal.subset_span (by simp))
lemma q_ypow (m n : ℕ) : q m n (Yp^n)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
  (Ideal.subset_span (by simp))

lemma q_mon_zero (m n i j : ℕ) (h : (m ≤ i) ∨ (n ≤ j)) : q m n (mon i j)=0 := by
  rcases h with h|h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [mon,pow_add,map_mul,map_mul,q_xpow,zero_mul,zero_mul]
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [mon,pow_add,map_mul,map_mul,q_ypow,zero_mul,mul_zero]

lemma coeff_mon (i j a b : ℕ) :
    coeff (degAt i j) (mon a b) = if a=i ∧ b=j then 1 else 0 := by
  rw [mon_eq,coeff_monomial]
  have he : degAt a b = degAt i j ↔ a=i ∧ b=j := by
    constructor
    · intro h
      have e := congrArg (fun f : Bool →₀ ℕ => f false) h
      have d := congrArg (fun f : Bool →₀ ℕ => f true) h
      exact ⟨by simpa only [degAt_false] using e,by simpa only [degAt_true] using d⟩
    · rintro ⟨rfl,rfl⟩; rfl
  simp [he,eq_comm]

noncomputable def geom (d : ℕ) : P := ∑ i ∈ range (d+1), mon i (d-i)

lemma geom3 : geom 3 = Yp^3 + Xp*Yp^2 + Xp^2*Yp + Xp^3 := by
  norm_num [geom,Finset.sum_range_succ,mon]

lemma geom5 : geom 5 = Yp^5 + Xp*Yp^4 + Xp^2*Yp^3 + Xp^3*Yp^2 + Xp^4*Yp + Xp^5 := by
  norm_num [geom,Finset.sum_range_succ,mon]

instance : CharP P 2 where
  cast_eq_zero_iff n := by
    rw [← CharP.cast_eq_zero_iff (ZMod 2) 2 n, ← map_natCast (C : ZMod 2 →+* P), map_eq_zero_iff _ (C_injective Bool (ZMod 2))]

lemma two_eq_zero : (2 : P) = 0 := by
  exact CharP.cast_eq_zero P 2

local notation "mono" i:max j:max => (Xp^i * Yp^j)

lemma geom3_sq : (geom 3)^2 =
    mon 0 6 + mon 2 4 + mon 4 2 + mon 6 0 := by
  rw [geom3]
  simp only [mon]
  linear_combination (mono 1 5 + mono 2 4 + 2 * mono 3 3 + mono 4 2 + mono 5 1) * two_eq_zero

lemma geom3_cube : (geom 3)^3 =
    mon 0 9 + mon 1 8 + mon 8 1 + mon 9 0 := by
  rw [geom3]
  simp only [mon]
  linear_combination (mono 1 8 + 3 * mono 2 7 + 5 * mono 3 6 + 6 * mono 4 5 + 6 * mono 5 4 + 5 * mono 6 3 + 3 * mono 7 2 + mono 8 1) * two_eq_zero

lemma geom3_fourth : (geom 3)^4 =
    mon 0 12 + mon 4 8 + mon 8 4 + mon 12 0 := by
  rw [geom3]
  simp only [mon]
  linear_combination (2 * mono 1 11 + 5 * mono 2 10 + 10 * mono 3 9 + 15 * mono 4 8 + 20 * mono 5 7 + 22 * mono 6 6 + 20 * mono 7 5 + 15 * mono 8 4 + 10 * mono 9 3 + 5 * mono 10 2 + 2 * mono 11 1) * two_eq_zero

lemma geom5_fourth : (geom 5)^4 =
    mon 0 20 + mon 4 16 + mon 8 12 + mon 12 8 + mon 16 4 + mon 20 0 := by
  rw [geom5]
  simp only [mon]
  linear_combination (2 * mono 1 19 + 5 * mono 2 18 + 10 * mono 3 17 + 17 * mono 4 16 + 28 * mono 5 15 + 40 * mono 6 14 + 52 * mono 7 13 + 62 * mono 8 12 + 70 * mono 9 11 + 73 * mono 10 10 + 70 * mono 11 9 + 62 * mono 12 8 + 52 * mono 13 7 + 40 * mono 14 6 + 28 * mono 15 5 + 17 * mono 16 4 + 10 * mono 17 3 + 5 * mono 18 2 + 2 * mono 19 1) * two_eq_zero

lemma combined_cube : (geom 3 + geom 5)^3 =
    mon 0 9 + mon 0 11 + mon 0 13 + mon 0 15 + mon 1 8 + mon 1 10 + mon 1 12 + mon 1 14 + mon 4 7 + mon 4 11 + mon 5 6 + mon 5 10 + mon 6 5 + mon 6 9 + mon 7 4 + mon 7 8 + mon 8 1 + mon 8 7 + mon 9 0 + mon 9 6 + mon 10 1 + mon 10 5 + mon 11 0 + mon 11 4 + mon 12 1 + mon 13 0 + mon 14 1 + mon 15 0 := by
  rw [geom3,geom5]
  simp only [mon]
  linear_combination (mono 0 11 + mono 0 13 + mono 1 8 + 4 * mono 1 10 + 4 * mono 1 12 + mono 1 14 + 3 * mono 2 7 + 9 * mono 2 9 + 9 * mono 2 11 + 3 * mono 2 13 + 5 * mono 3 6 + 15 * mono 3 8 + 15 * mono 3 10 + 5 * mono 3 12 + 6 * mono 4 5 + 19 * mono 4 7 + 21 * mono 4 9 + 7 * mono 4 11 + 6 * mono 5 4 + 22 * mono 5 6 + 27 * mono 5 8 + 10 * mono 5 10 + 5 * mono 6 3 + 22 * mono 6 5 + 30 * mono 6 7 + 12 * mono 6 9 + 3 * mono 7 2 + 19 * mono 7 4 + 30 * mono 7 6 + 13 * mono 7 8 + mono 8 1 + 15 * mono 8 3 + 27 * mono 8 5 + 13 * mono 8 7 + 9 * mono 9 2 + 21 * mono 9 4 + 12 * mono 9 6 + 4 * mono 10 1 + 15 * mono 10 3 + 10 * mono 10 5 + mono 11 0 + 9 * mono 11 2 + 7 * mono 11 4 + 4 * mono 12 1 + 5 * mono 12 3 + mono 13 0 + 3 * mono 13 2 + mono 14 1) * two_eq_zero

noncomputable def pure : Rect 8 8 := q 8 8 (geom 3)
noncomputable def perturbed : Rect 8 8 := q 8 8 (geom 3 + geom 5)

theorem pure_cube_zero : pure^3=0 := by
  rw [pure,←map_pow,geom3_cube]
  simp only [map_add, q_mon_zero 8 8 0 9 (by omega), q_mon_zero 8 8 1 8 (by omega),
    q_mon_zero 8 8 8 1 (by omega), q_mon_zero 8 8 9 0 (by omega),zero_add]

theorem pure_square_nonzero : pure^2≠0 := by
  rw [pure,←map_pow]
  intro hz
  have h := coeff_vanish_ideal (m:=8) (n:=8) (i:=0) (j:=6) (by decide) (by decide)
    (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  norm_num [geom3_sq, coeff_add, coeff_mon] at h

theorem perturbed_cube_nonzero : perturbed^3≠0 := by
  rw [perturbed,←map_pow]
  intro hz
  have h := coeff_vanish_ideal (m:=8) (n:=8) (i:=4) (j:=7) (by decide) (by decide)
    (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  norm_num [combined_cube, coeff_add, coeff_mon] at h

theorem perturbed_fourth_zero : perturbed^4=0 := by
  have e : (geom 3 + geom 5)^4 = (geom 3)^4 + (geom 5)^4 := by
    simpa only [show (2:ℕ)^2=4 by decide] using add_pow_char_pow (geom 3) (geom 5) 2 2
  rw [perturbed,←map_pow,e,geom3_fourth, geom5_fourth]
  simp only [map_add, q_mon_zero 8 8 0 12 (by omega), q_mon_zero 8 8 4 8 (by omega),
    q_mon_zero 8 8 8 4 (by omega), q_mon_zero 8 8 12 0 (by omega),
    q_mon_zero 8 8 0 20 (by omega), q_mon_zero 8 8 4 16 (by omega),
    q_mon_zero 8 8 8 12 (by omega), q_mon_zero 8 8 12 8 (by omega),
    q_mon_zero 8 8 16 4 (by omega), q_mon_zero 8 8 20 0 (by omega),zero_add]

#print axioms pure_cube_zero
#print axioms pure_square_nonzero
#print axioms perturbed_cube_nonzero
#print axioms perturbed_fourth_zero
end PrimeFrechet
