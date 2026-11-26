import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.Ring

open Polynomial Finset
open scoped BigOperators Polynomial

namespace ToeplitzResidues
variable {F : Type*} [Field F]

noncomputable def geom (D : ℕ) : F[X] := ∑ i ∈ range D, X^i

theorem geom_mul (D : ℕ) : (geom D : F[X]) * (X-1) = X^D-1 :=
  geom_sum_mul _ _

theorem coeff_geom (D i : ℕ) : (geom D : F[X]).coeff i = if i<D then 1 else 0 := by
  classical
  simp only [geom,finset_sum_coeff,coeff_X_pow]
  by_cases h : i < D
  · rw [if_pos h,Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb,Ne.symm hb]
    · intro h'
      exact (h' (mem_range.mpr h)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro b hb
    have he : b ≠ i := by intro he; subst b; exact h (mem_range.mp hb)
    simp [he,Ne.symm he]

theorem geom_deg {D : ℕ} (hD : 0 < D) : (geom D : F[X]).natDegree = D-1 := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_geom, if_neg]
    omega
  · apply le_natDegree_of_ne_zero
    rw [coeff_geom, if_pos (by omega : D-1<D)]
    exact one_ne_zero

lemma geom_dvd_pow_sub_mod {D : ℕ} (_hD : 0 < D) (n : ℕ) :
    (geom D : F[X]) ∣ X^n-X^(n%D) := by
  have ha : (geom D : F[X]) ∣ X^D-1 := ⟨X-1,(geom_mul D).symm⟩
  have hb : ((X:F[X])^D-1) ∣ ((X:F[X])^D)^(n/D)-1 := by
    simpa using sub_dvd_pow_sub_pow ((X:F[X])^D) 1 (n/D)
  have hc := dvd_mul_of_dvd_left (ha.trans hb) ((X:F[X])^(n%D))
  convert hc using 1
  rw [sub_mul, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod]
  
noncomputable def folded {I : Type*} (S : Finset I) (e : I → ℕ) (v : I → F) (D : ℕ) : F[X] :=
  ∑ t ∈ S, monomial (e t % D) (v t)

noncomputable def unfolded {I : Type*} (S : Finset I) (e : I → ℕ) (v : I → F) : F[X] :=
  ∑ t ∈ S, monomial (e t) (v t)

theorem geom_dvd_difference {I : Type*} (S : Finset I) (e : I → ℕ) (v : I → F)
    (D : ℕ) (hD : 0 < D) : geom D ∣ unfolded S e v - folded S e v D := by
  rw [unfolded,folded,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro t _
  simp only [← C_mul_X_pow_eq_monomial,← mul_sub]
  exact dvd_mul_of_dvd_right (geom_dvd_pow_sub_mod hD (e t)) _

def residueSum {I : Type*} (S : Finset I) (e : I → ℕ) (v : I → F) (D r : ℕ) : F :=
  ∑ t ∈ S, if e t % D = r then v t else 0

theorem coeff_folded {I : Type*} (S : Finset I) (e : I → ℕ) (v : I → F) (D r : ℕ) :
    (folded S e v D).coeff r = residueSum S e v D r := by
  classical
  simp [folded,residueSum,finset_sum_coeff,coeff_monomial,eq_comm]

theorem folded_degree {I : Type*} (S : Finset I) (e : I → ℕ) (v : I → F) (D : ℕ)
    (hD : 0 < D) : (folded S e v D).natDegree ≤ D-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_folded,residueSum]
  apply Finset.sum_eq_zero
  intro t _
  have hlt := Nat.mod_lt (e t) hD
  have hne : e t % D ≠ i := by omega
  rw [if_neg hne]

/-- Divisibility by the geometric polynomial is precisely the equality of
all residue sums, with no splitting field or root enumeration. -/
theorem geometric_dvd_iff_residue_sums {I : Type*} (S : Finset I) (e : I → ℕ) (v : I → F)
    (D : ℕ) (hD : 0 < D) : geom D ∣ unfolded S e v ↔
      ∃ a : F, ∀ r < D, residueSum S e v D r = a := by
  have diff := geom_dvd_difference S e v D hD
  have iff' : geom D ∣ unfolded S e v ↔ geom D ∣ folded S e v D := by
    constructor
    · intro h
      have hh := dvd_sub h diff
      simpa using hh
    · intro h
      have hh := dvd_add diff h
      simpa using hh
  rw [iff']
  constructor
  · rintro ⟨q,hq⟩
    by_cases q0 : q=0
    · refine ⟨0, fun r _ => ?_⟩
      rw [←coeff_folded,hq,q0,mul_zero,coeff_zero]
    · have hp : (geom D : F[X]) ≠ 0 := (monic_geom_sum_X hD.ne').ne_zero
      have hd := folded_degree S e v D hD
      rw [hq,natDegree_mul hp q0,geom_deg hD] at hd
      have hq0 : q.natDegree ≤ 0 := by omega
      have qe := eq_C_of_natDegree_le_zero hq0
      refine ⟨q.coeff 0,fun r hr => ?_⟩
      rw [←coeff_folded,hq,qe,coeff_mul_C,coeff_geom,if_pos hr,one_mul]
      simp
  · rintro ⟨a,ha⟩
    refine ⟨C a,?_⟩
    ext r
    rw [coeff_folded,coeff_mul_C,coeff_geom]
    split_ifs with hr
    · rw [ha r hr,one_mul]
    · rw [zero_mul,residueSum]
      apply Finset.sum_eq_zero
      intro t _
      rw [if_neg (by have := Nat.mod_lt (e t) hD; omega)]

#print axioms geometric_dvd_iff_residue_sums
end ToeplitzResidues
