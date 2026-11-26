import Multiplicity

open Polynomial Finset
open scoped BigOperators Polynomial
namespace ToeplitzResidues
variable {F : Type*} [Field F] [CharZero F]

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

lemma derivative_lift_monomial (a : F) (t j : ℕ) :
    X^j * derivative^[j] (monomial t a) = monomial t ((t.descFactorial j : F)*a) := by
  rw [← C_mul_X_pow_eq_monomial,iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,
    ← C_mul_X_pow_eq_monomial]
  by_cases h : j ≤ t
  · rw [show X^j*(C a*(C (t.descFactorial j:F)*X^(t-j))) =
        C ((t.descFactorial j:F)*a) * (X^j*X^(t-j)) by rw [C_mul]; ring,
      ← pow_add,Nat.add_sub_of_le h]
  · simp [Nat.descFactorial_of_lt (Nat.lt_of_not_ge h)]

lemma derivative_lift_unfolded {I : Type*} (S : Finset I) (e : I → ℕ) (v : I → F) (j : ℕ) :
    X^j * derivative^[j] (unfolded S e v) =
      unfolded S e (fun t => (Nat.descFactorial (e t) j : F)*v t) := by
  rw [unfolded,iterate_derivative_sum,mul_sum,unfolded]
  exact Finset.sum_congr rfl (fun t _ => derivative_lift_monomial _ _ _)

/-- Every geometric-power divisibility constraint reduces exactly to
equality of the falling-factorial moments, independently residue by residue. -/
theorem geometric_power_dvd_iff_residue_moments {I : Type*}
    (S : Finset I) (e : I → ℕ) (v : I → F) (D : ℕ) (hD : 0 < D) (L : ℕ) :
    (geom D)^L ∣ unfolded S e v ↔
      ∀ j < L, ∃ a : F, ∀ r < D,
        residueSum S e (fun t => (Nat.descFactorial (e t) j : F)*v t) D r = a := by
  rw [geometric_power_dvd_iff_derivatives hD]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _
  rw [← geometric_dvd_mul_X_pow_iff hD j, derivative_lift_unfolded,
    geometric_dvd_iff_residue_sums _ _ _ D hD]

#print axioms geometric_power_dvd_iff_residue_moments
end ToeplitzResidues
