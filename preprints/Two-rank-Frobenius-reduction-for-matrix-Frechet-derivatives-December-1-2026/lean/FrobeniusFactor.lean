import CoordinateModel

namespace PrimeGeneral
open MvPolynomial Finset
open scoped BigOperators
noncomputable section
variable {F : Type*} [CommRing F]

def scaleVars (e : ℕ) : P F →ₐ[F] P F :=
  MvPolynomial.aeval (fun b : Bool => (X b : P F)^e)

@[simp] theorem scaleVars_x (e : ℕ) : scaleVars (F:=F) e Xp = Xp^e :=
  MvPolynomial.aeval_X _ false

@[simp] theorem scaleVars_y (e : ℕ) : scaleVars (F:=F) e Yp = Yp^e :=
  MvPolynomial.aeval_X _ true

@[simp] theorem scaleVars_C (e : ℕ) (c : F) : scaleVars e (C c) = C c :=
  AlgHom.commutes _ _

def dividedScaled (e : ℕ) (poly : Polynomial F) : P F :=
  ∑ j ∈ poly.support, if j = 0 then 0 else C (poly.coeff j) * geom (j*e-1)

variable [IsDomain F] (p : ℕ) [Fact p.Prime] [CharP F p]

local instance : CharP (P F) p where
  cast_eq_zero_iff n := by
    rw [← CharP.cast_eq_zero_iff F p n, ← map_natCast (C : F →+* P F),
      map_eq_zero_iff _ (C_injective Bool F)]

theorem geom_scale_frobenius (a j : ℕ) (hj : 0 < j) :
    geom (F:=F) (j*p^a-1) =
      (Xp-Yp)^(p^a-1) * scaleVars (p^a) (geom (j-1)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have he : 0 < p^a := pow_pos hp _
  have hje : 0 < j*p^a := Nat.mul_pos hj he
  have h1 : j-1+1=j := by omega
  have h2 : j*p^a-1+1 = j*p^a := by omega
  have h3 : p^a-1+1 = p^a := by omega
  apply mul_left_cancel₀ (x_sub_y_ne_zero (F:=F))
  rw [sub_mul_geom,h2,←mul_assoc,mul_comm (Xp-Yp) ((Xp-Yp)^(p^a-1)),←pow_succ,h3,
    sub_pow_char_pow (p:=p) _ _ a]
  have e := congrArg (scaleVars (F:=F) (p^a)) (sub_mul_geom (F:=F) (j-1))
  simp only [h1,map_mul,map_sub,map_pow,scaleVars_x,scaleVars_y,←pow_mul] at e
  simpa only [Nat.mul_comm] using e.symm

theorem dividedScaled_factor (a : ℕ) (poly : Polynomial F) :
    dividedScaled (p^a) poly =
      (Xp-Yp)^(p^a-1) * scaleVars (p^a) (dividedScaled 1 poly) := by
  unfold dividedScaled
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : j = 0
  · simp [h]
  · simp only [if_neg h,Nat.mul_one,map_mul,scaleVars_C]
    rw [geom_scale_frobenius p a j (Nat.pos_of_ne_zero h)]
    ring

theorem dividedScaled_carry_factor (a ℓ : ℕ) (poly : Polynomial F) :
    (dividedScaled (p^a) poly)^ℓ =
      (Xp-Yp)^(((p^a-1)*ℓ) % p^a) *
        scaleVars (p^a)
          ((Xp-Yp)^(((p^a-1)*ℓ) / p^a) * (dividedScaled 1 poly)^ℓ) := by
  rw [dividedScaled_factor p,mul_pow,←pow_mul,map_mul,map_pow,map_sub,scaleVars_x,scaleVars_y,
    ←sub_pow_char_pow (p:=p) _ _ a,←pow_mul,←mul_assoc,←pow_add]
  rw [Nat.mod_add_div,map_pow]

#print axioms dividedScaled_carry_factor
end
end PrimeGeneral
