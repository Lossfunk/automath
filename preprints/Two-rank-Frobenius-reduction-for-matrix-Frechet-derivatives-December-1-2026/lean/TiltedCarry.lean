import CyclicRank

namespace PrimeGeneral
noncomputable section
variable {F : Type*} [CommRing F]
open MvPolynomial

def tiltTerm (P M N i j : ℕ) (a : Rect F M N) : Rect F (P*M) (P*N) :=
  q (P*M) (P*N) (Xp-Yp)^i * q (P*M) (P*N) Yp^j * coarseMap P M N a

def coarseDiff (M N : ℕ) : Rect F M N := q M N (Xp-Yp)

variable [IsDomain F] (p : ℕ) [Fact p.Prime] [CharP F p]

local instance : CharP (P F) p where
  cast_eq_zero_iff n := by
    rw [← CharP.cast_eq_zero_iff F p n, ← map_natCast (C : F →+* P F),
      map_eq_zero_iff _ (C_injective Bool F)]

omit [IsDomain F] in
theorem coarseDiff_eq_power (a M N : ℕ) :
    coarseMap (F:=F) (p^a) M N (coarseDiff M N) =
      q (p^a*M) (p^a*N) (Xp-Yp)^(p^a) := by
  rw [coarseDiff,coarseMap_q,map_sub,scaleVars_x,scaleVars_y,←sub_pow_char_pow (p:=p),map_pow]

theorem tilt_carry (a M N r : ℕ) (hr : r < p^a) (i j : Fin (p^a))
    (B u : Rect F M N) :
    (q (p^a*M) (p^a*N) (Xp-Yp)^r * coarseMap (p^a) M N B) *
      tiltTerm (p^a) M N i.val j.val u =
    tiltTerm (p^a) M N ((i.val+r) % p^a) j.val
      (if p^a ≤ i.val+r then coarseDiff M N * (B*u) else B*u) := by
  let P₀ := p^a
  let t := q (F:=F) (P₀*M) (P₀*N) (Xp-Yp)
  let y := q (F:=F) (P₀*M) (P₀*N) Yp
  let g := coarseMap (F:=F) P₀ M N
  change (t^r*g B)*(t^i.val*y^j.val*g u) =
    t^((i.val+r)%P₀)*y^j.val*g (if P₀ ≤ i.val+r then coarseDiff M N * (B*u) else B*u)
  have ex : (t^r*g B)*(t^i.val*y^j.val*g u) = t^(i.val+r)*y^j.val*g (B*u) := by
    rw [pow_add,map_mul]
    ring
  rw [ex]
  by_cases h : P₀ ≤ i.val+r
  · rw [if_pos h,map_mul g (coarseDiff M N) (B*u)]
    have hlt : i.val+r-P₀ < P₀ := by have := i.isLt; omega
    have hm : (i.val+r)%P₀ = i.val+r-P₀ := by
      rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt hlt]
    have ht : g (coarseDiff M N) = t^P₀ := coarseDiff_eq_power p a M N
    rw [hm,ht]
    conv_lhs => rw [show i.val+r = (i.val+r-P₀)+P₀ by omega,pow_add]
    ring_nf
  · rw [if_neg h,Nat.mod_eq_of_lt (lt_of_not_ge h)]

#print axioms tilt_carry
end
end PrimeGeneral
