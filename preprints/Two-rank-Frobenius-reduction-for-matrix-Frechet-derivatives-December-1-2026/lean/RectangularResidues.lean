import FrobeniusFactor

namespace PrimeGeneral
noncomputable section

def divModIndex (P M : ℕ) (hp : 0 < P) :
    Fin (P*M) ≃ Fin M × Fin P where
  toFun i := (⟨i.val / P, (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using i.isLt)⟩,
    ⟨i.val % P,Nat.mod_lt _ hp⟩)
  invFun ij := ⟨P*ij.1.val+ij.2.val,by
    have h := Nat.mul_le_mul_left P (Nat.succ_le_of_lt ij.1.isLt)
    rw [Nat.mul_succ] at h
    have h' := ij.2.isLt
    omega⟩
  left_inv i := Fin.ext (by change P*(i.val/P)+i.val%P=i.val; exact Nat.div_add_mod _ _)
  right_inv ij := by
    apply Prod.ext <;> apply Fin.ext
    · change (P*ij.1.val+ij.2.val)/P = ij.1.val
      rw [Nat.mul_add_div hp,Nat.div_eq_of_lt ij.2.isLt,add_zero]
    · change (P*ij.1.val+ij.2.val)%P = ij.2.val
      exact (Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt ij.2.isLt)

variable {F : Type*} [CommRing F]
open MvPolynomial

def coarseMap (P M N : ℕ) : Rect F M N →+* Rect F (P*M) (P*N) :=
  Ideal.Quotient.lift _ ((q (F:=F) (P*M) (P*N)).comp (scaleVars P).toRingHom) (by
    intro f h
    have inc : rectIdeal (F:=F) M N ≤
        RingHom.ker ((q (F:=F) (P*M) (P*N)).comp (scaleVars P).toRingHom) := by
      rw [rectIdeal,Ideal.span_le]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with hx | hy
      · subst z
        change q (P*M) (P*N) (scaleVars P (Xp^M)) = 0
        rw [map_pow,scaleVars_x,←pow_mul,q_xpow]
      · have hy := Set.mem_singleton_iff.mp hy
        subst z
        change q (P*M) (P*N) (scaleVars P (Yp^N)) = 0
        rw [map_pow,scaleVars_y,←pow_mul,q_ypow]
    exact inc h)

@[simp] theorem coarseMap_q (P M N : ℕ) (f : PrimeGeneral.P F) :
    coarseMap P M N (q M N f) = q (P*M) (P*N) (scaleVars P f) := rfl

theorem scaleVars_mon (P i j : ℕ) : scaleVars (F:=F) P (mon i j) = mon (P*i) (P*j) := by
  simp [mon,map_mul,map_pow,scaleVars_x,scaleVars_y,pow_mul]

theorem coarseMap_mon (P M N i j : ℕ) :
    coarseMap (F:=F) P M N (q M N (mon i j)) =
      q (P*M) (P*N) (mon (P*i) (P*j)) := by
  rw [coarseMap_q,scaleVars_mon]

def plainResidueTerm (P M N i j : ℕ) (a : Rect F M N) : Rect F (P*M) (P*N) :=
  coarseMap P M N a * q (P*M) (P*N) (mon i j)

theorem plainResidueTerm_qmon (P M N i j u v : ℕ) :
    plainResidueTerm (F:=F) P M N i j (q M N (mon u v)) =
      q (P*M) (P*N) (mon (P*u+i) (P*v+j)) := by
  rw [plainResidueTerm,coarseMap_mon,←map_mul,mon_mul_mon]

#print axioms divModIndex
#print axioms coarseMap_mon
end
end PrimeGeneral
