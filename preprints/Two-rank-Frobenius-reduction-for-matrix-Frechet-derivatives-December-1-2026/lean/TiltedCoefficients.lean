import TriangularCoordinates

namespace PrimeGeneral
open MvPolynomial Finset
open scoped BigOperators
noncomputable section
variable {F : Type*} [CommRing F]

def tiltPolynomial (a b i j : ℕ) : P F := (Xp-Yp)^i * Yp^j * mon a b

theorem tiltPolynomial_expansion (a b i j : ℕ) :
    tiltPolynomial (F:=F) a b i j = ∑ k ∈ range (i+1),
      C (((-1 : F)^(k+i)) * (i.choose k : F)) * mon (a+k) (b+j+(i-k)) := by
  unfold tiltPolynomial
  rw [sub_pow,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_mul,map_pow,map_neg,map_one,map_natCast]
  simp only [mon,pow_add]
  ring

theorem tiltPolynomial_leading_row (a b i j u v : ℕ) (h : a+i ≤ u) :
    coeff (degAt u v) (tiltPolynomial (F:=F) a b i j) =
      if a+i=u ∧ b+j=v then 1 else 0 := by
  rw [tiltPolynomial_expansion,coeff_sum]
  simp_rw [coeff_C_mul,coeff_mon]
  rw [Finset.sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · have e : ((-1 : F) ^ (i+i)) = 1 := by
      rw [pow_add,←mul_pow]
      simp
    simp only [e,Nat.choose_self,Nat.cast_one,mul_one,Nat.sub_self,Nat.add_zero,one_mul]
  · intro k hk ne
    have hk' := mem_range.mp hk
    have w : ¬ (a+k=u ∧ b+j+(i-k)=v) := by
      intro hw
      omega
    simp [w]

theorem tiltTerm_coeff_leading (P M N a b i j : ℕ)
    (uv : Fin (P*M) × Fin (P*N)) (hi : P*a+i ≤ uv.1.val) :
    qCoords (F:=F) (P*M) (P*N) (tiltTerm P M N i j (q M N (mon a b))) uv =
      if P*a+i = uv.1.val ∧ P*b+j = uv.2.val then 1 else 0 := by
  rw [tiltTerm,coarseMap_mon,←map_pow,←map_pow,←map_mul,←map_mul,qCoords_mk]
  exact tiltPolynomial_leading_row _ _ _ _ _ _ hi

#print axioms tiltTerm_coeff_leading
end
end PrimeGeneral
