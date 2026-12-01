import AllCarryMatrixRank

namespace PrimeGeneral
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000

def gradeWidth (P n : ℕ) : ℕ := (n+P-1)/P

theorem quotient_lt_gradeWidth (P n : ℕ) (hP : 0<P) (j : Fin n) :
    j.val/P < gradeWidth P n := by
  have h := Nat.div_add_mod j.val P
  have b : P*(j.val/P+1) ≤ n+P-1 := by
    rw [Nat.mul_add,mul_one]
    have l := j.isLt
    omega
  exact (Nat.le_div_iff_mul_le hP).mpr (by simpa [Nat.mul_comm] using b)

def boxGradeColumnEmbedding (P m n : ℕ) (hP : 0<P) (g : Fin P) :
    {i : BoxIndex m n // boxGrade P hP i=g} ↪ Fin m × Fin (gradeWidth P n) where
  toFun i := (i.val.1,⟨i.val.2.val/P,quotient_lt_gradeWidth P n hP i.val.2⟩)
  inj' := by
    intro ⟨⟨i,j⟩,hi⟩ ⟨⟨u,v⟩,hu⟩ h
    have iu := congrArg Prod.fst h
    change i=u at iu
    subst u
    have d := congrArg (fun (x : Fin m × Fin (gradeWidth P n)) => x.2.val) h
    change j.val/P=v.val/P at d
    have e := congrArg Fin.val (hi.trans hu.symm)
    change (i.val+j.val)%P = (i.val+v.val)%P at e
    rw [Nat.add_mod i.val j.val,Nat.add_mod i.val v.val] at e
    let r := i.val%P
    let hr : r<P := Nat.mod_lt _ hP
    have e' : addGrade P r hr ⟨j.val%P,Nat.mod_lt _ hP⟩ =
        addGrade P r hr ⟨v.val%P,Nat.mod_lt _ hP⟩ := by
      apply Fin.ext
      rw [addGrade_val,addGrade_val]
      simpa only [r,Nat.add_comm (j.val%P),Nat.add_comm (v.val%P)] using e
    have eqmod := congrArg Fin.val ((addGrade P r hr).injective e')
    change j.val%P=v.val%P at eqmod
    apply Subtype.ext
    change (i,j) = (i,v)
    refine Prod.ext rfl ?_
    apply Fin.ext
    calc
      j.val = P*(j.val/P)+j.val%P := (Nat.div_add_mod _ _).symm
      _ = P*(v.val/P)+v.val%P := by rw [d,eqmod]
      _ = v.val := Nat.div_add_mod _ _

theorem boxGrade_card_le (P m n : ℕ) (hP : 0<P) (g : Fin P) :
    Fintype.card {i : BoxIndex m n // boxGrade P hP i=g} ≤ m*gradeWidth P n := by
  have h := Fintype.card_le_of_injective _ (boxGradeColumnEmbedding P m n hP g).injective
  simpa using h

#print axioms boxGrade_card_le
end
end PrimeGeneral
