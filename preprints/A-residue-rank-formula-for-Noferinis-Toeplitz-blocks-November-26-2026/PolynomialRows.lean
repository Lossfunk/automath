import RankIdentity
import Mathlib.Algebra.Polynomial.FieldDivision

open Polynomial Finset
open scoped BigOperators Polynomial Matrix
namespace ToeplitzResidues
variable {F : Type*} [Field F] [CharZero F]

noncomputable def polyProduct {I : Type*} (s : Finset I) (x : I → F) : F[X] :=
  ∏ i ∈ s, (X - C (x i))

lemma product_dvd_iff_eval_zero {I : Type*} [DecidableEq I]
    (s : Finset I) (x : I → F) (inj : Function.Injective x) (p : F[X]) :
    polyProduct s x ∣ p ↔ ∀ i∈s, p.eval (x i)=0 := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp [polyProduct]
  | @insert i t hi ih =>
    rw [polyProduct,Finset.prod_insert hi]
    change (X-C (x i))*polyProduct t x ∣ p ↔ _
    constructor
    · rintro ⟨q,rfl⟩ j hj
      have he : j=i ∨ j∈t := Finset.mem_insert.mp hj
      rcases he with rfl | h
      · simp
      · have hz := (ih (polyProduct t x)).mp dvd_rfl j h
        simp [hz]
    · intro h
      have hd' : X-C (x i) ∣ p := dvd_iff_isRoot.mpr (h i (Finset.mem_insert_self _ _))
      obtain ⟨q,hq⟩ := hd'
      have hzero j (hj : j ∈ t) : q.eval (x j)=0 := by
        have hz := h j (Finset.mem_insert_of_mem hj)
        rw [hq,eval_mul,eval_sub,eval_X,eval_C] at hz
        refine (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ?_)
        intro he
        exact hi ((inj he) ▸ hj)
      obtain ⟨v,hv⟩ := (ih q).mpr hzero
      refine ⟨v,?_⟩
      rw [hq,hv,mul_assoc]

noncomputable def fallingPoly {L : ℕ} (a : Fin L → F) : F[X] :=
  ∑ j, a j • descPochhammer F j.val

noncomputable def weightDual {L : ℕ} (a : Fin L → F) : Module.Dual F (Fin L → F) :=
  ∑ j, a j • LinearMap.proj j

lemma weightDual_momentLin {S : Finset ℕ} {D L : ℕ} (r : Fin D) (a : Fin L → F)
    (v : fiber S D r → F) :
    weightDual a (momentLin S D L r v) =
      ∑ t, (fallingPoly a).eval (t.val:F) * v t := by
  simp only [weightDual,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.proj_apply,momentLin,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
    Matrix.of_apply, fallingPoly,eval_finset_sum,eval_smul]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro j _
  rw [descPochhammer_eval_eq_descFactorial]
  ring

/-- A residue annihilator consists exactly of the moment functionals whose
associated polynomial vanishes on that residue's supported exponents. -/
theorem weightDual_mem_annihilator_iff (S : Finset ℕ) (D L : ℕ) (r : Fin D) (a : Fin L → F) :
    weightDual a ∈ (LinearMap.range (momentLin S D L r)).dualAnnihilator ↔
      polyProduct (fiber S D r) (fun t => (t:F)) ∣ fallingPoly a := by
  rw [product_dvd_iff_eval_zero _ _ (fun i j hij => Nat.cast_inj.mp hij)]
  constructor
  · intro h t ht
    classical
    let i : fiber S D r := ⟨t,ht⟩
    let v : fiber S D r → F := fun j => if j=i then 1 else 0
    have hz := ((Submodule.mem_dualAnnihilator _).mp h) _ (LinearMap.mem_range_self _ v)
    rw [weightDual_momentLin] at hz
    simpa [v,i,mul_ite] using hz
  · intro h
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨v,rfl⟩
    rw [weightDual_momentLin]
    exact Finset.sum_eq_zero (fun t _ => by rw [h t.val t.property,zero_mul])

#print axioms weightDual_mem_annihilator_iff
end ToeplitzResidues
