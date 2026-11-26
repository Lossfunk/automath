import LucasSplit

open Polynomial Finset
open scoped Polynomial BigOperators
namespace ModularToeplitz
variable {F : Type*} [Field F]

noncomputable def jetPoly {P : ℕ} (f : Fin P → F) : F[X] :=
  ∑ i, monomial i.val (f i)

lemma coeff_jetPoly {P : ℕ} (f : Fin P → F) (j : Fin P) :
    (jetPoly f).coeff j.val = f j := by
  classical
  rw [jetPoly,finset_sum_coeff,Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    rw [coeff_monomial]
    exact if_neg (fun h => hb (Fin.ext h))
  · simp

lemma jetPoly_degree {P : ℕ} (hP : 0<P) (f : Fin P → F) :
    (jetPoly f).natDegree < P := by
  apply (Nat.lt_iff_le_pred hP).mpr
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [jetPoly,finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  have hj := j.isLt
  rw [coeff_monomial,if_neg (by omega)]

lemma jetPoly_rebuild {P : ℕ} (Q : F[X]) (hQ : Q.natDegree<P) :
    jetPoly (fun i : Fin P => Q.coeff i.val) = Q := by
  ext j
  by_cases hj : j<P
  · exact coeff_jetPoly _ ⟨j,hj⟩
  · rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree<j by omega),jetPoly,finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    have hi := i.isLt
    rw [coeff_monomial,if_neg (by omega)]

noncomputable def translateJet {P : ℕ} (s : F) (f : Fin P → F) (j : Fin P) : F :=
  (taylor s (jetPoly f)).coeff j.val

lemma translateJet_apply {P : ℕ} (s : F) (f : Fin P → F) (j : Fin P) :
    translateJet s f j =
      ∑ i : Fin P, (i.val.choose j.val : F) * s^(i.val-j.val)*f i := by
  simp only [translateJet, taylor_coeff, jetPoly, map_sum, eval_finset_sum, finset_sum_coeff,
    hasseDeriv_monomial, eval_monomial]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma translateJet_inverse {P : ℕ} (hP : 0<P) (s : F) (f : Fin P → F) :
    translateJet (-s) (translateJet s f) = f := by
  have hd : (taylor s (jetPoly f)).natDegree<P := by
    rw [natDegree_taylor]
    exact jetPoly_degree hP _
  funext j
  simp only [translateJet]
  rw [show jetPoly (translateJet s f) = taylor s (jetPoly f) from jetPoly_rebuild _ hd, taylor_taylor, neg_add_cancel, taylor_zero, coeff_jetPoly]

theorem pascal_eq_iff_inverse {P : ℕ} (hP : 0<P) (f g : Fin P → F) :
    (∀ j : Fin P, (∑ i : Fin P, (i.val.choose j.val : F)*f i) = g j) ↔
    ∀ i : Fin P, f i =
      ∑ j : Fin P, (j.val.choose i.val : F) * (-1 : F)^(j.val-i.val) * g j := by
  have h₁ : (fun j : Fin P => ∑ i : Fin P, (i.val.choose j.val : F)*f i) =
      translateJet 1 f := by
    funext j
    simp [translateJet_apply]
  constructor
  · intro h i
    have he : translateJet 1 f = g := h₁.symm.trans (funext h)
    have hh := congrFun (translateJet_inverse hP (1 : F) f) i
    rw [he, translateJet_apply] at hh
    exact hh.symm
  · intro h j
    have he : f = translateJet (-1 : F) g := by
      funext i
      rw [h i, translateJet_apply]
    have hh := congrFun (translateJet_inverse hP (-1 : F) g) j
    rw [neg_neg, ← he] at hh
    exact (congrFun h₁ j).trans hh

#print axioms pascal_eq_iff_inverse
end ModularToeplitz
