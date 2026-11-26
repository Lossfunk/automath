import RobustD
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Ring.Finset

open Matrix Finset
open scoped BigOperators Matrix
namespace FinalistSeparation
open RobustD

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

abbrev Edge (I : Type*) := Option I × Option I

def edgeAtom (e : Edge I) : Matrix I I ℝ := groundEdge e.1 e.2
def Vsize (I : Type*) [Fintype I] : ℝ := Fintype.card (Option I)
def dim (I : Type*) [Fintype I] : ℝ := Fintype.card I

noncomputable def uniform (e : Edge I) : ℝ :=
  if e.1=e.2 then 0 else 1/(Vsize I * dim I)

lemma size_relation : Vsize I = dim I + 1 := by
  simp [Vsize,dim,Fintype.card_option]

lemma dim_pos : 0 < dim I := by
  unfold dim
  exact_mod_cast Fintype.card_pos

lemma vsize_pos : 0 < Vsize I := by rw [size_relation]; linarith [dim_pos (I:=I)]

lemma uniform_nonneg (e : Edge I) : 0≤uniform e := by
  unfold uniform
  split
  · simp
  · exact div_nonneg (by norm_num) (mul_nonneg (vsize_pos (I:=I)).le (dim_pos (I:=I)).le)

lemma delta_sum (i : I) :
    (∑ a : Option I, if a=some i then (1:ℝ) else 0) = 1 := by
  simp

lemma delta_sqsum (i j : I) :
    (∑ a : Option I, (if a=some i then (1:ℝ) else 0)*(if a=some j then 1 else 0)) =
      if i=j then 1 else 0 := by
  by_cases e : i=j
  · subst j
    have h (a : Option I) :
        (if a=some i then (1:ℝ) else 0)*(if a=some i then 1 else 0)=
          (if a=some i then 1 else 0) := by split <;> simp
    rw [Finset.sum_congr rfl (fun a _ => h a),delta_sum,if_pos rfl]
  · have hz (a : Option I) :
      (if a=some i then (1:ℝ) else 0)*(if a=some j then 1 else 0) = 0 := by
       by_cases h : a=some i
       · simp [h,e]
       · simp [h]
    simp [hz,e]

lemma edgeAtom_same (a : Option I) : edgeAtom (a,a) = 0 := by
  ext i j
  simp [edgeAtom,groundEdge,groundProfile]

lemma summed_atoms_entry (i j : I) :
    (∑ e : Edge I, edgeAtom e i j) =
      2*(Vsize I * (if i=j then 1 else 0) - 1) := by
  rw [Fintype.sum_prod_type]
  let f (i : I) (a : Option I) : ℝ := if a=some i then 1 else 0
  change (∑ a : Option I, ∑ b : Option I, (f i a-f i b)*(f j a-f j b)) = _
  have h (a b : Option I) :
    (f i a-f i b)*(f j a-f j b) =
      f i a*f j a - (f i a*f j b + f i b*f j a) + f i b*f j b := by ring
  have hf (i : I) : ∑ a, f i a = 1 := delta_sum i
  have hf2 : (∑ a, f i a*f j a) = if i=j then 1 else 0 := delta_sqsum i j
  have hinner (a : Option I) :
      (∑ b : Option I, (f i a-f i b)*(f j a-f j b)) =
        Vsize I*(f i a*f j a) - (f i a+f j a) + (if i=j then 1 else 0) := by
    simp_rw [h]
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib]
    have h₁ : (∑ b, f i a * f j b) = f i a := by rw [← Finset.mul_sum,hf,mul_one]
    have h₂ : (∑ b, f i b * f j a) = f j a := by rw [← Finset.sum_mul,hf,one_mul]
    rw [h₁,h₂,hf2,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rfl
  simp_rw [hinner]
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,←Finset.mul_sum,hf,hf,hf2,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold Vsize
  ring

end FinalistSeparation
