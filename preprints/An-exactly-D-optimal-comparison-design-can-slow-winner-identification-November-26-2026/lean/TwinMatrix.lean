import UniformOptimal
open Matrix Finset
open scoped BigOperators Matrix
namespace FinalistSeparation

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

noncomputable def twinM (u v : ℝ) : Matrix (Option I) (Option I) ℝ :=
  of fun a b => match a,b with
    | none,none => dim I*u
    | none,some _ | some _,none => -u
    | some i,some j => (2*u+dim I*v)*(if i=j then 1 else 0)-v

noncomputable def twinInv (u v : ℝ) : Matrix (Option I) (Option I) ℝ :=
  of fun a b => match a,b with
    | none,none => 2/(dim I*u)
    | none,some _ | some _,none => 1/(dim I*u)
    | some i,some j => (if i=j then 1 else 0)/(2*u+dim I*v) +
      ((1/u)-(1/(2*u+dim I*v)))/dim I

lemma twinM_mul_inv (u v : ℝ) (hu : u≠0) (hdet : 2*u+dim I*v≠0) :
    twinM (I:=I) u v * twinInv u v = 1 := by
  have hk := (dim_pos (I:=I)).ne'
  let k := dim I
  have hsum (z : ℝ) : (∑ _ : I,z)=k*z := by simp [k,dim]
  have hdelta (j : I) (z : ℝ) : (∑ i : I, (if i=j then z else 0)) = z := by simp
  ext a b
  rw [Matrix.mul_apply,Fintype.sum_option]
  cases a <;> cases b <;> simp only [twinM,twinInv,of_apply,Matrix.one_apply,reduceCtorEq,
    Option.some.injEq,if_true,if_false]
  · rw [hsum]
    field_simp [hk,hu]
    <;> ring
  · rename_i j
    have h (i : I) :
        -u*((if i=j then 1 else 0)/(2*u+k*v)+(1/u-1/(2*u+k*v))/k) =
        (if i=j then -u/(2*u+k*v) else 0) + (-u)*((1/u-1/(2*u+k*v))/k) := by
      by_cases e:i=j <;> simp [e] <;> ring
    change k*u*(1/(k*u))+(∑ i : I,-u*((if i=j then 1 else 0)/(2*u+k*v)+(1/u-1/(2*u+k*v))/k))=0
    simp_rw [h]
    rw [sum_add_distrib,hdelta,hsum]
    dsimp [k] at *
    field_simp [hk,hu,hdet]
    <;> ring
  · rename_i i
    have h (j : I) :
        ((2*u+k*v)*(if i=j then 1 else 0)-v)*(1/(k*u)) =
        (if j=i then (2*u+k*v)*(1/(k*u)) else 0) - v*(1/(k*u)) := by
      by_cases e:i=j <;> simp [e,eq_comm] <;> ring
    change -u*(2/(k*u))+(∑ j : I,((2*u+k*v)*(if i=j then 1 else 0)-v)*(1/(k*u)))=0
    simp_rw [h]
    rw [sum_sub_distrib,hdelta,hsum]
    dsimp [k] at *
    field_simp [hk,hu,hdet]
    <;> ring
  · rename_i i j
    let c := (1/u-1/(2*u+k*v))/k
    let r := 1/(2*u+k*v)
    have h (l : I) :
        ((2*u+k*v)*(if i=l then 1 else 0)-v)*((if l=j then 1 else 0)/(2*u+k*v)+c) =
        (if l=i then (2*u+k*v)*((if i=j then 1 else 0)*r+c) else 0) -
        (if l=j then v*r else 0) - v*c := by
      by_cases e:l=i
      · subst l
        by_cases h:i=j <;> simp [h,r] <;> ring
      · by_cases h:l=j
        · subst j; simp [e,Ne.symm e,r] <;> ring
        · simp [e,Ne.symm e,h,r] <;> ring
    change -u*(1/(k*u))+(∑ l : I,((2*u+k*v)*(if i=l then 1 else 0)-v)*((if l=j then 1 else 0)/(2*u+k*v)+c))=(if i=j then 1 else 0)
    simp_rw [h]
    rw [sum_sub_distrib,sum_sub_distrib,hdelta,hdelta,hsum]
    dsimp [k,r,c] at *
    by_cases e:i=j <;> simp only [e,if_true,if_false] <;>
      field_simp [hk,hu,hdet] <;> ring

#print axioms twinM_mul_inv
end FinalistSeparation
