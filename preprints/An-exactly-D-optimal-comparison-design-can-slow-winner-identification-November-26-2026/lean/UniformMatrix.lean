import UniformComparison
import Mathlib.Tactic.FieldSimp

open Matrix Finset
open scoped BigOperators Matrix
namespace FinalistSeparation
open RobustD
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

noncomputable def uniformM (I : Type*) [Fintype I] [DecidableEq I] : Matrix I I ℝ :=
  info edgeAtom (fun e => uniform e/4)

lemma uniformM_entry (i j : I) :
    uniformM I i j = (Vsize I*(if i=j then 1 else 0)-1)/(2*Vsize I*dim I) := by
  unfold uniformM info
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have hu (e : Edge I) :
      (uniform e/4)*edgeAtom e i j =
        (1/(4*Vsize I*dim I))*edgeAtom e i j := by
    obtain ⟨a,b⟩ := e
    by_cases he : a=b
    · subst b
      simp [edgeAtom_same]
    · have hh : (1/(Vsize I*dim I))/4=1/(4*Vsize I*dim I) := by
        rw [div_div]
        congr 1
        ring
      simp only [uniform,Prod.fst,Prod.snd,he,if_false,hh]
  simp_rw [hu]
  rw [← Finset.mul_sum,summed_atoms_entry]
  ring

noncomputable def uniformInv (I : Type*) [Fintype I] [DecidableEq I] : Matrix I I ℝ :=
  fun i j => 2*dim I*((if i=j then 1 else 0)+1)

lemma uniformM_mul_inverse : uniformM I * uniformInv I = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [uniformM_entry,uniformInv]
  have m := vsize_pos (I:=I)
  have d := dim_pos (I:=I)
  let δ (i j : I) : ℝ := if i=j then 1 else 0
  change (∑ k, (Vsize I*δ i k-1)/(2*Vsize I*dim I) * (2*dim I*(δ k j+1))) = _
  have h (k : I) : (Vsize I*δ i k-1)/(2*Vsize I*dim I) * (2*dim I*(δ k j+1)) =
      (1/Vsize I)*(Vsize I*(δ i k*δ k j) + Vsize I*δ i k - δ k j - 1) := by
    field_simp [m.ne',d.ne']
    ring
  simp_rw [h]
  rw [← Finset.mul_sum,sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum]
  have a : (∑ k, δ i k*δ k j) = δ i j := by
    simp [δ,ite_mul]
  have b : (∑ k, δ i k) = 1 := by simp [δ]
  have c : (∑ k, δ k j) = 1 := by simp [δ]
  have e : (∑ _ : I, (1:ℝ)) = dim I := by simp [dim]
  have pd : Vsize I = dim I+1 := size_relation
  have hh : (∑ k, Vsize I*δ i k)=Vsize I := by rw [← Finset.mul_sum,b,mul_one]
  rw [a,hh,c,e]
  have reduced : Vsize I*δ i j+Vsize I-1-dim I=Vsize I*δ i j := by linarith only [pd]
  rw [reduced]
  field_simp [m.ne']
  simp [Matrix.one_apply,δ]

lemma uniformM_isUnitDet : IsUnit (uniformM I).det := by
  have h := congrArg Matrix.det (uniformM_mul_inverse (I:=I))
  rw [Matrix.det_mul,Matrix.det_one] at h
  exact isUnit_of_mul_eq_one _ _ h

lemma uniformM_inverse : (uniformM I)⁻¹=uniformInv I := by
  have h := uniformM_mul_inverse (I:=I)
  calc
    _ = (uniformM I)⁻¹ * (uniformM I * uniformInv I) := by rw [h,Matrix.mul_one]
    _ = _ := Matrix.nonsing_inv_mul_cancel_left _ _ uniformM_isUnitDet

lemma quad_atom (e : Edge I) (x : I → ℝ) :
    star x ⬝ᵥ edgeAtom e *ᵥ x = (groundProfile e.1 e.2 ⬝ᵥ x)^2 := by
  have hmv (i : I) : (edgeAtom e *ᵥ x) i =
      groundProfile e.1 e.2 i * (groundProfile e.1 e.2 ⬝ᵥ x) := by
    simp only [Matrix.mulVec,edgeAtom,groundEdge,dotProduct,Finset.mul_sum,mul_assoc]
  simp only [dotProduct,hmv,Pi.star_apply,star_trivial,pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma uniformM_posdef : (uniformM I).PosDef := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [uniformM_entry,star_trivial]
    simp only [eq_comm]
  · intro x hx
    have hX : ∃ i, x i≠0 := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨i,hi⟩ := hX
    let t : Edge I := (some i,none)
    have ht : 0 < uniform t/4 := by
      simp only [uniform,t,Option.some_ne_none,if_false]
      exact div_pos (one_div_pos.mpr (mul_pos vsize_pos dim_pos)) (by norm_num)
    have hdot : groundProfile t.1 t.2 ⬝ᵥ x = x i := by
      simp [t,groundProfile,dotProduct,ite_mul,eq_comm]
    rw [uniformM,quad_info]
    simp_rw [quad_atom]
    have hpos := mul_pos ht (sq_pos_of_ne_zero hi)
    rw [← hdot] at hpos
    apply hpos.trans_le
    exact Finset.single_le_sum (f := fun e : Edge I =>
      (uniform e/4)*(groundProfile e.1 e.2 ⬝ᵥ x)^2)
      (fun e _ => mul_nonneg (div_nonneg (uniform_nonneg e) (by norm_num)) (sq_nonneg _))
      (Finset.mem_univ t)

#print axioms uniformM_inverse
#print axioms uniformM_posdef
end FinalistSeparation
