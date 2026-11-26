import UniformMatrix
open Matrix Finset
open scoped BigOperators Matrix
namespace FinalistSeparation
open RobustD
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

def hit (a : Option I) : ℝ := if a=none then 0 else 1

lemma membershipIndicator_sum (a : Option I) :
    (∑ i : I, if a=some i then (1:ℝ) else 0) = hit a := by
  cases a
  · simp [hit]
  · simp [hit]

lemma profile_sum (a b : Option I) : (∑ i, groundProfile a b i) = hit a-hit b := by
  unfold groundProfile
  rw [Finset.sum_sub_distrib,membershipIndicator_sum,membershipIndicator_sum]

lemma profile_squares_distinct (a b : Option I) (h : a≠b) :
    (∑ i, (groundProfile a b i)^2) = hit a+hit b := by
  have he (i : I) : (groundProfile a b i)^2 =
      (if a=some i then 1 else 0)+(if b=some i then 1 else 0) := by
    unfold groundProfile
    by_cases ha : a=some i <;> by_cases hb : b=some i <;> simp [ha,hb] at *
  simp_rw [he,Finset.sum_add_distrib,membershipIndicator_sum]

lemma trace_inv_atom_formula (a b : Option I) :
    (uniformInv I * edgeAtom (a,b)).trace =
      2*dim I*((∑ i, (groundProfile a b i)^2)+(∑ i, groundProfile a b i)^2) := by
  let f := groundProfile a b
  unfold Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,uniformInv,edgeAtom,groundEdge]
  change (∑ i, ∑ j, 2*dim I*((if i=j then 1 else 0)+1)*(f j*f i)) =
    2*dim I*((∑ i,f i^2)+(∑ i,f i)^2)
  have hins (i : I) :
      (∑ j, 2*dim I*((if i=j then 1 else 0)+1)*(f j*f i)) =
        2*dim I*(f i^2+f i*(∑ j,f j)) := by
    have h (j : I) : 2*dim I*((if i=j then 1 else 0)+1)*(f j*f i) =
        (2*dim I) * ((if i=j then f i^2 else 0) + f i*f j) := by
      by_cases e:i=j
      · subst j; simp only [if_true]; ring
      · simp only [if_neg e,zero_add]; ring
    simp_rw [h]
    rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
    congr 2
    simp
  rw [show (∑ i, ∑ j, 2*dim I*((if i=j then 1 else 0)+1)*(f j*f i)) =
       ∑ i, 2*dim I*(f i^2+f i*(∑ j,f j)) from sum_congr rfl (fun i _=>hins i)]
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul]
  ring

lemma trace_inv_atom_distinct (a b : Option I) (h : a≠b) :
    ((uniformM I)⁻¹ * edgeAtom (a,b)).trace = 4*dim I := by
  rw [uniformM_inverse,trace_inv_atom_formula,profile_squares_distinct a b h,profile_sum]
  have ee : hit a + hit b + (hit a-hit b)^2=2 := by
    cases a <;> cases b <;> simp [hit] at * <;> norm_num
  rw [ee]
  ring

lemma leverage_uniform (e : Edge I) :
    (uniform e/4) * ((uniformM I)⁻¹*edgeAtom e).trace = dim I*uniform e := by
  obtain ⟨a,b⟩ := e
  by_cases h:a=b
  · subst b; simp [uniform]
  · rw [trace_inv_atom_distinct a b h]
    ring

/-- Tied-score D optimum on the complete comparison graph, even if
the rival chooses one orientation per pair or a different connected support. -/
theorem uniform_nominal_max (q : Edge I → ℝ) (hq : ∀ e,0≤q e)
    (hqsum : ∑ e,q e=1) (hM : (info edgeAtom (fun e => q e/4)).PosDef) :
    nominal edgeAtom q ≤ nominal (edgeAtom (I:=I)) (uniform (I:=I)) := by
  obtain ⟨a,ha,_,_,_,hu⟩ := logdet_tangent_sandwich (edgeAtom (I:=I))
    (fun e => uniform e/4) (fun e => groundEdge_psd e.1 e.2)
    (fun e => div_nonneg (uniform_nonneg e) (by norm_num)) uniformM_posdef
  have sum_bound : (∑ e, a e*(q e/4)) ≤ dim I := by
    calc
      _ ≤ ∑ e, q e*dim I := by
        apply Finset.sum_le_sum
        intro e _
        rw [ha]
        obtain ⟨u,v⟩ := e
        by_cases h:u=v
        · subst v
          simp [edgeAtom_same,mul_nonneg (hq _) (dim_pos (I:=I)).le]
        · change ((uniformM I)⁻¹*edgeAtom (u,v)).trace * (q (u,v)/4) ≤ q (u,v)*dim I
          rw [trace_inv_atom_distinct u v h]
          ring_nf
          rfl
      _ = _ := by rw [←Finset.sum_mul,hqsum,one_mul]
  have H := hu (fun e => q e/4) hM
  unfold nominal
  have hd : (Fintype.card I:ℝ) = dim I := rfl
  rw [hd] at H
  linarith

#print axioms uniform_nominal_max
#print axioms leverage_uniform
end FinalistSeparation
