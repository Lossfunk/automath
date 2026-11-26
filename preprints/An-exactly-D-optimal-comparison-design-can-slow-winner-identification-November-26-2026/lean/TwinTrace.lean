import TwinInfo
open Matrix Finset
open scoped BigOperators Matrix
namespace FinalistSeparation
open RobustD
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

lemma twin_inverse (u v : ℝ) (hu : u≠0) (hdet : 2*u+dim I*v≠0) :
    (twinM (I:=I) u v)⁻¹ = twinInv u v := by
  have h := twinM_mul_inv (I:=I) u v hu hdet
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_one] at hd
  have hunit := isUnit_of_mul_eq_one _ _ hd
  calc
    _ = (twinM (I:=I) u v)⁻¹ * (twinM u v * twinInv u v) := by rw [h,Matrix.mul_one]
    _ = _ := by rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hunit,Matrix.one_mul]

def lift (K : Matrix (Option I) (Option I) ℝ) :
    Option (Option I) → Option (Option I) → ℝ
  | some i,some j => K i j
  | _,_ => 0

lemma trace_atom_general (K : Matrix (Option I) (Option I) ℝ) (a b : Option (Option I)) :
    (K * edgeAtom (a,b)).trace = lift K a a - lift K a b - lift K b a + lift K b b := by
  let d (c : Option (Option I)) (i : Option I) : ℝ := if c=some i then 1 else 0
  have H (f : Option I → ℝ) (c : Option (Option I)) :
      ∑ i, f i*d c i = c.elim 0 f := by
    cases c <;> simp [d,mul_ite,eq_comm]
  have H2 (c t : Option (Option I)) :
      (∑ i, ∑ j, K i j * d t j * d c i) = lift K c t := by
    simp_rw [←Finset.sum_mul,H]
    cases t <;> cases c <;> simp [lift]
  have Q (i j : Option I) : K i j*((d a j-d b j)*(d a i-d b i)) =
      K i j*d a j*d a i - K i j*d b j*d a i - K i j*d a j*d b i + K i j*d b j*d b i := by ring
  unfold Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,edgeAtom,groundEdge]
  change (∑ i, ∑ j, K i j*((d a j-d b j)*(d a i-d b i))) = _
  simp_rw [Q,Finset.sum_add_distrib,Finset.sum_sub_distrib,H2]

lemma twin_posdef (u v : ℝ) (hu : 0<u) (hv : 0≤v) : (twinM (I:=I) u v).PosDef := by
  rw [←twin_info]
  have hp (e : Edge (Option I)) : 0≤twinC u v e.1 e.2/2 := by
    rcases e with ⟨(_|(_|i)),(_|(_|j))⟩ <;> simp [twinC,hu.le,hv] <;> positivity
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial,info,Matrix.sum_apply,Matrix.smul_apply]
    exact Finset.sum_congr rfl (fun e _ => congrArg (fun x => (twinC u v e.1 e.2/2) • x)
      ((groundEdge_psd e.1 e.2).1.apply i j))
  · intro x hx
    rw [quad_info]
    apply Finset.sum_pos' (fun e _ => mul_nonneg (hp e) ((groundEdge_psd e.1 e.2).2 x))
    have h (p q : Option (Option I)) :
        star x ⬝ᵥ (edgeAtom (p,q) *ᵥ x) =
        ((p.elim 0 x)-(q.elim 0 x))^2 := by
      rw [quad_atom]
      congr 1
      unfold dotProduct groundProfile
      simp_rw [sub_mul,Finset.sum_sub_distrib]
      have hf (a : Option (Option I)) :
          (∑ i : Option I, (if a=some i then (1:ℝ) else 0)*x i)=a.elim 0 x := by
        cases a <;> simp [ite_mul,eq_comm]
      rw [hf,hf]
    by_cases H : ∃ i : I, x (some i) ≠ 0
    · obtain ⟨i,hi⟩ := H
      refine ⟨(none,some (some i)),Finset.mem_univ _,?_⟩
      rw [show star x ⬝ᵥ (groundEdge none (some (some i)) *ᵥ x) = _ from h none (some (some i))]
      exact mul_pos (by simpa [twinC] using half_pos hu) (sq_pos_of_ne_zero (by simpa using hi))
    · push_neg at H
      obtain ⟨i⟩ := ‹Nonempty I›
      have hB : x none ≠ 0 := by
        intro h0
        apply hx
        funext j
        cases j with
        | none => exact h0
        | some j => exact H j
      refine ⟨(some none,some (some i)),Finset.mem_univ _,?_⟩
      rw [show star x ⬝ᵥ (groundEdge (some none) (some (some i)) *ᵥ x) = _ from h (some none) (some (some i))]
      exact mul_pos (by simpa [twinC] using half_pos hu) (sq_pos_of_ne_zero (by simpa [H] using hB))

end FinalistSeparation
