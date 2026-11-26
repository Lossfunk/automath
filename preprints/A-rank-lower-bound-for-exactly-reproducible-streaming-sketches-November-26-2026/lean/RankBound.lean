import SpanBound
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Dimension.RankNullity

open scoped BigOperators
namespace CanonicalSketch
variable {K J S : Type*} [Fintype K] [Fintype J]

noncomputable def rowLin (q : K→ℝ) : (K→ℝ) →ₗ[ℝ] ℝ where
  toFun := evalReal q
  map_add' x y := by simp [evalReal,mul_add,Finset.sum_add_distrib]
  map_smul' a x := evalReal_smul q a x

noncomputable def matrixLin (Q : J→K→ℝ) : (K→ℝ) →ₗ[ℝ] (J→ℝ) :=
  LinearMap.pi fun j => rowLin (Q j)

lemma realL1_add (x y : K→ℝ) : realL1 (x+y) ≤ realL1 x+realL1 y := by
  unfold realL1
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => abs_add_le (x i) (y i))

lemma realL1_neg (x : K→ℝ) : realL1 (-x)=realL1 x := by simp [realL1]

lemma extend_row (W : Submodule ℝ (K→ℝ)) (q : K→ℝ) (eps : ℝ) (he : 0≤eps)
    (h : ∀ x ∈ W, |evalReal q x|≤eps*realL1 x) :
    ∃ g : (K→ℝ) →ₗ[ℝ] ℝ, (∀ x ∈ W, g x=evalReal q x) ∧ ∀ x, |g x|≤eps*realL1 x := by
  let N (x : K→ℝ) := eps*realL1 x
  have hsm (c : ℝ) (hc : 0<c) (x : K→ℝ) : N (c•x)=c*N x := by
    simp [N,realL1_smul,abs_of_pos hc]
    ring
  obtain ⟨g,hg,hb⟩ := exists_extension_of_le_sublinear
    ⟨W,(rowLin q).comp W.subtype⟩ N hsm
    (fun x y => by unfold N; rw [←mul_add]; exact mul_le_mul_of_nonneg_left (realL1_add x y) he)
    (fun x => (le_abs_self _).trans (h x x.property))
  refine ⟨g,fun x hx => hg ⟨x,hx⟩,fun x => abs_le.mpr ⟨?_,hb x⟩⟩
  have hh := hb (-x)
  rw [map_neg, show N (-x)=N x from congrArg (fun z => eps*z) (realL1_neg x)] at hh
  change -g x ≤ eps*realL1 x at hh
  linarith

noncomputable def axis [DecidableEq K] (i : K) : K→ℝ := fun j => if j=i then 1 else 0

lemma axis_norm [DecidableEq K] (i : K) : realL1 (axis i)=1 := by
  simp [realL1,axis,apply_ite]

lemma eval_axis [DecidableEq K] (q : K→ℝ) (i : K) : evalReal q (axis i)=q i := by
  simp [evalReal,axis,mul_ite]

lemma sum_axis [DecidableEq K] (x : K→ℝ) : (∑ i, x i • axis i) = x := by
  funext j
  simp [axis,Finset.sum_apply,mul_ite,eq_comm]

lemma eval_axis_lin [DecidableEq K] (g : (K→ℝ) →ₗ[ℝ] ℝ) (x : K→ℝ) :
    evalReal (fun i => g (axis i)) x = g x := by
  conv_rhs => rw [←sum_axis x]
  simp [evalReal,map_sum,map_smul,mul_comm]

theorem rank_from_collision_span (Q : J→K→ℝ) (W : Submodule ℝ (K→ℝ))
    (eps : ℝ) (he : 0≤eps) (h : ∀ j x, x∈W → |evalReal (Q j) x| ≤ eps*realL1 x) :
    ∃ A : J→K→ℝ, (∀ j i, |Q j i-A j i|≤eps) ∧
      Module.finrank ℝ (LinearMap.range (matrixLin A)) ≤ Module.finrank ℝ ((K→ℝ) ⧸ W) := by
  classical
  choose g hg₁ hg₂ using fun j => extend_row W (Q j) eps he (h j)
  let A (j : J) (i : K) := Q j i - g j (axis i)
  have hA (j : J) (x : K→ℝ) :
      evalReal (A j) x = evalReal (Q j) x-g j x := by
    unfold A evalReal
    simp only [sub_mul,Finset.sum_sub_distrib]
    rw [show (∑ i, g j (axis i)*x i)=g j x from eval_axis_lin _ _]
  have hW : W ≤ LinearMap.ker (matrixLin A) := by
    intro x hx
    rw [LinearMap.mem_ker]
    funext j
    change evalReal (A j) x=0
    rw [hA,hg₁ _ _ hx,sub_self]
  refine ⟨A,?_,?_⟩
  · intro j i
    have hh := hg₂ j (axis i)
    rw [axis_norm,mul_one] at hh
    simpa [A,sub_sub_cancel] using hh
  · let f := W.liftQ (matrixLin A) hW
    have hh : LinearMap.range f = LinearMap.range (matrixLin A) := by
      rw [←LinearMap.range_comp_of_range_eq_top f (Submodule.range_mkQ W)]
      rfl
    rw [←hh]
    exact LinearMap.finrank_range_le f

theorem sketch_forces_approx_rank (sketch : Hist K→S) (hs : Congruent sketch)
    (Q : J→K→ℝ) (dec : J→S→ℝ) (eps : ℝ) (he : 0≤eps)
    (acc : ∀ j x, |evalHist (Q j) x-dec j (sketch x)|≤eps*mass x) :
    ∃ A : J→K→ℝ, (∀ j i, |Q j i-A j i|≤eps) ∧
      Module.finrank ℝ (LinearMap.range (matrixLin A)) ≤
        Module.finrank ℝ ((K→ℝ) ⧸ Lspan (collisions sketch hs)) := by
  apply rank_from_collision_span Q _ eps he
  intro j x hx
  exact real_span_bound _ _ _ (fun v hv => amplify_error hs (Q j) (dec j) eps (acc j) hv) x hx

#print axioms sketch_forces_approx_rank
end CanonicalSketch
