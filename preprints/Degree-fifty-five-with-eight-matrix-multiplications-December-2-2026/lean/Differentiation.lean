import EvalRelation
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

open Filter Topology
namespace Coverage
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {K E : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup E] [NormedSpace K E]

noncomputable def jetOps (K E : Type*) [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] : Ops (K × (E →L[K] K)) :=
  ⟨(0,0),(1,0),fun a b => (a.1+b.1,a.2+b.2),
    fun a b => (a.1*b.1,a.1 • b.2 + b.1 • a.2)⟩

def jetRel (x : E) (f : E→K) (v : K × (E →L[K] K)) : Prop :=
  f x=v.1 ∧ HasStrictFDerivAt f v.2 x

theorem jet_compatible (x : E) :
    Compatible (semiringOps (E→K)) (jetOps K E) (jetRel x) := by
  constructor
  · exact ⟨rfl,hasStrictFDerivAt_const _ _⟩
  · exact ⟨rfl,hasStrictFDerivAt_const _ _⟩
  · intro a b u v ha hb
    exact ⟨by simp [jetOps,semiringOps,ha.1,hb.1],ha.2.add hb.2⟩
  · intro a b u v ha hb
    refine ⟨by simp [jetOps,semiringOps,ha.1,hb.1],?_⟩
    have hh := ha.2.mul hb.2
    have he : b x • u.2 = u.2.smulRight (b x) := by
      ext w
      simp [smul_eq_mul,mul_comm]
    simpa only [semiringOps,jetOps,← he,ha.1,hb.1] using hh

theorem jet_eval_compatible (v : E) :
    Compatible (jetOps K E) (dualOps K) (fun a b => (a.1,a.2 v)=b) := by
  constructor
  · simp [jetOps,dualOps]
  · simp [jetOps,dualOps]
  · rintro a b _ _ rfl rfl
    simp [jetOps,dualOps]
  · rintro a b _ _ rfl rfl
    simp [jetOps,dualOps,smul_eq_mul,mul_comm]

theorem function_eval_compatible (x : E) :
    Compatible (semiringOps (E→K)) (semiringOps K) (fun f v => f x=v) := by
  constructor <;> intros <;> simp_all [semiringOps]

abbrev Param (K : Type*) (k : ℕ) := Fin k → K

def outVec (P : Program k) (f : Form k) (D : ℕ) (x : Param K k) : Fin (D+1) → K :=
  fun j => atCoeff (semiringOps K) (cfRun (semiringOps K) D x P f) j.val

noncomputable def jet (P : Program k) (f : Form k) (D : ℕ) (x : Param K k) (j : ℕ) :=
  atCoeff (jetOps K (Param K k))
    (cfRun (jetOps K (Param K k)) D
      (fun i => (x i,ContinuousLinearMap.proj i)) P f) j

noncomputable def derivative (P : Program k) (f : Form k) (D : ℕ) (x : Param K k) :
    Param K k →L[K] (Fin (D+1) → K) :=
  ContinuousLinearMap.pi fun j => (jet P f D x j.val).2

theorem strict_derivative (P : Program k) (f : Form k) (D : ℕ) (x : Param K k) :
    HasStrictFDerivAt (outVec P f D) (derivative P f D x) x := by
  rw [derivative,hasStrictFDerivAt_pi]
  intro j
  have hj : j.val≤D := by omega
  let F (j : ℕ) := atCoeff (semiringOps (Param K k → K))
    (cfRun (semiringOps (Param K k → K)) D (fun i y => y i) P f) j
  have h : jetRel x (F j.val) (jet P f D x j.val) :=
    run_rel (jet_compatible x) D
      (fun i => ⟨rfl,by simpa using (ContinuousLinearMap.proj i : Param K k →L[K] K).hasStrictFDerivAt (x:=x)⟩) P f j.val hj
  have hfun : (fun y => outVec P f D y j) = F j.val := by
    funext y
    have he := run_rel (function_eval_compatible (K:=K) y) D
      (θ:=fun (i : Fin k) (v : Param K k) => v i) (φ:=y) (fun _ => rfl) P f j.val hj
    exact he.symm
  rw [hfun]
  exact h.2

theorem derivative_direction (P : Program k) (f : Form k) (D : ℕ) (x v : Param K k)
    (j : Fin (D+1)) :
    derivative P f D x v j = (atCoeff (dualOps K)
      (cfRun (dualOps K) D (fun i => (x i,v i)) P f) j.val).2 := by
  have hj : j.val≤D := by omega
  exact congrArg Prod.snd (run_rel (jet_eval_compatible v) D (fun i => rfl) P f j.val hj)

end Coverage
#print axioms Coverage.strict_derivative
