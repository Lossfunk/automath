import EvalRelation
import Mathlib.Algebra.Polynomial.Eval.Defs

open Polynomial
namespace Coverage

def scForm (o : Ops A) (θ : Fin k → A) (g : List A) : Form k → A
  | [] => o.z
  | (i,j)::l => o.add (o.mul (wgt o θ j) (g.getD i o.z)) (scForm o θ g l)

def scExtend (o : Ops A) (θ : Fin k → A) (g : List A) (ab : Form k × Form k) : List A :=
  g ++ [o.mul (scForm o θ g ab.1) (scForm o θ g ab.2)]

def scRun (o : Ops A) (θ : Fin k → A) (t : A) (P : Program k) (f : Form k) : A :=
  scForm o θ (P.foldl (scExtend o θ) [o.o,t]) f

variable {o : Ops A} {p : Ops B} {r : A → B → Prop}

theorem scForm_rel (h : Compatible o p r) {θ : Fin k → A} {φ : Fin k → B}
    (hr : ∀ i, r (θ i) (φ i)) {a : List A} {b : List B}
    (hgs : List.Forall₂ r a b) (f : Form k) :
    r (scForm o θ a f) (scForm p φ b f) := by
  induction f with
  | nil => exact h.zero
  | cons ij l ih =>
    rcases ij with ⟨i,j⟩
    exact h.add (h.mul (wgt_rel h hr j) (getD_rel hgs h.zero i)) ih

theorem scFold_rel (h : Compatible o p r) {θ : Fin k → A} {φ : Fin k → B}
    (hr : ∀ i, r (θ i) (φ i)) (P : Program k) (a : List A) (b : List B)
    (hgs : List.Forall₂ r a b) :
    List.Forall₂ r (P.foldl (scExtend o θ) a) (P.foldl (scExtend p φ) b) := by
  induction P generalizing a b with
  | nil => exact hgs
  | cons ab l ih =>
    simp only [List.foldl_cons,scExtend]
    exact ih _ _ (append_rel hgs (.cons (h.mul
      (scForm_rel h hr hgs ab.1) (scForm_rel h hr hgs ab.2)) .nil))

theorem scRun_rel (h : Compatible o p r) {θ : Fin k → A} {φ : Fin k → B}
    (hr : ∀ i, r (θ i) (φ i)) {t : A} {u : B} (htu : r t u) (P : Program k) (f : Form k) :
    r (scRun o θ t P f) (scRun p φ u P f) :=
  scForm_rel h hr (scFold_rel h hr P _ _ (.cons h.one (.cons htu .nil))) f

variable {R : Type*} [CommSemiring R]

theorem scForm_equiv (θ : Fin k → R) (g : List R[X]) (f : Form k) :
    scForm (semiringOps R[X]) (fun i => C (θ i)) g f = asPoly θ g f := by
  induction f with
  | nil => rfl
  | cons ij l ih =>
    rcases ij with ⟨i,j⟩
    simp only [scForm,asPoly]
    have h : wgt (semiringOps R[X]) (fun i => C (θ i)) j =
        C (wgt (semiringOps R) θ j) := by cases j <;> simp [wgt,semiringOps]
    change wgt (semiringOps R[X]) _ j * g.getD i 0 +
      scForm (semiringOps R[X]) _ g l = _
    rw [h,ih]

theorem scPoly_equiv (θ : Fin k → R) (P : Program k) (f : Form k) :
    scRun (semiringOps R[X]) (fun i => C (θ i)) X P f = polynomial θ P f := by
  have h : scExtend (semiringOps R[X]) (fun i => C (θ i)) = polExtend θ := by
    funext g ab
    change g ++ [scForm (semiringOps R[X]) _ g ab.1 * scForm (semiringOps R[X]) _ g ab.2] = _
    rw [scForm_equiv,scForm_equiv]
    rfl
  simp [scRun,polynomial,h,polInit,scForm_equiv]
  rfl

theorem evalCompat (t : R) :
    Compatible (semiringOps R[X]) (semiringOps R) (fun p y => p.eval t=y) := by
  constructor <;> intros <;> simp_all [semiringOps,eval_add,eval_mul]

theorem eval_output (θ : Fin k → R) (t : R) (P : Program k) (f : Form k) :
    (polynomial θ P f).eval t = scRun (semiringOps R) θ t P f := by
  rw [← scPoly_equiv]
  exact scRun_rel (evalCompat t) (fun _ => eval_C) (eval_X (x:=t)) P f

end Coverage
