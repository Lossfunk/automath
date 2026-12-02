import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Basic

open Polynomial
namespace Coverage

/-- A parameter or the fixed scalar one. -/
abbrev Form (k : ℕ) := List (ℕ × Option (Fin k))
abbrev Program (k : ℕ) := List (Form k × Form k)
abbrev Coefficients (A : Type*) (D : ℕ) := Array A
structure Ops (A : Type*) where
  z : A
  o : A
  add : A → A → A
  mul : A → A → A

def semiringOps (A : Type*) [Semiring A] : Ops A := ⟨0,1,(·+·),(·*·)⟩

def tab (D : ℕ) (f : ℕ → A) : Coefficients A D :=
  (List.range (D+1) |>.map f).toArray

def atCoeff (o : Ops A) (p : Coefficients A D) (i : ℕ) :=
  p[i]?.getD o.z

@[simp] theorem at_tab (o : Ops A) (f : ℕ → A) (hi : i≤D) :
    atCoeff o (tab D f) i = f i := by
  have h : i < D+1 := by omega
  have ht : i < ((List.range (D+1)).map f).length := by simpa using h
  simp [atCoeff,tab,List.getElem?_eq_getElem ht]

def sumA (o : Ops A) : List A → A
  | [] => o.z
  | a::l => o.add a (sumA o l)

def wgt (o : Ops A) (θ : Fin k → A) : Option (Fin k) → A
  | none => o.o
  | some i => θ i

def cfForm (o : Ops A) (D : ℕ) (θ : Fin k → A) (g : List (Coefficients A D)) (f : Form k) :
    Coefficients A D :=
  tab D fun i => sumA o (f.map fun (gidx,pidx) =>
    o.mul (wgt o θ pidx) (atCoeff o (g.getD gidx (tab D fun _ => o.z)) i))

def cfMul (o : Ops A) (D : ℕ) (p q : Coefficients A D) : Coefficients A D :=
  tab D fun t => sumA o ((List.range (t+1)).map fun i =>
    o.mul (atCoeff o p i) (atCoeff o q (t-i)))

def cfInit (o : Ops A) (D : ℕ) : List (Coefficients A D) :=
  [tab D fun j => if j=0 then o.o else o.z,tab D fun j => if j=1 then o.o else o.z]

def cfExtend (o : Ops A) (D : ℕ) (θ : Fin k → A) (g : List (Coefficients A D)) (ab : Form k × Form k) :
    List (Coefficients A D) :=
  g ++ [cfMul o D (cfForm o D θ g ab.1) (cfForm o D θ g ab.2)]

def cfRun (o : Ops A) (D : ℕ) (θ : Fin k → A) (p : Program k) (f : Form k) :
    Coefficients A D :=
  cfForm o D θ (p.foldl (cfExtend o D θ) (cfInit o D)) f

variable {R : Type*} [CommSemiring R]

noncomputable def asPoly (θ : Fin k → R) (g : List R[X]) : Form k → R[X]
  | [] => 0
  | (i,j)::fs => C (wgt (semiringOps R) θ j) * g.getD i 0 + asPoly θ g fs

noncomputable def polExtend (θ : Fin k → R) (g : List R[X]) (ab : Form k × Form k) : List R[X] :=
  g ++ [asPoly θ g ab.1 * asPoly θ g ab.2]

noncomputable def polInit : List R[X] := [1,X]

noncomputable def polynomial (θ : Fin k → R) (p : Program k) (f : Form k) : R[X] :=
  asPoly θ (p.foldl (polExtend θ) polInit) f

/-- A list of actual intermediates, with each newly appended polynomial given
by one product of two linear combinations of the preceding polynomials. -/
inductive Circuit : List R[X] → ℕ → Prop
  | seed : Circuit [1,X] 0
  | extend {g : List R[X]} {n : ℕ} (hg : Circuit g n) (a b : R[X])
      (ha : a ∈ Submodule.span R {p | p∈g}) (hb : b ∈ Submodule.span R {p | p∈g}) :
      Circuit (g ++ [a*b]) (n+1)

def outputIn (p : R[X]) (n : ℕ) : Prop :=
  ∃ g, Circuit g n ∧ p ∈ Submodule.span R {q | q∈g}

theorem asPoly_span (θ : Fin k → R) (g : List R[X]) (f : Form k) :
    asPoly θ g f ∈ Submodule.span R {p | p∈g} := by
  induction f with
  | nil => exact Submodule.zero_mem _
  | cons ij fs ih =>
    apply Submodule.add_mem _ _ ih
    rw [← Polynomial.smul_eq_C_mul]
    apply Submodule.smul_mem
    by_cases h : ij.1 < g.length
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
      exact Submodule.subset_span (List.getElem_mem h)
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h),Option.getD_none]
      exact Submodule.zero_mem _

theorem allCircuit (θ : Fin k → R) (p : Program k) (g : List R[X]) (n : ℕ) (hg : Circuit g n) :
    Circuit (p.foldl (polExtend θ) g) (n+p.length) := by
  induction p generalizing g n with
  | nil => simpa using hg
  | cons ab l ih =>
    simp only [List.foldl_cons,List.length_cons]
    have hx : Circuit (polExtend θ g ab) (n+1) :=
      Circuit.extend hg _ _ (asPoly_span θ g _) (asPoly_span θ g _)
    rw [show n+(l.length+1)=n+1+l.length by omega]
    exact ih _ _ hx

theorem pol_output (θ : Fin k → R) (p : Program k) (f : Form k) :
    outputIn (polynomial θ p f) p.length := by
  refine ⟨_,by simpa using allCircuit θ p polInit 0 Circuit.seed,?_⟩
  exact asPoly_span _ _ _

end Coverage
