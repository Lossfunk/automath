import Programme
import Mathlib.Algebra.BigOperators.NatAntidiagonal

open scoped BigOperators
open Polynomial
namespace Coverage
variable {R : Type*} [CommSemiring R]

theorem getD_rel {r : A → B → Prop} {a : List A} {b : List B}
    (h : List.Forall₂ r a b) {x : A} {y : B} (hd : r x y) (i : ℕ) :
    r (a.getD i x) (b.getD i y) := by
  induction h generalizing i with
  | nil => exact hd
  | cons h _ ih => cases i with
    | zero => exact h
    | succ i => exact ih i

theorem append_rel {r : A → B → Prop} {a a' : List A} {b b' : List B}
    (h : List.Forall₂ r a b) (h' : List.Forall₂ r a' b') :
    List.Forall₂ r (a++a') (b++b') := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

def represents (D : ℕ) (a : Coefficients R D) (p : R[X]) : Prop :=
  ∀ i≤D, atCoeff (semiringOps R) a i = p.coeff i

theorem rep_zero (D : ℕ) : represents D (tab D fun _ => (0:R)) 0 := by
  intro i hi
  rw [at_tab _ _ hi]
  exact (Polynomial.coeff_zero (R:=R) i).symm

theorem rep_form {a : List (Coefficients R D)} {b : List R[X]}
    (h : List.Forall₂ (represents D) a b) (θ : Fin k → R) (f : Form k) :
    represents D (cfForm (semiringOps R) D θ a f) (asPoly θ b f) := by
  intro i hi
  unfold cfForm
  rw [at_tab _ _ hi]
  induction f with
  | nil => simp [sumA,asPoly,semiringOps]
  | cons ij l ih =>
    obtain ⟨j,p⟩ := ij
    simp only [List.map_cons,sumA,asPoly,coeff_add,coeff_C_mul]
    change wgt _ θ p * atCoeff _ (a.getD j _ ) i + _ = _
    rw [ih]
    have hh := getD_rel h (rep_zero (R:=R) D) j i hi
    exact congrArg (fun x => wgt (semiringOps R) θ p*x+(asPoly θ b l).coeff i) hh

theorem sumA_eq (l : List R) : sumA (semiringOps R) l = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => change x+sumA (semiringOps R) l = x+l.sum
                   rw [ih]

theorem range_sum (f : ℕ→R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih]; simp

theorem rep_mul {a b : Coefficients R D} {p q : R[X]}
    (hp : represents D a p) (hq : represents D b q) :
    represents D (cfMul (semiringOps R) D a b) (p*q) := by
  intro i hi
  unfold cfMul
  rw [at_tab _ _ hi,sumA_eq,range_sum,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => p.coeff j*q.coeff k)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show (semiringOps R).mul = (·*·) from rfl,hp _ (by
    have := Finset.mem_range.mp hj; omega),hq _ (by omega)]

theorem rep_fold (P : Program k) (θ : Fin k → R)
    (a : List (Coefficients R D)) (b : List R[X])
    (h : List.Forall₂ (represents D) a b) :
    List.Forall₂ (represents D) (P.foldl (cfExtend (semiringOps R) D θ) a)
      (P.foldl (polExtend θ) b) := by
  induction P generalizing a b with
  | nil => exact h
  | cons ab l ih =>
    simp only [List.foldl_cons,cfExtend,polExtend]
    apply ih
    exact append_rel h (List.Forall₂.cons (rep_mul (rep_form h θ _) (rep_form h θ _)) List.Forall₂.nil)

theorem run_poly (P : Program k) (f : Form k) (D) (θ : Fin k → R) :
    represents D (cfRun (semiringOps R) D θ P f) (polynomial θ P f) := by
  apply rep_form (rep_fold P θ _ _ ?_) θ f
  apply List.Forall₂.cons
  · intro i hi
    rw [at_tab _ _ hi]
    simp [semiringOps,coeff_one]
  apply List.Forall₂.cons
  · intro i hi
    rw [at_tab _ _ hi]
    simp [semiringOps,coeff_X,eq_comm]
  exact List.Forall₂.nil

def boundForm (ds : List ℕ) (f : Form k) : ℕ :=
  (f.map fun ij => ds.getD ij.1 0).foldr max 0

def boundExtend (ds : List ℕ) (ab : Form k × Form k) : List ℕ :=
  ds ++ [boundForm ds ab.1 + boundForm ds ab.2]

def bound (P : Program k) (f : Form k) : ℕ := boundForm (P.foldl boundExtend [0,1]) f

theorem deg_form (θ : Fin k → R) (f : Form k) {g : List R[X]} {ds : List ℕ}
    (h : List.Forall₂ (fun q n => q.natDegree≤n) g ds) :
    (asPoly θ g f).natDegree ≤ boundForm ds f := by
  induction f with
  | nil => simp [asPoly,boundForm]
  | cons ij l ih =>
    obtain ⟨j,a⟩ := ij
    simp only [asPoly,boundForm,List.map_cons,List.foldr_cons]
    apply (natDegree_add_le ..).trans
    apply max_le_max _ ih
    have h1 := getD_rel h (show (0:R[X]).natDegree≤0 by simp) j
    exact (natDegree_C_mul_le ..).trans h1

theorem deg_fold (P : Program k) (θ : Fin k → R) (g : List R[X]) (ds : List ℕ)
    (h : List.Forall₂ (fun q n => q.natDegree≤n) g ds) :
    List.Forall₂ (fun q n => q.natDegree≤n) (P.foldl (polExtend θ) g) (P.foldl boundExtend ds) := by
  induction P generalizing g ds with
  | nil => exact h
  | cons ab l ih =>
    simp only [List.foldl_cons,polExtend,boundExtend]
    apply ih
    apply append_rel h
    refine List.Forall₂.cons ?_ List.Forall₂.nil
    exact (natDegree_mul_le ..).trans (Nat.add_le_add (deg_form θ _ h) (deg_form θ _ h))

theorem degree_bound (P : Program k) (f : Form k) (θ : Fin k → R) :
    (polynomial θ P f).natDegree ≤ bound P f := by
  apply deg_form θ f (deg_fold P θ _ _ ?_)
  exact .cons (show (1:R[X]).natDegree≤0 by simp)
    (.cons natDegree_X_le .nil)

end Coverage
