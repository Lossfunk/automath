import ScalarProgramme
import Mathlib.Algebra.Polynomial.AlgebraMap

open Polynomial
namespace Coverage

theorem ringhom_compatible {A B : Type*} [Semiring A] [Semiring B] (f : A→+*B) :
    Compatible (semiringOps A) (semiringOps B) (fun x y => f x=y) := by
  constructor <;> intros <;> simp_all [semiringOps,map_add,map_mul]

/-- The same finite program evaluates its certified polynomial at an element
of any algebra, including a square matrix or another polynomial. -/
theorem transport_program {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (x : S) (θ : Fin k → R) (P : Program k) (f : Form k) :
    aeval x (polynomial θ P f) =
      scRun (semiringOps S) (fun i => algebraMap R S (θ i)) x P f := by
  rw [← scPoly_equiv]
  exact scRun_rel (ringhom_compatible (aeval x).toRingHom) (θ:=fun i => C (θ i))
    (φ:=fun i => algebraMap R S (θ i)) (fun i => aeval_C x (θ i))
    (aeval_X (R:=R) (x:=x)) P f

end Coverage
#print axioms Coverage.transport_program
