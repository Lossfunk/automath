import ExactFullChecks
import ExactFullGeometry
import ExactFullNormalChecks
import ExactTripleChecks
import ExactTripleGeometry
import ExactTripleNormalChecks

noncomputable section
namespace TriangleCertified

def renameCoordinates {I J M : Type*} [Add M] (e : I ≃ J) :
    (I→M) ≃+ (J→M) where
  toFun f j := f (e.symm j)
  invFun f i := f (e i)
  left_inv f := funext (fun i => congrArg f (e.symm_apply_apply i))
  right_inv f := funext (fun i => congrArg f (e.apply_symm_apply i))
  map_add' _ _ := rfl

namespace NormalData
def countCoordinates (n : NormalData) {r t : ℕ} (hr : n.free.card=r) (ht : n.two.card=t) :
    n.coordinates ≃+ ((Fin r → ℤ) × (Fin t → ZMod 2)) :=
  AddEquiv.prodCongr
    (renameCoordinates (Fintype.equivFinOfCardEq ((Fintype.card_coe n.free).trans hr)))
    (renameCoordinates (Fintype.equivFinOfCardEq ((Fintype.card_coe n.two).trans ht)))
end NormalData
end TriangleCertified

open TriangleCertified

namespace ExactFull

def v : a.Valid := board.checks_valid compressedFast allChecks dSupport dSquare


def nv : n.Valid a := board.validNormal n compressedFast allChecks tags validIndex validOut validTwice validColumn

/-- Edge-count-degree 5 relative integral homology when all 35 three-label supports
are forbidden in both orientations. The ordinary simplicial degree is 4. -/
def exactAll35 : a.homology v ≃+ ((Fin 50→ℤ) × (Fin 2→ZMod 2)) :=
  (n.exactNormal a v nv).trans ((n.coordinateEquiv a nv).trans (n.countCoordinates freeCard twoCard))

end ExactFull

namespace ExactTriple

def v : a.Valid := board.checks_valid compressedFast allChecks dSupport dSquare


def nv : n.Valid a := board.validNormal n compressedFast allChecks tags validIndex validOut validTwice validColumn

def dropEmpty {G : Type*} [Add G] : ((Fin 0→ℤ) × G) ≃+ G where
  toFun := Prod.snd
  invFun g := (fun _ => 0,g)
  left_inv g := Prod.ext (funext (fun i => Fin.elim0 i)) rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Edge-count-degree 5 relative integral homology when 21 three-label supports
are forbidden in both orientations, using steps 1, 2, 3 in the cyclic construction. -/
def exactOnly21 : a.homology v ≃+ (Fin 3→ZMod 2) :=
  (n.exactNormal a v nv).trans
    ((n.coordinateEquiv a nv).trans ((n.countCoordinates freeCard twoCard).trans dropEmpty))

end ExactTriple

#print axioms ExactFull.sem5
#print axioms ExactFull.sem6
#print axioms ExactFull.relative_column
#print axioms ExactFull.exactAll35
#print axioms ExactTriple.sem5
#print axioms ExactTriple.sem6
#print axioms ExactTriple.relative_column
#print axioms ExactTriple.exactOnly21
