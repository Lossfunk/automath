import UniformFamily
import DiagonalCoordinates

noncomputable section
namespace ExactFull
open TriangleCertified TriangleLocal UniformRestriction
set_option maxRecDepth 50000

abbrev Rank52 := (Fin 50 → ℤ) × (Fin 2 → ZMod 2)

def reindex {I J M : Type*} [Add M] (e : I ≃ J) :
    (I→M) ≃+ (J→M) where
  toFun f j := f (e.symm j)
  invFun f i := f (e i)
  left_inv f := funext (fun i => congrArg f (e.symm_apply_apply i))
  right_inv f := funext (fun i => congrArg f (e.apply_symm_apply i))
  map_add' _ _ := rfl

theorem cardFree52 : n.free.card=50 := by decide +kernel
theorem cardTwo52 : n.two.card=2 := by decide +kernel

def normal52 (allC : ∀ j ∈ board.positions, coreCheck board compressedFast j=true)
    (nv : n.Valid a) : a.homology (validity allC) ≃+ Rank52 :=
  (n.exactNormal a (validity allC) nv).trans ((n.coordinateEquiv a nv).trans
    (AddEquiv.prodCongr
      (reindex (Fintype.equivFinOfCardEq ((Fintype.card_coe n.free).trans cardFree52)))
      (reindex (Fintype.equivFinOfCardEq ((Fintype.card_coe n.two).trans cardTwo52)))))

/-- Omitted individual coordinates in the single full homology normal form. -/
def omitted52 (allC : ∀ j ∈ board.positions, coreCheck board compressedFast j=true)
    (nv : n.Valid a) (F : List ℕ) : AddSubgroup Rank52 :=
  ((forget (coord F) a.compressed).ker.map
    ((QuotientAddGroup.mk' (a.bd (validity allC)).range).comp
       (a.incl (validity allC)))).map (normal52 allC nv).toAddMonoidHom

def selectedH4 (allC : ∀ j ∈ board.positions, coreCheck board compressedFast j=true)
    (F : List ℕ) (hF : ∀ t ∈ F, t ∈ board.masks) :=
  selectedCycle a (keep F) ⧸ (selectedBd a (validity allC) (keep F)
    (stable_keep F hF allC)).range

instance (allC : ∀ j ∈ board.positions, coreCheck board compressedFast j=true)
    (F : List ℕ) (hF : ∀ t ∈ F, t ∈ board.masks) :
    AddCommGroup (selectedH4 allC F hF) := inferInstanceAs (AddCommGroup (_ ⧸ _))

def uniform52 (allC : ∀ j ∈ board.positions, coreCheck board compressedFast j=true)
    (nv : n.Valid a) (F : List ℕ) (hF : ∀ t ∈ F, t ∈ board.masks) :
    (Rank52 ⧸ omitted52 allC nv F) ≃+ selectedH4 allC F hF :=
  uniformFamily F hF allC (normal52 allC nv)

end ExactFull
#print axioms ExactFull.uniform52
