import FanoAmbientCycle
import FanoOrbit

namespace KneserIntegral.Fano
open Finset SignedFaces SquareZero
open KneserColumn (Triple pairwiseMeet)
open scoped BigOperators
variable {I : Type*} [DecidableEq I] [Fintype I] [LinearOrder (Triple I)]
local instance (priority := 2000) : DecidableEq (Triple I) := LinearOrder.toDecidableEq
set_option linter.unusedSectionVars false

def renameEmb (i : Fin 29) : Points ↪ Points :=
  ⟨rename i,fun a b h => rename_inj i a b h⟩
def relabelled (f : Points ↪ I) (i : Fin 29) : Points ↪ I := (renameEmb i).trans f

def markRow (f : Points ↪ I) (j : Fin 30) : Ambient (I:=I) :=
  Fin.cases (marker f base) (fun i => marker (relabelled f i) exchanged) j

def pointImage (f : Points ↪ I) (s : Finset (Finset Points)) : Finset (Finset I) :=
  s.image (fun t => t.map f)

theorem pointImage_inj (f : Points ↪ I) : Function.Injective (pointImage f) :=
  Finset.image_injective (Finset.map_injective f)

def forget (a : Ambient (I:=I)) : Finset (Finset I) := a.val.image Subtype.val

theorem forget_inj : Function.Injective (forget (I:=I)) :=
  fun _ _ h => Subtype.ext (Finset.image_injective Subtype.val_injective h)

theorem marker_forget (f : Points ↪ I) (b : Choice) :
    forget (marker f b)=pointImage f (face b) := by
  unfold forget marker pointImage face CubeCycle.facet
  simp only [image_image]
  rfl

theorem pointImage_comp (f : Points ↪ I) (i : Fin 29) (s : Finset (Finset Points)) :
    pointImage (relabelled f i) s=pointImage f (move (rename i) s) := by
  unfold pointImage move
  rw [image_image]
  apply image_congr
  intro t _
  change t.map ((renameEmb i).trans f)=(t.image (renameEmb i)).map f
  rw [←Finset.map_eq_image,Finset.map_map]

theorem row_forget (f : Points ↪ I) (j : Fin 30) :
    forget (markRow f j)=pointImage f (rows j) := by
  induction j using Fin.cases with
  | zero =>
    change forget (marker f base) = _
    rw [marker_forget,base_row]
  | succ j =>
    change forget (marker (relabelled f j) exchanged)=pointImage f (rows (child j))
    rw [marker_forget,pointImage_comp,edge_finish]

theorem markRow_inj (f : Points ↪ I) : Function.Injective (markRow f) := by
  intro i j h
  apply row_inj
  apply pointImage_inj f
  rw [←row_forget,←row_forget,h]

theorem at_parent (f : Points ↪ I) (i : Fin 29) :
    marker (relabelled f i) base=markRow f (parent i) := by
  apply forget_inj
  rw [marker_forget,pointImage_comp,edge_start,row_forget]

theorem at_child (f : Points ↪ I) (i : Fin 29) :
    marker (relabelled f i) exchanged=markRow f (child i) := rfl

theorem fano_from_row (f : Points ↪ I) (i : Fin 29) (j : Fin 30) (b : Choice)
    (h : marker (relabelled f i) b=markRow f j) : fanoFacet b := by
  have eq :
      pointImage f (move (rename i) (face b))=pointImage f (rows j) := by
    rw [←pointImage_comp,←marker_forget,h,row_forget]
  have equal := pointImage_inj f eq
  have fano := rows_marked j
  intro u v ne
  let a := vertex (u,b u)
  let c := vertex (v,b v)
  let φ := renameEmb i
  have ha : a.map φ∈rows j := by
    rw [←equal]
    rw [map_eq_image]
    change a.image (rename i)∈move (rename i) (face b)
    exact mem_image.mpr ⟨a,mem_image.mpr ⟨u,mem_univ _,rfl⟩,rfl⟩
  have hc : c.map φ∈rows j := by
    rw [←equal]
    rw [map_eq_image]
    change c.image (rename i)∈move (rename i) (face b)
    exact mem_image.mpr ⟨c,mem_image.mpr ⟨v,mem_univ _,rfl⟩,rfl⟩
  have diff : a.map φ≠c.map φ :=
    fun ee => pairs_are_distinct _ _ (fun e => ne (congrArg Prod.fst e)) (map_injective φ ee)
  have hh := fano _ ha _ hc diff
  rw [←map_inter,card_map] at hh
  exact hh

theorem row_maximal (f : Points ↪ I) (j : Fin 30) (a : Ambient (I:=I)) :
    coeff (markRow f j).val a.val=0 := by
  induction j using Fin.cases with
  | zero => exact marker_coeff_zero f base (Or.inl rfl) a
  | succ j => exact marker_coeff_zero (relabelled f j) exchanged (Or.inr rfl) a

theorem cycle_rows (f : Points ↪ I) (i : Fin 29) (j : Fin 30)
    (hp : j≠parent i) (hc : j≠child i) :
    pairedCycle (relabelled f i) (markRow f j)=0 := by
  classical
  rw [pairedCycle_formula]
  apply sum_eq_zero
  intro b _
  apply if_neg
  intro h
  have hh := (face_fano_iff b).mp (fano_from_row f i j b h)
  rcases hh with rfl|rfl
  · rw [at_parent] at h
    exact hp (markRow_inj f h.symm)
  · rw [at_child] at h
    exact hc (markRow_inj f h.symm)

theorem cycle_diagonal (f : Points ↪ I) (i : Fin 29) :
    IsUnit (pairedCycle (relabelled f i) (markRow f (child i))) := by
  rw [←at_child]
  exact paired_unit _ _

#print axioms cycle_rows
#print axioms cycle_diagonal
end KneserIntegral.Fano
