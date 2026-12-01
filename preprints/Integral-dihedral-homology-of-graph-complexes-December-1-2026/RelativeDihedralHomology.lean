import InducedPolygonModule
import EquivariantGraphSegment

namespace TriconnectedCharacter
open Polygon
open scoped TriconnectedCharacter.Polygon
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1450000
variable {V : Type*} [DecidableEq V] [Fintype V] [LinearOrder (Sym2 V)]
local notation "n" => Fintype.card V
local notation "d" => (2*n-3)

def fullCycleNumbering (hn : 4≤n) : CyclicNumbering (⊤ : SimpleGraph V) where
  ind := (Fintype.equivFin V).symm
  next_adj i := by
    change _ ≠ _
    intro e
    have h := congrArg Fin.val ((Fintype.equivFin V).symm.injective e)
    have il := i.isLt
    change i.val = (i.val+1)%n at h
    by_cases w : i.val+1<n
    · rw [Nat.mod_eq_of_lt w] at h
      omega
    · have e : i.val+1=n := by omega
      rw [e,Nat.mod_self] at h
      omega

def numberedPolygonKey {G : SimpleGraph V} (C : CyclicNumbering G) (h : 0<n) (hn : 4≤n) :
    PolygonKeyType hn :=
  ⟨C.boundaryEdges h,⟨packChords C h ∅,packChords_survives C h hn (by simp [FiniteFace])⟩⟩

theorem polygon_key_stabilizer_iff {G : SimpleGraph V} (C : CyclicNumbering G)
    (h : 0<n) (hn : 4≤n) (B : PolygonKeyType hn) (eq : C.boundaryEdges h = B.val)
    (p : Equiv.Perm V) :
    polygonKeyAction hn p B = B ↔ ∃ t : ℕ, p = numberedRelabel C (finRotate n^t) ∨
      p = numberedRelabel C (finRotate n^t * reflectVerticesIndex n) := by
  have rot : polygonKeyAction hn (numberedRelabel C (finRotate n)) B = B := by
    apply Subtype.ext
    change B.val.map (relabelEdges (numberedRelabel C (finRotate n))) = B.val
    rw [←eq]
    exact (actual_boundary_rotation C h hn).1
  have ref : polygonKeyAction hn (numberedRelabel C (reflectVerticesIndex n)) B = B := by
    apply Subtype.ext
    change B.val.map (relabelEdges (numberedRelabel C (reflectVerticesIndex n))) = B.val
    rw [←eq]
    exact (actual_boundary_reflection C h hn).1
  have mul (a b : Equiv.Perm (Fin n)) : numberedRelabel C (a*b) = numberedRelabel C a * numberedRelabel C b :=
    numberedRelabel_group_mul C a b
  have rpow (t : ℕ) : polygonKeyAction hn (numberedRelabel C (finRotate n^t)) B = B := by
    induction t with
    | zero =>
      rw [pow_zero]
      have one : numberedRelabel C (1 : Equiv.Perm (Fin n)) = 1 := by
        apply Equiv.ext
        intro i
        simp [numberedRelabel]
      rw [one,polygonKeyAction_one]
    | succ t ih =>
      rw [pow_succ',mul,←polygonKeyAction_mul,ih,rot]
  constructor
  · intro fix
    apply graph_polygon_stabilizer_form C h hn p
    rw [eq]
    exact congrArg Subtype.val fix
  · rintro ⟨t,rfl | rfl⟩
    · exact rpow t
    · rw [mul,←polygonKeyAction_mul,ref,rpow]

theorem dihedralPolygonSign_mul {G : SimpleGraph V} (C : CyclicNumbering G)
    (h : 0<n) (hn : 4≤n) (B : PolygonKeyType hn) (eq : C.boundaryEdges h = B.val)
    (p q : Equiv.Perm V) (hp : polygonKeyAction hn p B = B) (hq : polygonKeyAction hn q B = B) :
    dihedralPolygonSign C (p*q) = dihedralPolygonSign C p * dihedralPolygonSign C q := by
  have fix : polygonKeyAction hn (p*q) B = B := by rw [←polygonKeyAction_mul,hq,hp]
  have e := polygonAction_mul d p q (polygonUnit hn B)
  rw [relative_unit_stabilizer C h hn B eq q hq,map_smul,
    relative_unit_stabilizer C h hn B eq p hp,relative_unit_stabilizer C h hn B eq (p*q) fix,
    smul_smul,mul_comm (dihedralPolygonSign C q)] at e
  have t := congrArg (fun x => relativePolygonEquiv hn x B) e
  simpa only [map_smul,Pi.smul_apply,smul_eq_mul,polygonUnit_nonzero,mul_one] using t.symm

/-- Unconditional integral computation: the labeled relative quotient
is zero outside edge degree 2n−3. At that degree it is equivariantly
the coset model induced from the cycle stabilizer's dihedral character. -/
theorem graph_relative_dihedral_homology (hn : 4≤n) :
    let h : 0<n := by omega
    let C := fullCycleNumbering (V:=V) hn
    let B := numberedPolygonKey C h hn
    (∀ k, k ≠ d → ∀ x : IntegralGraphHomology (relativeGraphSet (V:=V)) pairGraphD k, x = 0) ∧
    ∃ E : (PolygonKeyType hn → ℤ) ≃ₗ[ℤ] RelativePolygonH V,
      ∀ p x, E (inducedPolygonAction C hn B p x) = relativeAction d p (E x) := by
  dsimp only
  exact ⟨fun k h x => relativePolygonVanish hn k h x,
    ⟨inducedPolygonEquiv hn _,inducedPolygonEquivariant _ _ hn _ rfl⟩⟩

#print axioms polygon_key_stabilizer_iff
#print axioms dihedralPolygonSign_mul
#print axioms graph_relative_dihedral_homology
end
end TriconnectedCharacter
