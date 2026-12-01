import SingleBoard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
open scoped BigOperators
namespace ExactFull.Single
open SingleOrientation TriangleLocal

abbrev F2 := ZMod 2
abbrev Edge := Fin 15
def anch (e : Edge) : Idx := ⟨e.val,by have h := e.isLt; omega⟩
def sep (a : Idx) : Idx :=
  ⟨min 34 (labels.idxOf ((List.range 7).filter fun j => j != 0 && !(labels[a.val]!).contains j)),
    by omega⟩
def wt (a r : Idx) : F2 :=
  if r.val < 15 ∧ ((labels[r.val]!).drop 1).all (labels[a.val]!).contains then 1 else 0
def del (a r : Idx) : F2 := if a=r then 1 else 0

def row (a : Idx) (x : Idx → F2) : F2 := ∑ i : Fin 4, x (neigh a i)
def edgePart (x : Idx → F2) (a : Idx) : F2 := ∑ r, wt a r * x r
def zeroParity := {x : Idx → F2 // ∀ a, row a x=0}

def vertexChecks (a r : Idx) : Prop :=
  row a (fun b => wt b r)=0 ∧
  (if a.val<15 then wt a r = del a r else
    row (sep a) (fun b => del b r) = wt a r + del a r)

instance (a r : Idx) : Decidable (vertexChecks a r) :=
  inferInstanceAs (Decidable (_ ∧ _))

def vertexRow (a : ℕ) : Bool :=
  (List.range 35).all fun r => decide (vertexChecks ⟨a%35,by omega⟩ ⟨r%35,by omega⟩)

theorem checkedVertices : ∀ a∈List.range 35, vertexRow a=true :=
  all_check (by decide +kernel)

theorem getVertexChecks (a r : Idx) : vertexChecks a r := by
  have h := List.all_eq_true.mp (checkedVertices a.val (List.mem_range.mpr a.isLt))
    r.val (List.mem_range.mpr r.isLt)
  simpa only [Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt r.isLt,decide_eq_true_eq] using h

theorem delta_eval (a : Idx) (x : Idx → F2) : (∑ r, del a r * x r) = x a := by
  simp [del,ite_mul]

theorem row_linear (a : Idx) (x : Idx → F2) :
    (∑ r, row a (fun b => del b r) * x r) = row a x := by
  unfold row
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [delta_eval]

theorem edgePart_zero (x : Idx → F2) (a : Idx) : row a (edgePart x) = 0 := by
  unfold row edgePart
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro r _
  change row a (fun b => wt b r) * x r=0
  rw [(getVertexChecks a r).1,zero_mul]

theorem anchor_eval (x : Idx → F2) (a : Idx) (ha : a.val<15) : edgePart x a = x a := by
  unfold edgePart
  conv_lhs => arg 2; intro r; rw [(show wt a r = del a r by simpa only [if_pos ha] using (getVertexChecks a r).2)]
  exact delta_eval a x

theorem edgeComplete (x : zeroParity) (a : Idx) : edgePart x.1 a = x.1 a := by
  by_cases ha : a.val<15
  · exact anchor_eval _ a ha
  · have h := row_linear (sep a) x.1
    have chk (r : Idx) : row (sep a) (fun b => del b r) = wt a r + del a r := by
      simpa only [if_neg ha] using (getVertexChecks a r).2
    simp_rw [chk,add_mul,Finset.sum_add_distrib,delta_eval] at h
    rw [x.2] at h
    have hh : x.1 a + x.1 a=0 := by
      rw [← two_mul]
      rw [show (2:F2)=0 by decide +kernel,zero_mul]
    unfold edgePart
    exact add_right_cancel (h.trans hh.symm)

def pad (y : Edge → F2) (r : Idx) : F2 :=
  if h : r.val<15 then y ⟨r.val,h⟩ else 0
def expand (y : Edge → F2) : zeroParity := ⟨edgePart (pad y),edgePart_zero _⟩
def restrict (x : zeroParity) : Edge → F2 := fun e => x.1 (anch e)

/-- Fixing one label gives arbitrary edge bits on the other six labels.
All 35 orientation bits are determined by this data. -/
def parityParameterization : (Edge → F2) ≃ zeroParity where
  toFun := expand
  invFun := restrict
  left_inv y := by
    funext e
    change edgePart (pad y) (anch e) = y e
    rw [anchor_eval _ _ e.isLt]
    simp [pad,anch,e.isLt]
  right_inv x := by
    apply Subtype.ext
    funext a
    change edgePart (pad (restrict x)) a = x.1 a
    rw [← edgeComplete x a]
    unfold edgePart
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r.val<15
    · simp [pad,restrict,hr,anch]
    · simp [pad,wt,hr]

instance : Fintype zeroParity := Fintype.ofEquiv (Edge→F2) parityParameterization

theorem orientation_count : Fintype.card zeroParity=32768 := by
  rw [← Fintype.card_congr parityParameterization,Fintype.card_fun]
  decide +kernel

end ExactFull.Single
#print axioms ExactFull.Single.parityParameterization
#print axioms ExactFull.Single.orientation_count
