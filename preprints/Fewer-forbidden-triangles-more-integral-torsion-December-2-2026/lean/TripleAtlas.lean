import TripleData
import TripleTags
import TripleHash
import CycleAtlas
import Mathlib.Tactic.FinCases

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
namespace TripleCycle

def allMasks : List ℕ := groupMasks 0 ++ groupMasks 1 ++ groupMasks 2

def supportStep (k i : ℕ) : List ℕ :=
  (List.range 7).filter (fun j => j == i || j == (i+2*k)%7 || j == (i+4*k)%7)

def masks (k i : ℕ) : List ℕ :=
  match supportStep k i with
  | [a,b,c] => [TriangleCycle.cycleMask a b c,TriangleCycle.cycleMask a c b]
  | _ => []

def layout (k : ℕ) : List ℕ := (List.range 7).flatMap (masks k)

theorem exact_schedule : ∀ i : Fin 3,
    (layout (i.val+1)).all (fun t => (groupMasks i.val).contains t) = true ∧
    (groupMasks i.val).all (fun t => (layout (i.val+1)).contains t) = true := by decide +kernel

def faces5 : List Nat := allMasks.flatMap (fun t => TriangleLocal.cells2.map (TriangleCycle.extMask t))
def local6 : List Nat := TriangleLocal.cells3 ++ TriangleLocal.forbidden
def faces6 : List Nat := allMasks.flatMap (fun t => local6.map (TriangleCycle.extMask t))

def remainsForbidden (s : ℕ) : Bool := allMasks.any (fun t => t &&& s == t)
def relativeBoundary (s : ℕ) : Chain :=
  ((TriangleCycle.globalArcs s).zipIdx).filterMap fun (i,j) =>
    let d := s ^^^ (1 <<< i)
    if remainsForbidden d then some (d,if j%2 = 0 then 1 else -1) else none

def parityEvalRaw (i : Fin 3) (v : Chain) : ℤ :=
  (v.map (fun (a,b) => if quick i.val a then b else 0)).sum

theorem compatibility_separate : ∀ i j : Fin 3, i≠j →
    (groupMasks i.val).all (fun t => (groupMasks j.val).all (fun u =>
      (TriangleCycle.support t).any (fun k => (TriangleCycle.support u).contains k))) = true := by
  decide +kernel

theorem mask_mem {t : ℕ} (he : t ∈ allMasks) :
    t ∈ groupMasks 0 ∨ t ∈ groupMasks 1 ∨ t ∈ groupMasks 2 := by
  simpa only [allMasks,List.mem_append,or_assoc] using he

theorem zCycle : ∀ i : Fin 3, TriangleLocal.agrees
    (TriangleLocal.applyRaw relativeBoundary (z i.val)) [] := by
  intro i
  fin_cases i <;> decide +kernel

theorem wBounds : ∀ i : Fin 3, TriangleLocal.agrees
    (TriangleLocal.applyRaw relativeBoundary (w i.val)) (TriangleLocal.scale 2 (z i.val)) := by
  intro i
  fin_cases i <;> decide +kernel

theorem pairing_matrix : ∀ i j : Fin 3,
    parityEvalRaw i (z j.val) % 2 = (if i=j then 1 else 0) := by decide +kernel

def decodeTags (v : List ((ℕ×ℕ)×ℤ)) : Chain :=
  v.map fun ((t,q),a) => (TriangleCycle.extMask t q,a)

theorem zValid : ∀ i : Fin 3, ∀ a ∈ z i.val,a.1 ∈ faces5 := by
  intro i a ha
  have hz : ∀ i : Fin 3, decodeTags (tagZ i.val)=z i.val := by decide +kernel
  have htag : ∀ i : Fin 3,
      (tagZ i.val).all (fun z => allMasks.contains z.1.1 && TriangleLocal.cells2.contains z.1.2)=true := by
    decide +kernel
  rw [← hz] at ha
  rcases List.mem_map.mp ha with ⟨⟨⟨t,q⟩,b⟩,hm,rfl⟩
  have hh := List.all_eq_true.mp (htag i) _ hm
  simp only [Bool.and_eq_true,List.contains_iff_mem] at hh
  exact List.mem_flatMap.mpr ⟨t,hh.1,List.mem_map.mpr ⟨q,hh.2,rfl⟩⟩

theorem wValid : ∀ i : Fin 3, ∀ a ∈ w i.val,a.1 ∈ faces6 := by
  intro i a ha
  have hz : ∀ i : Fin 3, decodeTags (tagW i.val)=w i.val := by decide +kernel
  have htag : ∀ i : Fin 3,
      (tagW i.val).all (fun z => allMasks.contains z.1.1 && local6.contains z.1.2)=true := by
    decide +kernel
  rw [← hz] at ha
  rcases List.mem_map.mp ha with ⟨⟨⟨t,q⟩,b⟩,hm,rfl⟩
  have hh := List.all_eq_true.mp (htag i) _ hm
  simp only [Bool.and_eq_true,List.contains_iff_mem] at hh
  exact List.mem_flatMap.mpr ⟨t,hh.1,List.mem_map.mpr ⟨q,hh.2,rfl⟩⟩

end TripleCycle
#print axioms TripleCycle.exact_schedule
#print axioms TripleCycle.wBounds
