import CycleAtlas

namespace FullCycle
open TriangleCycle

/-- Every support is listed once in increasing order, then both orientations. -/
def allMasks : List ℕ :=
  (List.range 7).flatMap fun a => (List.range 7).flatMap fun b =>
    (List.range 7).flatMap fun c =>
      if a<b ∧ b<c then [cycleMask a b c,cycleMask a c b] else []

theorem all_masks_count : allMasks.length=70 := by decide +kernel

def local6 : List Nat := TriangleLocal.cells3 ++ TriangleLocal.forbidden
def faces (q : List Nat) : List Nat := allMasks.flatMap (fun t => q.map (extMask t))
def faces5 : List Nat := faces TriangleLocal.cells2
def faces6 : List Nat := faces local6

def remainsForbidden (s : ℕ) : Bool := allMasks.any (fun t => t &&& s == t)
def relativeBoundary (s : ℕ) : Chain :=
  ((globalArcs s).zipIdx).filterMap fun (i,j) =>
    let d := s ^^^ (1 <<< i)
    if remainsForbidden d then some (d,if j%2 = 0 then 1 else -1) else none

end FullCycle
