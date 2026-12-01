import CycleData
import LocalCheck

set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
namespace TriangleCycle

def arcIndex (a b : ℕ) : ℕ := 6*a + (if b < a then b else b-1)
def globalSrc (i : ℕ) : ℕ := i / 6
def globalDst (i : ℕ) : ℕ := if i%6 < globalSrc i then i%6 else i%6+1

def globalArcs (s : ℕ) : List ℕ := (List.range 42).filter (fun i => s.testBit i)
def support (s : ℕ) : List ℕ := (globalArcs s).map globalSrc
def remains (s : ℕ) : List ℕ := (List.range 7).filter (fun k => !(support s).contains k)

def sortedSupports (i : ℕ) : List ℕ :=
  (List.range 7).filter (fun j => j == i || j == (i+2)%7 || j == (i+4)%7)

def cycleMask (a b c : ℕ) : ℕ :=
  (1 <<< arcIndex a b) + (1 <<< arcIndex b c) + (1 <<< arcIndex c a)

def twoMasks (i : ℕ) : List ℕ :=
  match sortedSupports i with
  | [a,b,c] => [cycleMask a b c,cycleMask a c b]
  | _ => []

theorem exact_chosen : (List.range 7).flatMap twoMasks = chosenMasks := by decide +kernel

def embed (rem : List ℕ) (q : ℕ) : ℕ :=
  ((TriangleLocal.arBits q).map fun k =>
    1 <<< arcIndex rem[TriangleLocal.src k]! rem[TriangleLocal.dst k]!).sum

def extMask (t q : ℕ) : ℕ := t ||| embed (remains t) q

def atlas (qs : List ℕ) : List ℕ :=
  chosenMasks.flatMap fun t => qs.map (extMask t)

def faces4 : List ℕ := atlas TriangleLocal.cells1
def faces5 : List ℕ := atlas TriangleLocal.cells2
def faces6 : List ℕ := atlas (TriangleLocal.cells3 ++ TriangleLocal.forbidden)

def remainsForbidden (s : ℕ) : Bool := chosenMasks.any (fun t => t &&& s == t)
def relativeBoundary (s : ℕ) : Chain :=
  ((globalArcs s).zipIdx).filterMap fun (i,j) =>
    let d := s ^^^ (1 <<< i)
    if remainsForbidden d then some (d,if j%2 = 0 then 1 else -1) else none

def parityEvalRaw (v : Chain) : ℤ := (v.map (fun (a,b) => if positive.contains a then b else 0)).sum

theorem parityColumn {t q : ℕ} (ht : t ∈ chosenMasks)
    (hq : q ∈ TriangleLocal.cells3 ++ TriangleLocal.forbidden) :
    (parityEvalRaw (relativeBoundary (extMask t q))) % 2 = 0 := by
  revert q
  have h : ∀ t ∈ chosenMasks,
      ((TriangleLocal.cells3 ++ TriangleLocal.forbidden).all
        (fun q => decide ((parityEvalRaw (relativeBoundary (extMask t q))) % 2 = 0))) = true := by
    intro t ht
    simp only [chosenMasks,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with e|e|e|e|e|e|e|e|e|e|e|e|e|e <;>
      rw [e] <;> decide +kernel
  exact TriangleLocal.all_check (h t ht)

theorem all_parityColumns (s : ℕ) (hs : s ∈ faces6) :
    (parityEvalRaw (relativeBoundary s)) % 2 = 0 := by
  obtain ⟨t,ht,he⟩ := List.mem_flatMap.mp hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  exact parityColumn ht hq

theorem zCycle : TriangleLocal.agrees (TriangleLocal.applyRaw relativeBoundary z) [] := by
  decide +kernel

theorem wBounds : TriangleLocal.agrees (TriangleLocal.applyRaw relativeBoundary w)
    (TriangleLocal.scale 2 z) := by decide +kernel

theorem zOdd : parityEvalRaw z % 2 = 1 := by decide +kernel

theorem zValid : (z.all (fun a => decide (a.1 ∈ faces5))) = true := by decide +kernel
theorem wValid : (w.all (fun a => decide (a.1 ∈ faces6))) = true := by decide +kernel

end TriangleCycle
#print axioms TriangleCycle.exact_chosen
#print axioms TriangleCycle.all_parityColumns
#print axioms TriangleCycle.wBounds
