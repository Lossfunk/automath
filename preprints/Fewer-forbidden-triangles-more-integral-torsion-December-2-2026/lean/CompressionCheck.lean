import ExactBoardLaws

namespace TriangleCertified
open TriangleLocal

def coreCheck (b : Board) (f : Nat → Chain) (j : ℕ) : Bool :=
  let a := b.complex
  let t := b.block j
  (cells2.all (fun q =>
    let k := TriangleCycle.extMask t q
    decide (b.locate k=(j,q) ∧
      agrees (applyRaw a.d (a.surface k) ++ applyRaw a.tree (a.d k) ++
        applyRaw a.basisLift (a.project k)) [(k,1)]))) &&
  (Board.local6.all (fun q =>
    let k := TriangleCycle.extMask t q
    decide (agrees (NormalData.compressedColumn a k) (f k)))) &&
  ((List.range 4).all (fun i =>
    let k := 4*j+i
    decide (agrees (applyRaw a.d (a.basisLift k)) [] ∧
      agrees (applyRaw a.project (a.basisLift k)) [(k,1)])))

end TriangleCertified
