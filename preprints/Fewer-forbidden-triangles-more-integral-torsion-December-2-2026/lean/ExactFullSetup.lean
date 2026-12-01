import CompressionCheck
import ExactFullLabels
import ExactFullLocate
import ExactFullColumns
import ExactFullNormalData

open TriangleCertified TriangleLocal
namespace ExactFull
def board : Board := ⟨masks,identify⟩
abbrev a := board.complex
def halfCol (m : ℕ) : Chain :=
  (norm (applyRaw normalRead (compressedFast m))).map fun (j,k) => (j,k/2)
def n : NormalData := ⟨pivots,torsion,normalRead,normalReal,normalFill,halfCol,normalTwice⟩
end ExactFull
