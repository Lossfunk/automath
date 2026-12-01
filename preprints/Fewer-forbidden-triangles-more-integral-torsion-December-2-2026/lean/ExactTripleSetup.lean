import CompressionCheck
import ExactTripleLabels
import ExactTripleLocate
import ExactTripleColumns
import ExactTripleNormalData

open TriangleCertified TriangleLocal
namespace ExactTriple
def board : Board := ⟨masks,identify⟩
abbrev a := board.complex
def halfCol (m : ℕ) : Chain :=
  (norm (applyRaw normalRead (compressedFast m))).map fun (j,k) => (j,k/2)
def n : NormalData := ⟨pivots,torsion,normalRead,normalReal,normalFill,halfCol,normalTwice⟩
end ExactTriple
