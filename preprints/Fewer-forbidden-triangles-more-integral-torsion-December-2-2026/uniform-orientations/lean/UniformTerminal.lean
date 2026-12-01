import UniformCoordinates
import ExactFullChecks
import ExactFullNormalChecks

noncomputable section
namespace ExactFull
open TriangleCertified

def uniformCertificate : n.Valid a :=
  board.validNormal n compressedFast allChecks tags validIndex validOut validTwice validColumn

/-- In the relative signed simplicial complex on loopless partial permutations of
seven labels, ordinary H4 for an arbitrary choice of the 70 directed triangle
masks uses the same 52 generators, and only kills omitted coordinate images. -/
def allOrientations (F : List ℕ) (hF : ∀ t ∈ F, t ∈ board.masks) :
    (Rank52 ⧸ omitted52 allChecks uniformCertificate F) ≃+ selectedH4 allChecks F hF :=
  uniform52 allChecks uniformCertificate F hF

end ExactFull
#print axioms ExactFull.allOrientations
