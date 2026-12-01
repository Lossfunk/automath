import CertifiedNormal
import CycleAtlas

namespace TriangleCertified
open TriangleCycle TriangleLocal

structure Board where
  masks : List Nat
  locate : Nat → Nat × Nat

namespace Board
variable (b : Board)

def positions : List Nat := List.range b.masks.length
def block (j : ℕ) := b.masks[j]!
def baseCoords : List Nat := List.range (4*b.masks.length)
def local6 : List Nat := cells3 ++ forbidden
def cells (qs : List Nat) (j : ℕ) := qs.map (extMask (b.block j))
def atlas (qs : List Nat) : List Nat := b.positions.flatMap (b.cells qs)
def degree5 : List Nat := b.atlas cells2
def degree6 : List Nat := b.atlas local6
def fastKeep (s : ℕ) (xs : List Nat) : Bool := xs.any (fun t => t &&& s == t)
def fastBd (s : ℕ) : TriangleLocal.Chain :=
  let here := b.masks.filter (fun t => t &&& s == t)
  ((globalArcs s).zipIdx).filterMap fun (i,j) =>
    let d := s ^^^ (1 <<< i)
    if fastKeep d here then some (d,if j%2=0 then 1 else -1) else none

def eps (t q : ℕ) : ℤ :=
  let localArcs := globalArcs (embed (remains t) q)
  let crossings := ((globalArcs t).map fun i => (localArcs.filter (· < i)).length).sum
  if crossings%2=0 then 1 else -1

def up (j : ℕ) (v : TriangleLocal.Chain) : TriangleLocal.Chain :=
  v.map fun (q,a) => (extMask (b.block j) q,eps (b.block j) q*a)

def proj (m : ℕ) : TriangleLocal.Chain :=
  let (j,q) := b.locate m
  let sign := eps (b.block j) q
  (TriangleLocal.project q).map fun (i,a) => (4*j+i,sign*a)

def liftBasis (j : ℕ) : TriangleLocal.Chain :=
  b.up (j/4) (generators (j%4))

def liftSurface (m : ℕ) : TriangleLocal.Chain :=
  let (j,q) := b.locate m
  scale (-eps (b.block j) q) (b.up j (surfaceFill q))

def liftTree (m : ℕ) : TriangleLocal.Chain :=
  let (j,q) := b.locate m
  scale (-eps (b.block j) q) (b.up j (treeFill q))

def complex : TriangleCertified.ComplexData :=
  ⟨b.degree5,b.degree6,b.baseCoords,b.fastBd,b.proj,b.liftBasis,b.liftSurface,b.liftTree⟩

end Board
end TriangleCertified
