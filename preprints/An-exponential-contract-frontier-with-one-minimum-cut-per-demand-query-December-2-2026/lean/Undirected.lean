import AffineCut

open scoped BigOperators
namespace BipartiteContracts.Model
variable {n : ℕ}

def unorientedCut (m : Model n) (t : ℚ) (s : Choice n) : ℚ :=
  ((∑ i, (m.left i*bit (s.1 i) + t*m.costL i*bit (!(s.1 i)))) +
    ∑ j, (t*m.costR j*bit (s.2 j) + m.right j*bit (!(s.2 j)))) +
    ∑ i, ∑ j, (m.edge i j/2) *
      (bit (Bool.xor (s.1 i) (s.2 j)) + bit (s.1 i) + bit (!(s.2 j)))

theorem edge_identity (a b : Bool) (w : ℚ) :
    (w/2)*(bit (Bool.xor a b)+bit a+bit (!b)) =
      w*bit (a && !b)+w/2 := by
  cases a <;> cases b <;> simp [bit] <;> ring

/-- Replace each directed cross edge by three positive undirected edges,
of equal half weight: between its endpoints, from its left endpoint to
the sink, and from the source to its right endpoint. -/
theorem unoriented_identity (m : Model n) (t : ℚ) (s : Choice n) :
    unorientedCut m t s = affineCut m t s + ∑ i, ∑ j, m.edge i j/2 := by
  simp only [unorientedCut,affineCut,edge_identity,Finset.sum_add_distrib]
  ring

theorem exponential_undirected_cuts (n : ℕ) (x : Fin n → Bool) :
    ∀ s ≠ cutState (diagonal x),
      unorientedCut (family n) (time x) (cutState (diagonal x)) <
      unorientedCut (family n) (time x) s := by
  intro s hs
  rw [unoriented_identity,unoriented_identity]
  exact add_lt_add_right (exponential_affine_cuts n x s hs) _

end BipartiteContracts.Model
#print axioms BipartiteContracts.Model.exponential_undirected_cuts
