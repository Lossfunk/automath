import Main
import ExposedChain
namespace StanleyGraph
theorem Walk.mapEdges {E F : Set Band→Set Band→Prop}
    (f : ∀ {S T}, E S T→F S T) {n A B} (h : Walk E n A B) : Walk F n A B := by
  induction h with
  | nil s => exact Walk.nil s
  | step e _ ih => exact Walk.step (f e) ih

/-- The bounds hold for actual exposed edges of the indicator hulls. -/
theorem exposed_counterexample17 :
    Fintype.card Band=17 ∧ connected Set.univ ∧
      (∃ I J : Set Band, ideal I ∧ ideal J ∧
        ∀ n, Walk (exposed ideal) n I J → 7≤n) ∧
      (∀ A B : Set Band, anti A → anti B →
        ∃ n≤5, Walk (exposed anti) n A B) := by
  obtain ⟨hc,hn,⟨I,J,hI,hJ,hO⟩,hC⟩ := counterexample17
  refine ⟨hc,hn,⟨I,J,hI,hJ,fun n p => hO n (p.mapEdges exposed_is_order)⟩,?_⟩
  intro A B ha hb
  obtain ⟨n,hn,hp⟩ := hC A B ha hb
  exact ⟨n,hn,hp.mapEdges chain_is_exposed⟩

#print axioms exposed_counterexample17
end StanleyGraph
