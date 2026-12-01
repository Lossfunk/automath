import SemanticAtlas
import TripleCertificate
open scoped BigOperators

namespace TripleCycle
open BitFaces TriangleCycle

theorem arBits_card (q : ℕ) : (TriangleLocal.arBits q).length = (decode 12 q).card := by
  rw [← BitFaces.listed 12 q,
    List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
  rfl

theorem no_local_loop (i : ℕ) : TriangleLocal.src i ≠ TriangleLocal.dst i := by
  unfold TriangleLocal.dst
  split <;> omega

theorem no_triangle_with_two (q : ℕ) (h : (TriangleLocal.arBits q).length=2) :
    TriangleLocal.containsTriangle q=false := by
  have ex : ∃ a b : ℕ, TriangleLocal.arBits q=[a,b] := by
    cases e : TriangleLocal.arBits q with
    | nil => simp [e] at h
    | cons a ls =>
      cases ls with
      | nil => simp [e] at h
      | cons b ts =>
        have ht : ts.length=0 := by simpa [e] using h
        simpa [List.length_eq_zero_iff.mp ht] using (show ∃ a' b', a::b::ts=a'::b'::ts from ⟨a,b,rfl⟩)
  obtain ⟨a,b,e⟩ := ex
  simp [TriangleLocal.containsTriangle,e,Ne.symm (no_local_loop a),Ne.symm (no_local_loop b)]

theorem small2 (q : ℕ) :
    q ∈ TriangleLocal.cells2 ↔ q<2^12 ∧ localLegal (decode 12 q) ∧ (decode 12 q).card=2 := by
  rw [← TriangleLocal.exact_cells2]
  constructor
  · intro h
    obtain ⟨hr,hb⟩ := List.mem_filter.mp h
    have h' : (TriangleLocal.arBits q).length=2 ∧
        TriangleLocal.distinctEnds (TriangleLocal.arBits q)=true := by
      simp only [Bool.and_eq_true,beq_iff_eq] at hb
      exact hb.1
    exact ⟨List.mem_range.mp hr,(local_bool_iff q).mp h'.2,(arBits_card q).symm.trans h'.1⟩
  · rintro ⟨hq,hLegal,hC⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr hq,?_⟩
    have hd := (local_bool_iff q).mpr hLegal
    rw [← arBits_card] at hC
    simp [hC,hd,no_triangle_with_two q hC]

theorem triangle_membership (q : ℕ) :
    q ∈ TriangleLocal.actualTriangles ↔ q ∈ TriangleLocal.forbidden := by
  rw [TriangleLocal.exact_triangles]
  simp [TriangleLocal.forbidden,or_assoc,or_comm,or_left_comm]

theorem small3 (q : ℕ) :
    q ∈ local6 ↔ q<2^12 ∧ localLegal (decode 12 q) ∧ (decode 12 q).card=3 := by
  unfold local6
  rw [List.mem_append,← TriangleLocal.exact_cells3,← triangle_membership]
  constructor
  · intro h
    have common : q ∈ List.range 4096 ∧ (TriangleLocal.arBits q).length=3 ∧
        TriangleLocal.distinctEnds (TriangleLocal.arBits q)=true := by
      rcases h with h|h
      · obtain ⟨h₁,h₂⟩ := List.mem_filter.mp h
        simp only [Bool.and_eq_true,beq_iff_eq] at h₂
        exact ⟨h₁,h₂.1.1,h₂.1.2⟩
      · obtain ⟨h₁,h₂⟩ := List.mem_filter.mp h
        simp only [Bool.and_eq_true,beq_iff_eq] at h₂
        exact ⟨h₁,h₂.1.1,h₂.1.2⟩
    exact ⟨List.mem_range.mp common.1,(local_bool_iff q).mp common.2.2,(arBits_card q).symm.trans common.2.1⟩
  · rintro ⟨hq,hl,hc⟩
    rw [← arBits_card] at hc
    have hb := (local_bool_iff q).mpr hl
    cases he : TriangleLocal.containsTriangle q
    · exact .inl (List.mem_filter.mpr ⟨List.mem_range.mpr hq,by simp [hc,hb,he]⟩)
    · exact .inr (List.mem_filter.mpr ⟨List.mem_range.mpr hq,by simp [hc,hb,he]⟩)

theorem degree5_actual (m : ℕ) : m ∈ faces5 ↔ semanticFace 2 m := by
  rw [semantic_atlas]
  simp only [faces5,List.mem_flatMap,List.mem_map,small2]
  constructor
  · rintro ⟨t,ht,q,⟨ha,hb,hc⟩,he⟩
    exact ⟨t,ht,q,ha,hb,hc,he.symm⟩
  · rintro ⟨t,ht,q,ha,hb,hc,he⟩
    exact ⟨t,ht,q,⟨ha,hb,hc⟩,he.symm⟩

theorem degree6_actual (m : ℕ) : m ∈ faces6 ↔ semanticFace 3 m := by
  rw [semantic_atlas]
  simp only [faces6,List.mem_flatMap,List.mem_map,small3]
  constructor
  · rintro ⟨t,ht,q,⟨ha,hb,hc⟩,he⟩
    exact ⟨t,ht,q,ha,hb,hc,he.symm⟩
  · rintro ⟨t,ht,q,ha,hb,hc,he⟩
    exact ⟨t,ht,q,⟨ha,hb,hc⟩,he.symm⟩

theorem typed_three_torsion :
    (∀ i : Fin 3,(∀ a ∈ z i.val,semanticFace 2 a.1) ∧
      TriangleLocal.linMap relativeBoundary (gens i) = 0) ∧
    (∀ i : Fin 3, ∃ s : Chain, (∀ a ∈ s, semanticFace 3 a.1) ∧
      TriangleLocal.linMap relativeBoundary (TriangleLocal.lin s) = (2:ℤ) • gens i) ∧
    (∀ (d : Fin 3→ℤ) (s : Chain), (∀ a ∈ s,semanticFace 3 a.1) →
      TriangleLocal.linMap relativeBoundary (TriangleLocal.lin s) =
        ∑ j : Fin 3,d j • gens j → ∀ i : Fin 3,d i%2=0) := by
  simp only [← degree5_actual,← degree6_actual]
  exact three_independent_two_torsion

end TripleCycle
#print axioms TripleCycle.typed_three_torsion
