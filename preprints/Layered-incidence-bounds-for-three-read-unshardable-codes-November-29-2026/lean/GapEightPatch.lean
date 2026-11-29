import GapEightRooted
import Mathlib.Data.Finset.Preimage

open Finset
namespace Unshardable.GapEight

variable {X X' Y Y' : Type*}
  [DecidableEq X] [DecidableEq X'] [DecidableEq Y] [DecidableEq Y']

/-- If the hit map changed only at marked sites, check only roots at the marked sites.
Components avoiding marks retain the old bound. -/
theorem coverage_patch (memOld : X ↪ X') (memHit : Y ↪ Y')
    (I : X → Finset Y) (J : X' → List Y') (adj : X' → List X')
    (D : Finset X') (a lim : ℕ)
    (hf : ∀ x ∉ D, x ∈ Set.range memOld)
    (hs : ∀ v, memOld v ∉ D → (I v).map memHit = (J (memOld v)).toFinset)
    (old : ∀ P : Finset X, P.card ≤ lim → a * P.card ≤ (P.biUnion I).card)
    (root : ∀ x ∈ D, growCheck adj J a (lim-1) [x] = true)
    (ha : ∀ x z, (∃ y ∈ J x, y ∈ J z) → z ∈ adj x)
    (E : Finset X') (hE : E.card ≤ lim) :
    a * E.card ≤ (E.biUnion (fun x => (J x).toFinset)).card := by
  apply cover_of_clusters _ a lim (E := E) _ hE
  intro P hp hc
  by_cases h : ∃ x ∈ P, x ∈ D
  · obtain ⟨x,hx,hxD⟩ := h
    exact root_checked_coverage (root x hxD) ha P hp (cluster_at hc x hx)
  · let Q := P.preimage memOld memOld.injective.injOn
    have hQ : Q.map memOld = P := by
      apply Finset.ext
      intro x
      constructor
      · intro hx
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_preimage.mp hj
      · intro hx
        obtain ⟨j,rfl⟩ := hf x (fun hd => h ⟨x,hx,hd⟩)
        exact Finset.mem_map.mpr ⟨j,Finset.mem_preimage.mpr hx,rfl⟩
    have he : (Q.biUnion I).map memHit = P.biUnion (fun v => (J v).toFinset) := by
      apply Finset.ext
      intro x
      constructor
      · intro hx
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨u,hu,hyu⟩ := Finset.mem_biUnion.mp hy
        have huP := Finset.mem_preimage.mp hu
        have hm := hs u (fun hd => h ⟨memOld u,huP,hd⟩)
        refine Finset.mem_biUnion.mpr ⟨memOld u,huP,?_⟩
        rw [← hm]
        exact Finset.mem_map.mpr ⟨y,hyu,rfl⟩
      · intro hx
        obtain ⟨v,hv,hxv⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨u,rfl⟩ := hf v (fun hd => h ⟨v,hv,hd⟩)
        rw [← hs u (fun hd => h ⟨memOld u,hv,hd⟩)] at hxv
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hxv
        exact Finset.mem_map.mpr ⟨y,
          Finset.mem_biUnion.mpr ⟨u,Finset.mem_preimage.mpr hv,hy⟩,rfl⟩
    have hcard : Q.card = P.card := by rw [← hQ,Finset.card_map]
    have H := old Q (by simpa [hcard] using hp)
    rw [hcard,← Finset.card_map (f := memHit) (s := Q.biUnion I),he] at H
    exact H

#print axioms coverage_patch
end Unshardable.GapEight
