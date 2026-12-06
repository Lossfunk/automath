import Lean

/-- If a cell is boundary-free, membership is constant. Any covering polygon therefore
occupies the full cell, and a center burn can use the same stable index tie break. This
abstract lemma consumes constant membership and the coverage contract; it does not
verify a polygon rasterizer. -/
theorem full_coverage_iff_center {X : Type} (center : X) (inside : X → Prop)
    (constant : ∀ x : X, inside x ↔ inside center) (coverage full : Nat)
    (hfull : (∀ x, inside x) → coverage = full)
    (hempty : (∀ x, ¬ inside x) → coverage = 0) (hpos : 0 < full) :
    0 < coverage ↔ inside center := by
  constructor
  · intro h
    by_cases hn : inside center
    · exact hn
    · have he := hempty (fun x hx => hn ((constant x).mp hx))
      omega
  · intro h
    rw [hfull (fun x => (constant x).mpr h)]
    exact hpos

theorem center_min_max {X : Type} (center : X) (inside : Nat → X → Prop)
    (constant : ∀ (i : Nat) (x : X), inside i x ↔ inside i center)
    (cover : Nat → Nat) (full j : Nat) (hj : inside j center)
    (hmin : ∀ i, inside i center → j ≤ i)
    (hfull : ∀ i, (∀ x, inside i x) → cover i = full)
    (hempty : ∀ i, (∀ x, ¬ inside i x) → cover i = 0) :
    ∀ i, cover i ≤ cover j ∧ (0 < cover i → cover i = cover j → j ≤ i) := by
  intro i
  have hcov : cover j = full := hfull j (fun x => (constant j x).mpr hj)
  by_cases hi : inside i center
  · have hcov' := hfull i (fun x => (constant i x).mpr hi)
    exact ⟨by simp [hcov, hcov'], fun _ _ => hmin i hi⟩
  · have he := hempty i (fun x hx => hi ((constant i x).mp hx))
    exact ⟨by omega, by omega⟩

#print axioms full_coverage_iff_center
#print axioms center_min_max
