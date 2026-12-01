import UniformGeometry

noncomputable section
namespace ExactFull
open UniformRestriction TriangleCertified TriangleLocal TriangleCycle

variable (F : List ℕ) (hF : ∀ t ∈ F, t ∈ board.masks)
variable (allC : ∀ j ∈ board.positions, coreCheck board compressedFast j = true)

def selectedFace (k s : ℕ) : Prop :=
  s<2^42 ∧ FullCycle.globalLegal (BitFaces.decode 42 s) ∧
  (BitFaces.decode 42 s).card=3+k ∧ ∃ t ∈ F, BitFaces.decode 42 t ⊆ BitFaces.decode 42 s

include hF in
theorem selected_face_iff (k s : ℕ) :
    FullCycle.semanticFace k s ∧ keep F s=true ↔ selectedFace F k s := by
  rw [keep_iff F hF]
  constructor
  · rintro ⟨⟨hb,hl,hc,_⟩,ht⟩
    exact ⟨hb,hl,hc,ht⟩
  · rintro ⟨hb,hl,hc,t,ht,hu⟩
    exact ⟨⟨hb,hl,hc,t,toStandardMasks t (hF t ht),hu⟩,t,ht,hu⟩

include hF in
theorem selected_actual5 (s : ℕ) :
    s ∈ selected (keep F) a.degree5 ↔ selectedFace F 2 s := by
  rw [selected,List.mem_filter,sem5,selected_face_iff F hF]

include hF in
theorem selected_actual6 (s : ℕ) :
    s ∈ selected (keep F) a.degree6 ↔ selectedFace F 3 s := by
  rw [selected,List.mem_filter,sem6,selected_face_iff F hF]

/-- Signed deletion on the real selected relative simplicial complex. -/
def selectedColumn (s : ℕ) : TriangleLocal.Chain :=
  ((globalArcs s).zipIdx).filterMap fun (i,j) =>
    let d := s ^^^ (1 <<< i)
    if keep F d then some (d, if j%2=0 then 1 else -1) else none

include hF in
theorem selected_column (s : ℕ) :
    (a.d s).filter (fun c => keep F c.1) = selectedColumn F s := by
  rw [relative_column]
  unfold FullCycle.relativeBoundary selectedColumn
  rw [List.filter_filterMap]
  apply List.filterMap_congr
  intro q _
  obtain ⟨i,j⟩ := q
  dsimp only
  set d := s ^^^ (1 <<< i)
  have hpos : keep F d=true → FullCycle.remainsForbidden d=true := by
    rintro hk
    obtain ⟨t,ht,hs⟩ := (keep_iff F hF d).mp hk
    exact (FullCycle.retained_exact d).mpr ⟨t,toStandardMasks t (hF t ht),hs⟩
  cases hk : keep F d
  · cases hb : FullCycle.remainsForbidden d <;> simp [hb,hk]
  · simp [hpos hk,hk]

include hF allC in
theorem selected_cycle_actual (x : Vec) :
    x ∈ selectedCycle a (keep F) ↔
    x ∈ chains (selected (keep F) a.degree5) ∧ linMap (selectedColumn F) x=0 := by
  change (x ∈ chains (selected (keep F) a.degree5) ∧ linMap a.d x=0) ↔ _
  apply and_congr_right
  intro hx
  have eq : linMap a.d x = linMap (selectedColumn F) x := by
    apply column_ext _ _ ?_ hx
    intro s hs
    obtain ⟨hs,hk⟩ := List.mem_filter.mp hs
    simp only [lmap_single,one_zsmul,← selected_column F hF]
    have hh : (a.d s).filter (fun c => keep F c.1)=a.d s :=
      List.filter_eq_self.mpr (fun c hc => (stable_keep F hF allC s hs c hc).symm.trans hk)
    rw [hh]
  rw [eq]

def validity : a.Valid := board.checks_valid compressedFast allC dSupport dSquare

include hF allC in
theorem selected_bd_actual (x : chains (selected (keep F) a.degree6)) :
    ((selectedBd a (validity allC) (keep F) (stable_keep F hF allC) x :
        selectedCycle a (keep F)) : Vec) =
      linMap (selectedColumn F) x := by
  rw [selectedBd_formula]
  rw [funext (selected_column F hF)]

variable {Z : Type*} [AddCommGroup Z]

/-- Any family of oriented triangles (one orientation may be selected without
the other) has its actual degree-four relative simplicial homology given by
the full normal form with the omitted coordinates killed. The actual face
and boundary claims are selected_actual5, selected_actual6,
selected_cycle_actual and selected_bd_actual. -/
def uniformFamily (m : a.homology (validity allC) ≃+ Z) :
    (Z ⧸ ((forget (coord F) a.compressed).ker.map
      ((QuotientAddGroup.mk' (a.bd (validity allC)).range).comp
        (a.incl (validity allC)))).map m.toAddMonoidHom) ≃+
    (selectedCycle a (keep F) ⧸
      (selectedBd a (validity allC) (keep F) (stable_keep F hF allC)).range) :=
  selectedNormal a (validity allC) (keep F) (coord F) (project_compatible F hF allC)
    (lift_compatible F hF allC) m (stable_keep F hF allC)
    (fun s _ x hx => column_monotone F hF s x hx)

end ExactFull
#print axioms ExactFull.uniformFamily
#print axioms ExactFull.selected_actual5
#print axioms ExactFull.selected_actual6
#print axioms ExactFull.selected_cycle_actual
#print axioms ExactFull.selected_bd_actual
