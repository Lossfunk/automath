import SignedFaces

open scoped BigOperators
namespace KneserIntegral.SignedFaces

variable {I : Type*} [LinearOrder I] [Fintype I]
variable (F G : Finset I → Prop)
variable (closed : ∀ b, F b → ∀ i, F (b.erase i))
abbrev OffFace := {b : Face F // ¬G b.val}

noncomputable instance : Fintype (OffFace F G) := Fintype.ofFinite _

def restrictOff : (Face F → ℤ) →ₗ[ℤ] (OffFace F G → ℤ) where
  toFun x b := x b.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def extendOff : (OffFace F G → ℤ) →ₗ[ℤ] (Face F → ℤ) := by
  classical
  exact
    { toFun := fun x b => if h : ¬G b.val then x ⟨b,h⟩ else 0
      map_add' := by intro x y; funext b; by_cases hb : G b.val <;> simp [hb]
      map_smul' := by intro c x; funext b; by_cases hb : G b.val <;> simp [hb] }

theorem restrict_extend (x : OffFace F G → ℤ) :
    restrictOff F G (extendOff F G x)=x := by
  funext b
  simp [extendOff,restrictOff,b.property]

theorem off_commute (smallClosed : ∀ b, G b → ∀ i, G (b.erase i)) (x : Face F → ℤ) :
    restrictOff F G ((complex F closed).d (extendOff F G (restrictOff F G x))) =
      restrictOff F G ((complex F closed).d x) := by
  funext a
  change (∑ b : Face F, coeff a.val.val b.val * extendOff F G (restrictOff F G x) b) = _
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : G b.val
  · have hz : coeff a.val.val b.val=0 := by
      by_contra hc
      obtain ⟨i,_,he⟩ := coeff_support hc
      exact a.property (he ▸ smallClosed b.val hb i)
    simp [hz,diffMatrix]
  · simp [extendOff,restrictOff,hb,diffMatrix]

noncomputable def relative (smallClosed : ∀ b, G b → ∀ i, G (b.erase i)) :
    SquareZero.Complex ℤ (OffFace F G → ℤ) where
  d := (restrictOff F G).comp ((complex F closed).d.comp (extendOff F G))
  square x := by
    change restrictOff F G ((complex F closed).d (extendOff F G (restrictOff F G
      ((complex F closed).d (extendOff F G x)))))=0
    rw [off_commute F G closed smallClosed,(complex F closed).square,map_zero]

theorem relative_d (smallClosed : ∀ b, G b → ∀ i, G (b.erase i))
    (x : OffFace F G → ℤ) (a : OffFace F G) :
    (relative F G closed smallClosed).d x a =
      ∑ b : OffFace F G, coeff a.val.val b.val.val*x b := by
  classical
  let e : OffFace F G ↪ Face F := ⟨Subtype.val,Subtype.val_injective⟩
  have hi : (Finset.univ : Finset (OffFace F G)).map e =
      Finset.univ.filter (fun b : Face F => ¬G b.val) := by
    ext b
    constructor
    · intro h
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp h
      simp [e,a.property]
    · intro h
      exact Finset.mem_map.mpr ⟨⟨b,(Finset.mem_filter.mp h).2⟩,Finset.mem_univ _,rfl⟩
  change (∑ b : Face F, coeff a.val.val b.val * extendOff F G x b) = _
  calc
    _ = ∑ b ∈ Finset.univ.filter (fun b : Face F => ¬G b.val),
        coeff a.val.val b.val * extendOff F G x b := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hg : G b.val <;> simp [extendOff,hg]
    _ = _ := by
      rw [← hi,Finset.sum_map]
      apply Finset.sum_congr rfl
      intro b _
      change coeff a.val.val b.val.val * extendOff F G x b.val = _
      simp [extendOff,b.property]

theorem relative_quotient_chain (smallClosed : ∀ b, G b → ∀ i, G (b.erase i))
    (x : Face F → ℤ) :
    (relative F G closed smallClosed).d (restrictOff F G x)=
      restrictOff F G ((complex F closed).d x) :=
  off_commute F G closed smallClosed x

end KneserIntegral.SignedFaces
#print axioms KneserIntegral.SignedFaces.relative_d
