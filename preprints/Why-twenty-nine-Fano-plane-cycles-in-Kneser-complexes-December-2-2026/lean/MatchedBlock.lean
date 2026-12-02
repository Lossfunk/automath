import SquareZeroCancellation

namespace KneserIntegral.SquareZero.Complex
variable {R A B C : Type*} [Ring R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

abbrev joinB : B →ₗ[R] (A × B × C) :=
  (0 : B →ₗ[R] A).prod ((LinearMap.id : B →ₗ[R] B).prod (0 : B →ₗ[R] C))

abbrev joinC : C →ₗ[R] (A × B × C) :=
  (0 : C →ₗ[R] A).prod ((0 : C →ₗ[R] B).prod (LinearMap.id : C →ₗ[R] C))

abbrev readA : A × B × C →ₗ[R] A := LinearMap.fst R A _
abbrev readC : A × B × C →ₗ[R] C :=
  (LinearMap.snd R B C).comp (LinearMap.snd R A _)

def contraction (f : B ≃ₗ[R] A) : (A × B × C) →ₗ[R] (A × B × C) :=
  joinB.comp (f.symm.toLinearMap.comp readA)

theorem contraction_apply (f : B ≃ₗ[R] A) (x : A × B × C) :
    contraction f x = (0,f.symm x.1,0) := rfl

theorem contraction_square (f : B ≃ₗ[R] A) (x : A × B × C) :
    contraction f (contraction f x) = 0 := by simp [contraction_apply]

theorem contraction_identity (d : Complex R (A × B × C)) (f : B ≃ₗ[R] A)
    (hf : ∀ b, (d.d (0,b,0)).1=f b) (x : A × B × C) :
    contraction f (d.d (contraction f x))=contraction f x := by
  simp [contraction_apply,hf]

theorem contraction_zero (f : B ≃ₗ[R] A) (x : A × B × C) :
    contraction f x = 0 ↔ x.1=0 := by
  simp [contraction_apply]

theorem remainder_shape (d : Complex R (A × B × C)) (f : B ≃ₗ[R] A)
    (hf : ∀ b, (d.d (0,b,0)).1=f b) (x : d.remainder (contraction f)) :
    (x : A × B × C) = (0, -f.symm (d.d (0,0,(x : A × B × C).2.2)).1,
      (x : A × B × C).2.2) := by
  obtain ⟨h1,h2⟩ := (mem_remainder d (contraction f) _).mp x.property
  rw [contraction_zero] at h1 h2
  rcases x with ⟨⟨a,b,c⟩,hx⟩
  change a=0 at h1
  subst a
  have hb : (d.d (0,b,0)).1+(d.d (0,0,c)).1=0 := by
    have he := congrArg Prod.fst (d.d.map_add (0,b,0) (0,0,c))
    simpa using he.symm.trans (by simpa using h2)
  rw [hf,← eq_neg_iff_add_eq_zero] at hb
  have hbb := congrArg f.symm hb
  simp only [LinearEquiv.symm_apply_apply,map_neg] at hbb
  exact Prod.ext rfl (Prod.ext hbb rfl)

def readCritical (d : Complex R (A × B × C)) (f : B ≃ₗ[R] A) :
    d.remainder (contraction f) →ₗ[R] C :=
  readC.comp (d.remainder (contraction f)).subtype

def liftCritical (d : Complex R (A × B × C)) (f : B ≃ₗ[R] A)
    (hf : ∀ b, (d.d (0,b,0)).1=f b) :
    C →ₗ[R] d.remainder (contraction f) :=
  (d.projectTo (contraction f) (contraction_square f) (contraction_identity d f hf)).comp joinC

theorem liftCritical_apply (d : Complex R (A × B × C)) (f : B ≃ₗ[R] A)
    (hf : ∀ b, (d.d (0,b,0)).1=f b) (c : C) :
    (liftCritical d f hf c : A × B × C) =
      (0, -f.symm (d.d (0,0,c)).1,c) := by
  change d.projection (contraction f) (0,0,c) = _
  simp [projection_apply,contraction_apply]

noncomputable def criticalEquiv (d : Complex R (A × B × C)) (f : B ≃ₗ[R] A)
    (hf : ∀ b, (d.d (0,b,0)).1=f b) : d.remainder (contraction f) ≃ₗ[R] C :=
  LinearEquiv.ofLinear (readCritical d f) (liftCritical d f hf)
    (by
      apply LinearMap.ext; intro c
      change (liftCritical d f hf c : A × B × C).2.2=c
      rw [liftCritical_apply])
    (by
      apply LinearMap.ext; intro x
      apply Subtype.ext
      change (liftCritical d f hf ((x : A × B × C).2.2) : A × B × C) = (x : A × B × C)
      rw [liftCritical_apply]
      exact (remainder_shape d f hf x).symm)

end KneserIntegral.SquareZero.Complex
#print axioms KneserIntegral.SquareZero.Complex.criticalEquiv
