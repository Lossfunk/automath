import SquareZeroHomology
import Mathlib.Tactic.Abel

namespace KneserIntegral.SquareZero.Complex

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

def remainder (d : Complex R M) (h : M →ₗ[R] M) : Submodule R M :=
  LinearMap.ker h ⊓ LinearMap.ker (h.comp d.d)

theorem mem_remainder (d : Complex R M) (h : M →ₗ[R] M) (x : M) :
    x ∈ d.remainder h ↔ h x=0 ∧ h (d.d x)=0 := by
  simp [remainder]

def remainderComplex (d : Complex R M) (h : M →ₗ[R] M) :
    Complex R (d.remainder h) where
  d := (d.d.comp (d.remainder h).subtype).codRestrict _ (fun x => by
    have he := (mem_remainder d h x).mp x.property
    apply (mem_remainder d h _).mpr
    exact ⟨he.2, by simp [d.square]⟩)
  square x := by apply Subtype.ext; exact d.square x

def projection (d : Complex R M) (h : M →ₗ[R] M) : M →ₗ[R] M :=
  LinearMap.id - d.d.comp h - h.comp d.d

theorem projection_apply (d : Complex R M) (h : M →ₗ[R] M) (x : M) :
    d.projection h x = x-d.d (h x)-h (d.d x) := rfl

theorem projection_chain (d : Complex R M) (h : M →ₗ[R] M) (x : M) :
    d.d (d.projection h x) = d.projection h (d.d x) := by
  simp [projection_apply,d.square]

theorem projection_remainder (d : Complex R M) (h : M →ₗ[R] M)
    (hh : ∀ x, h (h x)=0) (hdh : ∀ x, h (d.d (h x))=h x) (x : M) :
    d.projection h x ∈ d.remainder h := by
  rw [mem_remainder,projection_chain]
  constructor <;> simp [projection_apply,hh,hdh]

def projectTo (d : Complex R M) (h : M →ₗ[R] M)
    (hh : ∀ x, h (h x)=0) (hdh : ∀ x, h (d.d (h x))=h x) :
    M →ₗ[R] d.remainder h := (d.projection h).codRestrict _ (projection_remainder d h hh hdh)

theorem projection_fixed (d : Complex R M) (h : M →ₗ[R] M) (x : d.remainder h) :
    d.projection h (x : M) = x := by
  obtain ⟨ha,hb⟩ := (mem_remainder d h (x : M)).mp x.property
  simp [projection_apply,ha,hb]

/-- Cancel a whole matched block once its signed differential is invertible.
The matching operator can be constructed by inverting a unit triangular block. -/
def blockCancellation (d : Complex R M) (h : M →ₗ[R] M)
    (hh : ∀ x, h (h x)=0) (hdh : ∀ x, h (d.d (h x))=h x) :
    d.Homology ≃ₗ[R] (d.remainderComplex h).Homology := by
  apply homologyEquiv (d := d) (e := d.remainderComplex h) (d.projectTo h hh hdh)
    (d.remainder h).subtype
  · intro x; apply Subtype.ext; exact d.projection_chain h x
  · intro x; rfl
  · intro x hx
    refine ⟨-h x,?_⟩
    change d.projection h x - x = d.d (-h x)
    simp [projection_apply,hx]
  · intro x _
    refine ⟨0,?_⟩
    have he : d.projectTo h hh hdh ((d.remainder h).subtype x) = x := by
      apply Subtype.ext
      exact d.projection_fixed h x
    rw [he,sub_self,map_zero]

end KneserIntegral.SquareZero.Complex
#print axioms KneserIntegral.SquareZero.Complex.blockCancellation
