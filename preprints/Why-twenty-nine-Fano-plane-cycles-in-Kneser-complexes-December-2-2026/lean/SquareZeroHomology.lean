import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.LinearPMap

namespace KneserIntegral
namespace SquareZero

variable {R M N : Type*} [Ring R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

structure Complex (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] where
  d : M →ₗ[R] M
  square : ∀ x, d (d x) = 0

namespace Complex

def cycles (d : Complex R M) := LinearMap.ker d.d

def toCycles (d : Complex R M) : M →ₗ[R] d.cycles :=
  d.d.codRestrict d.cycles (fun x => d.square x)

def boundaries (d : Complex R M) : Submodule R d.cycles := LinearMap.range d.toCycles

abbrev Homology (d : Complex R M) := d.cycles ⧸ d.boundaries

variable {d : Complex R M} {e : Complex R N}

def cyclesMap (f : M →ₗ[R] N) (hf : ∀ x, e.d (f x)=f (d.d x)) :
    d.cycles →ₗ[R] e.cycles where
  toFun x := ⟨f (x : M),by simp [cycles, hf, (x.property : d.d x = 0)]⟩
  map_add' x y := by apply Subtype.ext; exact f.map_add x y
  map_smul' c x := by apply Subtype.ext; exact f.map_smul c x

theorem cyclesMap_boundaries (f : M →ₗ[R] N) (hf : ∀ x, e.d (f x)=f (d.d x)) :
    d.boundaries ≤ e.boundaries.comap (cyclesMap f hf) := by
  rintro _ ⟨x,rfl⟩
  change ∃ y, e.toCycles y = cyclesMap f hf (d.toCycles x)
  refine ⟨f x,?_⟩
  apply Subtype.ext
  exact hf x

def homologyMap (f : M →ₗ[R] N) (hf : ∀ x, e.d (f x)=f (d.d x)) :
    d.Homology →ₗ[R] e.Homology :=
  d.boundaries.mapQ e.boundaries (cyclesMap f hf) (cyclesMap_boundaries f hf)

theorem homologyMap_mk (f : M →ₗ[R] N) (hf : ∀ x, e.d (f x)=f (d.d x))
    (x : d.cycles) : homologyMap f hf (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (cyclesMap f hf x) := rfl

theorem homology_leftInverse (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    (hf : ∀ x, e.d (f x)=f (d.d x)) (hg : ∀ y, d.d (g y)=g (e.d y))
    (hl : ∀ x, d.d x=0 → ∃ b, g (f x)-x=d.d b) :
    Function.LeftInverse (homologyMap g hg) (homologyMap f hf) := by
  intro u
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective d.boundaries u
  rw [homologyMap_mk,homologyMap_mk]
  apply (Submodule.Quotient.eq d.boundaries).mpr
  obtain ⟨b,hb⟩ := hl x x.property
  change ∃ y, d.toCycles y = _
  refine ⟨b,?_⟩
  apply Subtype.ext
  exact hb.symm

/-- Two chain maps inverse on cycles modulo boundaries give isomorphic
homology, using actual cycle and boundary submodules. -/
def homologyEquiv (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    (hf : ∀ x, e.d (f x)=f (d.d x)) (hg : ∀ y, d.d (g y)=g (e.d y))
    (hl : ∀ x, d.d x=0 → ∃ b, g (f x)-x=d.d b)
    (hr : ∀ y, e.d y=0 → ∃ b, f (g y)-y=e.d b) :
    d.Homology ≃ₗ[R] e.Homology :=
  LinearEquiv.ofLinear (homologyMap f hf) (homologyMap g hg)
    (LinearMap.ext (homology_leftInverse g f hg hf hr))
    (LinearMap.ext (homology_leftInverse f g hf hg hl))

end Complex
end SquareZero
end KneserIntegral
#print axioms KneserIntegral.SquareZero.Complex.homologyEquiv
