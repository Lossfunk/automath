import SquareZeroHomology
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Prod

namespace KneserIntegral.SquareZero.Complex
variable {R M N : Type*} [Ring R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def Acyclic (d : Complex R M) : Prop := ∀ x, d.d x=0 → ∃ b, d.d b=x

/-- No spectral sequence is necessary to lift exact leading terms through a
finite filtration. A cycle can be peeled one layer at a time. -/
theorem acyclic_of_peeling (d : Complex R M) (F : ℕ → Submodule R M)
    (n : ℕ) (h₀ : F 0=⊥) (htop : F n=⊤)
    (peel : ∀ i<n, ∀ x∈F (i+1), d.d x=0 →
      ∃ b, x-d.d b ∈ F i) : d.Acyclic := by
  have step (i : ℕ) (hi : i≤n) (x : M) (hx : x∈F i) (hcycle : d.d x=0) :
      ∃ b, d.d b=x := by
    induction i generalizing x with
    | zero =>
      have e : x=0 := by simpa [h₀] using hx
      exact ⟨0,by simp [e]⟩
    | succ i ih =>
      obtain ⟨b,hb⟩ := peel i (by omega) x hx hcycle
      obtain ⟨b',hb'⟩ := ih (by omega) (x-d.d b) hb (by simp [hcycle,d.square])
      refine ⟨b'+b,?_⟩
      rw [map_add,hb',sub_add_cancel]
  intro x hx
  exact step n (le_refl _) x (by simp [htop]) hx

variable (d : Complex R M) (e : Complex R N)
variable (f : M →ₗ[R] N) (hf : ∀ x, e.d (f x)=f (d.d x))

def cone : Complex R (M × N) where
  d := (-(d.d.comp (LinearMap.fst R M N))).prod
    ((f.comp (LinearMap.fst R M N)) + (e.d.comp (LinearMap.snd R M N)))
  square x := by
    change (-d.d (-d.d x.1), f (-d.d x.1)+e.d (f x.1+e.d x.2))=0
    simp [d.square,e.square,hf]

theorem cone_d (x : M × N) : (cone d e f hf).d x = (-d.d x.1,f x.1+e.d x.2) := rfl

theorem cone_acyclic_injective (hc : (cone d e f hf).Acyclic) :
    Function.Injective (homologyMap f hf) := by
  apply (LinearMap.ker_eq_bot.mp ?_)
  apply (Submodule.eq_bot_iff _).mpr
  rintro u hu
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective d.boundaries u
  have hx : f x.val ∈ LinearMap.range e.d := by
    rw [LinearMap.mem_ker,homologyMap_mk] at hu
    obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hu
    exact ⟨y,congrArg Subtype.val hy⟩
  obtain ⟨y,hy⟩ := hx
  obtain ⟨b,hb⟩ := hc (x.val,-y) (by simp [cone_d,show d.d x.val=0 from x.property,hy])
  have he : d.d (-b.1)=x.val := by
    rw [map_neg]
    exact congrArg Prod.fst hb
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨-b.1,Subtype.ext he⟩

theorem cone_acyclic_surjective (hc : (cone d e f hf).Acyclic) :
    Function.Surjective (homologyMap f hf) := by
  intro u
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective e.boundaries u
  obtain ⟨b,hb⟩ := hc (0,y.val) (by simp [cone_d,show e.d y.val=0 from y.property])
  have h₁ : d.d b.1=0 := by
    have h := congrArg Prod.fst hb
    change -d.d b.1=0 at h
    exact neg_eq_zero.mp h
  have h₂ : f b.1 + e.d b.2 = y.val := congrArg Prod.snd hb
  refine ⟨Submodule.Quotient.mk ⟨b.1,h₁⟩,?_⟩
  rw [homologyMap_mk]
  apply (Submodule.Quotient.eq e.boundaries).mpr
  refine ⟨-b.2,Subtype.ext ?_⟩
  change e.d (-b.2)=f b.1-y.val
  rw [map_neg,← h₂]
  abel

/-- A finite cone whose leading terms can all be peeled induces an equivalence
on the cycle/boundary quotients. -/
noncomputable def homologyEquiv_of_acyclic_cone (hc : (cone d e f hf).Acyclic) :
    d.Homology ≃ₗ[R] e.Homology :=
  LinearEquiv.ofBijective (homologyMap f hf)
     ⟨cone_acyclic_injective d e f hf hc,cone_acyclic_surjective d e f hf hc⟩

end KneserIntegral.SquareZero.Complex
#print axioms KneserIntegral.SquareZero.Complex.acyclic_of_peeling
#print axioms KneserIntegral.SquareZero.Complex.homologyEquiv_of_acyclic_cone
