import LocalHomology
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
namespace TriangleCertified

open TriangleLocal

def chains (s : List Nat) : AddSubgroup Vec where
  carrier := {x | ∃ v : Chain, supported s v ∧ lin v = x}
  zero_mem' := ⟨[],by simp [supported],rfl⟩
  add_mem' := by
    rintro x y ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    refine ⟨a++b,?_,lin_append ..⟩
    intro z hz
    exact (List.mem_append.mp hz).elim (ha z) (hb z)
  neg_mem' := by
    rintro x ⟨a,ha,rfl⟩
    refine ⟨scale (-1) a,?_,by rw [lin_scale,neg_one_zsmul]⟩
    intro z hz
    obtain ⟨⟨i,k⟩,h,rfl⟩ := List.mem_map.mp hz
    exact ha (i,k) h

theorem supported_map (f : Nat → Chain) {s t : List Nat}
    (hf : ∀ x ∈ s, supported t (f x)) {v : Vec}
    (hv : v ∈ chains s) : linMap f v ∈ chains t := by
  obtain ⟨l,hl,rfl⟩ := hv
  exact ⟨applyRaw f l,raw_supported f l hl hf,lin_raw ..⟩

theorem column_ext {G : Type*} [AddCommGroup G] (f g : Vec →+ G) {s : List Nat}
    (h : ∀ i ∈ s, f (Finsupp.single i 1)=g (Finsupp.single i 1))
    {v : Vec} (hv : v ∈ chains s) : f v = g v := by
  obtain ⟨l,hl,rfl⟩ := hv
  induction l with
  | nil => simp [lin]
  | cons a l ih =>
    obtain ⟨i,k⟩ := a
    have hi := h i (hl (i,k) (by simp))
    have hs : Finsupp.single i k = k • (Finsupp.single i (1:ℤ) : Vec) := by
      rw [Finsupp.smul_single]
      simp
    simp only [lin,map_add,hs,map_zsmul,hi,ih (fun z hz => hl z (by simp [hz]))]

def onChains (f : Nat → Chain) {s t : List Nat}
    (hf : ∀ x ∈ s, supported t (f x)) : chains s →+ chains t where
  toFun v := ⟨linMap f v,supported_map f hf v.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)

section Quotient

variable {X Y V : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup V]
variable (d : V →+ X) (p : X →+ Y) (i : Y →+ X)

def descendMap : X →+ Y ⧸ (p.comp d).range :=
  (QuotientAddGroup.mk' (p.comp d).range).comp p

theorem descendKer
    (h : ∀ x, x-i (p x) ∈ d.range) :
    (descendMap d p).ker=d.range := by
  ext x
  rw [AddMonoidHom.mem_ker]
  change QuotientAddGroup.mk' (p.comp d).range (p x)=0 ↔ x∈d.range
  rw [QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨u,hu⟩
    have ht : p (x-d u)=0 := by
      change p (d u) = p x at hu
      rw [map_sub,hu,sub_self]
    have hv := h (x-d u)
    rw [ht,map_zero,sub_zero] at hv
    have htot := d.range.add_mem hv (show d u ∈ d.range from ⟨u,rfl⟩)
    simpa only [sub_add_cancel] using htot
  · rintro ⟨u,rfl⟩
    exact ⟨u,rfl⟩

def transfer (hp : ∀ y, p (i y)=y)
    (h : ∀ x, x-i (p x) ∈ d.range) :
    (X ⧸ d.range) ≃+ (Y ⧸ (p.comp d).range) :=
  (QuotientAddGroup.quotientAddEquivOfEq (descendKer d p i h).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (descendMap d p)
      ((QuotientAddGroup.mk'_surjective _).comp (fun y => ⟨i y,hp y⟩)))

end Quotient
end TriangleCertified

#print axioms TriangleCertified.transfer
