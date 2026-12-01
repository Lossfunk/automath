import CompressionChecked
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin

noncomputable section
namespace TriangleCertified
open TriangleLocal
open scoped BigOperators

theorem chain_zeros (s : List ℕ) (x : Vec) :
    x∈chains s ↔ ∀ j ∉ s,x j=0 := by
  constructor
  · rintro ⟨u,hu,rfl⟩ j hj
    induction u with
    | nil => rfl
    | cons a u ih =>
      obtain ⟨i,k⟩ := a
      have hne : i≠j := fun h => hj (h ▸ hu (i,k) (by simp))
      simp [lin,Finsupp.single_apply,hne,ih (fun p hp => hu p (by simp [hp]))]
  · intro h
    let v := x.support.toList.map (fun i => (i,x i))
    refine ⟨v,?_,?_⟩
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      by_contra hn
      exact (Finsupp.mem_support_iff.mp (Finset.mem_toList.mp hi)) (h i hn)
    · have hlist (l : List ℕ) :
          lin (l.map (fun i => (i,x i))) = (l.map (fun i => Finsupp.single i (x i))).sum := by
        induction l with
        | nil => rfl
        | cons i l ih => simp only [List.map_cons,List.sum_cons,lin,ih]
      rw [hlist,FullCycle.sumMapFinset _ (Finset.nodup_toList _)]
      rw [Finset.toList_toFinset]
      exact Finsupp.sum_single x

def supportedFun (s : List ℕ) (f : ℕ → ℤ) (h : ∀ j ∉ s,f j=0) :
    chains s :=
  let x : Vec := Finsupp.onFinset s.toFinset f
    (fun i hi => List.mem_toFinset.mpr (not_not.mp (fun hj => hi (h i hj))))
  ⟨x,(chain_zeros s x).mpr (by simpa [x] using h)⟩

theorem supportedFun_coord (s : List ℕ) (f : ℕ → ℤ) (h : ∀ j ∉ s,f j=0) (i : ℕ) :
    (supportedFun s f h : Vec) i=f i := by simp [supportedFun]

namespace NormalData
variable (a : ComplexData) (n : NormalData) (nv : n.Valid a)
def free : Finset ℕ := n.indices.toFinset \ n.doubleIndices.toFinset
def two : Finset ℕ := n.doubleIndices.toFinset

abbrev coordinates :=
  (↥n.free → ℤ) × (↥n.two → ZMod 2)

def coord : chains n.indices →+ n.coordinates where
  toFun z := (fun i => (z:Vec) i,fun i => (((z:Vec) i):ZMod 2))
  map_zero' := by ext i <;> simp
  map_add' x y := by
    apply Prod.ext <;> funext i <;> simp [Int.cast_add]

theorem two_coeff (u : chains n.doubleIndices) (i : ℕ) :
    (n.twoMap a nv u : Vec) i=2*(u:Vec) i := by
  obtain ⟨s,hs,he⟩ := u.2
  change linMap twice u i=_
  rw [← he]
  clear he hs u
  induction s with
  | nil => simp [lin]
  | cons a s ih =>
    obtain ⟨j,k⟩ := a
    simp only [lin,map_add,lmap_single,twice,add_zero,Finsupp.smul_single]
    simp only [Finsupp.add_apply,ih,mul_add,Finsupp.single_apply]
    split <;> simp [zsmul_eq_mul] <;> ring

theorem coord_kernel : n.coord.ker=(n.twoMap a nv).range := by
  ext z
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro hz
    let f : ℕ → ℤ := fun i => if i∈n.doubleIndices then (z:Vec) i/2 else 0
    let h : ∀ i ∉ n.doubleIndices,f i=0 := by
      intro i hi
      simp [f,hi]
    refine ⟨supportedFun _ f h,Subtype.ext ?_⟩
    ext i
    rw [n.two_coeff a nv,supportedFun_coord]
    by_cases ht : i∈n.doubleIndices
    · have hi : i ∈ n.two := List.mem_toFinset.mpr ht
      have hz₂ := congrFun (congrArg Prod.snd hz) ⟨i,hi⟩
      change (((z:Vec) i):ZMod 2)=0 at hz₂
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz₂
      simp only [f,ht,if_true]
      omega
    · have hz₀ : (z:Vec) i=0 := by
        by_cases hi : i∈n.indices
        · have hi' : i∈n.free :=
            Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hi,fun hh=>ht (List.mem_toFinset.mp hh)⟩
          exact congrFun (congrArg Prod.fst hz) ⟨i,hi'⟩
        · exact (chain_zeros _ _).mp z.2 _ hi
      simp [f,ht,hz₀]
  · rintro ⟨u,rfl⟩
    apply Prod.ext <;> funext i
    · change (n.twoMap a nv u : Vec) i.1=0
      rw [n.two_coeff a nv,(chain_zeros _ _).mp u.2 _]
      · ring
      · exact fun h => (Finset.mem_sdiff.mp i.2).2 (List.mem_toFinset.mpr h)
    · change (((n.twoMap a nv u : Vec) i.1):ZMod 2)=0
      rw [n.two_coeff a nv,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_mul_right 2 _

include nv in
theorem coord_surj : Function.Surjective n.coord := by
  rintro ⟨x,y⟩
  let z : ℕ → ℤ := fun i =>
    if hi : i∈n.free then x ⟨i,hi⟩
    else if hi' : i∈n.two then ZMod.cast (y ⟨i,hi'⟩) else 0
  let hz : ∀ i ∉ n.indices,z i=0 := by
    intro i hi
    have hfree : i∉n.free := fun hf => hi (List.mem_toFinset.mp (Finset.mem_sdiff.mp hf).1)
    have htwo : i∉n.two := fun ht => hi (nv.subset _ (List.mem_toFinset.mp ht))
    simp [z,hfree,htwo]
  refine ⟨supportedFun _ z hz,?_⟩
  apply Prod.ext <;> funext i
  · change (supportedFun _ z hz : Vec) i.1=x i
    rw [supportedFun_coord]
    simp [z,i.2]
  · change (((supportedFun _ z hz : Vec) i.1): ZMod 2)=y i
    rw [supportedFun_coord]
    have hf : i.1∉n.free := fun h => (Finset.mem_sdiff.mp h).2 i.2
    simp [z,hf,i.2,ZMod.intCast_zmod_cast]

def coordinateEquiv : n.normalQuotient a nv ≃+ n.coordinates :=
  (QuotientAddGroup.quotientAddEquivOfEq (n.coord_kernel a nv).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective n.coord (n.coord_surj a nv))

end NormalData
end TriangleCertified

#print axioms TriangleCertified.NormalData.coordinateEquiv
