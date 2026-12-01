import BoundaryTransport
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic

noncomputable section
open scoped BigOperators
namespace TripleCycle
open TriangleCycle
open TriangleLocal (Vec lin linMap lmap_single lin_raw lin_append lin_scale)

theorem boundary_valid (s : ℕ) (hs : semanticFace 3 s) (a : ℕ×ℤ)
    (ha : a ∈ relativeBoundary s) : semanticFace 2 a.1 := by
  obtain ⟨⟨i,j⟩,hi,h⟩ := List.mem_filterMap.mp ha
  have hmem : i∈globalArcs s := by
    rw [← List.zipIdx_map_fst 0 (globalArcs s)]
    exact List.mem_map.mpr ⟨(i,j),hi,rfl⟩
  let d := s ^^^ (1<<<i)
  change (if remainsForbidden d then some (d, if j%2=0 then (1:ℤ) else -1) else none)=some a at h
  by_cases hr : remainsForbidden d=true
  · rw [if_pos hr] at h
    have eq : d=a.1 := by
      have hh := congrArg (fun c : ℕ×ℤ=>c.1) (Option.some.inj h)
      exact hh
    rw [← eq]
    have he := listed_erase s i hmem
    have hm : i ∈ BitFaces.decode 42 s := by
      rw [← BitFaces.listed]
      exact List.mem_toFinset.mpr hmem
    refine ⟨listed_erase_bounded s i hs.1 hmem,?_ ,?_ ,(retained_exact d).mp hr⟩
    · rw [he]
      intro t ht u hu e
      exact hs.2.1 _ (Finset.erase_subset _ _ ht) _ (Finset.erase_subset _ _ hu) e
    · rw [he]
      have hc := Finset.card_erase_add_one hm
      rw [hs.2.2.1] at hc
      omega
  · rw [if_neg hr] at h
    contradiction

def validChain (k : ℕ) : AddSubgroup Vec where
  carrier := {v | ∃ s : Chain, (∀ a ∈ s, semanticFace k a.1) ∧ lin s=v}
  zero_mem' := ⟨[],by simp, rfl⟩
  add_mem' := by
    rintro a b ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    refine ⟨u++v,?_,lin_append ..⟩
    intro a ha
    exact (List.mem_append.mp ha).elim (hu a) (hv a)
  neg_mem' := by
    rintro a ⟨u,hu,rfl⟩
    refine ⟨TriangleLocal.scale (-1) u,?_,by rw [lin_scale,neg_one_zsmul]⟩
    intro q hq
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp hq
    rw [← eq]
    rcases p with ⟨r,k⟩
    exact hu (r,k) hp

def cycles5 : AddSubgroup Vec := validChain 2 ⊓ (linMap relativeBoundary).ker

theorem fold_squared (v : Chain) (hv : ∀ a ∈ v,a.1<2^42) :
    linMap relativeBoundary (linMap relativeBoundary (lin v))=0 := by
  induction v with
  | nil => simp [lin]
  | cons a v ih =>
    obtain ⟨r,k⟩ := a
    have h := law_boundary_squared r (hv (r,k) (by simp))
    simp only [lin,add_zero,lmap_single,one_zsmul] at h
    simp only [lin,map_add,lmap_single,map_zsmul,h,zsmul_zero,zero_add]
    exact ih (fun a ha => hv a (by simp [ha]))

theorem reverse_bd_valid (v : Vec) (h : v∈validChain 3) :
    linMap relativeBoundary v∈cycles5 := by
  obtain ⟨s,hs,rfl⟩ := h
  refine ⟨⟨TriangleLocal.applyRaw relativeBoundary s, ?_,lin_raw ..⟩,?_⟩
  · intro a ha
    obtain ⟨⟨i,k⟩,hi,ha⟩ := List.mem_flatMap.mp ha
    change a ∈ (relativeBoundary i).map (fun (j,q) => (j,k*q)) at ha
    obtain ⟨x,hx,e⟩ := List.mem_map.mp ha
    rw [← e]
    cases x with
    | mk r b => exact boundary_valid i (hs (i,k) hi) (r,b) hx
  · exact fold_squared s (fun a ha => (hs a ha).1)

def linD6 : validChain 3 →+ cycles5 where
  toFun x := ⟨linMap relativeBoundary x,reverse_bd_valid x x.2⟩
  map_zero' := by ext; simp
  map_add' := by intro a b; ext; simp

def homology5 := cycles5 ⧸ linD6.range

noncomputable instance : AddCommGroup homology5 := inferInstanceAs <| AddCommGroup (cycles5 ⧸ linD6.range)

def cl : cycles5 →+ homology5 := QuotientAddGroup.mk' _

def observedCycle (i : Fin 3) : cycles5 :=
  ⟨gens i,⟨⟨z i.val,(typed_three_torsion.1 i).1,rfl⟩,(typed_three_torsion.1 i).2⟩⟩

theorem cl_order_two (i : Fin 3) : (2:ℤ) • cl (observedCycle i)=0 := by
  obtain ⟨s,hs,he⟩ := typed_three_torsion.2.1 i
  let x : validChain 3 := ⟨lin s,⟨s,hs,rfl⟩⟩
  have h : linD6 x = (2:ℤ) • observedCycle i := Subtype.ext he
  rw [← map_zsmul,← h]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩

theorem coord_even_of_zero (d : Fin 3→ℤ) (h : cl (∑ j,d j • observedCycle j)=0) :
    ∀ i : Fin 3,d i%2=0 := by
  obtain ⟨u,hx⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
  obtain ⟨s,hs,hs'⟩ := u.2
  apply typed_three_torsion.2.2 d s hs
  have ht := congrArg (fun x : cycles5 => (x:Vec)) hx
  change linMap relativeBoundary u = _ at ht
  rw [hs']
  change linMap relativeBoundary u = cycles5.subtype (∑ j,d j • observedCycle j) at ht
  rw [map_sum] at ht
  simpa only [map_zsmul,observedCycle] using ht

/- Kernel of ℤ³ → H₅ is precisely 2ℤ³; the converse uses each double-boundary. -/
theorem exact_kernel (d : Fin 3→ℤ) :
    cl (∑ j,d j • observedCycle j)=0 ↔ ∀ i : Fin 3,d i%2=0 := by
  refine ⟨coord_even_of_zero d,?_⟩
  intro h
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_zsmul]
  have hi := h i
  have he : d i=(d i/2)*2 := by omega
  rw [he,mul_zsmul,cl_order_two,zsmul_zero]

end TripleCycle
#print axioms TripleCycle.exact_kernel
