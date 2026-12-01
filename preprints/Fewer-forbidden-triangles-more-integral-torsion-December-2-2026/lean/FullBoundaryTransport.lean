import RelativeBoundary
import FullIndexParity

noncomputable section
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

namespace FullCycle

open TriangleCycle
open TriangleLocal (Vec lin linMap lmap_single lin_raw)
open BitFaces

def keepFace (c : Finset ℕ) : Prop := ∃ t ∈ allMasks, decode 42 t ⊆ c
noncomputable instance : DecidablePred keepFace := Classical.decPred _

theorem keep_mono {a b : Finset ℕ} (h : a⊆b) (ha : keepFace a) : keepFace b := by
  obtain ⟨t,ht,ht'⟩ := ha
  exact ⟨t,ht,ht'.trans h⟩

def maskImage : Vec →+ RelativeBoundary.Vec ℕ :=
  Finsupp.liftAddHom fun s => Finsupp.singleAddHom (decode 42 s)

def backImage : RelativeBoundary.Vec ℕ →+ Vec :=
  Finsupp.liftAddHom fun s => Finsupp.singleAddHom (encode 42 s)

theorem mask_single (n : ℕ) (a : ℤ) :
    maskImage (Finsupp.single n a) = Finsupp.single (decode 42 n) a := by
  unfold maskImage
  rw [Finsupp.liftAddHom_apply_single]
  rfl

theorem back_single (n : Finset ℕ) (a : ℤ) :
    backImage (Finsupp.single n a) = Finsupp.single (encode 42 n) a := by
  unfold backImage
  rw [Finsupp.liftAddHom_apply_single]
  rfl

theorem react_encode (s : ℕ) (h : s<2^42) : encode 42 (decode 42 s) = s := by
  apply bounded_eq_of_decode (encode_lt ..) h
  exact decode_encode 42 _ (Finset.filter_subset ..)

theorem back_on_raw (v : Chain) (hs : ∀ a ∈ v,a.1<2^42) :
    backImage (maskImage (lin v)) = lin v := by
  induction v with
  | nil => simp [lin]
  | cons a v ih =>
    obtain ⟨s,k⟩ := a
    simp only [lin,map_add,mask_single,back_single,
      react_encode s (hs (s,k) (by simp)),ih (fun a ha => hs a (by simp [ha]))]

theorem sumMapFinset {Y M : Type*} [DecidableEq Y] [AddCommMonoid M]
    (v : List Y) (hn : v.Nodup) (f : Y→M) :
    (v.map f).sum = ∑ a ∈ v.toFinset,f a := by
  induction v with
  | nil => simp
  | cons a v ih =>
    have h := List.nodup_cons.mp hn
    rw [List.map_cons,List.sum_cons,ih h.2,List.toFinset_cons,Finset.sum_insert]
    simpa using h.1

def deleteInfo (s : ℕ) (v : ℕ×ℕ) : Option (ℕ×ℤ) :=
  let d := s ^^^ (1<<<v.1)
  if remainsForbidden d then some (d,if v.2%2=0 then 1 else -1) else none

def unitInfo (s : ℕ) (i : ℕ) : RelativeBoundary.Vec ℕ :=
  RelativeBoundary.unit keepFace ((decode 42 s).erase i)
    (Saturation.parity (Saturation.ltCount (decode 42 s) i))

theorem parity_signed (n : ℕ) : Saturation.parity n = if n%2=0 then (1:ℤ) else -1 := by
  unfold Saturation.parity
  rw [show n=2*(n/2)+n%2 by omega,pow_add,pow_mul]
  have h : n%2<2 := Nat.mod_lt _ (by decide)
  simp only [show (-1:ℤ)^2=1 by decide,one_pow,one_mul]
  have h' : (2*(n/2)+n%2)%2=n%2 := by omega
  rw [h']
  have h'' : n%2=0 ∨ n%2=1 := by omega
  rcases h'' with h''|h'' <;> simp [h'']

theorem mask_image_column (s : ℕ) :
    maskImage (lin (relativeBoundary s)) = RelativeBoundary.dCol keepFace (decode 42 s) := by
  let ls := (globalArcs s).zipIdx
  have hx : ∀ p ∈ ls,p.1 ∈ globalArcs s := by
    intro p hp
    rw [← List.zipIdx_map_fst 0 (globalArcs s)]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  have he : ∀ v : List (ℕ×ℕ), (∀ p∈v,p∈ls) →
      maskImage (lin (v.filterMap (deleteInfo s))) =
        (v.map (fun p => unitInfo s p.1)).sum := by
    intro v hp
    induction v with
    | nil => simp [lin]
    | cons p v ih =>
      obtain ⟨i,j⟩ := p
      have hi := hx (i,j) (hp _ (by simp))
      have hj := geometric_indices s i j (hp _ (by simp))
      have herase := listed_erase s i hi
      have ih' := ih (fun p hp' => hp p (by simp [hp']))
      by_cases h : remainsForbidden (s ^^^ (1 <<< i))=true
      · have hr := (retained_exact _).mp h
        change keepFace (decode 42 (s ^^^ (1<<<i))) at hr
        rw [herase] at hr
        simp only [List.filterMap_cons,deleteInfo,h,if_true,lin,map_add,mask_single,ih',
          List.map_cons,List.sum_cons,unitInfo,RelativeBoundary.unit,hr,herase,parity_signed,← hj]
      · have hr : ¬keepFace ((decode 42 s).erase i) := by
          rw [← herase]
          exact fun r => h ((retained_exact _).mpr r)
        simp only [List.filterMap_cons,deleteInfo,if_neg h,ih',List.map_cons,List.sum_cons,
          unitInfo,RelativeBoundary.unit,hr,if_false,zero_add]
  change maskImage (lin (ls.filterMap (deleteInfo s))) = _
  rw [he ls (fun _ hp=>hp)]
  have eq : ls.map (fun p => unitInfo s p.1) = (globalArcs s).map (unitInfo s) := by
    rw [← List.zipIdx_map_fst 0 (globalArcs s),List.map_map]
    rfl
  have hn : (globalArcs s).Nodup := List.Nodup.filter _ List.nodup_range
  rw [eq,sumMapFinset _ hn]
  unfold RelativeBoundary.dCol unitInfo
  rw [← BitFaces.listed 42 s]
  rfl

theorem image_intertwine (v : Chain) :
    maskImage (linMap relativeBoundary (lin v)) =
      RelativeBoundary.boundary keepFace (maskImage (lin v)) := by
  induction v with
  | nil => simp [lin]
  | cons a v ih =>
    obtain ⟨s,k⟩ := a
    simp only [lin,map_add,lmap_single,map_zsmul,mask_single,RelativeBoundary.boundary_single,
      mask_image_column,ih]

theorem raw_bd_bounded (s : ℕ) (hs : s<2^42) (x : ℕ×ℤ) (hx : x∈relativeBoundary s) :
    x.1<2^42 := by
  obtain ⟨⟨i,j⟩,hi,h⟩ := List.mem_filterMap.mp hx
  have he : i ∈ globalArcs s := by
    rw [← List.zipIdx_map_fst 0 (globalArcs s)]
    exact List.mem_map.mpr ⟨(i,j),hi,rfl⟩
  have hb := listed_erase_bounded s i hs he
  change deleteInfo s (i,j) = some x at h
  change (if remainsForbidden (s ^^^ (1<<<i)) then
    some (s ^^^ (1<<<i), if j%2=0 then (1:ℤ) else -1) else none)=some x at h
  by_cases h0 : remainsForbidden (s ^^^ (1<<<i))=true
  · rw [if_pos h0] at h
    have ht := Option.some.inj h
    rw [← ht]
    exact hb
  · rw [if_neg h0] at h
    contradiction

theorem law_boundary_squared (s : ℕ) (hs : s<2^42) :
    linMap relativeBoundary (linMap relativeBoundary (lin [(s,1)]))=0 := by
  simp only [lin,add_zero,lmap_single,one_zsmul]
  let xs := TriangleLocal.applyRaw relativeBoundary (relativeBoundary s)
  have hX : ∀ a ∈ xs,a.1<2^42 := by
    intro a ha
    obtain ⟨⟨m,k⟩,hm,ha⟩ := List.mem_flatMap.mp ha
    change a ∈ (relativeBoundary m).map (fun (i,j) => (i,k*j)) at ha
    obtain ⟨u,hu,hx⟩ := List.mem_map.mp ha
    have hi := raw_bd_bounded m (raw_bd_bounded s hs _ hm) u hu
    have e : u.1 = a.1 := by
      cases u with
      | mk i j =>
        have h : (i,k*j)=a := hx
        have he := congrArg (fun u : ℕ×ℤ => u.1) h
        exact he
    rwa [← e]
  have he : maskImage (lin xs)=0 := by
    dsimp only [xs]
    rw [lin_raw,image_intertwine,mask_image_column]
    exact RelativeBoundary.twice_column keepFace _ (fun {a b} h => keep_mono h)
  have h := back_on_raw xs hX
  rw [he,map_zero] at h
  rw [← lin_raw]
  exact h.symm

end FullCycle
#print axioms FullCycle.mask_image_column
#print axioms FullCycle.law_boundary_squared
