import UniformQuotient
import CertifiedTransfer

noncomputable section
namespace UniformRestriction
open TriangleCertified TriangleLocal

variable (keep : ℕ → Bool)

def maskedCol (s : ℕ) : Chain := if keep s then [(s,1)] else []
def selected (L : List ℕ) : List ℕ := L.filter keep

theorem column_selected (L : List ℕ) (s : ℕ) (hs : s ∈ L) :
    supported (selected keep L) (maskedCol keep s) := by
  unfold maskedCol
  split
  · intro p hp
    have he := List.mem_singleton.mp hp
    rw [he]
    exact List.mem_filter.mpr ⟨hs,by assumption⟩
  · simp [supported]

def forget (L : List ℕ) : chains L →+ chains (selected keep L) :=
  onChains (maskedCol keep) (column_selected keep L)

theorem selected_subset (L : List ℕ) {v : Vec} (hv : v ∈ chains (selected keep L)) :
    v ∈ chains L := by
  obtain ⟨raw,hr,rfl⟩ := hv
  exact ⟨raw,fun a ha => (List.mem_filter.mp (hr a ha)).1,rfl⟩

def includeSelected (L : List ℕ) : chains (selected keep L) →+ chains L where
  toFun x := ⟨x,selected_subset keep L x.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem raw_mask (raw : Chain) :
    linMap (maskedCol keep) (lin raw) = lin (raw.filter (fun a => keep a.1)) := by
  induction raw with
  | nil => simp [lin]
  | cons q raw ih =>
    obtain ⟨i,k⟩ := q
    by_cases h : keep i = true
    · simp [lin,maskedCol,h,lmap_single,ih,Finsupp.smul_single]
    · have hf : keep i = false := Bool.eq_false_iff.mpr h
      simp [lin,maskedCol,hf,lmap_single,ih]

theorem filter_eq_self (L : List ℕ) {w : Vec} (hw : w ∈ chains (selected keep L)) :
    linMap (maskedCol keep) w = w := by
  obtain ⟨s,hs,rfl⟩ := hw
  rw [raw_mask]
  have h : s.filter (fun a => keep a.1) = s := by
    apply List.filter_eq_self.mpr
    intro a ha
    exact (List.mem_filter.mp (hs a ha)).2
  rw [h]

theorem forget_include (L : List ℕ) (w : chains (selected keep L)) :
    forget keep L (includeSelected keep L w) = w :=
  Subtype.ext (filter_eq_self keep L w.property)

theorem forget_surj (L : List ℕ) : Function.Surjective (forget keep L) :=
  fun w => ⟨includeSelected keep L w,forget_include keep L w⟩

/-- No cancellation among retained coordinates can create an extra relation:
the kernel consists of the vectors supported on the omitted coordinates. -/
theorem forget_ker (L : List ℕ) (x : chains L) :
    x ∈ (forget keep L).ker ↔ (x : Vec) ∈ chains (selected (fun s => !keep s) L) := by
  constructor
  · intro hx
    obtain ⟨raw,hraw,he⟩ := x.property
    have h0 : lin (raw.filter (fun a => keep a.1)) = 0 := by
      rw [← raw_mask,he]
      exact congrArg Subtype.val (AddMonoidHom.mem_ker.mp hx)
    refine ⟨raw.filter (fun a => !keep a.1),?_,?_⟩
    · intro a ha
      obtain ⟨hm,hk⟩ := List.mem_filter.mp ha
      exact List.mem_filter.mpr ⟨hraw a hm,hk⟩
    · have hp (u : Chain) :
        lin (u.filter (fun a => keep a.1)) + lin (u.filter (fun a => !keep a.1)) = lin u := by
        induction u with
        | nil => simp [lin]
        | cons a u ih =>
          obtain ⟨i,k⟩ := a
          cases hk : keep i <;> simp [hk,lin,← ih] <;> abel
      simpa only [h0,zero_add,he] using hp raw
  · rintro ⟨raw,hraw,hr⟩
    rw [AddMonoidHom.mem_ker]
    apply Subtype.ext
    change linMap (maskedCol keep) x = 0
    rw [← hr,raw_mask]
    have hnone : raw.filter (fun a => keep a.1) = [] :=
      List.filter_eq_nil_iff.mpr fun a ha hk => by
        have h := (List.mem_filter.mp (hraw a ha)).2
        simp [hk] at h
    simp [hnone,lin]

variable (f : ℕ → Chain) (L : List ℕ)

/-- A matrix with no entries between distinct blocks commutes with the
coordinate mask. Only equality of the keep statuses is required. -/
theorem mask_commutes (hs : ∀ s∈L, ∀ a∈f s, keep s = keep a.1)
    {x : Vec} (hx : x ∈ chains L) :
    linMap (maskedCol keep) (linMap f x) =
      linMap f (linMap (maskedCol keep) x) := by
  apply column_ext ((linMap (maskedCol keep)).comp (linMap f))
    ((linMap f).comp (linMap (maskedCol keep))) ?_ hx
  intro s hL
  simp only [AddMonoidHom.comp_apply,lmap_single,one_zsmul,raw_mask]
  by_cases h : keep s = true
  · have hf : (f s).filter (fun a => keep a.1) = f s :=
      List.filter_eq_self.mpr (fun a ha => (hs s hL a ha).symm.trans h)
    rw [hf]
    simp [maskedCol,h,lin,lmap_single]
  · have hf : keep s = false := Bool.eq_false_iff.mpr h
    have he : (f s).filter (fun a => keep a.1) = [] :=
      List.filter_eq_nil_iff.mpr (fun a ha => by rw [← hs s hL a ha,hf]; decide)
    simp [he,maskedCol,hf,lin]

theorem mask_commutes_two (out : ℕ → Bool) (hs : ∀ s∈L, ∀ a∈f s, keep s = out a.1)
    {x : Vec} (hx : x ∈ chains L) :
    linMap (maskedCol out) (linMap f x) =
      linMap f (linMap (maskedCol keep) x) := by
  apply column_ext ((linMap (maskedCol out)).comp (linMap f))
    ((linMap f).comp (linMap (maskedCol keep))) ?_ hx
  intro s hL
  simp only [AddMonoidHom.comp_apply,lmap_single,one_zsmul,raw_mask]
  by_cases h : keep s = true
  · have hf : (f s).filter (fun a => out a.1) = f s :=
      List.filter_eq_self.mpr (fun a ha => (hs s hL a ha).symm.trans h)
    rw [hf]
    simp [maskedCol,h,lin,lmap_single]
  · have hf : keep s = false := Bool.eq_false_iff.mpr h
    have he : (f s).filter (fun a => out a.1) = [] :=
      List.filter_eq_nil_iff.mpr (fun a ha => by rw [← hs s hL a ha,hf]; decide)
    simp [he,maskedCol,hf,lin]

/-- Columns discarded from the upper chain group cannot hit a retained row. -/
theorem mask_boundary (hs : ∀ s∈L, ∀ a∈f s, keep a.1=true → keep s=true)
    {x : Vec} (hx : x ∈ chains L) :
    linMap (maskedCol keep) (linMap f x) =
      linMap (fun s => (f s).filter (fun a => keep a.1)) (linMap (maskedCol keep) x) := by
  let b : ℕ → Chain := fun s => (f s).filter (fun a => keep a.1)
  apply column_ext ((linMap (maskedCol keep)).comp (linMap f))
    ((linMap b).comp (linMap (maskedCol keep))) ?_ hx
  intro s hL
  simp only [AddMonoidHom.comp_apply,lmap_single,one_zsmul,raw_mask]
  by_cases h : keep s = true
  · simp [b,maskedCol,h,lin,lmap_single]
  · have hf : keep s = false := Bool.eq_false_iff.mpr h
    have he : (f s).filter (fun a => keep a.1) = [] :=
       List.filter_eq_nil_iff.mpr (fun a ha ht => h (hs s hL a ha ht))
    simp [he,maskedCol,hf,lin]

end UniformRestriction
#print axioms UniformRestriction.mask_commutes
#print axioms UniformRestriction.mask_boundary
