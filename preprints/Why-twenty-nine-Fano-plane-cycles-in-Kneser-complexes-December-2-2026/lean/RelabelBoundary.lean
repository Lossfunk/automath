import RelabelOrientation

namespace KneserIntegral.Relabel
open Finset SignedFaces
open scoped BigOperators
variable {A B : Type*} [LinearOrder A] [LinearOrder B]
noncomputable local instance (f : A→B) (s : Finset A) : Decidable (Set.InjOn f ↑s) := Classical.propDecidable _

noncomputable def entry (f : A→B) (a : Finset B) (s : Finset A) : ℤ := by
  classical
  exact if Set.InjOn f ↑s ∧ s.image f=a then orientation f s else 0

theorem entry_eq (f : A→B) (a : Finset B) (s : Finset A)
    (hi : Set.InjOn f ↑s) : entry f a s = if s.image f=a then orientation f s else 0 := by
  classical
  unfold entry
  simp only [hi,true_and]

theorem image_collision (f : A→B) (s : Finset A) {i j : A}
    (hi : i∈s) (hj : j∈s) (hne : i≠j) (he : f i=f j) :
    (s.erase i).image f = (s.erase j).image f := by
  have spread {u v : A} (hu : u∈s) (hne : u≠v) (he : f u=f v) :
      (s.erase v).image f = s.image f := by
    apply Finset.Subset.antisymm
    · exact image_subset_image (erase_subset _ _)
    · intro a ha
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
      by_cases h : k=v
      · subst k
        exact mem_image.mpr ⟨u,mem_erase.mpr ⟨hne,hu⟩,he⟩
      · exact mem_image_of_mem _ (mem_erase.mpr ⟨h,hk⟩)
  exact (spread hj hne.symm he.symm).trans (spread hi hne he).symm

theorem inj_collision (f : A→B) (s : Finset A) {i j : A}
    (hi : i∈s) (hj : j∈s) (hne : i≠j) (he : f i=f j) :
    Set.InjOn f ↑(s.erase i) ↔ Set.InjOn f ↑(s.erase j) := by
  have shift {u v : A} (hv : v∈s) (hne : u≠v) (he : f u=f v)
      (H : Set.InjOn f ↑(s.erase u)) : Set.InjOn f ↑(s.erase v) := by
    intro x hx y hy h
    have hx' := mem_erase.mp hx
    have hy' := mem_erase.mp hy
    have vm : v∈s.erase u := mem_erase.mpr ⟨hne.symm,hv⟩
    by_cases xx : x=u
    · by_cases yy : y=u
      · exact xx.trans yy.symm
      · have e : v=y := H vm (mem_erase.mpr ⟨yy,hy'.2⟩) (he.symm.trans (xx ▸ h))
        exact False.elim (hy'.1 e.symm)
    · by_cases yy : y=u
      · have e : x=v := H (mem_erase.mpr ⟨xx,hx'.2⟩) vm ((yy ▸ h).trans he)
        exact False.elim (hx'.1 e)
      · exact H (mem_erase.mpr ⟨xx,hx'.2⟩) (mem_erase.mpr ⟨yy,hy'.2⟩) h
  exact ⟨shift hj hne he,shift hi hne.symm he.symm⟩

theorem erase_injOn (f : A→B) (s : Finset A) (i : A)
    (h : Set.InjOn f ↑s) : Set.InjOn f ↑(s.erase i) :=
  fun _ hx _ hy e => h (mem_of_mem_erase hx) (mem_of_mem_erase hy) e

theorem collision_cancel (f : A→B) (s : Finset A) {i j : A}
    (hi : i∈s) (hj : j∈s) (hne : i≠j) (he : f i=f j)
    (inli : Set.InjOn f ↑(s.erase i)) :
    sign s i * orientation f (s.erase i) +
      sign s j * orientation f (s.erase j)=0 := by
  have inlj := (inj_collision f s hi hj hne he).mp inli
  have hji : j ∈ s.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
  have hij : i ∈ s.erase j := mem_erase.mpr ⟨hne,hi⟩
  let c := sign ((s.erase i).image f) (f j)
  have hι := orientation_boundary f (s.erase i) hji inli
  have hϕ := orientation_boundary f (s.erase j) hij inlj
  rw [←image_collision f s hi hj hne he,he,erase_right_comm] at hϕ
  change orientation f (s.erase i)*c = _ at hι
  change orientation f (s.erase j)*c = _ at hϕ
  have hz : (sign s i * orientation f (s.erase i) +
      sign s j * orientation f (s.erase j))*c=0 := by
    calc
      _ = sign s i*(orientation f (s.erase i)*c) +
        sign s j*(orientation f (s.erase j)*c) := by ring
      _ = orientation f ((s.erase i).erase j) *
        (sign s i*sign (s.erase i) j + sign s j*sign (s.erase j) i) := by rw [hι,hϕ]; ring
      _ = 0 := by rw [signed_commute hi hj hne]; ring
  exact (mul_eq_zero.mp hz).resolve_right (sign_unit ((s.erase i).image f) (f j)).ne_zero

theorem entry_chain (f : A→B) (a : Finset B) (s : Finset A) :
    (if Set.InjOn f ↑s then orientation f s * coeff a (s.image f) else 0) =
      ∑ i∈s, sign s i * entry f a (s.erase i) := by
  classical
  by_cases inj : Set.InjOn f ↑s
  · rw [if_pos inj]
    unfold coeff
    rw [sum_image (fun _ ha _ hb e => inj ha hb e),mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [entry_eq _ _ _ (erase_injOn f s i inj),image_erase f s hi inj]
    by_cases eq : (s.image f).erase (f i)=a
    · rw [if_pos eq.symm,if_pos eq,orientation_boundary f s hi inj,mul_comm]
    · simp [eq,Ne.symm eq]
  · rw [if_neg inj]
    have hex : ∃ i∈s, ∃ j∈s, i≠j ∧ f i=f j := by
      by_contra hn
      apply inj
      intro i hi j hj he
      by_contra e
      exact hn ⟨i,hi,j,hj,e,he⟩
    obtain ⟨i,hi,j,hj,hne,he⟩ := hex
    have hji : j ∈ s.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
    let g := fun i => sign s i * entry f a (s.erase i)
    have zero : (∑ k∈(s.erase i).erase j, g k)=0 := by
      apply sum_eq_zero
      intro k hk
      have nkj := (mem_erase.mp hk).1
      have nki := (mem_erase.mp (mem_of_mem_erase hk)).1
      have hn : ¬Set.InjOn f ↑(s.erase k) := fun H =>
        hne (H (mem_erase.mpr ⟨nki.symm,hi⟩) (mem_erase.mpr ⟨nkj.symm,hj⟩) he)
      unfold g entry
      rw [if_neg (fun e => hn e.1),mul_zero]
    change 0=(∑ k∈s,g k)
    rw [←sum_erase_add _ _ hi,←sum_erase_add _ _ hji,zero,zero_add,add_comm]
    by_cases H : Set.InjOn f ↑(s.erase i)
    · have H' := (inj_collision f s hi hj hne he).mp H
      simp only [g,entry_eq _ _ _ H,entry_eq _ _ _ H',image_collision f s hi hj hne he]
      split
      · exact (collision_cancel f s hi hj hne he H).symm
      · simp
    · have H' := fun h => H ((inj_collision f s hi hj hne he).mpr h)
      unfold g entry
      rw [if_neg (fun e => H e.1),if_neg (fun e => H' e.1),mul_zero,mul_zero,add_zero]

#print axioms entry_chain
end KneserIntegral.Relabel
