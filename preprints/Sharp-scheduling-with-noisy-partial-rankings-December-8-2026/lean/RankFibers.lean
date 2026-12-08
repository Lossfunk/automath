import AnchorGeometry

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.NoisyOrdinal

lemma slot_mono (B : ℕ) : Monotone (slot B) := by
  intro i j hj
  unfold slot
  have hidx : B-1-j≤B-1-i := by omega
  have hh := cut_separation hidx
  omega

lemma slot_upper (B i : ℕ) : slot B (i+1) ≤ slot B i+2 := by
  unfold slot
  by_cases h : i+1<B
  · have hh := cut_step_upper (B-1-(i+1))
    have he : B-1-(i+1)+1=B-1-i := by omega
    rw [he] at hh
    omega
  · have he : B-1-(i+1)=B-1-i := by omega
    rw [he]
    omega

lemma slot_zero (B : ℕ) (hB : 1≤B) : slot B 0=0 := by
  have hh := RankTransfer.Ordinal.cut_is_prior false (B-1) (Or.inl rfl)
  change (B-1)+1 < descCut (B-1) at hh
  unfold slot
  simp only [Nat.sub_zero]
  omega

lemma slot_final (B K : ℕ) (hB : 3≤B) (hK : K=B ∨ K=B-1) :
    slot B (K-1)=K-1 := by
  obtain he|he := hK
  · subst K
    unfold slot
    rw [Nat.sub_self]
    change B+1-2=B-1
    omega
  · subst K
    unfold slot
    have h : B-1-(B-1-1)=1 := by omega
    rw [h]
    change B+1-3=B-1-1
    omega

def boundary (B K t : ℕ) := (range K).filter (fun i => t≤slot B i)
def numberOrd (B K t : ℕ) : ℕ :=
   if hn : (boundary B K t).Nonempty then (boundary B K t).min' hn else K

lemma number_le (B K t : ℕ) : numberOrd B K t≤K := by
  unfold numberOrd
  split_ifs with hn
  · exact (mem_range.mp (mem_filter.mp (min'_mem _ hn)).1).le
  · omega

lemma number_ord_iff {B K t i : ℕ} (hi : i<K) :
    i<numberOrd B K t ↔ slot B i<t := by
  classical
  unfold numberOrd
  by_cases hn : (boundary B K t).Nonempty
  · rw [dif_pos hn]
    have hm := (mem_filter.mp (min'_mem _ hn)).2
    constructor
    · intro h
      by_contra! hno
      have hjmem : i∈boundary B K t := mem_filter.mpr ⟨mem_range.mpr hi,hno⟩
      exact (not_lt_of_ge (min'_le _ _ hjmem)) h
    · intro h
      by_contra! hn'
      exact (not_lt_of_ge (hm.trans (slot_mono B hn'))) h
  · rw [dif_neg hn]
    constructor
    · intro _
      by_contra! h
      exact hn ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,h⟩⟩
    · intro _
      exact hi

lemma ordinary_filter (B K t : ℕ) :
    ((range K).filter (fun i => slot B i<t))=range (numberOrd B K t) := by
  ext i
  simp only [mem_filter,mem_range]
  constructor
  · rintro ⟨hi,hs⟩
    exact (number_ord_iff hi).mpr hs
  · intro hi
    have hk := hi.trans_le (number_le B K t)
    exact ⟨hk,(number_ord_iff hk).mp hi⟩

theorem rank_fibers {n K : ℕ} (hB : 3≤n-1) (hK : K=n-1 ∨ K=n-2)
    (R : ℕ → ℕ) (hR : ∀ j<n,1≤R j ∧ R j≤n)
    (hInj : ∀ i<n,∀ j<n,R i=R j → i=j) (d : ℕ) :
    ((range n).filter (fun j => numberOrd (n-1) K (R j)=d)).card≤3 := by
  let S := (range n).filter (fun j => numberOrd (n-1) K (R j)=d)
  change S.card≤3
  by_cases hn : S.Nonempty
  · have hn' : K=n-1 ∨ K=n-1-1 := by omega
    have hKp : 0<K := by omega
    have hd (j : ℕ) (hj : j∈S) : 0<d ∧ d≤K := by
      obtain ⟨hjN,he⟩ := mem_filter.mp hj
      have hr := (hR j (mem_range.mp hjN)).1
      have hz := slot_zero (n-1) (by omega)
      have h0 := (number_ord_iff (B := n-1) (K := K) (t := R j) hKp).mpr (by omega)
      rw [he] at h0
      exact ⟨h0, he ▸ number_le (n-1) K (R j)⟩
    obtain ⟨j₀,hj₀⟩ := hn
    obtain ⟨hd0,hdK⟩ := hd j₀ hj₀
    let a := slot (n-1) (d-1)
    have hwidth (j : ℕ) (hj : j∈S) : a<R j ∧ R j≤a+3 := by
      obtain ⟨hjN,he⟩ := mem_filter.mp hj
      have ha : a<R j := by
        apply (number_ord_iff (by omega : d-1<K)).mp
        rw [he]
        omega
      refine ⟨ha,?_⟩
      by_cases hdt : d<K
      · have hb : R j≤slot (n-1) d := by
          by_contra! hc
          have hh := (number_ord_iff hdt).mpr hc
          rw [he] at hh
          omega
        have hhop := slot_upper (n-1) (d-1)
        rw [show d-1+1=d by omega] at hhop
        have hp : slot (n-1) d≤a+2 := hhop
        omega
      · have heK : d=K := by omega
        have hf := slot_final (n-1) K hB hn'
        have haK : a=K-1 := by dsimp [a]; rw [heK,hf]
        have hn1 := (hR j (mem_range.mp hjN)).2
        omega
    have hSm : Set.InjOn (fun j => R j-a-1) (↑S : Set ℕ) := by
      intro i hi j hj he
      have hi1 := (hwidth i hi).1
      have hj1 := (hwidth j hj).1
      apply hInj i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1)
      dsimp at he
      omega
    rw [←card_image_of_injOn hSm]
    have hs : S.image (fun j => R j-a-1) ⊆ range 3 := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      have hw := hwidth j hj
      exact mem_range.mpr (by omega)
    exact (card_le_card hs).trans_eq (card_range 3)
  · simp [not_nonempty_iff_eq_empty.mp hn]

#print axioms rank_fibers
end RankTransfer.NoisyOrdinal
