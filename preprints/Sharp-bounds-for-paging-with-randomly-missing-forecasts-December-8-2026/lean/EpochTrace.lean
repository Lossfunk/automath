import EpochWitness
import OfflineWitness
import Mathlib.Data.List.Nodup

open Finset
open scoped BigOperators
noncomputable section
namespace AutoMath.PassivePaging

def challenge (dummy : List ℕ) : List ℕ → List ℕ → List ℕ
  | seen,[] => dummy++seen
  | seen,a::xs => (dummy++seen)++a::challenge dummy (a::seen) xs

lemma challenge_support (dummy seen draws : List ℕ) :
    (challenge dummy seen draws).toFinset=dummy.toFinset∪seen.toFinset∪draws.toFinset := by
  induction draws generalizing seen with
  | nil => simp [challenge,List.toFinset_append]
  | cons a xs ih =>
    rw [challenge,List.toFinset_append,List.toFinset_append,List.toFinset_cons,ih,List.toFinset_cons,List.toFinset_cons]
    ext i
    simp only [mem_union,mem_insert]
    tauto

lemma outside_zero {W : Finset ℕ} {xs : List ℕ} (h : xs.toFinset⊆W) :
    outsideCount W xs=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have hh : a∈W := h (by simp)
    have ht : xs.toFinset⊆W := fun j hj=>h (by simp [hj])
    simp [outsideCount,hh,ih ht]

lemma outside_card (W : Finset ℕ) (xs : List ℕ) (h : xs.Nodup) : outsideCount W xs=(xs.toFinset\W).card := by
  have hf : outsideCount W xs=(xs.filter (fun j=>decide (j∉W))).length := by
    clear h
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      by_cases ha : a∈W <;> simp [outsideCount,ih,ha]
  rw [hf,←List.toFinset_card_of_nodup (h.filter _)]
  congr 1
  ext j
  simp

-- An epoch is feasible for clairvoyant paging in at most three faults.
theorem constructed_epoch_offline {L k : ℕ} (hL : 2≤L) (dummy reset draws : List ℕ)
    (hreset : reset.Nodup) (hcore : reset.toFinset.card=L+1)
    (hd : Disjoint dummy.toFinset reset.toFinset) (hK : dummy.toFinset.card+L=k)
    (omitted prev : ℕ) (home : omitted∈reset.toFinset) (hprev : prev∈reset.toFinset)
    (hdraw : draws.toFinset=reset.toFinset.erase omitted) :
    let S := dummy.toFinset∪reset.toFinset.erase prev
    let W := dummy.toFinset∪reset.toFinset.erase omitted
    ∃ T a b, StrictRun k S reset T a ∧ StrictRun k T (challenge dummy [] draws) W b ∧ a+b≤3 := by
  let S := dummy.toFinset∪reset.toFinset.erase prev
  let W := dummy.toFinset∪reset.toFinset.erase omitted
  have hd' : ∀ q, Disjoint dummy.toFinset (reset.toFinset.erase q) := fun q =>
    hd.mono_right (erase_subset q _)
  have hW : W.card=k := by
    unfold W
    rw [card_union_of_disjoint (hd' omitted),card_erase_of_mem home,hcore]
    omega
  have hS : S.card=k := by
    unfold S
    rw [card_union_of_disjoint (hd' prev),card_erase_of_mem hprev,hcore]
    omega
  have hgap : gap W S≤1 := by
    apply (card_le_card (show W\S⊆{prev} from ?_)).trans_eq (card_singleton _)
    intro j hj
    obtain ⟨hWj,hSj⟩ := mem_sdiff.mp hj
    have hRC : j∈reset.toFinset := by
      rcases mem_union.mp hWj with hh|hh
      · exact False.elim (hSj (mem_union_left _ hh))
      · exact (mem_erase.mp hh).2
    have hne : j=prev := by
      by_contra! hh
      exact hSj (mem_union_right _ (mem_erase.mpr ⟨hh,hRC⟩))
    simpa [hne]
  have hR : outsideCount W reset≤1 := by
    rw [outside_card W reset hreset]
    apply (card_le_card (show reset.toFinset\W⊆{omitted} from ?_)).trans_eq (card_singleton _)
    intro j hj
    obtain ⟨hr,hw⟩ := mem_sdiff.mp hj
    have he : j=omitted := by
      by_contra! hw'
      exact hw (mem_union_right _ (mem_erase.mpr ⟨hw',hr⟩))
    simp [he]
  have heq : (challenge dummy [] draws).toFinset=W := by
    rw [challenge_support,List.toFinset_nil,union_empty,hdraw]
  exact offline_epoch_three k (by omega) W S hW hS _ _ hgap hR
    (outside_zero (by rw [heq])) (by rw [heq])

-- Fixed resets seal off next-use information from earlier core requests.
def seek (a : ℕ) : List ℕ → Option ℕ
  | [] => none
  | b::bs => if b=a then some 0 else (seek a bs).map Nat.succ

theorem earlier_core_hint_closed (a : ℕ) (common x y : List ℕ) (h : a∈common) :
    seek a (common++x)=seek a (common++y) := by
  induction common with
  | nil => simp at h
  | cons b bs ih =>
    rw [List.cons_append,List.cons_append,seek,seek]
    by_cases hb : b=a
    · simp [hb]
    · simp only [hb,if_false]
      have hh : a∈bs := by simpa [hb,Ne.symm hb] using h
      rw [ih hh]

lemma map_false (z : ℕ) (xs : List ℕ) (h : z∉xs) :
    xs.map (fun q=>decide (q=z))=List.replicate xs.length false := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha : a≠z := by intro he; subst a; exact h (by simp)
    have hh : z∉xs := fun h0=>h (List.mem_cons_of_mem _ h0)
    simp [ha,ih hh,List.replicate_succ]

lemma seek_flags (a : ℕ) (x y : List ℕ)
    (h : x.map (fun q=>decide (q=a))=y.map (fun q=>decide (q=a))) :
    seek a x=seek a y := by
  induction x generalizing y with
  | nil => simp at h; subst y; rfl
  | cons b xs ih =>
    cases y with
    | nil => simp at h
    | cons d ys =>
      simp only [List.map_cons,List.cons.injEq,decide_eq_decide] at h
      simp only [seek,h.1,ih ys h.2]

theorem dummy_flags_fixed (z : ℕ) (D seen seen' draws draws' : List ℕ)
    (hs : seen.length=seen'.length) (hd : draws.length=draws'.length)
    (hz : z∉seen) (hz' : z∉seen') (hr : z∉draws) (hr' : z∉draws') :
    (challenge D seen draws).map (fun q=>decide (q=z)) =
      (challenge D seen' draws').map (fun q=>decide (q=z)) := by
  induction draws generalizing seen seen' draws' with
  | nil =>
    have h' : draws'=[] := by simpa using hd.symm
    subst draws'
    simp [challenge,List.map_append,map_false z seen hz,map_false z seen' hz',hs]
  | cons a xs ih =>
    cases draws' with
    | nil => simp at hd
    | cons b ys =>
      have hxy : xs.length=ys.length := by simpa using hd
      have ha : a≠z := fun h=>hr (h ▸ List.mem_cons_self ..)
      have hb : b≠z := fun h=>hr' (h ▸ List.mem_cons_self ..)
      have hrest := ih (a::seen) (b::seen') ys (by simp [hs]) hxy
         (by simp [hz,Ne.symm ha]) (by simp [hz',Ne.symm hb])
         (fun h=>hr (List.mem_cons_of_mem _ h)) (fun h=>hr' (List.mem_cons_of_mem _ h))
      simp [challenge,List.map_append,map_false z seen hz,map_false z seen' hz',hs,ha,hb,hrest]

theorem dummy_hint_closed (z : ℕ) (D seen seen' draws draws' : List ℕ)
    (hs : seen.length=seen'.length) (hd : draws.length=draws'.length)
    (hz : z∉seen) (hz' : z∉seen') (hr : z∉draws) (hr' : z∉draws') :
    seek z (challenge D seen draws)=seek z (challenge D seen' draws') :=
  seek_flags _ _ _ (dummy_flags_fixed z D seen seen' draws draws' hs hd hz hz' hr hr')

#print axioms constructed_epoch_offline
#print axioms earlier_core_hint_closed
#print axioms dummy_hint_closed
end AutoMath.PassivePaging
