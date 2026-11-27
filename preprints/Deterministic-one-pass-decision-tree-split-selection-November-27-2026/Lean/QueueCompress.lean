import Sparse
namespace MergeableSplit
open Finset
open scoped BigOperators
variable {h : ℕ}

theorem counter_id (c : Node h→ℕ) : counter c id=c := by
  classical
  funext v
  simp [counter]

theorem after_total (c : Node h→ℕ) (u : Node h) : (∑ v,afterMove u c v)=∑ v,c v := by
  nth_rw 1 [← counter_id c]
  rw [← move_counter,total_counter]
  rfl

theorem sparseMove_total (c : Sparse h) {u : Node h} (hu : depth u<h) :
    sparseTotal (sparseMove c u)=sparseTotal c := by
  simp only [sparseTotal_eq,sparseMove_eq c hu]
  exact after_total c u

theorem sparseMove_support_le {K : ℕ} (c : Sparse h) {u : Node h} (he : eligible K c u) :
    (sparseMove c u).support.card≤c.support.card := by
  obtain ⟨v,hv,hw⟩ := positive_direct he.1
  have hu := eligible_internal he
  have hne := direct_ne hv
  have hm : v∈c.support := Finsupp.mem_support_iff.mpr hw.ne'
  have hs : (sparseMove c u).support⊆insert u (c.support.erase v) := by
    intro p hp
    have hpos := Finsupp.mem_support_iff.mp hp
    have hnew : afterMove u c p≠0 := by simpa only [sparseMove_eq c hu] using hpos
    by_cases hpu : p=u
    · exact mem_insert.mpr (Or.inl hpu)
    · have hpc : ¬direct u p := by
        intro hh
        exact hnew (by simp [afterMove,hpu,hh])
      refine mem_insert.mpr (Or.inr (mem_erase.mpr ⟨fun hh=>hpc (hh.symm ▸ hv),?_⟩))
      exact Finsupp.mem_support_iff.mpr (by simpa [afterMove,hpu,hpc] using hnew)
  calc
    _ ≤ (insert u (c.support.erase v)).card := card_le_card hs
    _ ≤ (c.support.erase v).card+1 := card_insert_le _ _
    _ = _ := by
      rw [card_erase_of_mem hm]
      have hv' := card_pos.mpr ⟨v,hm⟩
      omega

theorem initial_potential_le (c : Sparse h) : potential c≤c.support.card*h := by
  unfold potential
  have ht : (∑ v : Node h, if 0<c v then depth v else 0)=∑ v∈c.support,depth v := by
    have he : c.support = univ.filter (fun v=>0<c v) := sparse_support_eq c
    rw [he,Finset.sum_filter]
  rw [ht]
  calc
    _ ≤ ∑ _v∈c.support,h := Finset.sum_le_sum (fun v _=>depth_le v)
    _ = _ := by simp

def affected (u : Node h) : Finset (Node h) :=
  if hu : depth u<h then {u,parent u,child u hu 0,child u hu 1} else {u}

theorem affected_card (u : Node h) : (affected u).card≤4 := by
  unfold affected
  split
  · calc
      _ ≤ ({parent u,child u ‹depth u<h› 0,child u ‹depth u<h› 1} : Finset (Node h)).card+1 :=
        card_insert_le _ _
      _ ≤ _ := by
        have h1 := card_insert_le (parent u)
          ({child u ‹depth u<h› 0,child u ‹depth u<h› 1} : Finset (Node h))
        have h2 := card_insert_le (child u ‹depth u<h› 0) ({child u ‹depth u<h› 1} : Finset (Node h))
        simp only [card_singleton] at h2
        omega
  · simp

private theorem move_change_iff {c : Node h→ℕ} {u p : Node h}
    (hne : p≠u) (hd : ¬direct u p) : afterMove u c p = c p := by simp [afterMove,hne,hd]

theorem unaffected {c : Sparse h} {u p : Node h} (hu : depth u<h) (hp : p∉affected u) :
    sparseMove c u p=c p ∧ sparseKids (sparseMove c u) p=sparseKids c p := by
  have hpu : p≠u := fun he=>hp (by simp [affected,hu,he])
  have hpp : p≠parent u := fun he=>hp (by simp [affected,hu,he])
  have hpc : ¬direct u p := by
    intro hd
    obtain he|he := (direct_iff_children u hu p).mp hd
    all_goals exact hp (by simp [affected,hu,he])
  refine ⟨?_,?_⟩
  · rw [sparseMove_eq c hu]
    exact move_change_iff hpu hpc
  · rw [sparseKids_eq,sparseKids_eq,sparseMove_eq c hu]
    unfold directChildMass
    apply Finset.sum_congr rfl
    intro v _
    by_cases hd : direct p v
    · have h1 : v≠u := by
        intro hev
        exact hpp (by rw [hev] at hd; exact hd.2.symm)
      have h2 : ¬direct u v := fun hv=>hpu (hd.2.symm.trans hv.2)
      change (if direct p v then afterMove u c v else 0)=(if direct p v then c v else 0)
      simp [hd,move_change_iff h1 h2]
    · change (if direct p v then afterMove u c v else 0)=(if direct p v then c v else 0)
      simp [hd]

structure Work (h : ℕ) where
  counts : Sparse h
  queue : Finset (Node h)

def workInvariant (K : ℕ) (s : Work h) : Prop :=
  (∀ u, canMove K s.counts u → u∈s.queue) ∧
  (∀ u∈s.queue,0<sparseKids s.counts u)

def startWork (c : Sparse h) : Work h := ⟨c,parentsOfSupport c⟩

theorem start_invariant (K : ℕ) (c : Sparse h) : workInvariant K (startWork c) := by
  unfold workInvariant startWork
  simp only [parentsOfSupport_iff,sparseKids_eq,canMove]
  exact ⟨fun _ hu=>hu.1,fun _ hu=>hu⟩

def perform (K : ℕ) (s : Work h) (u : Node h) : Work h :=
  if canMove K s.counts u then
    let new := sparseMove s.counts u
    ⟨new,(s.queue\affected u) ∪ (affected u).filter (fun p=>0<sparseKids new p)⟩
  else ⟨s.counts,s.queue.erase u⟩

theorem perform_invariant {K : ℕ} {s : Work h} (hs : workInvariant K s) (u : Node h) :
    workInvariant K (perform K s u) := by
  by_cases he : canMove K s.counts u
  · have hu := eligible_internal ((canMove_iff K s.counts u).mp he)
    simp only [perform,if_pos he,workInvariant]
    constructor
    · intro p hp
      by_cases hmem : p∈affected u
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hmem,hp.1⟩))
      · obtain ⟨H1,H2⟩ := unaffected (c:=s.counts) hu hmem
        have hm : canMove K s.counts p := by
          simpa only [canMove,H1,H2,sparseMove_total s.counts hu] using hp
        exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hs.1 p hm,hmem⟩))
    · intro p hp
      rcases mem_union.mp hp with h|h
      · have hh := mem_sdiff.mp h
        rw [(unaffected hu hh.2 (c:=s.counts)).2]
        exact hs.2 p hh.1
      · exact (mem_filter.mp h).2
  · simp only [perform,if_neg he,workInvariant]
    refine ⟨?_,fun p hp=>hs.2 p (mem_of_mem_erase hp)⟩
    intro p hp
    exact mem_erase.mpr ⟨fun heq=>he (heq ▸ hp),hs.1 p hp⟩

def budget (s : Work h) : ℕ := 5*potential s.counts+s.queue.card

theorem perform_budget {K : ℕ} {s : Work h} {u : Node h} (hum : u∈s.queue) :
    budget (perform K s u)<budget s := by
  by_cases he : canMove K s.counts u
  · have he' := (canMove_iff K s.counts u).mp he
    have hu := eligible_internal he'
    have hp := potential_decreases he'
    have hQ : ((s.queue\affected u) ∪ (affected u).filter
        (fun p=>0<sparseKids (sparseMove s.counts u) p)).card ≤ s.queue.card+4 := by
      apply (card_union_le _ _).trans
      apply Nat.add_le_add
      · exact card_le_card sdiff_subset
      · exact (card_filter_le _ _).trans (affected_card u)
    unfold budget perform
    simp only [if_pos he,sparseMove_eq s.counts hu]
    omega
  · unfold budget perform
    simp only [if_neg he,card_erase_of_mem hum]
    have hh := card_pos.mpr ⟨u,hum⟩
    omega

theorem perform_support {K : ℕ} (s : Work h) (u : Node h) :
    (perform K s u).counts.support.card≤s.counts.support.card := by
  by_cases he : canMove K s.counts u
  · simp only [perform,if_pos he]
    exact sparseMove_support_le _ ((canMove_iff K s.counts u).mp he)
  · simp [perform,he]

theorem work_queue_space {K : ℕ} (s : Work h) (hs : workInvariant K s) :
    s.queue.card ≤ s.counts.support.card := by
  have he : s.queue⊆parentsOfSupport s.counts := fun u hu =>
    (parentsOfSupport_iff _ u).mpr (by simpa only [sparseKids_eq] using hs.2 u hu)
  exact (card_le_card he).trans (card_image_le.trans (card_le_card (erase_subset _ _)))

#print axioms perform_invariant
#print axioms perform_budget
end MergeableSplit
