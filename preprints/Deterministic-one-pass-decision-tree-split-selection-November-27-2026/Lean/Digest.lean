import QueueCompress
namespace MergeableSplit
open Finset
open scoped BigOperators

variable {h : ℕ}

def performCached (K W : ℕ) (s : Work h) (u : Node h) : Work h :=
  if 0<sparseKids s.counts u ∧ K*(s.counts u+sparseKids s.counts u)≤W then
    let new := sparseMove s.counts u
    ⟨new,(s.queue\affected u) ∪ (affected u).filter (fun p=>0<sparseKids new p)⟩
  else ⟨s.counts,s.queue.erase u⟩

theorem performCached_eq {K W : ℕ} {s : Work h} (hW : W=sparseTotal s.counts) (u : Node h) :
    performCached K W s u=perform K s u := by
  subst W
  rfl

theorem perform_total (K : ℕ) (s : Work h) (u : Node h) :
    sparseTotal (perform K s u).counts=sparseTotal s.counts := by
  by_cases hh : canMove K s.counts u
  · simp only [perform,if_pos hh]
    exact sparseMove_total s.counts (eligible_internal ((canMove_iff K s.counts u).mp hh))
  · simp [perform,hh]

def sweep (K W : ℕ) : ℕ → Work h → Work h
  | 0,s => s
  | f+1,s =>
    if hs : s.queue.Nonempty then sweep K W f (performCached K W s (s.queue.min' hs)) else s

theorem sweep_final {K W fuel : ℕ} (s : Work h) (hW : W=sparseTotal s.counts)
    (hinv : workInvariant K s) (hbudget : budget s≤fuel) :
    workInvariant K (sweep K W fuel s) ∧ (sweep K W fuel s).queue=∅ ∧
      (sweep K W fuel s).counts.support.card≤s.counts.support.card := by
  induction fuel generalizing s with
  | zero =>
    simp only [sweep]
    have hz : s.queue.card=0 := by unfold budget at hbudget; omega
    exact ⟨hinv,card_eq_zero.mp hz,le_rfl⟩
  | succ f ih =>
    by_cases hu : s.queue.Nonempty
    · let u := s.queue.min' hu
      let ss := perform K s u
      have hss : W=sparseTotal ss.counts := hW.trans (perform_total K s u).symm
      have hle : budget ss≤f := by
        have h := perform_budget (K:=K) (min'_mem _ hu)
        change budget ss<budget s at h
        omega
      have H := ih ss hss (perform_invariant hinv u) hle
      simp only [sweep,dif_pos hu,performCached_eq hW]
      exact ⟨H.1,H.2.1,H.2.2.trans (perform_support (K:=K) s u)⟩
    · simp only [sweep,dif_neg hu]
      exact ⟨hinv,not_nonempty_iff_eq_empty.mp hu,le_rfl⟩

def normalize (K : ℕ) (c : Sparse h) : Sparse h :=
  (sweep K (sparseTotal c) ((5*h+1)*c.support.card) (startWork c)).counts

theorem normalize_normal (K : ℕ) (c : Sparse h) : Normal K (normalize K c) := by
  have hinv := start_invariant K c
  have hq := work_queue_space (startWork c) hinv
  change (startWork c).queue.card≤c.support.card at hq
  have hp := initial_potential_le c
  have hbud : budget (startWork c)≤(5*h+1)*c.support.card := by
    unfold budget
    change 5*potential c+(startWork c).queue.card≤_
    nlinarith
  have hh := sweep_final (W:=sparseTotal c) (startWork c) rfl hinv hbud
  apply no_eligible_normal
  intro u hu
  have hmove := hh.1.1 u ((canMove_iff _ _ _).mpr hu)
  rw [hh.2.1] at hmove
  exact not_mem_empty _ hmove

def holds {R : Type*} [Fintype R] (K : ℕ) (x : R→Fin (2^h)) (w : R→ℕ) (c : Sparse h) : Prop :=
  (∃ a : R→Node h, valid x a ∧ (c : Node h→ℕ)=counter w a) ∧ cap K c

theorem perform_holds {R : Type*} [Fintype R] {K : ℕ} {x : R→Fin (2^h)} {w : R→ℕ}
    {s : Work h} (hv : holds K x w s.counts) (u : Node h) : holds K x w (perform K s u).counts := by
  by_cases hm : canMove K s.counts u
  · have he := (canMove_iff _ _ _).mp hm
    have hu := eligible_internal he
    obtain ⟨⟨a,ha,hw⟩,hc⟩ := hv
    rw [hw] at hc he
    have hp := move_preserve x w a u K ha hc he
    simp only [perform,if_pos hm]
    have H : (sparseMove s.counts u : Node h→ℕ)=afterMove u (counter w a) := by
      rw [sparseMove_eq s.counts hu,hw]
    refine ⟨⟨fun i=>relocate u (a i),hp.1,H.trans (move_counter w a u).symm⟩,?_⟩
    rw [H]
    exact hp.2
  · simpa only [perform,if_neg hm] using hv

theorem sweep_holds {R : Type*} [Fintype R] {K : ℕ} {x : R→Fin (2^h)} {w : R→ℕ}
    {W fuel : ℕ} {s : Work h} (hW : W=sparseTotal s.counts) (hv : holds K x w s.counts) :
    holds K x w (sweep K W fuel s).counts := by
  induction fuel generalizing s with
  | zero => exact hv
  | succ f ih =>
    by_cases hu : s.queue.Nonempty
    · simp only [sweep,dif_pos hu,performCached_eq hW]
      exact ih (hW.trans (perform_total K s _).symm) (perform_holds hv _)
    · simpa only [sweep,dif_neg hu] using hv

theorem normalize_holds {R : Type*} [Fintype R] {K : ℕ} {x : R→Fin (2^h)} {w : R→ℕ}
    {c : Sparse h} (hv : holds K x w c) : holds K x w (normalize K c) :=
  sweep_holds rfl hv

theorem normalize_space (K : ℕ) (c : Sparse h) : (normalize K c).support.card≤4*K+1 := by
  rw [sparse_support_eq]
  exact support_size _ (normalize_normal K c)

#print axioms normalize_holds
#print axioms normalize_space
end MergeableSplit
