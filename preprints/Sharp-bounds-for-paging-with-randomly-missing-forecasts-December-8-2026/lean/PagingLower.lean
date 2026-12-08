import EpochTrace

open Finset
open scoped BigOperators
noncomputable section
namespace AutoMath.PassivePaging

def coreValid (core U : Finset ℕ) (pre : List ℕ) :=
  U=core\pre.toFinset ∧ pre.toFinset⊆core

lemma core_next (core U : Finset ℕ) (pre : List ℕ) (h : coreValid core U pre)
    {q : ℕ} (hq : q∈U) : coreValid core (U.erase q) (q::pre) := by
  obtain ⟨he,hs⟩ := h
  rw [he] at hq
  unfold coreValid
  constructor
  · rw [he,List.toFinset_cons]
    ext x
    simp only [mem_erase,mem_sdiff,mem_insert]
    tauto
  · rw [List.toFinset_cons]
    exact insert_subset (mem_sdiff.mp hq).1 hs

lemma core_sweep_missing {k L : ℕ} (D : List ℕ) (core U S T : Finset ℕ) (pre : List ℕ)
    (hcore : core.card=L+1) (hd : Disjoint D.toFinset core)
    (hk : D.toFinset.card+L=k) (h : coreValid core U pre)
    (hr : DemandRun k S (D++pre) T 0) : ∃ q∈U,q∉T := by
  obtain ⟨he,hs⟩ := h
  have hu : U⊆core := by rw [he]; exact sdiff_subset
  have hun : Disjoint pre.toFinset U := by
    rw [he]
    exact disjoint_sdiff_self_right
  have hh : Disjoint (D++pre).toFinset U := by
    rw [List.toFinset_append,disjoint_union_left]
    exact ⟨hd.mono_right hu,hun⟩
  have hp : Disjoint D.toFinset pre.toFinset := hd.mono_right hs
  have hx : U.card+pre.toFinset.card=core.card := by
    rw [he,card_sdiff_add_card_eq_card hs]
  apply erased_step_missing hr hh
  rw [List.toFinset_append,card_union_of_disjoint hp]
  omega

-- A deterministic strategy conditioned on the pre-epoch history and empty
-- advice mask has one sweep computation at each revealed prefix.
theorem paging_erased_epoch_lb (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (L ell k : ℕ) (hL : 2≤L) (hsmall : p*((L^2:ℕ):ℝ)≤1/4)
    (hscale : 2^ell≤L+1) (d : ℕ)
    (D : List ℕ) (core : Finset ℕ) (hcore : core.card=L+1)
    (hd : Disjoint D.toFinset core) (hk : D.toFinset.card+L=k)
    (sweep : List ℕ → ℕ) (before after : List ℕ → Finset ℕ)
    (hsteps : ∀ U pre, coreValid core U pre → 1<U.card →
        DemandRun k (before pre) (D++pre) (after pre) (sweep pre))
    (fullCost : Finset ℕ → ℝ) (hcost : ∀ S,0≤fullCost S)
    (hErased : revealCost sweep after L core []≤fullCost ∅) :
    (ell:ℝ)/4 ≤ avgMask p ((L+1)+L+L*(L+1)/2) d fullCost := by
  apply lower_at_scale p hp hp1 L ell hL hsmall hscale d sweep after core [] (coreValid core)
  · exact core_next core
  · intro U pre h hU h0
    have hr := hsteps U pre h hU
    rw [h0] at hr
    exact core_sweep_missing D core U _ _ pre hcore hd hk h hr
  · exact hcore
  · simp [coreValid]
  · exact hcost
  · exact hErased

def triangle : ℕ → ℕ
  | 0 => 0
  | n+1 => triangle n+(n+1)

lemma triangle_formula (n : ℕ) : triangle n = n*(n+1)/2 := by
  suffices h : 2*triangle n=n*(n+1) by omega
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangle,mul_add,ih]
    ring

lemma outside_append (W : Finset ℕ) (xs ys : List ℕ) :
    outsideCount W (xs++ys)=outsideCount W xs+outsideCount W ys := by
  induction xs with
  | nil => simp [outsideCount]
  | cons a xs ih =>
    simp only [List.cons_append,outsideCount,ih]
    omega

lemma outside_all (W : Finset ℕ) (xs : List ℕ) (h : Disjoint xs.toFinset W) : outsideCount W xs=xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha : a∉W := fun hW=> (disjoint_left.mp h) (by simp) hW
    have htail : Disjoint xs.toFinset W := h.mono_left (by simp [List.toFinset_cons,subset_insert])
    rw [outsideCount,if_neg ha,ih htail]
    rfl

lemma outside_challenge (D seen draws : List ℕ)
    (hS : Disjoint seen.toFinset D.toFinset) (hD : Disjoint draws.toFinset D.toFinset) :
    outsideCount D.toFinset (challenge D seen draws) =
     (draws.length+1)*seen.length+draws.length+triangle draws.length := by
  have hd := outside_zero (W := D.toFinset) (xs := D) Subset.rfl
  induction draws generalizing seen with
  | nil => simp [challenge,outside_append,hd,outside_all D.toFinset seen hS,triangle]
  | cons a xs ih =>
    have ha : a∉D.toFinset := fun h=> (disjoint_left.mp hD) (by simp) h
    have htail : Disjoint xs.toFinset D.toFinset := hD.mono_left (by simp [List.toFinset_cons,subset_insert])
    have hpre : Disjoint (a::seen).toFinset D.toFinset := by
      rw [disjoint_left]
      intro c hc hdc
      simp only [List.toFinset_cons,mem_insert] at hc
      rcases hc with rfl|hc
      · exact ha hdc
      · exact (disjoint_left.mp hS) hc hdc
    simp only [challenge,outside_append,outsideCount,ha,if_false,hd,zero_add,List.length_cons,
      outside_all D.toFinset seen hS,ih _ hpre htail,triangle]
    ring

theorem core_epoch_slots (D reset draws : List ℕ) (L : ℕ)
    (hreset : reset.length=L+1) (hdraws : draws.length=L)
    (hR : Disjoint reset.toFinset D.toFinset) (hD : Disjoint draws.toFinset D.toFinset) :
    outsideCount D.toFinset (reset++challenge D [] draws) = (L+1)+L+L*(L+1)/2 := by
  rw [outside_append,outside_all D.toFinset reset hR,
    outside_challenge D [] draws (by simp) hD,hreset,hdraws,triangle_formula]
  simp [Nat.add_assoc]

#print axioms paging_erased_epoch_lb
#print axioms core_epoch_slots
end AutoMath.PassivePaging
