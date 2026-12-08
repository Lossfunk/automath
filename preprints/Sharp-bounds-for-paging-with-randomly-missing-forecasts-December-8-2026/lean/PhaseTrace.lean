import Upper
import Offline
import Mathlib.Data.List.Nodup

open Finset
open scoped BigOperators
noncomputable section
namespace AutoMath.PassivePaging

def uniqueSeq : Finset ℕ → List ℕ → List ℕ
  | _,[] => []
  | S,a::xs => if a∈S then uniqueSeq S xs else a::uniqueSeq (insert a S) xs

lemma unique_support (S : Finset ℕ) (xs : List ℕ) :
    (uniqueSeq S xs).toFinset=xs.toFinset\S := by
  induction xs generalizing S with
  | nil => simp [uniqueSeq]
  | cons a xs ih =>
    rw [uniqueSeq]
    by_cases ha : a∈S
    · rw [if_pos ha,ih]
      ext q
      simp only [mem_sdiff,List.toFinset_cons,mem_insert]
      by_cases hq : q=a
      · subst q; simp [ha]
      · simp [hq]
    · rw [if_neg ha,List.toFinset_cons,ih]
      ext q
      simp only [mem_insert,mem_sdiff,List.toFinset_cons]
      by_cases hq : q=a
      · subst q; simp [ha]
      · simp [hq]

lemma unique_nodup (S : Finset ℕ) (xs : List ℕ) : (uniqueSeq S xs).Nodup := by
  induction xs generalizing S with
  | nil => simp [uniqueSeq]
  | cons x xs ih =>
    rw [uniqueSeq]
    by_cases hx : x∈S
    · rw [if_pos hx]
      exact ih _
    · rw [if_neg hx,List.nodup_cons]
      refine ⟨?_,ih _⟩
      intro h
      have h' : x∈(uniqueSeq (insert x S) xs).toFinset := List.mem_toFinset.mpr h
      rw [unique_support] at h'
      exact (mem_sdiff.mp h').2 (mem_insert_self _ _)

def phaseStep (P : Finset ℕ) (a : ℕ) : Step := if a∈P then .old else .clean
def phaseScript (P : Finset ℕ) (xs : List ℕ) : List Step := (uniqueSeq ∅ xs).map (phaseStep P)

lemma clean_script_count (P : Finset ℕ) (ys : List ℕ) :
    nClean (ys.map (phaseStep P)) = (ys.filter (fun a=> decide (a∉P))).length := by
  induction ys with
  | nil => simp [nClean]
  | cons a ys ih =>
    by_cases h : a∈P <;> simp [phaseStep,h,nClean,ih,Nat.add_comm]

lemma total_step_count (ys : List Step) : nClean ys+nOld ys=ys.length := by
  induction ys with
  | nil => rfl
  | cons s ys ih =>
    cases s <;> simp [nClean,nOld] <;> omega

lemma phaseScript_clean (P : Finset ℕ) (xs : List ℕ) :
    nClean (phaseScript P xs)=(xs.toFinset\P).card := by
  unfold phaseScript
  rw [clean_script_count]
  let ys := uniqueSeq ∅ xs
  let zs := ys.filter (fun a => decide (a∉P))
  have hn : zs.Nodup := (unique_nodup ∅ xs).filter _
  have hz : zs.toFinset=xs.toFinset\P := by
    ext a
    simp only [zs,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_sdiff]
    have he := unique_support ∅ xs
    simp only [sdiff_empty] at he
    change ys.toFinset=xs.toFinset at he
    simpa only [←List.mem_toFinset,he]
  change zs.length=_
  rw [←hz,List.toFinset_card_of_nodup hn]

lemma phaseScript_total (P : Finset ℕ) (xs : List ℕ) :
    nClean (phaseScript P xs)+nOld (phaseScript P xs)=xs.toFinset.card := by
  rw [total_step_count]
  unfold phaseScript
  rw [List.length_map, ←List.toFinset_card_of_nodup (unique_nodup ∅ xs),unique_support,sdiff_empty]

lemma zero_clean_phase (F : Fallback) (A : Finset ℕ) (xs : List Step) (r : ℕ) (h : nClean xs=0) :
    phaseCost F A xs r ∅=0 := by
  induction xs generalizing r with
  | nil => simp [phaseCost]
  | cons s xs ih =>
    cases s with
    | clean => simp [nClean] at h
    | old => simpa [phaseCost] using ih (r-1) (by simpa [nClean] using h)

theorem phase_from_trace (p : ℝ) (hp : 0<p) (hp1 : p≤1) (ell k : ℕ)
    (hpE : 1≤p*((2:ℕ)^ell:ℕ)) (F : Fallback) (D P : Finset ℕ) (xs : List ℕ)
    (hk : xs.toFinset.card≤k) :
    passivePhase F p (xs.toFinset\P).card k D (phaseScript P xs) ≤
       ((xs.toFinset\P).card:ℝ)*(13+4*ell) := by
  let c := (xs.toFinset\P).card
  have h := phaseScript_clean P xs
  have he := phaseScript_total P xs
  by_cases hc : c=0
  · have h' : nClean (phaseScript P xs)=0 := h.trans hc
    change passivePhase F p c k D (phaseScript P xs) ≤ (c:ℝ)*(13+4*ell)
    unfold passivePhase
    simp only [zero_clean_phase F _ _ _ h',avgmask_const,h',hc,Nat.cast_zero,zero_mul,le_refl]
  · have hck : c≤k := by dsimp [c]; omega
    have hO : nOld (phaseScript P xs)+c≤k := by dsimp [c]; omega
    exact passive_phase_dyadic p hp hp1 ell hpE c k (Nat.pos_of_ne_zero hc) hck F D (phaseScript P xs) h hO

theorem full_finished_phase_upper (p : ℝ) (hp : 0<p) (hp1 : p≤1) (ell k n : ℕ)
    (hpE : 1≤p*((2:ℕ)^ell:ℕ))
    (ph : ℕ → List ℕ) (cache : ℕ → Finset ℕ) (a : ℕ → ℕ)
    (F : ℕ → Fallback) (D : ℕ → Finset ℕ)
    (hcap : ∀ i≤n, (ph i).toFinset.card≤k)
    (hcomplete : ∀ i<n,(ph i).toFinset.card=k)
    (hr : ∀ i≤n,DemandRun k (cache i) (ph i) (cache (i+1)) (a i)) :
    (2*k:ℕ)+
      (∑ i ∈ range n, passivePhase (F i) p ((ph (i+1)).toFinset\(ph i).toFinset).card k
        (D i) (phaseScript (ph i).toFinset (ph (i+1)))) ≤
       (2*k:ℕ)+2*(13+4*ell)*(∑ i ∈ range (n+1), (a i:ℝ)) := by
  let c := fun i => ((ph (i+1)).toFinset\(ph i).toFinset).card
  let C := fun i => passivePhase (F i) p (c i) k (D i) (phaseScript (ph i).toFinset (ph (i+1)))
  change (2*k:ℕ)+(∑ i ∈ range n,C i)≤_
  apply global_upper n k a c C (13+4*ell) (by positivity)
  · intro i hi
    exact adjacent_clean_charge (hr i hi.le) (hr (i+1) (by omega)) (hcomplete i hi) rfl
  · intro i hi
    have h := phase_from_trace p hp hp1 ell k hpE (F i) (D i) (ph i).toFinset (ph (i+1)) (hcap _ (by omega))
    change C i≤(c i:ℝ)*(13+4*ell) at h
    linarith

#print axioms phase_from_trace
#print axioms full_finished_phase_upper
end AutoMath.PassivePaging
