import Phase
import Offline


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


end AutoMath.PassivePaging
