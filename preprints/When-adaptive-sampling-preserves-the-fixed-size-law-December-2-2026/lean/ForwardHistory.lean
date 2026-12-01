import FiniteHistories

namespace Stratified
variable {I X K : Type*} [DecidableEq I] [DecidableEq X] [DecidableEq K]

def insertAt (S : State I X) (i : I) (x : X) : State I X :=
  Function.update S i (insert x (S i))

theorem delete_insertAt (S : State I X) {i : I} {x : X} (h : x ∉ S i) :
    delete (insertAt S i x) i x = S := by
  funext j
  by_cases e : j=i
  · subst j
    simp [delete,insertAt,Finset.erase_insert h]
  · simp [delete,insertAt,Function.update_of_ne e]

theorem insertAt_delete (S : State I X) {i : I} {x : X} (h : x∈S i) :
    insertAt (delete S i x) i x=S := by
  funext j
  by_cases e : j=i
  · subst j
    simp [delete,insertAt,Finset.insert_erase h]
  · simp [delete,insertAt,Function.update_of_ne e]

theorem fresh_after_delete (S : State I X) (i : I) (x : X) :
    x∉delete S i x i := by simp [delete]

inductive Run (g : Sensor I X K) (init : State I X) :
    List (Step I K) → List X → State I X → Prop
  | initial : Run g init [] [] init
  | draw {p xs S} (h : Run g init p xs S) (i : I) (x : X) (hnew : x ∉ S i) :
      Run g init ((i,g (insertAt S i x) i x)::p) (x::xs) (insertAt S i x)

theorem run_monotone (g : Sensor I X K) {init S : State I X} {p xs}
    (r : Run g init p xs S) : ∀ i, init i ⊆ S i := by
  induction r with
  | initial => simp
  | @draw p xs S h i x hnew ih =>
    intro j
    by_cases e : j=i
    · subst j
      exact (ih i).trans (by simp [insertAt,Finset.subset_insert])
    · simpa [insertAt,Function.update_of_ne e] using ih j

theorem history_iff_run (g : Sensor I X K) (p : List (Step I K)) (S : State I X)
    (xs : List X) : xs ∈ histories g p S ↔ ∃ init,Run g init p xs S := by
  constructor
  · induction p generalizing S xs with
    | nil =>
      intro h
      have he : xs=[] := Finset.mem_singleton.mp h
      subst xs
      exact ⟨S,Run.initial⟩
    | cons a p ih =>
      obtain ⟨i,k⟩ := a
      intro h
      obtain ⟨x,hx,hi⟩ := Finset.mem_biUnion.mp h
      obtain ⟨ys,hy,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨init,r⟩ := ih _ _ hy
      have hm := Finset.mem_filter.mp hx
      have r' := r.draw i x (fresh_after_delete S i x)
      rw [insertAt_delete _ hm.1,hm.2] at r'
      exact ⟨init,r'⟩
  · rintro ⟨init,r⟩
    induction r with
    | initial => simp [histories]
    | @draw p xs S r i x hnew ih =>
      apply Finset.mem_biUnion.mpr
      refine ⟨x,?_,?_⟩
      · apply Finset.mem_filter.mpr
        exact ⟨by simp [insertAt],rfl⟩
      · apply Finset.mem_image.mpr
        rw [delete_insertAt S hnew]
        exact ⟨xs,ih,rfl⟩

def startingSizes : List (Step I K) → (I→ℕ) → I→ℕ
  | [], r => r
  | (i,_)::p,r => startingSizes p (shrink r i)

theorem run_start (g : Sensor I X K) {init S : State I X} {p xs}
    (r : Run g init p xs S) : startingSizes p (sizes S) = sizes init := by
  induction r with
  | initial => rfl
  | @draw p xs S r i x hnew ih =>
    have hmem : x ∈ insertAt S i x i := by simp [insertAt]
    have hs := sizes_delete (insertAt S i x) hmem
    rw [delete_insertAt S hnew] at hs
    change startingSizes p (shrink (sizes (insertAt S i x)) i) = sizes init
    rw [← hs,ih]

abbrev Policy (I K : Type*) := List (Step I K) → Option I

def follows (policy : Policy I K) : List (Step I K) → Prop
  | [] => True
  | (i,_)::p => follows policy p ∧ policy p=some i

def stops (policy : Policy I K) (p : List (Step I K)) : Prop :=
  follows policy p ∧ policy p=none

end Stratified
#print axioms Stratified.history_iff_run
#print axioms Stratified.run_start
