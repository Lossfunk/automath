import StoppedTrace

noncomputable section
namespace Stratified
variable {I X K : Type*} [DecidableEq I] [DecidableEq X] [DecidableEq K]

def constantOneStep (g : Sensor I X K) : Prop :=
  ∀ i k S T, sizes S=sizes T →
    (histories g [(i,k)] S).card=(histories g [(i,k)] T).card

theorem one_step_count (g : Sensor I X K) (i : I) (k : K) (S : State I X) :
    (histories g [(i,k)] S).card=(lastChoices g S i k).card := by
  rw [histories,Finset.card_biUnion]
  · simp [histories]
  · intro x hx y hy h
    exact histories_disjoint g [] S i x y h

def someState (r : I→ℕ) (hr : ∃ S : State I X,sizes S=r) : State I X :=
  Classical.choose hr

def canonicalHist (g : Sensor I X K) (r : I→ℕ) (i : I) (k : K) : ℕ := by
  classical
  exact if hr : ∃ S : State I X,sizes S=r then (lastChoices g (someState r hr) i k).card else 0

theorem one_step_necessary (g : Sensor I X K) (h : constantOneStep g) :
    histogram g (canonicalHist g) := by
  intro S i k
  have he : ∃ T : State I X,sizes T=sizes S := ⟨S,rfl⟩
  rw [canonicalHist,dif_pos he]
  have hS : sizes (someState (sizes S) he)=sizes S := Classical.choose_spec he
  simpa only [one_step_count] using h i k S _ hS.symm

theorem histogram_iff_one_step (g : Sensor I X K) :
    (∃ w, histogram g w) ↔ constantOneStep g := by
  constructor
  · rintro ⟨w,hw⟩ i k S T h
    exact fixed_trace_uniform g w hw [(i,k)] S T h
  · intro h
    exact ⟨_,one_step_necessary g h⟩

theorem histogram_iff_all_steps (g : Sensor I X K) :
    (∃ w, histogram g w) ↔
      ∀ p S T, sizes S=sizes T →
        (histories g p S).card=(histories g p T).card := by
  constructor
  · rintro ⟨w,hw⟩ p S T h
    exact fixed_trace_uniform g w hw p S T h
  · intro h
    exact histogram_iff_one_step g |>.mpr (fun i k S T hsize => h [(i,k)] S T hsize)

end Stratified
#print axioms Stratified.histogram_iff_all_steps
