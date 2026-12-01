import ProfileDetermines
import TraceCharacterization

namespace Stratified
variable {I X K : Type*} [DecidableEq I] [DecidableEq X] [Fintype I] [DecidableEq K]

theorem WeightedRun.unweighted (g : Sensor I X K)
    {pop init S : State I X} {p xs a} (h : WeightedRun g pop init p xs S a) :
    Run g init p xs S := by
  induction h with
  | initial => exact Run.initial
  | draw _ i x hnew _ ih => exact ih.draw i x hnew

theorem exact_weighted_worlds (g : Sensor I X K) (pop : State I X) (r : I→ℕ)
    (policy : Policy I K) (p : List (Step I K)) (hp : stops policy p)
    (start : I→ℕ) (hstart : startingSizes p r=start)
    (z : Σ _ : State I X,List X) :
    z ∈ worlds g p (samples pop r) ↔
      sizes z.1=r ∧ stops policy p ∧ ∃ init, sizes init=start ∧
      WeightedRun g pop init p z.2 z.1 (pathMass pop p r) := by
  have he := worlds_exact g p (samples pop r) policy hp start
    (fun S hS => by rw [supported_samples pop r S hS,hstart]) z
  rw [he]
  constructor
  · rintro ⟨hs,hp',o,ho,hR⟩
    obtain ⟨hin,hsz⟩ := (mem_samples _ _ _).mp hs
    refine ⟨hsz,hp',o,ho,?_⟩
    rw [← hsz]
    exact run_weight g hR hin
  · rintro ⟨hr,hp',o,ho,hW⟩
    exact ⟨(mem_samples _ _ _).mpr ⟨hW.inside_ g,hr⟩,hp',o,ho,hW.unweighted g⟩

variable (B : BasisScheme I X) (A : State I X→State I X)
def traceMass (pop : State I X) (p : List (Step I Bool)) (r : I→ℕ) : ℚ :=
  massOf pop p (worlds B.updateSignal p (samples pop r))

def traceCountMass (pop : State I X) (p : List (Step I Bool)) (r a : I→ℕ) : ℚ :=
  massOf pop p ((worlds B.updateSignal p (samples pop r)).filter
    (fun z=>observed A pop z.1=a))

theorem stopped_profile_probability (pop : State I X) (p : List (Step I Bool)) (r a : I→ℕ)
    (d : (I→ℕ)→I→ℕ) (hd : B.sized d) :
    traceCountMass B A pop p r a * ((samples pop r).card : ℚ) =
      (freq A pop r a : ℚ) * traceMass B pop p r :=
  probability_ancillary B.updateSignal _ (B.update_histogram d hd) pop p r
    (fun z=>observed A pop z=a)

/-- Exact selective distribution transfer: algorithms may use different policies,
different populations, and different decisions. If the stratum sizes and the
deterministic basis-size profile agree, then at the same final sample sizes all
positive-mass stopped traces give the same law of unseen accepted counts. The
cross-multiplied equation also covers impossible traces without dividing. -/
theorem selective_profile_transfer
    (C : BasisScheme I X) (D : State I X→State I X)
    (hB : projective B A) (hC : projective C D) (pop pop' : State I X)
    (hpop : sizes pop=sizes pop') (d : (I→ℕ)→I→ℕ) (hd : B.sized d) (hd' : C.sized d)
    (p p' : List (Step I Bool)) (r a : I→ℕ) (hpossible : (samples pop r).card≠0) :
    traceCountMass B A pop p r a * traceMass C pop' p' r =
      traceCountMass C D pop' p' r a * traceMass B pop p r := by
  have hc : (samples pop r).card=(samples pop' r).card := by
    rw [samples_count,samples_count]
    apply Finset.prod_congr rfl
    intro i hi
    rw [show (pop i).card=(pop' i).card from congrFun hpop i]
  have hf := same_profile_same_law B C A D hB hC pop pop' hpop r d hd hd' a
  have hl := stopped_profile_probability B A pop p r a d hd
  have hr := stopped_profile_probability C D pop' p' r a d hd'
  rw [← hc,← hf] at hr
  apply mul_right_cancel₀ (show ((samples pop r).card:ℚ)≠0 by exact_mod_cast hpossible)
  calc
    _ = (traceCountMass B A pop p r a * ((samples pop r).card : ℚ)) *
          traceMass C pop' p' r := by ring
    _ = (traceCountMass C D pop' p' r a * ((samples pop r).card : ℚ)) *
          traceMass B pop p r := by rw [hl,hr]; ring
    _ = _ := by ring

end Stratified
#print axioms Stratified.exact_weighted_worlds
#print axioms Stratified.stopped_profile_probability
#print axioms Stratified.selective_profile_transfer
