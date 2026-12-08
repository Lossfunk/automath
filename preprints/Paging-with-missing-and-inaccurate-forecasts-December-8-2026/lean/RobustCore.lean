import ExactPhase

open Finset
noncomputable section
namespace MixedPaging
open AutoMath.PassivePaging

/-- A reserve pays for each retry even if every present hint is wrong. -/
def robustCredit (c k quota r : ℕ) : Mode → ℝ
  | .uniform => 4*weight c r
  | .greedy a => 1+4*weight c k+((quota-a:ℕ):ℝ)

lemma robustCredit_nonneg (c k quota r : ℕ) (m : Mode) :
    0 ≤ robustCredit c k quota r m := by
  cases m <;> unfold robustCredit <;> have h := wt_nonneg c k <;> have hh := wt_nonneg c r <;> positivity

def robustCharge (c k quota r : ℕ) : Reason → ℝ
  | .clean => 2+4*weight c k+quota
  | .stale .uniform _ => if r<4*c then 1 else 0
  | .stale (.greedy _) _ => 0

def robustInitial (c k quota r : ℕ) : Reason → ℝ
  | .clean => 0
  | .stale m _ => robustCredit c k quota r m

def robustDebit (c k quota : ℕ) (S : Finset ℕ) (why : Reason) (pick : Option ℕ) : ℝ :=
  match (if usesGreedy quota why then pick else none) with
  | some q => 1+robustCredit c k quota q (.greedy (started why))
  | none => 1+av S (fun q=>robustCredit c k quota q .uniform)

theorem robust_local (c k quota r : ℕ) (H : Finset ℕ) (why : Reason) (pick : Option ℕ)
    (hc : 0<c) (hh : H.card≤c-1) (hk : r≤k) (hs : 0<(candidates r H).card) :
    robustDebit c k quota (candidates r H) why pick ≤
      robustInitial c k quota r why + robustCharge c k quota r why := by
  have hmean : av (candidates r H) (fun q=>robustCredit c k quota q .uniform) ≤ 4*weight c k := by
    rw [← av_const _ hs (4*weight c k)]
    apply av_mono
    intro q hq
    have h := wt_mono c ((mem_range.mp (mem_sdiff.mp hq).1).le.trans hk)
    simp [robustCredit]
    linarith
  cases why with
  | clean =>
    cases pick <;> simp [robustDebit,robustCharge,robustInitial,usesGreedy,robustCredit,started]
    · have h := wt_nonneg c k
      have hq : (0:ℝ)≤quota := by positivity
      change (1+av (candidates r H) (fun q=>robustCredit c k quota q .uniform)) ≤ _
      linarith
    · ring_nf
      exact le_refl _
  | stale mode bad =>
    cases mode with
    | uniform =>
      cases bad <;> simpa [robustDebit,robustCharge,robustInitial,usesGreedy,robustCredit,credit]
        using uniform_step c k r H hc hh hs
    | greedy a =>
      have hnon : (0:ℝ)≤((quota-a:ℕ):ℝ) := by positivity
      have hmain : 1+av (candidates r H) (fun q=>robustCredit c k quota q .uniform) ≤
        robustCredit c k quota r (.greedy a) := by
        simp [robustCredit] at *
        linarith
      cases bad with
      | false => simpa [robustDebit,usesGreedy,robustCharge,robustInitial] using hmain
      | true =>
        by_cases h : a+1<quota
        · cases pick with
          | none => simpa [robustDebit,usesGreedy,robustCharge,robustInitial,h] using hmain
          | some q =>
            have h' : (((quota-a:ℕ):ℝ))=(((quota-(a+1):ℕ):ℝ))+1 := by
              exact_mod_cast (show quota-a=quota-(a+1)+1 by omega)
            simp [robustDebit,robustCharge,robustInitial,usesGreedy,h,robustCredit,started]
            linarith
        · simpa [robustDebit,usesGreedy,robustCharge,robustInitial,h] using hmain

#print axioms robust_local
end MixedPaging
