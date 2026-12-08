import Phase

open Finset
open scoped BigOperators
noncomputable section
namespace MixedPaging
open AutoMath.PassivePaging

inductive Mode
  | greedy (errors : ℕ)
  | uniform
  deriving DecidableEq

def credit (c b : ℕ) (rank : ℕ) (mode : Mode) : ℝ :=
  match mode with
  | .greedy errors => 1 + 4*weight c b + 4*(errors:ℝ)
  | .uniform => 4*weight c rank

lemma credit_nonneg (c b r : ℕ) (m : Mode) : 0 ≤ credit c b r m := by
  cases m <;> unfold credit <;> have h := wt_nonneg c b <;> have h' := wt_nonneg c r <;> positivity

lemma start_greedy (c b q : ℕ) :
    1+credit c b q (.greedy 0) = 2+4*weight c b := by simp [credit]; ring

lemma escrow_retry (c b r q a : ℕ) :
    1 + credit c b q (.greedy (a+1)) ≤ credit c b r (.greedy a) + 5 := by
  simp [credit,Nat.cast_add]
  linarith

lemma switch_late (c b r q a : ℕ) (h : q≤b) :
    1+credit c b q .uniform ≤ credit c b r (.greedy a) := by
  have h₁ := wt_mono c h
  have h₂ : 0 ≤ (a:ℝ) := by positivity
  simp [credit]
  linarith

lemma switch_capped (c b k r q a : ℕ) (hq : q≤k)
    (h : weight c k≤(a:ℝ)+1) :
    1+credit c b q .uniform ≤ credit c b r (.greedy a)+5 := by
  have h₁ := wt_mono c hq
  have h₂ := wt_nonneg c b
  simp [credit]
  linarith

lemma uniform_step (c b r : ℕ) (H : Finset ℕ) (hc : 0<c)
    (hcard : H.card≤c-1) (hpos : 0<(candidates r H).card) :
    1+av (candidates r H) (fun q=>credit c b q .uniform) ≤
      credit c b r .uniform + (if r<4*c then 1 else 0) := by
  simp only [credit]
  rw [av_mul]
  by_cases hr : 4*c≤r
  · simp only [if_neg (Nat.not_lt.mpr hr),add_zero]
    have h := stale_candidate_avg hc hr (show H.card≤c by omega)
    change av (candidates r H) (weight c)+1/4 ≤weight c r at h
    linarith
  · simp only [if_pos (show r<4*c by omega)]
    have h := plain_candidate_avg (c := c) hpos
    change av (candidates r H) (weight c)≤weight c r at h
    linarith

#print axioms uniform_step
#print axioms switch_capped
end MixedPaging
