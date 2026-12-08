import Escrow
import MixedCore

open Finset
noncomputable section
namespace MixedPaging
open AutoMath.PassivePaging

/-- Availability and timestamps carried from the last request for the old page.
The special infinity value can be represented by a fixed number larger than
the horizon plus tolerance. No true rank or time is used to choose a victim. -/
abbrev Reports := ℕ → Option ℤ

def present (S : Finset ℕ) (P : Reports) : Finset ℕ :=
  S.filter (fun q => (P q).isSome)


/-- Witness of any deterministic tie-breaking implementation of max report. -/
structure Choice (S : Finset ℕ) (P : Reports) where
  page : Option ℕ
  chooses : ∀ q, page = some q →
    q∈S ∧ ∀ p∈S, ∀ h : ℤ, P p=some h → ∃ hq, P q=some hq ∧ h≤hq
  reports : page=none → ∀ p∈S, P p=none

/-- Given a surviving later good report, an early greedy choice cannot
come back in tolerance. Statement applies to any tie-breaking method. -/
theorem causal_early_return (S : Finset ℕ) (P : Reports) (G : Choice S P)
    (q p : ℕ) (hpage : G.page = some q) (hp : p∈S) (gp : ℤ)
    (hgood : P p = some gp) (r s w : ℤ)
    (hr : r<s-2*w) (hg : s-w≤gp) :
    ∃ hq, P q=some hq ∧ w<hq-r := by
  obtain ⟨hq, hqv, hqmax⟩ := (G.chooses q hpage).2 p hp gp hgood
  exact ⟨hq,hqv,early_greedy_is_wrong r s w hq gp hr hg hqmax⟩

theorem no_early_nohint (S H good : Finset ℕ) (P : Reports) (G : Choice S P)
    (hcard : H.card<good.card) (hs : ∀ p∈good, p∉H → p∈S)
    (hg : ∀ p∈good, ∃ t, P p=some t) : G.page ≠ none := by
  intro hnone
  obtain ⟨p,hpg,hph⟩ := surviving_candidate good H hcard
  obtain ⟨t,ht⟩ := hg p hpg
  have h := G.reports hnone p (hs p hpg hph)
  rw [ht] at h
  contradiction

/-- Future arrivals are not inputs: auditedBad is evaluated only at a
returning miss, comparing stored predicted time with current request. -/
inductive Reason
  | clean
  | stale (mode : Mode) (auditedBad : Bool)

def usesGreedy (quota : ℕ) : Reason → Bool
  | .clean => true
  | .stale (.greedy a) true => a+1 < quota
  | _ => false

def charges (c b r : ℕ) : Reason → ℝ
  | .clean => 2+4*weight c b
  | .stale .uniform _ => if r<4*c then 1 else 0
  | .stale (.greedy _) true => 5
  | .stale (.greedy _) false => 0

def initialCredit (c b r : ℕ) : Reason → ℝ
  | .clean => 0
  | .stale m _ => credit c b r m

def started (reason : Reason) : ℕ :=
  match reason with
  | .clean => 0
  | .stale (.greedy a) _ => a+1
  | .stale .uniform _ => 0

def debit (c b : ℕ) (S : Finset ℕ) (r : Reason) (pick : Option ℕ) (quota : ℕ) : ℝ :=
  match (if usesGreedy quota r then pick else none) with
  | some q => 1 + credit c b q (.greedy (started r))
  | none => 1 + av S (fun q => credit c b q .uniform)

/-- Local actual eviction cost plus inherited new hole credit. In uncapped
cases RankSafe is the only deferred semantic premise. It holds if a uniform
chain is already in use, a returned greedy victim is not early, and a
missing hint cannot be reported when a witness survives. -/
def RankSafe (b r quota : ℕ) : Reason → Option ℕ → Prop
  | .clean, none => r≤b
  | .stale (.greedy a) true, none => a+1<quota → r≤b
  | .stale (.greedy _) false, _ => r≤b
  | _, _ => True

theorem local_budget (c b r quota k : ℕ) (H : Finset ℕ) (reason : Reason)
    (pick : Option ℕ) (hc : 0<c) (hh : H.card≤c-1) (hr : r≤k)
    (hquota : weight c k≤(quota:ℝ)) (hs : 0<(candidates r H).card)
    (hl : RankSafe b r quota reason pick) :
    debit c b (candidates r H) reason pick quota ≤
      initialCredit c b r reason + charges c b r reason := by
  have havFun : ∀ B : ℝ, (∀ q∈candidates r H, credit c b q .uniform ≤ B) →
      av (candidates r H) (fun q=>credit c b q .uniform) ≤ B := by
    intro B h
    rw [← av_const _ hs B]
    exact av_mono _ _ _ h
  have hrank : ∀ q ∈ candidates r H, q≤r := fun q hq =>
    (mem_range.mp (mem_sdiff.mp hq).1).le
  cases reason with
  | clean =>
    cases pick with
    | some q =>
      simpa [debit,usesGreedy,started,initialCredit,charges] using (start_greedy c b q).le
    | none =>
      have h : r≤b := hl
      have h1 := havFun (4*weight c b) (fun q hq => by
        have hm := wt_mono c ((hrank q hq).trans h)
        simp [credit]
        linarith)
      simp [debit,usesGreedy,initialCredit,charges]
      linarith
  | stale mode e =>
    cases mode with
    | uniform =>
      cases e <;> simpa [debit,usesGreedy,initialCredit,charges] using uniform_step c b r H hc hh hs
    | greedy a =>
      cases e with
      | false =>
        have h : r≤b := by cases pick <;> exact hl
        have h1 := havFun (credit c b r (.greedy a)-1) (fun q hq => by
          have h' := switch_late c b r q a ((hrank q hq).trans h)
          linarith)
        simp [debit,usesGreedy,initialCredit,charges]
        linarith
      | true =>
        by_cases he : a+1<quota
        · cases pick with
          | some q =>
            simpa [debit,usesGreedy,started,initialCredit,charges,he] using escrow_retry c b r q a
          | none =>
            have h : r≤b := hl he
            have h1 := havFun (credit c b r (.greedy a)-1) (fun q hq => by
              have h' := switch_late c b r q a ((hrank q hq).trans h)
              linarith)
            simp [debit,usesGreedy,initialCredit,charges]
            linarith
        · have h0 : (quota:ℝ) ≤ (a:ℝ)+1 := by exact_mod_cast (show quota≤a+1 by omega)
          have h1 := havFun (credit c b r (.greedy a)+4) (fun q hq => by
            have he' := switch_capped c b k r q a ((hrank q hq).trans hr) (hquota.trans h0)
            linarith)
          simp [debit,usesGreedy,initialCredit,charges,he]
          linarith

#print axioms local_budget
#print axioms causal_early_return
end MixedPaging
