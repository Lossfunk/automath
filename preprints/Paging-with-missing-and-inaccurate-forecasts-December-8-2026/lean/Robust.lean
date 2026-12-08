
import RobustCore
open Finset
noncomputable section
namespace MixedPaging
open AutoMath.PassivePaging

def robustHoles (c k quota : ℕ) (H : Finset ℕ) (M : ℕ → Mode) : ℝ :=
  ∑ q∈H, robustCredit c k quota q (M q)

lemma robustHoles_put (c k quota : ℕ) (H : Finset ℕ) (M : ℕ → Mode)
    (x : ℕ) (m : Mode) (hx : x∉H) :
    robustHoles c k quota (insert x H) (put M x m) =
      robustHoles c k quota H M + robustCredit c k quota x m := by
  simp only [robustHoles,sum_insert hx,put,if_pos]
  rw [add_comm]
  congr 1
  exact sum_congr rfl (fun y hy=>by
    have h : y≠x := fun h=>hx (h ▸ hy)
    simp [h])

lemma robustHoles_erase (c k quota : ℕ) (H : Finset ℕ) (M : ℕ → Mode)
    (x : ℕ) (hx : x∈H) :
    robustHoles c k quota (H.erase x) M =
      robustHoles c k quota H M - robustCredit c k quota x (M x) := by
  have hh := sum_erase_add H (fun q=>robustCredit c k quota q (M q)) hx
  unfold robustHoles
  linarith

def robustBase (c k quota : ℕ) (xs : List Step) (r : ℕ) : ℝ :=
  (nClean xs:ℝ)*(2+4*weight c k+quota)+ (min r (4*c):ℕ)

def robustBudget (c k quota : ℕ) (xs : List Step) (r : ℕ) (H : Finset ℕ) (M : ℕ→Mode) : ℝ :=
  robustBase c k quota xs r+robustHoles c k quota H M

lemma robust_nil (T : Tape) (quota k c r : ℕ) (H : Finset ℕ) (M : ℕ→Mode) :
    exactPhase T quota [] r H M ≤ robustBudget c k quota [] r H M := by
  have h : 0 ≤ robustHoles c k quota H M :=
    sum_nonneg (fun q _=>robustCredit_nonneg c k quota q (M q))
  simp only [exactPhase,robustBudget,robustBase,nClean,Nat.cast_zero,zero_mul,zero_add]
  positivity
lemma robust_branch_spend (T : Tape) (b c k quota r : ℕ) (xs : List Step)
    (H : Finset ℕ) (M : ℕ → Mode) (why : Reason)
    (hr : r≤k) (hold : nOld xs+c≤r) (hcard : H.card+1+nClean xs≤c)
    (hH : H⊆range r) (hc : 0<c)
    (hprev : ∀ j∈H, ∀ a, M j=.greedy a → j≥b → T.bad j=true)
    (hT : validTape T b c k) (hquota : weight c k≤(quota:ℝ))
    (hsafe : RankSafe b r quota why (T.choose (candidates r H)).page)
    (ih : ∀ j Q N, reachable T b c k xs j Q N →
      exactPhase T quota xs j Q N ≤ robustBudget c k quota xs j Q N) :
    (match (if usesGreedy quota why then (T.choose (candidates r H)).page else none) with
      | some q => 1+exactPhase T quota xs r (insert q H) (put M q (.greedy (started why)))
      | none => 1+av (candidates r H) (fun q => exactPhase T quota xs r (insert q H) (put M q .uniform)))
      ≤ robustBase c k quota xs r + robustHoles c k quota H M + (robustInitial c k quota r why + robustCharge c k quota r why) := by
  let S := candidates r H
  have hs : 0<S.card := candidates_pos (c:=c-1) (by omega) (by omega)
  have hbudget := robust_local c k quota r H why (T.choose S).page hc (by omega) hr hs
  let B := robustBase c k quota xs r + robustHoles c k quota H M
  have hbnd : ∀ q∈S, ∀ m,
      (∀ a, m=.greedy a → q≥b → T.bad q=true) →
        exactPhase T quota xs r (insert q H) (put M q m) ≤ B+robustCredit c k quota q m := by
    intro q hq m hnew
    have h := ih _ _ _ (successor_valid T b c k r xs H M q m hr hold hcard hH hprev hq hnew)
    unfold robustBudget at h
    rw [robustHoles_put c k quota H M q m (mem_sdiff.mp hq).2] at h
    dsimp [B]
    rw [add_assoc]
    exact h
  change (match (if usesGreedy quota why then (T.choose S).page else none) with
      | some q => 1+exactPhase T quota xs r (insert q H) (put M q (.greedy (started why)))
      | none => 1+av S (fun q => exactPhase T quota xs r (insert q H) (put M q .uniform)))
      ≤ B + _
  change robustDebit c k quota S why (T.choose S).page ≤ _ at hbudget
  unfold robustDebit at hbudget
  cases hguess : (if usesGreedy quota why then (T.choose S).page else none) with
  | none =>
    simp only [hguess] at hbudget ⊢
    have ha : av S (fun q => exactPhase T quota xs r (insert q H) (put M q .uniform)) ≤
        B+av S (fun q => robustCredit c k quota q .uniform) := by
      rw [← av_const S hs B, ← av_add]
      exact av_mono S _ _ (fun q hq => hbnd q hq .uniform (by simp))
    exact (add_le_add_left ha 1).trans (by rw [← add_assoc, add_comm 1 B, add_assoc]; exact add_le_add_left hbudget B)
  | some q =>
    simp only [hguess] at hbudget ⊢
    have hq : (T.choose S).page=some q := by
      split at hguess
      · exact hguess
      · contradiction
    have h := hbnd q (pick_legal T S q hq) (.greedy (started why))
      (fun _ _ hge => hT.2 r hr H (by omega) q hge hq)
    exact (add_le_add_left h 1).trans (by rw [← add_assoc, add_comm 1 B, add_assoc]; exact add_le_add_left hbudget B)


theorem robust_tape_paging (T : Tape) (b c k quota : ℕ)
    (hT : validTape T b c k) (hc : 0<c) (hq : weight c k≤(quota:ℝ))
    (xs : List Step) (r : ℕ) (H : Finset ℕ) (M : ℕ → Mode)
    (hs : reachable T b c k xs r H M) :
    exactPhase T quota xs r H M ≤ robustBudget c k quota xs r H M := by
  induction xs generalizing r H M with
  | nil => exact robust_nil T quota k c r H M
  | cons a xs ih =>
    obtain ⟨hk,hold,hcount,hH,hbad⟩ := hs
    cases a with
    | clean =>
      simp only [nClean,nOld] at hcount hold
      have hcard : H.card+1+nClean xs≤c := by omega
      have hsafe : RankSafe b r quota .clean (T.choose (candidates r H)).page :=
        rankSafe_clean T b c k r quota H hT hk (by omega)
      have ht := robust_branch_spend T b c k quota r xs H M .clean hk hold hcard hH hc hbad hT hq hsafe ih
      simp only [exactPhase,move]
      apply ht.trans
      simp only [robustBase,robustBudget,robustInitial,robustCharge,nClean,Nat.cast_add,Nat.cast_one]
      ring_nf
      exact le_refl _
    | old =>
      have hrpos : 0<r := by simp [nOld] at hold; omega
      have hOld : nOld xs+c≤r-1 := by simp [nOld] at hold; omega
      simp only [nClean] at hcount
      let j := r-1
      have hjr : r=j+1 := by dsimp [j]; omega
      have hmn : ((min j (4*c):ℕ):ℝ)≤(min r (4*c):ℕ) := by
        exact_mod_cast min_le_min_right (4*c) (show j≤r by dsimp [j]; omega)
      have hrs : j≤k := by dsimp [j]; omega
      simp only [exactPhase,move]
      change (match (if j∈H then some (H.erase j, .stale (M j) (T.bad j), j) else none :
        Option (Finset ℕ × Reason × ℕ)) with
        | none => exactPhase T quota xs j H M
        | some (H',why,r') =>
          let S := candidates r' H'
          match (if usesGreedy quota why then (T.choose S).page else none) with
          | some q => 1+exactPhase T quota xs r' (insert q H') (put M q (.greedy (started why)))
          | none => 1+av S (fun q => exactPhase T quota xs r' (insert q H') (put M q .uniform)))
        ≤ robustBudget c k quota (.old::xs) r H M
      by_cases hh : j∈H
      · simp only [if_pos hh]
        have hcr := card_erase_add_one hh
        have hHr : H.erase j⊆range j := old_restrict hH
        have hnext : ∀ q∈H.erase j, ∀ a, M q=.greedy a → q≥b → T.bad q=true :=
          fun q h => hbad q (mem_erase.mp h).2
        have hsafe := rankSafe_old T b c k quota j (H.erase j) M hT hrs (by omega) (hbad j hh)
        have ht := robust_branch_spend T b c k quota j xs (H.erase j) M (.stale (M j) (T.bad j))
          hrs hOld (by omega) hHr hc hnext hT hq hsafe ih
        apply ht.trans
        rw [robustHoles_erase c k quota H M j hh]
        simp only [robustBase,robustBudget,nClean,robustInitial]
        have hl : (if j<4*c then 1 else (0:ℝ)) ≤ ((min r (4*c):ℕ):ℝ) - ((min j (4*c):ℕ):ℝ) := by
          split
          · have hw := low_budget (c:=c) hrpos (show r-1 < 4*c by assumption)
            have hw' : ((min r (4*c):ℕ):ℝ) = ((min j (4*c):ℕ):ℝ) + 1 := by exact_mod_cast hw
            linarith
          · linarith
        cases he : M j <;> cases hb : T.bad j <;>
          simp only [he,hb,robustCharge,Bool.false_eq_true,if_false,if_true] <;> linarith
      · simp only [if_neg hh]
        have hHr : H⊆range j := by
          have h0 : H.erase j⊆range j := old_restrict hH
          rwa [erase_eq_of_not_mem hh] at h0
        have ht := ih j H M ⟨hrs,hOld,hcount,hHr,hbad⟩
        apply ht.trans
        simp only [robustBudget,robustBase,nClean]
        linarith


/-- Same policy, with no probabilistic or accuracy assumptions on the forecasts. -/
theorem robust_phase (T : Tape) (c k quota : ℕ) (xs : List Step)
    (M : ℕ→Mode) (hc : 0<c) (hq : weight c k≤(quota:ℝ))
    (hclean : nClean xs=c) (hold : nOld xs+c≤k) :
    exactPhase T quota xs k ∅ M ≤ (c:ℝ)*(6+4*weight c k+quota) := by
  have h := robust_tape_paging T k c k quota (validTape_of_trivial T k c) hc hq xs k ∅ M
    ⟨le_rfl,hold,by simp [hclean],empty_subset _,by simp⟩
  simp only [robustBudget,robustBase,robustHoles,hclean,sum_empty,add_zero] at h
  have hh : ((min k (4*c):ℕ):ℝ) ≤ 4*(c:ℝ) := by exact_mod_cast min_le_right k (4*c)
  linarith
#print axioms robust_phase
end MixedPaging
