import Telescope

open Finset
noncomputable section
namespace MixedPaging
open AutoMath.PassivePaging

structure Tape where
  report : Reports
  choose : ∀ S : Finset ℕ, Choice S report
  /-- At a returning old first-use, compare stored report to current time.
  No predictive verdict is used for an old page before that page returns. -/
  bad : ℕ → Bool

def move (T : Tape) (tick : Step) (r : ℕ)
    (H : Finset ℕ) (M : ℕ → Mode) :
      Option (Finset ℕ × Reason × ℕ) :=
  match tick with
  | .clean => some (H, .clean, r)
  | .old =>
    let q := r-1
    if q∈H then some (H.erase q, .stale (M q) (T.bad q), q)
    else none

/-- Marked first occurrences are the only events with cache decisions.
Each greedy audit occurs only when its evicted page is demanded. -/
def exactPhase (T : Tape) (quota : ℕ) : List Step → ℕ → Finset ℕ → (ℕ → Mode) → ℝ
  | [], _, _, _ => 0
  | s::xs, r, H, M =>
    match move T s r H M with
    | none => exactPhase T quota xs (r-1) H M
    | some (H', why, r') =>
      let S := candidates r' H'
      let guess := if usesGreedy quota why then (T.choose S).page else none
      match guess with
      | some q => 1+exactPhase T quota xs r' (insert q H') (put M q (.greedy (started why)))
      | none => 1+av S (fun q => exactPhase T quota xs r' (insert q H') (put M q .uniform))

def validTape (T : Tape) (b c k : ℕ) : Prop :=
  (∀ r > b, r ≤ k → ∀ H : Finset ℕ, H.card<c → (T.choose (candidates r H)).page ≠ none) ∧
  (∀ r : ℕ, r ≤ k → ∀ H : Finset ℕ, H.card<c → ∀ q ≥ b,
    (T.choose (candidates r H)).page=some q → T.bad q=true)

def badLeft (T : Tape) (r : ℕ) : ℕ := ((range r).filter (fun q => T.bad q)).card

lemma badLeft_step (T : Tape) (r : ℕ) :
    badLeft T (r+1) = badLeft T r + (if T.bad r then 1 else 0) := by
  rw [badLeft,range_succ,filter_insert]
  split <;> simp_all [badLeft]

def phaseBudget (T : Tape) (b c : ℕ) (xs : List Step) (r : ℕ)
    (H : Finset ℕ) (M : ℕ → Mode) : ℝ :=
  (nClean xs:ℝ)*(2+4*weight c b)+ (min r (4*c):ℕ) + 5*(badLeft T r:ℝ) + holesCredit c b H M

def reachable (T : Tape) (b c k : ℕ) (xs : List Step) (r : ℕ)
    (H : Finset ℕ) (M : ℕ → Mode) : Prop :=
  r ≤ k ∧ nOld xs+c≤r ∧ H.card+nClean xs≤c ∧ H⊆range r ∧
    ∀ q∈H, ∀ a, M q = .greedy a → q≥b → T.bad q=true

lemma exactPhase_nil (T : Tape) (quota b c r : ℕ) (H : Finset ℕ) (M : ℕ → Mode) :
    exactPhase T quota [] r H M ≤ phaseBudget T b c [] r H M := by
  have h : 0 ≤ holesCredit c b H M := sum_nonneg fun q _ => credit_nonneg c b q (M q)
  simp [exactPhase,phaseBudget,nClean]
  positivity

theorem pick_legal (T : Tape) (S : Finset ℕ) (q : ℕ)
    (h : (T.choose S).page=some q) : q∈S := ((T.choose S).chooses q h).1

theorem rankSafe_clean (T : Tape) (b c k r quota : ℕ) (H : Finset ℕ)
    (hT : validTape T b c k) (hr : r≤k) (hH : H.card<c) :
    RankSafe b r quota .clean (T.choose (candidates r H)).page := by
  cases he : (T.choose (candidates r H)).page with
  | some _ => trivial
  | none => exact le_of_not_gt (fun h => hT.1 r h hr H hH he)

theorem rankSafe_old (T : Tape) (b c k quota r : ℕ) (H : Finset ℕ) (M : ℕ → Mode)
    (hT : validTape T b c k) (hr : r≤k) (hH : H.card<c)
    (hbad : ∀ a, M r = .greedy a → r≥b → T.bad r=true) :
    RankSafe b r quota (.stale (M r) (T.bad r)) (T.choose (candidates r H)).page := by
  cases hm : M r with
  | uniform => cases T.bad r <;> cases (T.choose (candidates r H)).page <;> trivial
  | greedy a =>
    cases hib : T.bad r with
    | false =>
      have hh : r≤b := by
        by_contra! hh
        have h := hbad a hm (by omega)
        rw [hib] at h
        contradiction
      cases (T.choose (candidates r H)).page <;> exact hh
    | true =>
      cases hp : (T.choose (candidates r H)).page with
      | some _ => trivial
      | none =>
        intro _
        exact le_of_not_gt (fun hh => hT.1 r hh hr H hH hp)


lemma successor_valid (T : Tape) (b c k r : ℕ) (xs : List Step)
    (H : Finset ℕ) (M : ℕ → Mode) (q : ℕ) (m : Mode)
    (hr : r≤k) (hold : nOld xs+c≤r) (hcard : H.card+1+nClean xs≤c)
    (hH : H⊆range r)
    (hprev : ∀ j∈H, ∀ a, M j=.greedy a → j≥b → T.bad j=true)
    (hq : q∈candidates r H)
    (hnew : ∀ a, m=.greedy a → q≥b → T.bad q=true) :
    reachable T b c k xs r (insert q H) (put M q m) := by
  have hm := mem_sdiff.mp hq
  refine ⟨hr,hold,?_,insert_subset hm.1 hH,?_⟩
  · rwa [card_insert_of_not_mem hm.2]
  · intro j hj a he hge
    rcases mem_insert.mp hj with h | h
    · subst j
      exact hnew a (by simpa [put] using he) hge
    · have hne : j≠q := fun e => hm.2 (e ▸ h)
      exact hprev j h a (by simpa [put,hne] using he) hge

def phaseBase (T : Tape) (b c : ℕ) (xs : List Step) (r : ℕ) : ℝ :=
  (nClean xs:ℝ)*(2+4*weight c b)+ (min r (4*c):ℕ) + 5*(badLeft T r:ℝ)

lemma branch_spend (T : Tape) (b c k quota r : ℕ) (xs : List Step)
    (H : Finset ℕ) (M : ℕ → Mode) (why : Reason)
    (hr : r≤k) (hold : nOld xs+c≤r) (hcard : H.card+1+nClean xs≤c)
    (hH : H⊆range r) (hc : 0<c)
    (hprev : ∀ j∈H, ∀ a, M j=.greedy a → j≥b → T.bad j=true)
    (hT : validTape T b c k) (hquota : weight c k≤(quota:ℝ))
    (hsafe : RankSafe b r quota why (T.choose (candidates r H)).page)
    (ih : ∀ j Q N, reachable T b c k xs j Q N →
      exactPhase T quota xs j Q N ≤ phaseBudget T b c xs j Q N) :
    (match (if usesGreedy quota why then (T.choose (candidates r H)).page else none) with
      | some q => 1+exactPhase T quota xs r (insert q H) (put M q (.greedy (started why)))
      | none => 1+av (candidates r H) (fun q => exactPhase T quota xs r (insert q H) (put M q .uniform)))
      ≤ phaseBase T b c xs r + holesCredit c b H M + (initialCredit c b r why + charges c b r why) := by
  let S := candidates r H
  have hs : 0<S.card := candidates_pos (c:=c-1) (by omega) (by omega)
  have hbudget := local_budget c b r quota k H why (T.choose S).page hc (by omega) hr hquota hs hsafe
  let B := phaseBase T b c xs r + holesCredit c b H M
  have hbnd : ∀ q∈S, ∀ m,
      (∀ a, m=.greedy a → q≥b → T.bad q=true) →
        exactPhase T quota xs r (insert q H) (put M q m) ≤ B+credit c b q m := by
    intro q hq m hnew
    have h := ih _ _ _ (successor_valid T b c k r xs H M q m hr hold hcard hH hprev hq hnew)
    unfold phaseBudget at h
    rw [holesCredit_put c b H M q m (mem_sdiff.mp hq).2] at h
    dsimp [B,phaseBase]
    linarith
  change (match (if usesGreedy quota why then (T.choose S).page else none) with
      | some q => 1+exactPhase T quota xs r (insert q H) (put M q (.greedy (started why)))
      | none => 1+av S (fun q => exactPhase T quota xs r (insert q H) (put M q .uniform)))
      ≤ B + _
  change debit c b S why (T.choose S).page quota ≤ _ at hbudget
  unfold debit at hbudget
  cases hguess : (if usesGreedy quota why then (T.choose S).page else none) with
  | none =>
    simp only [hguess] at hbudget ⊢
    have ha : av S (fun q => exactPhase T quota xs r (insert q H) (put M q .uniform)) ≤
        B+av S (fun q => credit c b q .uniform) := by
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


theorem fixed_tape_paging (T : Tape) (b c k quota : ℕ)
    (hT : validTape T b c k) (hc : 0<c) (hq : weight c k≤(quota:ℝ))
    (xs : List Step) (r : ℕ) (H : Finset ℕ) (M : ℕ → Mode)
    (hs : reachable T b c k xs r H M) :
    exactPhase T quota xs r H M ≤ phaseBudget T b c xs r H M := by
  induction xs generalizing r H M with
  | nil => exact exactPhase_nil T quota b c r H M
  | cons a xs ih =>
    obtain ⟨hk,hold,hcount,hH,hbad⟩ := hs
    cases a with
    | clean =>
      simp only [nClean,nOld] at hcount hold
      have hcard : H.card+1+nClean xs≤c := by omega
      have hsafe : RankSafe b r quota .clean (T.choose (candidates r H)).page :=
        rankSafe_clean T b c k r quota H hT hk (by omega)
      have ht := branch_spend T b c k quota r xs H M .clean hk hold hcard hH hc hbad hT hq hsafe ih
      simp only [exactPhase,move]
      apply ht.trans
      simp only [phaseBase,phaseBudget,initialCredit,charges,nClean,Nat.cast_add,Nat.cast_one]
      ring_nf
      exact le_refl _
    | old =>
      have hrpos : 0<r := by simp [nOld] at hold; omega
      have hOld : nOld xs+c≤r-1 := by simp [nOld] at hold; omega
      simp only [nClean] at hcount
      let j := r-1
      have hjr : r=j+1 := by dsimp [j]; omega
      have hcnt := badLeft_step T j
      rw [← hjr] at hcnt
      have hmn : ((min j (4*c):ℕ):ℝ)≤(min r (4*c):ℕ) := by
        exact_mod_cast min_le_min_right (4*c) (show j≤r by dsimp [j]; omega)
      have hcast : (badLeft T r:ℝ) = (badLeft T j:ℝ) + (if T.bad j then 1 else 0) := by
        rw [hcnt, Nat.cast_add]
        congr 1
        split <;> norm_num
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
        ≤ phaseBudget T b c (.old::xs) r H M
      by_cases hh : j∈H
      · simp only [if_pos hh]
        have hcr := card_erase_add_one hh
        have hHr : H.erase j⊆range j := old_restrict hH
        have hnext : ∀ q∈H.erase j, ∀ a, M q=.greedy a → q≥b → T.bad q=true :=
          fun q h => hbad q (mem_erase.mp h).2
        have hsafe := rankSafe_old T b c k quota j (H.erase j) M hT hrs (by omega) (hbad j hh)
        have ht := branch_spend T b c k quota j xs (H.erase j) M (.stale (M j) (T.bad j))
          hrs hOld (by omega) hHr hc hnext hT hq hsafe ih
        apply ht.trans
        rw [holesCredit_erase c b H M j hh]
        simp only [phaseBase,phaseBudget,nClean,initialCredit]
        have hl : (if j<4*c then 1 else (0:ℝ)) ≤ ((min r (4*c):ℕ):ℝ) - ((min j (4*c):ℕ):ℝ) := by
          split
          · have hw := low_budget (c:=c) hrpos (show r-1 < 4*c by assumption)
            have hw' : ((min r (4*c):ℕ):ℝ) = ((min j (4*c):ℕ):ℝ) + 1 := by exact_mod_cast hw
            linarith
          · linarith
        cases he : M j <;> cases hb : T.bad j <;>
          simp only [he,hb,charges,Bool.false_eq_true,if_false,if_true] at hcast ⊢ <;> linarith
      · simp only [if_neg hh]
        have hHr : H⊆range j := by
          have h0 : H.erase j⊆range j := old_restrict hH
          rwa [erase_eq_of_not_mem hh] at h0
        have ht := ih j H M ⟨hrs,hOld,hcount,hHr,hbad⟩
        apply ht.trans
        simp only [phaseBudget,nClean]
        have hnon : 0 ≤ (if T.bad j then 1 else (0:ℝ)) := by split <;> norm_num
        linarith

theorem clean_start_fixed_tape (T : Tape) (b c k quota : ℕ) (xs : List Step)
    (M : ℕ → Mode) (hT : validTape T b c k) (hc : 0<c) (hq : weight c k≤(quota:ℝ))
    (hclean : nClean xs=c) (hold : nOld xs+c≤k) :
    exactPhase T quota xs k ∅ M ≤
      (c:ℝ)*(6+4*weight c b)+5*(badLeft T k:ℝ) := by
  have h := fixed_tape_paging T b c k quota hT hc hq xs k ∅ M
    ⟨le_rfl, hold, by simp [hclean], empty_subset _, by simp⟩
  simp only [phaseBudget,holesCredit,hclean,sum_empty,add_zero] at h
  have hh : ((min k (4*c):ℕ):ℝ) ≤ 4*(c:ℝ) := by exact_mod_cast min_le_right k (4*c)
  linarith


/-- Deterministic cutoff certificate: enough low-rank reported witnesses,
and every high-rank report large enough to beat one is out of tolerance. -/
theorem validTape_of_suffix (T : Tape) (b c k : ℕ) (G : Finset ℕ) (L : ℤ)
    (hc : c≤G.card) (hrank : G⊆range b)
    (hg : ∀ p∈G, ∃ t, T.report p=some t ∧ L≤t)
    (hbad : ∀ q≥b, q<k → ∀ t, T.report q=some t → L≤t → T.bad q=true) :
    validTape T b c k := by
  refine ⟨?_,?_⟩
  · intro r hr _ H hh
    apply no_early_nohint (candidates r H) H G T.report (T.choose _)
      (by omega) _ (fun p hp => (hg p hp).imp (fun _ h=>h.1))
    intro p hp hph
    exact mem_sdiff.mpr ⟨mem_range.mpr ((mem_range.mp (hrank hp)).trans hr),hph⟩
  · intro r hkr H hh q hq he
    have hqmem := pick_legal T (candidates r H) q he
    have hr : b<r := hq.trans_lt (mem_range.mp (mem_sdiff.mp hqmem).1)
    obtain ⟨p,hpg,hph⟩ := surviving_candidate G H (by omega)
    have hp : p ∈ candidates r H :=
      mem_sdiff.mpr ⟨mem_range.mpr ((mem_range.mp (hrank hpg)).trans hr),hph⟩
    obtain ⟨t,ht,hL⟩ := hg p hpg
    obtain ⟨u,hu,htu⟩ := ((T.choose (candidates r H)).chooses q he).2 p hp t ht
    exact hbad q hq ((mem_range.mp (mem_sdiff.mp hqmem).1).trans_le hkr) u hu (hL.trans htu)

theorem validTape_of_trivial (T : Tape) (k c : ℕ) :
    validTape T k c k := by
  constructor
  · intro r hr hk
    omega
  · intro r hr H _ q hq h
    have hh := mem_range.mp (mem_sdiff.mp (pick_legal T (candidates r H) q h)).1
    omega

#print axioms validTape_of_suffix

#print axioms fixed_tape_paging
#print axioms clean_start_fixed_tape

#print axioms branch_spend

#print axioms rankSafe_clean
#print axioms rankSafe_old
end MixedPaging
