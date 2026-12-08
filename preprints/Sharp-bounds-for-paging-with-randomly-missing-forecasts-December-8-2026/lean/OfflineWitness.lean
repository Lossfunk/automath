import Offline

open Finset
open scoped BigOperators
namespace AutoMath.PassivePaging

-- Offline witness moves are ordinary paging: the requested page must be
-- resident afterwards as well as forbidding every unrequested insertion.
inductive StrictRun (k : ℕ) : Finset ℕ → List ℕ → Finset ℕ → ℕ → Prop where
  | nil {H} (hcap : H.card=k) : StrictRun k H [] H 0
  | cons {S T U a xs c} (hcap : S.card=k) (hno : T⊆insert a S) (hreq : a∈T)
      (hlook : StrictRun k T xs U c) :
      StrictRun k S (a::xs) U (c+(if a∈S then 0 else 1))

def gap (W S : Finset ℕ) := (W\S).card

def outsideCount (W : Finset ℕ) : List ℕ → ℕ
  | [] => 0
  | a::xs => outsideCount W xs+(if a∈W then 0 else 1)

lemma swap_full {S : Finset ℕ} {a b : ℕ} (ha : a∉S) (hb : b∈S) :
    (insert a (S.erase b)).card=S.card := by
  rw [card_insert_of_not_mem (fun hn=>ha (mem_erase.mp hn).2),card_erase_add_one hb]

lemma choose_desired_victim {W S : Finset ℕ} {a : ℕ} (hcard : W.card=S.card)
    (ha : a∈W) (hm : a∉S) : ∃ b∈S,b∉W := by
  by_contra! h
  have he : S=W := eq_of_subset_of_card_le h hcard.le
  exact hm (he.symm ▸ ha)

lemma gap_preferred {W S : Finset ℕ} {a b : ℕ} (ha : a∈W) (hm : a∉S) (hb : b∉W) :
    gap W (insert a (S.erase b))+1=gap W S := by
  have he : W\(insert a (S.erase b))=(W\S).erase a := by
    ext q
    simp only [mem_sdiff,mem_insert,mem_erase]
    by_cases hq : q=b
    · subst q; simp [hb]
    · tauto
  unfold gap
  rw [he,card_erase_add_one (mem_sdiff.mpr ⟨ha,hm⟩)]

lemma gap_omitted {W S : Finset ℕ} {a b : ℕ} :
    gap W (insert a (S.erase b))≤gap W S+1 := by
  have he : W\(insert a (S.erase b))⊆insert b (W\S) := by
    intro q hq
    rw [mem_sdiff] at hq
    rw [mem_insert]
    by_cases h : q=b
    · exact Or.inl h
    · refine Or.inr (mem_sdiff.mpr ⟨hq.1,?_⟩)
      intro hj
      exact hq.2 (mem_insert.mpr (Or.inr (mem_erase.mpr ⟨h,hj⟩)))
  exact (card_le_card he).trans (card_insert_le _ _)

theorem budgeted_offline_run (k : ℕ) (hk : 0<k) (W S : Finset ℕ) (hW : W.card=k) (hS : S.card=k)
    (xs : List ℕ) :
    ∃ U cost, StrictRun k S xs U cost ∧ U.card=k ∧
      cost+gap W U≤gap W S+2*outsideCount W xs ∧
      (outsideCount W xs=0 → (S∪xs.toFinset)∩W⊆U) := by
  induction xs generalizing S with
  | nil =>
    refine ⟨S,0,StrictRun.nil hS,hS,by simp [outsideCount],fun _=>?_⟩
    simpa using inter_subset_left (s₁:=S) (s₂:=W)
  | cons a xs ih =>
    by_cases hh : a∈S
    · obtain ⟨U,c,hr,hUc,hbudget,hsub⟩ := ih S hS
      refine ⟨U,c,?_,hUc,?_,?_⟩
      · have hr' := StrictRun.cons hS (subset_insert a S) hh hr
        simpa [hh] using hr'
      · simp only [outsideCount]
        split_ifs <;> omega
      · intro hz
        have hzs : outsideCount W xs=0 := by simp only [outsideCount] at hz; omega
        apply (show (S∪(a::xs).toFinset)∩W⊆(S∪xs.toFinset)∩W by
          intro i hi
          simp only [List.toFinset_cons,mem_inter,mem_union,mem_insert] at hi ⊢
          rcases hi with ⟨(hc|(rfl|hc)),hw⟩
          · exact ⟨Or.inl hc,hw⟩
          · exact ⟨Or.inl hh,hw⟩
          · exact ⟨Or.inr hc,hw⟩).trans (hsub hzs)
    · by_cases ha : a∈W
      · obtain ⟨b,hb,hbW⟩ := choose_desired_victim (hW.trans hS.symm) ha hh
        let T := insert a (S.erase b)
        have hT : T.card=k := (swap_full hh hb).trans hS
        obtain ⟨U,c,hr,hUc,hbudget,hsub⟩ := ih T hT
        have hno : T⊆insert a S := insert_subset_insert a (erase_subset _ _)
        have hreq : a∈T := mem_insert_self _ _
        have he := StrictRun.cons hS hno hreq hr
        rw [if_neg hh] at he
        refine ⟨U,c+1,he,hUc,?_,?_⟩
        · have hg : gap W T+1=gap W S := gap_preferred ha hh hbW
          simp only [outsideCount,if_pos ha,add_zero]
          omega
        · intro hz
          have hzs : outsideCount W xs=0 := by simp [outsideCount,ha] at hz; exact hz
          apply (show (S∪(a::xs).toFinset)∩W⊆(T∪xs.toFinset)∩W by
            intro i hi
            simp only [List.toFinset_cons,mem_inter,mem_union,mem_insert] at hi ⊢
            rcases hi with ⟨(hc|(rfl|hc)),hw⟩
            · have hne : i≠b := fun h=>hbW (h ▸ hw)
              exact ⟨Or.inl (mem_insert_of_mem (mem_erase.mpr ⟨hne,hc⟩)),hw⟩
            · exact ⟨Or.inl hreq,ha⟩
            · exact ⟨Or.inr hc,hw⟩).trans (hsub hzs)
      · have hn : S.Nonempty := card_pos.mp (hS.symm ▸ hk)
        obtain ⟨b,hb⟩ := hn
        let T := insert a (S.erase b)
        have hT : T.card=k := (swap_full hh hb).trans hS
        obtain ⟨U,c,hr,hUc,hbudget,hsub⟩ := ih T hT
        have hno : T⊆insert a S := insert_subset_insert a (erase_subset _ _)
        have hreq : a∈T := mem_insert_self _ _
        have he := StrictRun.cons hS hno hreq hr
        rw [if_neg hh] at he
        refine ⟨U,c+1,he,hUc,?_,?_⟩
        · have hg : gap W T≤gap W S+1 := gap_omitted
          simp only [outsideCount,if_neg ha]
          omega
        · intro hz
          simp [outsideCount,ha] at hz

theorem offline_epoch_three (k : ℕ) (hk : 0<k) (W S : Finset ℕ) (hW : W.card=k) (hS : S.card=k)
    (reset challenge : List ℕ) (hgap : gap W S≤1)
    (hR : outsideCount W reset≤1) (hC : outsideCount W challenge=0)
    (hcover : W⊆challenge.toFinset) :
    ∃ T a b, StrictRun k S reset T a ∧ StrictRun k T challenge W b ∧ a+b≤3 := by
  obtain ⟨T,a,hRT,hTS,ha,_⟩ := budgeted_offline_run k hk W S hW hS reset
  obtain ⟨U,b,hCU,hUS,hb,hsub⟩ := budgeted_offline_run k hk W T hW hTS challenge
  have hu : W⊆U := by
    intro j hj
    exact hsub hC (mem_inter.mpr ⟨mem_union.mpr (Or.inr (hcover hj)),hj⟩)
  have he : W=U := eq_of_subset_of_card_le hu (hUS.trans hW.symm).le
  rw [←he] at hCU
  exact ⟨T,a,b,hRT,hCU,by omega⟩

#print axioms offline_epoch_three
end AutoMath.PassivePaging
