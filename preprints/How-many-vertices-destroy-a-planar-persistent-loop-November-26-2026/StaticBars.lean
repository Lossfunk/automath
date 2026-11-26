import HubCuts

namespace PlanarVertex
open Relation
variable {F V : Type*}

def Mixed (B R : F → F → Prop) (a b : F) : Prop := B a b ∨ R a b

theorem mixed_reach_congr {B R T : F → F → Prop}
    (h : ∀ a b, ReflTransGen R a b ↔ ReflTransGen T a b) (a b : F) :
    ReflTransGen (Mixed B R) a b ↔ ReflTransGen (Mixed B T) a b := by
  have impl (R T : F → F → Prop)
      (h : ∀ a b, ReflTransGen R a b → ReflTransGen T a b)
      (p : ReflTransGen (Mixed B R) a b) : ReflTransGen (Mixed B T) a b := by
    induction p with
    | refl => exact .refl
    | tail _ hs ih =>
      rcases hs with hs|hs
      · exact ih.tail (Or.inl hs)
      · exact ih.trans ((h _ _ (.single hs)).mono fun _ _ e => Or.inr e)
  exact ⟨impl R T (fun a b => (h a b).mp),impl T R (fun a b => (h a b).mpr)⟩

/-- Free dual moves start at an already later (or permanently exterior)
face. Thus a path to the first later face never needs one. -/
theorem truncate_free (B : F → F → Prop) (I : V → F → Prop)
    (S : Finset V) (late : F → Prop)
    (baseLate : ∀ a b, B a b → late a) {a b : F}
    (w : ReflTransGen (Mixed B (Hop I S)) a b) (hl : late b) :
    ∃ t, late t ∧ ReflTransGen (Hop I S) a t := by
  classical
  have inv : (∃ t, late t ∧ ReflTransGen (Hop I S) a t) ∨
      ReflTransGen (Hop I S) a b := by
    clear hl
    induction w with
    | refl => exact Or.inr .refl
    | tail _ e ih =>
      rcases ih with done|p
      · exact Or.inl done
      · rcases e with e|e
        · exact Or.inl ⟨_,baseLate _ _ e,p⟩
        · exact Or.inr (p.tail e)
  rcases inv with h|p
  · exact h
  · exact ⟨b,hl,p⟩

/-- A path cut off at its first later face uses only present vertices. -/
theorem trace_present_prefix {I : V → F → Prop} {S : Finset V}
    {late : F → Prop} {present : V → Prop}
    (inc : ∀ v f, ¬ late f → I v f → present v)
    {a b : F} {xs : List V} (p : Trace I S a b xs) (hb : late b) :
    ∃ t ys, late t ∧ Trace I S a t ys ∧ ys.length ≤ xs.length ∧
      ∀ v∈ys, present v := by
  classical
  induction p with
  | nil => exact ⟨_,[],hb,.nil _,le_rfl,by simp⟩
  | @cons a b c v xs hv ha h_b p ih =>
    by_cases h : late a
    · exact ⟨a,[],h,.nil _,by simp,by simp⟩
    · obtain ⟨t,ys,ht,htp,hlen,hpr⟩ := ih hb
      refine ⟨t,v::ys,ht,.cons hv ha h_b htp,by simpa using Nat.succ_le_succ hlen,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact inc _ _ h ha
      · exact hpr _ hw

/-- Static radial-distance formula for deletion in a fixed filtration,
stated in budget form to include disconnected graphs and impossible cuts. -/
theorem static_target_budget [Fintype V]
    (B : F → F → Prop) (E : V → F → F → Prop) (I : V → F → Prop)
    (late : F → Prop) (present : V → Prop)
    (ends : ∀ v a b, E v a b → I v a ∧ I v b)
    (bundle : ∀ v a b, I v a → I v b → ReflTransGen (E v) a b)
    (baseLate : ∀ a b, B a b → late a)
    (inc : ∀ v f, ¬ late f → I v f → present v)
    (a : F) (k : ℕ) :
    (∃ S : Finset V, S.card ≤ k ∧ (∀ v∈S,present v) ∧
      ∃ t, late t ∧ ReflTransGen (Mixed B (Raw E S)) a t) ↔
    ∃ t xs, late t ∧ Trace I Finset.univ a t xs ∧ xs.length ≤ k := by
  classical
  constructor
  · rintro ⟨S,hSc,hpr,t,ht,hreach⟩
    have hr := (mixed_reach_congr (B:=B) (raw_hop_reach E I ends bundle S) a t).mp hreach
    obtain ⟨w,hw,hW⟩ := truncate_free B I S late baseLate hr ht
    obtain ⟨xs,hxs⟩ := Trace.ofReach hW
    obtain ⟨ys,hys,hn⟩ := hxs.withoutRepeats
    refine ⟨w,ys,hw,hys.restrict (by simp),?_⟩
    have hs : ys.toFinset ⊆ S := by
      intro v hv
      exact hys.uses v (List.mem_toFinset.mp hv)
    rw [←List.toFinset_card_of_nodup hn]
    exact (Finset.card_le_card hs).trans hSc
  · rintro ⟨t,xs,ht,hp,hlen⟩
    obtain ⟨w,ys,hw,hwp,hl,hs⟩ := trace_present_prefix inc hp ht
    let S := ys.toFinset
    refine ⟨S,(List.toFinset_card_le _).trans (hl.trans hlen),by simpa [S] using hs,w,hw,?_⟩
    have hh := (hwp.restrict (U:=S) (by simp [S])).toReach
    have hz := (raw_hop_reach E I ends bundle S a w).mpr hh
    exact hz.mono fun _ _ e => Or.inr e

#print axioms static_target_budget
end PlanarVertex
