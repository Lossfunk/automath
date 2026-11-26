import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation

set_option maxHeartbeats 3000000

namespace MatchingComponent

/-- Simple graphs on a fixed labeled vertex type. -/
structure Graph (V : Type*) where
  adj : V → V → Prop
  symm : ∀ {a b}, adj a b → adj b a
  loopless : ∀ a, ¬ adj a a

namespace Graph
variable {V : Type*}

theorem eq_of_adj_iff {G K : Graph V}
    (h : ∀ a b, G.adj a b ↔ K.adj a b) : G = K := by
  cases G with
  | mk g gsym gloop =>
    cases K with
    | mk k ksym kloop =>
      have he : g = k := funext fun a => funext fun b => propext (h a b)
      cases he
      rfl

def empty (V : Type*) : Graph V := ⟨fun _ _ => False, fun h => h, fun _ h => h⟩
def complete (V : Type*) : Graph V := ⟨fun a b => a ≠ b, fun h => Ne.symm h, fun _ h => h rfl⟩

/-- The symmetric edge address of a single unordered pair. -/
def Pair (p q a b : V) : Prop := (a = p ∧ b = q) ∨ (a = q ∧ b = p)

theorem pair_symm {p q a b : V} : Pair p q a b ↔ Pair p q b a := by
  unfold Pair
  tauto

/-- At most one unordered edge is edited. The self-loop relation is
included harmlessly: its paths give exactly ordinary edit reachability. -/
def Edit (G K : Graph V) : Prop :=
  G = K ∨ ∃ p q, p ≠ q ∧ ∀ a b, ¬ Pair p q a b → (G.adj a b ↔ K.adj a b)

def Matching (G : Graph V) : Prop :=
  ∀ ⦃a b c⦄, G.adj a b → G.adj a c → b = c

def Independent (G : Graph V) (s : Finset V) : Prop :=
  ∀ ⦃a b⦄, a ∈ s → b ∈ s → ¬ G.adj a b

/-- Exactly an induced copy of P₃ together with t isolated vertices. -/
def HasWedgeIsolates (t : ℕ) (G : Graph V) : Prop :=
  ∃ a b c, a ≠ c ∧ G.adj b a ∧ G.adj b c ∧ ¬ G.adj a c ∧
    ∃ T : Finset V, T.card = t ∧ G.Independent T ∧
      ∀ x ∈ T, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ¬ G.adj a x ∧ ¬ G.adj b x ∧ ¬ G.adj c x

def FreeEdit (t : ℕ) (G K : Graph V) : Prop :=
  ¬ G.HasWedgeIsolates t ∧ ¬ K.HasWedgeIsolates t ∧ G.Edit K

def Reach (t : ℕ) : Graph V → Graph V → Prop := Relation.ReflTransGen (FreeEdit t)

theorem matching_free {G : Graph V} (h : G.Matching) (t : ℕ) : ¬ G.HasWedgeIsolates t := by
  rintro ⟨a,b,c,hac,hba,hbc,_⟩
  exact hac (h hba hbc)

theorem empty_matching : (empty V).Matching := by
  intro a b c h
  exact False.elim h

theorem complete_free (t : ℕ) : ¬ (complete V).HasWedgeIsolates t := by
  rintro ⟨a,b,c,hac,_,_,h,_⟩
  exact h hac

private theorem card_erase_bound [DecidableEq V] (s : Finset V) (x : V) :
    s.card ≤ (s.erase x).card + 1 := by
  by_cases h : x ∈ s
  · exact (Finset.card_erase_add_one h).ge
  · rw [Finset.erase_eq_of_not_mem h]
    exact Nat.le_succ _

/-- Any induced subgraph of a matching has an independent set of size
at least its order rounded up after halving. -/
theorem independent_in_matching {G : Graph V} (hm : G.Matching) (s : Finset V)
    (t : ℕ) (hsize : 2*t ≤ s.card+1) :
    ∃ T : Finset V, T ⊆ s ∧ T.card = t ∧ G.Independent T := by
  classical
  induction t generalizing s with
  | zero => exact ⟨∅, by simp, by simp, by simp [Independent]⟩
  | succ t ih =>
    have hs : 0 < s.card := by omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hs
    have hV : ∃ y : V, ∀ z, G.adj x z → z = y := by
      by_cases h : ∃ y, G.adj x y
      · obtain ⟨y,hy⟩ := h
        exact ⟨y,fun z hz => hm hz hy⟩
      · exact ⟨x, fun z hz => False.elim (h ⟨z,hz⟩)⟩
    obtain ⟨y,hy⟩ := hV
    let S := (s.erase x).erase y
    have hS : 2*t ≤ S.card+1 := by
      have h₁ := card_erase_bound s x
      have h₂ := card_erase_bound (s.erase x) y
      dsimp [S]
      omega
    obtain ⟨T,hTS,hT,hi⟩ := ih S hS
    have hxT : x ∉ T := fun hx' =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp (hTS hx')).2).1 rfl
    have hyT (a : V) (ha : a ∈ T) : ¬ G.adj x a := fun had =>
      (Finset.mem_erase.mp (hTS ha)).1 (hy a had)
    refine ⟨insert x T, ?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | h
      · exact hx
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hTS h)).2).2
    · rw [Finset.card_insert_of_not_mem hxT, hT]
    · intro a b ha hb
      rcases Finset.mem_insert.mp ha with he | ha'
      · subst a
        rcases Finset.mem_insert.mp hb with he | hb'
        · subst b
          exact G.loopless x
        · exact hyT b hb'
      · rcases Finset.mem_insert.mp hb with he | hb'
        · subst b
          exact fun had => hyT a ha' (G.symm had)
        · exact hi ha' hb' 

private theorem pair_excl_left {p q a b c : V} (hbc : b ≠ c) (hab : a ≠ b)
    (hac : a ≠ c) (h : Pair p q a c) : ¬ Pair p q a b := by
  unfold Pair at *
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rintro (⟨hp,hq⟩ | ⟨hp,hq⟩) <;> subst_vars <;> contradiction

private theorem pair_replace {p q a c x y : V} (h : Pair p q a c) :
    Pair p q x y ↔ Pair a c x y := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · unfold Pair
    tauto

private theorem closing_wedge {G K : Graph V} (hm : G.Matching)
    (hE : G.Edit K) (hnm : ¬ K.Matching) :
    ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      G.adj b a ∧ K.adj b a ∧ K.adj b c ∧
      (∀ x y, ¬ Pair b c x y → (G.adj x y ↔ K.adj x y)) := by
  classical
  rcases hE with rfl | ⟨p,q,_,he⟩
  · exact False.elim (hnm hm)
  unfold Matching at hnm
  push_neg at hnm
  obtain ⟨o,u,v,hou,hov,huv⟩ := hnm
  have hnu : o ≠ u := fun h => (K.loopless o) (h ▸ hou)
  have hnv : o ≠ v := fun h => (K.loopless o) (h ▸ hov)
  by_cases h : Pair p q o v
  · have h' := pair_excl_left huv hnu hnv h
    exact ⟨u,o,v,hnu.symm,hnv,huv,(he _ _ h').mpr hou,hou,hov,
      fun x y hn => he x y (fun hp => hn ((pair_replace h).mp hp))⟩
  · have h' : Pair p q o u := by
      by_contra hh
      exact huv (hm ((he _ _ hh).mpr hou) ((he _ _ h).mpr hov))
    exact ⟨v,o,u,hnv.symm,hnu,huv.symm,(he _ _ h).mpr hov,hov,hou,
      fun x y hn => he x y (fun hp => hn ((pair_replace h').mp hp))⟩

/-- A single allowed edit cannot leave the matchings once n ≥ 2t+3. -/
theorem matching_preserved [Fintype V] {G K : Graph V} (t : ℕ)
    (hn : 2*t+3 ≤ Fintype.card V) (hm : G.Matching) (h : G.FreeEdit t K) : K.Matching := by
  classical
  by_contra hnm
  obtain ⟨a,b,c,hab,hbc,hac,hold,hba,hnew,he⟩ := closing_wedge hm h.2.2 hnm
  have leaf_nonedge : ¬ K.adj a c := by
    intro hk
    have hn : ¬ Pair b c a c := by
      rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
      · exact hab h₁
      · exact hac h₁
    have hk' := (he _ _ hn).mpr hk
    exact hbc (hm (G.symm hold) hk')
  obtain ⟨d,hd⟩ : ∃ d, ∀ x, G.adj c x → x = d := by
    by_cases hq : ∃ x, G.adj c x
    · obtain ⟨d,hd⟩ := hq
      exact ⟨d,fun x hx => hm hx hd⟩
    · exact ⟨c,fun x hx => False.elim (hq ⟨x,hx⟩)⟩
  let F : Finset V := Finset.univ
  let S := (((F.erase a).erase b).erase c).erase d
  have hS : 2*t ≤ S.card+1 := by
    have h₁ := card_erase_bound F a
    have h₂ := card_erase_bound (F.erase a) b
    have h₃ := card_erase_bound ((F.erase a).erase b) c
    have h₄ := card_erase_bound (((F.erase a).erase b).erase c) d
    have hF : F.card = Fintype.card V := by simp [F]
    dsimp [S]
    omega
  obtain ⟨T,hT,hTc,hTi⟩ := independent_in_matching hm S t hS
  have outside (x : V) (hx : x ∈ T) :
      x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
    have h' := hT hx
    dsimp [S] at h'
    simp only [Finset.mem_erase] at h'
    exact ⟨h'.2.2.2.1,h'.2.2.1,h'.2.1,h'.1⟩
  have stable (x y : V) (hy : y ∈ T) : G.adj x y ↔ K.adj x y := by
    have ho := outside y hy
    exact he x y (fun hp => hp.elim (fun j => ho.2.2.1 j.2) (fun j => ho.2.1 j.2))
  apply h.2.1
  refine ⟨a,b,c,hac,hba,hnew,leaf_nonedge,T,hTc,?_,?_⟩
  · intro x y hx hy hxy
    exact hTi hx hy ((stable x y hy).mpr hxy)
  · intro x hx
    have hs := outside x hx
    refine ⟨hs.1,hs.2.1,hs.2.2.1,?_,?_,?_⟩
    · intro had
      exact hs.2.1 (hm ((stable a x hx).mpr had) (G.symm hold))
    · intro had
      exact hs.1 (hm ((stable b x hx).mpr had) hold)
    · intro had
      exact hs.2.2.2 (hd _ ((stable c x hx).mpr had))

theorem reachable_from_empty_matching [Fintype V] (t : ℕ)
    (hn : 2*t+3 ≤ Fintype.card V) (G : Graph V) :
    Reach t (empty V) G → G.Matching := by
  intro h
  induction h with
  | refl => exact empty_matching
  | tail _ he hi => exact matching_preserved t hn hi he

private def deletePair (G : Graph V) (a b : V) : Graph V :=
  ⟨fun x y => G.adj x y ∧ ¬ Pair a b x y,
    fun h => ⟨G.symm h.1, fun hp => h.2 (pair_symm.mpr hp)⟩,
    fun x h => G.loopless x h.1⟩

private theorem delete_matching {G : Graph V} (hm : G.Matching) (a b : V) :
    (deletePair G a b).Matching := by
  intro x y z h₁ h₂
  exact hm h₁.1 h₂.1

private theorem delete_step (t : ℕ) {G : Graph V} (hm : G.Matching) (a b : V) :
    (deletePair G a b).FreeEdit t G := by
  refine ⟨matching_free (delete_matching hm a b) t, matching_free hm t, ?_⟩
  by_cases hab : a = b
  · subst b
    left
    apply eq_of_adj_iff
    intro x y
    constructor
    · exact And.left
    · intro h
      refine ⟨h,?_⟩
      rintro (⟨hx,hy⟩ | ⟨hx,hy⟩) <;> exact G.loopless a (by simpa [hx,hy] using h)
  · exact Or.inr ⟨a,b,hab,fun x y hp => and_iff_left hp⟩

private def deleteList (G : Graph V) (en : List (V × V)) : Graph V :=
  match en with
  | [] => G
  | (a,b)::l => deleteList (deletePair G a b) l

private theorem delete_list_subset (G : Graph V) (en : List (V × V)) {a b : V} :
    (deleteList G en).adj a b → G.adj a b := by
  induction en generalizing G with
  | nil => exact id
  | cons p en ih =>
    rcases p with ⟨x,y⟩
    intro hh
    exact (ih (deletePair G x y) hh).1

private theorem delete_list_nonadj (G : Graph V) (en : List (V × V)) {a b : V}
    (hm : (a,b) ∈ en) :
    ¬ (deleteList G en).adj a b := by
  induction en generalizing G with
  | nil => simp at hm
  | cons p en ih =>
    rcases p with ⟨x,y⟩
    rcases List.mem_cons.mp hm with h | h
    · cases h
      intro hadd
      exact (delete_list_subset (deletePair G a b) en hadd).2 (Or.inl ⟨rfl,rfl⟩)
    · exact ih (deletePair G x y) h

private theorem delete_list_reach (G : Graph V) (hm : G.Matching) (en : List (V × V))
    (t : ℕ) : Reach t (deleteList G en) G := by
  induction en generalizing G with
  | nil => exact .refl
  | cons p en ih =>
    rcases p with ⟨a,b⟩
    exact (ih _ (delete_matching hm a b)).tail (delete_step t hm a b)

theorem matching_reachable_empty [Fintype V] (t : ℕ) (G : Graph V) (hm : G.Matching) :
    Reach t (empty V) G := by
  classical
  let en := (Finset.univ : Finset (V × V)).toList
  have he : deleteList G en = empty V := by
    apply eq_of_adj_iff
    intro a b
    exact iff_false_intro (delete_list_nonadj _ _ (by simp [en]))
  rw [← he]
  exact delete_list_reach G hm en t

/-- At order n ≥ 2t+3, the component of the empty graph in the edit
graph for forbidding an induced P₃ plus t isolates is exactly all matchings. -/
theorem empty_component_exact [Fintype V] (t : ℕ)
    (hn : 2*t+3 ≤ Fintype.card V) (G : Graph V) :
    Reach t (empty V) G ↔ G.Matching :=
  ⟨reachable_from_empty_matching t hn G, matching_reachable_empty t G⟩

theorem empty_complete_separated (t n : ℕ) (hn : 2*t+3 ≤ n) :
    ¬ Reach t (empty (Fin n)) (complete (Fin n)) := by
  intro he
  have hm := (empty_component_exact t (by simpa using hn) (complete (Fin n))).mp he
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  have hab : a ≠ b := by intro h; have hh := congrArg Fin.val h; simp [a,b] at hh
  have hac : a ≠ c := by intro h; have hh := congrArg Fin.val h; simp [a,c] at hh
  have hbc : b ≠ c := by intro h; have hh := congrArg Fin.val h; simp [b,c] at hh
  exact hbc (hm (a := a) hab hac)

#print axioms empty_component_exact
#print axioms empty_complete_separated
end Graph
end MatchingComponent
