import MatchingComponent

set_option maxHeartbeats 3000000

namespace MatchingComponent.Graph

variable {V W : Type*}

private def Subgraph (G K : Graph V) : Prop :=
  ∀ ⦃a b⦄, G.adj a b → K.adj a b

private def addEdge (G : Graph V) (a b : V) (hn : a ≠ b) : Graph V :=
  ⟨fun x y => G.adj x y ∨ Pair a b x y, by
    rintro x y (h|h)
    · exact .inl (G.symm h)
    · exact .inr (pair_symm.mp h), by
    intro x h
    rcases h with h | (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
    · exact G.loopless x h
    · exact hn (h₁.symm.trans h₂)
    · exact hn (h₂.symm.trans h₁)⟩

private theorem fill_between_aux (t : ℕ) (G K : Graph V) (hGK : Subgraph G K)
    (safe : ∀ J : Graph V, Subgraph G J → Subgraph J K → ¬ J.HasWedgeIsolates t)
    (l : List (V × V)) (hl : ∀ a b, (a,b) ∈ l → K.adj a b) :
    ∃ J : Graph V, Reach t G J ∧ Subgraph G J ∧ Subgraph J K ∧
      ∀ a b, (a,b) ∈ l → J.adj a b := by
  induction l generalizing G with
  | nil => exact ⟨G,.refl,by intro a b h;exact h,hGK,by simp⟩
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    have hKab := hl a b (by simp)
    have hn : a ≠ b := fun h => K.loopless a (h ▸ hKab)
    let E := addEdge G a b hn
    have hGE : Subgraph G E := by intro a b h;exact .inl h
    have hEK : Subgraph E K := by
      intro x y h
      rcases h with h | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact hGK h
      · exact hKab
      · exact K.symm hKab
    have qed : Reach t G E := .single
      ⟨safe G (by intro a b h;exact h) hGK, safe E hGE hEK, .inr ⟨a,b,hn,
        fun x y hp => ⟨Or.inl, fun h => h.elim id (False.elim ∘ hp)⟩⟩⟩
    have safE J (h₁ : Subgraph E J) (h₂ : Subgraph J K) :=
      safe J (by intro a b h;exact h₁ (hGE h)) h₂
    obtain ⟨J,hpath,hEJ,hJK,hJl⟩ := ih E hEK safE (fun x y hp => hl x y (List.mem_cons_of_mem _ hp))
    refine ⟨J,qed.trans hpath,by intro a b h;exact hEJ (hGE h),hJK,?_⟩
    intro x y h
    rcases List.mem_cons.mp h with he | he
    · cases he
      exact hEJ (Or.inr (Or.inl ⟨rfl,rfl⟩))
    · exact hJl x y he

private theorem fill_between [Fintype V] (t : ℕ) (G K : Graph V) (hGK : Subgraph G K)
    (safe : ∀ J : Graph V, Subgraph G J → Subgraph J K → ¬ J.HasWedgeIsolates t) :
    Reach t G K := by
  classical
  let l := (Finset.univ : Finset (V × V)).toList.filter (fun p => decide (K.adj p.1 p.2))
  obtain ⟨J,hpath,_,hJK,hJl⟩ := fill_between_aux t G K hGK safe l
    (fun a b h => by simpa [l] using h)
  have h : J = K := eq_of_adj_iff (fun a b => ⟨fun h=>hJK h,fun h => hJl a b (by simp [l,h])⟩)
  exact h ▸ hpath

private abbrev Paired (t : ℕ) := Fin (t+1) × Bool

/-- The first k pairs form a clique, the other pairs are each isolated K₂s. -/
private def blockGraph (t k : ℕ) : Graph (Paired t) :=
  ⟨fun a b => a ≠ b ∧ (a.1 = b.1 ∨ (a.1.val < k ∧ b.1.val < k)),
    fun h => ⟨h.1.symm,h.2.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ And.symm)⟩,
    fun _ h => h.1 rfl⟩

private theorem block_mono (t : ℕ) {k j : ℕ} (h : k ≤ j) :
    Subgraph (blockGraph t k) (blockGraph t j) := by
  intro _ _ h'
  exact ⟨h'.1,h'.2.elim Or.inl (fun s=>.inr ⟨lt_of_lt_of_le s.1 h,lt_of_lt_of_le s.2 h⟩)⟩

private theorem block_one_matching (t : ℕ) : (blockGraph t 1).Matching := by
  intro a b c hb hc
  have hb₁ : a.1=b.1 := by
    rcases hb.2 with h|h
    · exact h
    · apply Fin.ext
      omega
  have hc₁ : a.1=c.1 := by
    rcases hc.2 with h|h
    · exact h
    · apply Fin.ext
      omega
  have hb₂ : a.2 ≠ b.2 := fun h => hb.1 (Prod.ext hb₁ h)
  have hc₂ : a.2 ≠ c.2 := fun h => hc.1 (Prod.ext hc₁ h)
  apply Prod.ext (hb₁.symm.trans hc₁)
  cases ha : a.2 <;> cases hbb : b.2 <;> cases hcc : c.2 <;> simp_all

private theorem block_between_free (t k : ℕ) (hk : 1 ≤ k) (hk' : k < t+1)
    (J : Graph (Paired t)) (hL : Subgraph (blockGraph t k) J)
    (hU : Subgraph J (blockGraph t (k+1))) :
    ¬ J.HasWedgeIsolates t := by
  classical
  rintro ⟨a,b,c,hac,hba,hbc,hac',T,hT,hTi,hOut⟩
  have hba' := hU hba
  have hbc' := hU hbc
  have hb : b.1.val < k+1 := by
    by_contra hnot
    have h₁ : b.1=a.1 := hba'.2.elim id (fun h=>False.elim (hnot h.1))
    have h₂ : b.1=c.1 := hbc'.2.elim id (fun h=>False.elim (hnot h.1))
    exact hac' (hL ⟨hac,.inl (h₁.symm.trans h₂)⟩)
  have ha : a.1.val < k+1 := hba'.2.elim (fun h=>h ▸ hb) And.right
  have hc : c.1.val < k+1 := hbc'.2.elim (fun h=>h ▸ hb) And.right
  have covers (x : Paired t) (hx : x.1.val < k+1) (hna : x ≠ a) (hnc : x ≠ c) :
      J.adj a x ∨ J.adj c x := by
    by_cases hat : a.1.val < k
    · have hct : ¬ c.1.val < k := fun hct => hac' (hL ⟨hac,.inr ⟨hat,hct⟩⟩)
      by_cases hxt : x.1.val < k
      · exact .inl (hL ⟨hna.symm,.inr ⟨hat,hxt⟩⟩)
      · have he : c.1=x.1 := by apply Fin.ext; omega
        exact .inr (hL ⟨hnc.symm,.inl he⟩)
    · have hct : c.1.val < k := by
        by_contra h
        have he : a.1=c.1 := by apply Fin.ext; omega
        exact hac' (hL ⟨hac,.inl he⟩)
      by_cases hxt : x.1.val < k
      · exact .inr (hL ⟨hnc.symm,.inr ⟨hct,hxt⟩⟩)
      · have he : a.1=x.1 := by apply Fin.ext; omega
        exact .inl (hL ⟨hna.symm,.inl he⟩)
  have outside (x : Paired t) (hx : x ∈ T) : k+1 ≤ x.1.val := by
    by_contra ht
    obtain ⟨hxa,_,hxc,hA,_,hC⟩ := hOut x hx
    exact (covers x (Nat.lt_of_not_ge ht) hxa hxc).elim hA hC
  have hi : Set.InjOn (fun x : Paired t => x.1) T := by
    intro x hx y hy he
    by_contra hn
    exact hTi hx hy (hL ⟨hn,.inl he⟩)
  let i0 : Fin (t+1) := 0
  let ik : Fin (t+1) := ⟨k,hk'⟩
  have hneq : ik ≠ i0 := by
    intro he
    have hh := congrArg Fin.val he
    simp [ik,i0] at hh
    omega
  let U : Finset (Fin (t+1)) := Finset.univ
  have hU0 : i0 ∈ U := Finset.mem_univ _
  have hUk : ik ∈ U.erase i0 := Finset.mem_erase.mpr ⟨hneq,Finset.mem_univ _⟩
  have hCard0 := Finset.card_erase_add_one hU0
  have hCardk := Finset.card_erase_add_one hUk
  have hCardU : U.card=t+1 := by simp [U]
  have hsub : T.image (fun x=>x.1) ⊆ (U.erase i0).erase ik := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩⟩
    · intro he
      have hh := congrArg Fin.val he
      change x.1.val=k at hh
      have := outside x hx
      omega
    · intro he
      have hh := congrArg Fin.val he
      change x.1.val=0 at hh
      have := outside x hx
      omega
  have hCard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hi,hT] at hCard
  omega

theorem paired_empty_complete (t : ℕ) :
    Reach t (empty (Paired t)) (complete (Paired t)) := by
  have reachBlock : ∀ i : ℕ, i+1 ≤ t+1 → Reach t (empty (Paired t)) (blockGraph t (i+1)) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact matching_reachable_empty t _ (block_one_matching t)
    | succ i ih =>
      intro hi
      have h := ih (by omega)
      exact h.trans (fill_between t _ _ (block_mono t (by omega)) (block_between_free t (i+1) (by omega) (by omega)))
  have h := reachBlock t (by omega)
  have he : blockGraph t (t+1) = complete (Paired t) := by
    apply eq_of_adj_iff
    intro a b
    exact ⟨fun h => h.1,fun h => ⟨h,.inr ⟨a.1.isLt,b.1.isLt⟩⟩⟩
  exact he ▸ h

private def restrict (G : Graph W) (e : V → W) (_hi : Function.Injective e) : Graph V :=
  ⟨fun a b => G.adj (e a) (e b),G.symm,fun a => G.loopless (e a)⟩

private theorem restrict_free (G : Graph W) (e : V → W) (hi : Function.Injective e)
    (t : ℕ) (h : ¬ G.HasWedgeIsolates t) : ¬ (restrict G e hi).HasWedgeIsolates t := by
  classical
  rintro ⟨a,b,c,hac,hba,hbc,hac',T,hT,hTi,hOut⟩
  apply h
  refine ⟨e a,e b,e c,hi.ne hac,hba,hbc,hac',T.image e,?_,?_,?_⟩
  · rwa [Finset.card_image_of_injective _ hi]
  · intro x y hx hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact hTi ha hb
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha,hb,hc,hnoa,hnob,hnoc⟩ := hOut y hy
    exact ⟨hi.ne ha,hi.ne hb,hi.ne hc,hnoa,hnob,hnoc⟩

private theorem restrict_edit (G K : Graph W) (e : V → W) (hi : Function.Injective e)
    (h : G.Edit K) : (restrict G e hi).Edit (restrict K e hi) := by
  classical
  rcases h with rfl | ⟨p,q,hn,he⟩
  · exact .inl rfl
  by_cases has : ∃ a b, Pair p q (e a) (e b)
  · obtain ⟨a,b,hab⟩ := has
    have hne : a ≠ b := by
      intro hh
      rcases hab with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact hn (h₁.symm.trans ((congrArg e hh).trans h₂))
      · exact hn (h₂.symm.trans ((congrArg e hh).symm.trans h₁))
    refine .inr ⟨a,b,hne,fun x y hp => he (e x) (e y) ?_⟩
    intro hxy
    apply hp
    rcases hab with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases hxy with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact .inl ⟨hi (hx.trans ha.symm),hi (hy.trans hb.symm)⟩
    · exact .inr ⟨hi (hx.trans hb.symm),hi (hy.trans ha.symm)⟩
    · exact .inr ⟨hi (hx.trans hb.symm),hi (hy.trans ha.symm)⟩
    · exact .inl ⟨hi (hx.trans ha.symm),hi (hy.trans hb.symm)⟩
  · refine .inl (eq_of_adj_iff (fun x y => he _ _ (fun h => has ⟨x,y,h⟩)))

private def pairEmbed (n t : ℕ) (ht : n ≤ 2*t+2) (a : Fin n) : Paired t :=
  (⟨a.val/2,by have hh := a.isLt; omega⟩, decide (a.val%2=1))

private theorem pairEmbed_inj (n t : ℕ) (ht : n ≤ 2*t+2) : Function.Injective (pairEmbed n t ht) := by
  intro a b h
  have h1 := congrArg (fun (p : Paired t) => p.1.val) h
  have h2 := congrArg (fun (p : Paired t) => p.2) h
  change a.val/2=b.val/2 at h1
  change decide (a.val%2=1)=decide (b.val%2=1) at h2
  have hh : a.val%2=1 ↔ b.val%2=1 := by simp_all only [decide_eq_decide]
  apply Fin.ext
  by_cases hp : a.val%2=1
  · have hp' := hh.mp hp
    omega
  · have hp' : ¬ b.val%2=1 := fun h => hp (hh.mpr h)
    omega

theorem empty_complete_connected (t n : ℕ) (hn : n ≤ 2*t+2) :
    Reach t (empty (Fin n)) (complete (Fin n)) := by
  let e := pairEmbed n t hn
  have hi := pairEmbed_inj n t hn
  let f := fun G : Graph (Paired t) => restrict G e hi
  have hmap (G K : Graph (Paired t)) (h : FreeEdit t G K) : FreeEdit t (f G) (f K) :=
    ⟨restrict_free G e hi t h.1,restrict_free K e hi t h.2.1,restrict_edit G K e hi h.2.2⟩
  have h := (paired_empty_complete t).lift f hmap
  have he : f (empty (Paired t)) = empty (Fin n) := rfl
  have hc : f (complete (Paired t)) = complete (Fin n) :=
    eq_of_adj_iff (fun a b => ⟨fun h h' => h (congrArg e h'),hi.ne⟩)
  exact hc ▸ he ▸ h

/-- The empty and complete graphs in the forbidden-P₃-plus-isolates edit
graph are connected exactly up through order 2t+2. This is not a claim
that every state is connected at those small orders. -/
theorem empty_complete_threshold (t n : ℕ) :
    Reach t (empty (Fin n)) (complete (Fin n)) ↔ n ≤ 2*t+2 := by
  refine ⟨?_,empty_complete_connected t n⟩
  intro h
  by_contra hn
  exact empty_complete_separated t n (by omega) h

#print axioms empty_complete_threshold
end MatchingComponent.Graph
