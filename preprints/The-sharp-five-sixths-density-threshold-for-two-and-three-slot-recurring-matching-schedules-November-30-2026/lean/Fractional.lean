import Coloring
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace PolyDensity23
open PolyPhase SimpleGraph
open scoped BigOperators
noncomputable section
open Classical

variable {E V I : Type*} [Fintype E] [Fintype I]

/-- Edge demand under the two allowed deadlines. -/
def demand (short : Prop) : ℚ := if short then 1/2 else 1/3

lemma demand_ge (short : Prop) : (1:ℚ)/3 ≤ demand short := by
  by_cases h : short <;> norm_num [demand,h]

def inc (l r : E → V) (v : V) (e : E) : Prop := l e = v ∨ r e = v

def touches (l r : E → V) (a b : E) : Prop :=
  a ≠ b ∧ ∃ v, inc l r v a ∧ inc l r v b

/-- The finite support of an admissible nonnegative fractional sum of matchings. -/
structure Budget (l r : E → V) (short : E → Prop) (I : Type*) [Fintype I] where
  w : I → ℚ
  nz : ∀ i, 0 ≤ w i
  on : I → E → Prop
  mtch : ∀ i a b, touches l r a b → ¬ (on i a ∧ on i b)
  covers : ∀ e, demand (short e) ≤ ∑ i, if on i e then w i else 0

namespace Budget

variable {l r : E → V} {short : E → Prop}
variable (B : Budget l r short I)

def mass (i : I) (e : E) : ℚ := if B.on i e then B.w i else 0

omit [Fintype E] in
lemma pair_le {a b : E} (hab : touches l r a b) (i : I) :
    B.mass i a + B.mass i b ≤ B.w i := by
  have no := B.mtch i a b hab
  by_cases ha : B.on i a <;> by_cases hb : B.on i b
  · exact False.elim (no ⟨ha,hb⟩)
  all_goals simp [mass,ha,hb,B.nz]

omit [Fintype E] in
lemma triple_le {a b c : E}
    (hab : touches l r a b) (hac : touches l r a c) (hbc : touches l r b c) (i : I) :
    B.mass i a + B.mass i b + B.mass i c ≤ B.w i := by
  have nab := B.mtch i a b hab
  have nac := B.mtch i a c hac
  have nbc := B.mtch i b c hbc
  by_cases ha : B.on i a <;> by_cases hb : B.on i b <;> by_cases hc : B.on i c
  all_goals simp_all [mass,B.nz]

omit [Fintype E] in
lemma not_two_short (hcap : (∑ i, B.w i) ≤ 5/6)
    {a b : E} (hab : touches l r a b) (ha : short a) (hb : short b) : False := by
  have ht := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => B.pair_le hab i)
  rw [Finset.sum_add_distrib] at ht
  have ca := B.covers a
  have cb := B.covers b
  simp only [demand,ha,hb,if_true] at ca cb
  change (1:ℚ)/2 ≤ ∑ i, B.mass i a at ca
  change (1:ℚ)/2 ≤ ∑ i, B.mass i b at cb
  linarith

omit [Fintype E] in
lemma not_three (hcap : (∑ i, B.w i) ≤ 5/6)
    {a b c : E} (hab : touches l r a b) (hac : touches l r a c)
    (hbc : touches l r b c) : False := by
  have ht := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => B.triple_le hab hac hbc i)
  simp only [Finset.sum_add_distrib] at ht
  have ca : (1:ℚ)/3 ≤ ∑ i, B.mass i a := (demand_ge _).trans (B.covers a)
  have cb : (1:ℚ)/3 ≤ ∑ i, B.mass i b := (demand_ge _).trans (B.covers b)
  have cc : (1:ℚ)/3 ≤ ∑ i, B.mass i c := (demand_ge _).trans (B.covers c)
  linarith

omit [Fintype E] in
/-- At total mass 5/6, a tight two/three pair uses every positive-weight
matching on exactly one of the two edges. -/
lemma saturated_pair (hcap : (∑ i, B.w i) ≤ 5/6)
    {a b : E} (hab : touches l r a b) (ha : short a) (hb : ¬ short b)
    (i : I) (hi : 0 < B.w i) : B.on i a ↔ ¬ B.on i b := by
  have hd (j : I) : 0 ≤ B.w j - (B.mass j a + B.mass j b) :=
    sub_nonneg.mpr (B.pair_le hab j)
  have ht : (∑ j, (B.w j - (B.mass j a + B.mass j b))) ≤ 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ca := B.covers a
    have cb := B.covers b
    simp only [demand,ha,hb,if_true,if_false] at ca cb
    change (1:ℚ)/2 ≤ ∑ j, B.mass j a at ca
    change (1:ℚ)/3 ≤ ∑ j, B.mass j b at cb
    linarith
  have hdi : B.w i - (B.mass i a + B.mass i b) ≤ 0 :=
    (Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ i)).trans ht
  by_cases hx : B.on i a <;> by_cases hy : B.on i b <;> simp [hx,hy]
  · exact False.elim (B.mtch i a b hab ⟨hx,hy⟩)
  · simp [mass,hx,hy] at hdi
    exact False.elim (not_lt_of_ge hdi hi)

omit [Fintype E] in
lemma some_positive (e : E) : ∃ i, 0 < B.w i ∧ B.on i e := by
  by_contra! h
  have hc : (1:ℚ)/3 ≤ ∑ i, B.mass i e := (demand_ge _).trans (B.covers e)
  have hs (i : I) : B.mass i e = 0 := by
    by_cases hi : B.on i e
    · have hz : B.w i = 0 := le_antisymm (le_of_not_gt (fun hp => h i hp hi)) (B.nz i)
      simp [mass,hi,hz]
    · simp [mass,hi]
  simp only [hs, Finset.sum_const_zero] at hc
  norm_num at hc

end Budget

def eqGraph (l r : E → V) (short : E → Prop) : SimpleGraph E where
  Adj a b := touches l r a b ∧ (short a ↔ ¬short b)
  symm := by
    rintro a b ⟨⟨hne,v,ha,hb⟩,h⟩
    exact ⟨⟨hne.symm,v,hb,ha⟩, by tauto⟩
  loopless := by rintro a ⟨⟨hne,_⟩,_⟩; exact hne rfl

def neGraph (l r : E → V) (short : E → Prop) : SimpleGraph E where
  Adj a b := touches l r a b ∧ ¬short a ∧ ¬short b
  symm := by
    rintro a b ⟨⟨hne,v,ha,hb⟩,hna,hnb⟩
    exact ⟨⟨hne.symm,v,hb,ha⟩,hnb,hna⟩
  loopless := by rintro a ⟨⟨hne,_⟩,_⟩; exact hne rfl

variable {l r : E → V} {short : E → Prop}
variable (B : Budget l r short I) (hcap : (∑ i, B.w i) ≤ 5/6)

namespace Budget

def matching_label (i : I) (e : E) : Prop :=
  if short e then ¬ B.on i e else B.on i e

include hcap

omit [Fintype E] in
lemma matching_label_eq (i : I) (hi : 0 < B.w i) {a b : E}
    (h : (eqGraph l r short).Adj a b) : B.matching_label i a ↔ B.matching_label i b := by
  rcases h with ⟨hab,he⟩
  by_cases ha : short a
  · have hb := he.mp ha
    have hh := B.saturated_pair hcap hab ha hb i hi
    simp only [matching_label,ha,hb,if_true,if_false]
    tauto
  · have hb : short b := by tauto
    have hs : touches l r b a := by
      rcases hab with ⟨hne,v,hva,hvb⟩
      exact ⟨hne.symm,v,hvb,hva⟩
    have hh := B.saturated_pair hcap hs hb ha i hi
    simp only [matching_label,ha,hb,if_true,if_false]
    tauto

lemma no_loop {a b : E} (hab : (neGraph l r short).Adj a b) :
    (eqGraph l r short).connectedComponentMk a ≠
      (eqGraph l r short).connectedComponentMk b := by
  intro hc
  obtain ⟨i,hi,hia⟩ := B.some_positive a
  obtain ⟨P⟩ := ConnectedComponent.eq.mp hc
  have hw {v w : E} (p : (eqGraph l r short).Walk v w) :
      B.matching_label i v ↔ B.matching_label i w := by
    induction p with
    | nil => rfl
    | cons hvw _ ih => exact (B.matching_label_eq hcap i hi hvw).trans ih
  have hp := hw P
  rcases hab with ⟨ht,ha,hb⟩
  simp only [matching_label,ha,hb,if_false] at hp
  exact B.mtch i a b ht ⟨hia,hp.mp hia⟩

end Budget

omit hcap in
lemma max_degree_two_of_no_triple (noTriple : ∀ (x : V) (a b c : E), a ≠ b → a ≠ c → b ≠ c →
    inc l r x a → inc l r x b → inc l r x c → False) (a : E) :
    ((eqGraph l r short) ⊔ (neGraph l r short)).degree a ≤ 2 := by
  let G := (eqGraph l r short) ⊔ (neGraph l r short)
  let T (x : V) := (Finset.univ.filter (inc l r x)).erase a
  have at_most_one (x : V) (hx : inc l r x a) : (T x).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro b hb c hc
    have tb := Finset.mem_erase.mp hb
    have tc := Finset.mem_erase.mp hc
    have hbx := (Finset.mem_filter.mp tb.2).2
    have hcx := (Finset.mem_filter.mp tc.2).2
    by_contra hn
    exact noTriple x a b c tb.1.symm tc.1.symm hn hx hbx hcx
  have hsub : G.neighborFinset a ⊆ T (l a) ∪ T (r a) := by
    intro b hb
    have hab := (G.mem_neighborFinset a b).mp hb
    have ht : touches l r a b := hab.elim And.left And.left
    obtain ⟨hne,v,hva,hvb⟩ := ht
    apply Finset.mem_union.mpr
    rcases hva with hv | hv
    · exact Or.inl (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hv ▸ hvb⟩⟩)
    · exact Or.inr (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hv ▸ hvb⟩⟩)
  have h1 := at_most_one (l a) (Or.inl rfl)
  have h2 := at_most_one (r a) (Or.inr rfl)
  have hU := Finset.card_union_le (T (l a)) (T (r a))
  have hd := Finset.card_le_card hsub
  change (G.neighborFinset a).card ≤ 2
  omega

namespace Budget

include B hcap

lemma max_degree_two (a : E) :
    ((eqGraph l r short) ⊔ (neGraph l r short)).degree a ≤ 2 :=
  max_degree_two_of_no_triple (fun x _ _ _ hab hac hbc hxa hxb hxc =>
    B.not_three hcap ⟨hab,x,hxa,hxb⟩ ⟨hac,x,hxa,hxc⟩ ⟨hbc,x,hxb,hxc⟩) a

/-- Any matching budget of mass at most 5/6 gives an actual
period-three calendar with the stated two- or three-day deadlines. -/
theorem upper_threshold :
    ∃ X : E → ℕ → Prop, (∀ e, Meets (if short e then 2 else 3) (X e)) ∧
      (∀ a b, touches l r a b → Apart (X a) (X b)) ∧
      (∀ e t, X e (t+3) ↔ X e t) := by
  obtain ⟨f,he,hn⟩ := signed_two_degree_colors (eqGraph l r short) (neGraph l r short)
    (fun _ _ h => B.no_loop hcap h) (B.max_degree_two hcap)
  exact calendar_from_colors short (touches l r) f
    (fun _ _ h ha hb => B.not_two_short hcap h ha hb)
    (fun _ _ h ht => he _ _ ⟨h,ht⟩)
    (fun _ _ h ha hb => hn _ _ ⟨h,ha,hb⟩)

end Budget

#print axioms Budget.upper_threshold
end
end PolyDensity23
