import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Union
import Mathlib.Logic.Relation

namespace Saturation

variable {E R : Type*} [DecidableEq E]
variable (touch : E → R → Bool) (cap : R → ℕ)

def load (s : Finset E) (r : R) : ℕ := (s.filter fun e => touch e r = true).card
def feasible (s : Finset E) : Prop := ∀ r, load touch s r ≤ cap r
def saturated (g : Finset E) : Prop := ∀ r, 0 < load touch g r → load touch g r = cap r
def away (g s : Finset E) : Prop := ∀ r, 0 < load touch g r → load touch s r = 0

theorem load_union {g s : Finset E} (h : Disjoint g s) (r : R) :
    load touch (g ∪ s) r = load touch g r + load touch s r := by
  unfold load
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset ..) (Finset.filter_subset ..)

omit [DecidableEq E] in
theorem feasible_subset {g s : Finset E} (h : g ⊆ s) (hs : feasible touch cap s) :
    feasible touch cap g := by
  intro r
  exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ h)) (hs r)

theorem feasible_union_iff {g s : Finset E} (hg : feasible touch cap g)
    (hsat : saturated touch cap g) (hd : Disjoint g s) :
    feasible touch cap (g ∪ s) ↔ feasible touch cap s ∧ away touch g s := by
  constructor
  · intro H
    refine ⟨feasible_subset touch cap Finset.subset_union_right H, ?_⟩
    intro r hr
    have h := H r
    rw [load_union touch hd, hsat r hr] at h
    omega
  · rintro ⟨hs, ha⟩ r
    rw [load_union touch hd]
    by_cases h : 0 < load touch g r
    · rw [ha r h, Nat.add_zero]
      exact hg r
    · rw [show load touch g r = 0 by omega, Nat.zero_add]
      exact hs r

theorem link_iff {g t : Finset E} (hg : feasible touch cap g)
    (hsat : saturated touch cap g) (hgt : g ⊆ t) :
    feasible touch cap t ↔ feasible touch cap (t \ g) ∧ away touch g (t \ g) := by
  have hd : Disjoint g (t \ g) := Finset.disjoint_sdiff
  have hu : g ∪ (t \ g) = t := Finset.union_sdiff_of_subset hgt
  simpa only [hu] using feasible_union_iff touch cap hg hsat hd

def neighboring (g : Finset E) (e f : E) : Prop :=
  e ∈ g ∧ f ∈ g ∧ ∃ r, touch e r = true ∧ touch f r = true

def connected (g : Finset E) : Prop :=
  ∀ e ∈ g, ∀ f ∈ g, Relation.ReflTransGen (neighboring touch g) e f

theorem contains_neighbor {g t : Finset E} (hgt : g ⊆ t)
    (ht : feasible touch cap t) (hg : saturated touch cap g)
    {e f : E} (he : e ∈ g) (hf : f ∈ t)
    {r : R} (her : touch e r = true) (hfr : touch f r = true) : f ∈ g := by
  by_contra hn
  have ha := ((link_iff touch cap (feasible_subset touch cap hgt ht) hg hgt).mp ht).2
  have hpos : 0 < load touch g r :=
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, her⟩⟩
  have hf' : f ∈ t \ g := Finset.mem_sdiff.mpr ⟨hf, hn⟩
  have hpos' : 0 < load touch (t \ g) r :=
    Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hf', hfr⟩⟩
  rw [ha r hpos] at hpos'
  exact (Nat.lt_irrefl _ hpos')

theorem connected_at_most_one {g h t : Finset E} (hgt : g ⊆ t) (hht : h ⊆ t)
    (ht : feasible touch cap t) (hg : saturated touch cap g)
    (hh : connected touch h) {e : E} (eg : e ∈ g) (eh : e ∈ h) : h ⊆ g := by
  intro f hf
  have p := hh e eh f hf
  induction p with
  | refl => exact eg
  | tail _ hn ih =>
    obtain ⟨hprev, hnext, r, her, hfr⟩ := hn
    exact contains_neighbor touch cap hgt ht hg (ih hprev) (hht hnext) her hfr

theorem distinct_connected_saturated_avoid {g h t : Finset E}
    (hgt : g ⊆ t) (hht : h ⊆ t) (ht : feasible touch cap t)
    (hg : saturated touch cap g) (hh : saturated touch cap h)
    (gc : connected touch g) (hc : connected touch h)
    (hne : g ≠ h) :
    ∀ e ∈ g, ∀ f ∈ h, ∀ r, touch e r = true → touch f r = false := by
  intro e he f hf r h1
  cases hv : touch f r with
  | false => rfl
  | true =>
    have hfg := contains_neighbor touch cap hgt ht hg he (hht hf) h1 hv
    exact (hne (Finset.Subset.antisymm
      (connected_at_most_one touch cap hht hgt ht hh gc hf hfg)
      (connected_at_most_one touch cap hgt hht ht hg hc hfg hf))).elim

def occurs (gadgets : Finset (Finset E)) (s : Finset E) : Finset (Finset E) :=
  gadgets.filter (· ⊆ s)

theorem erase_occurs (gadgets : Finset (Finset E)) (s : Finset E) (e : E) :
    occurs gadgets (s.erase e) = (occurs gadgets s).filter (fun g => e ∉ g) := by
  ext g
  simp only [occurs, Finset.mem_filter]
  constructor
  · rintro ⟨hg, hs⟩
    exact ⟨⟨hg, hs.trans (Finset.erase_subset _ _)⟩, fun he => (Finset.mem_erase.mp (hs he)).1 rfl⟩
  · rintro ⟨⟨hg, hs⟩, he⟩
    exact ⟨hg, fun f hf => Finset.mem_erase.mpr
      ⟨fun h => he (h ▸ hf), hs hf⟩⟩

theorem no_two_lost {gadgets : Finset (Finset E)} {s : Finset E} {e : E}
    (hf : feasible touch cap s)
    (hgs : ∀ g ∈ gadgets, saturated touch cap g ∧ connected touch g)
    (hTouch : ∃ r, touch e r = true) :
    ((occurs gadgets s).filter (fun g => e ∈ g)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro g hg h hh
  rcases Finset.mem_filter.mp hg with ⟨hg, eg⟩
  rcases Finset.mem_filter.mp hh with ⟨hh, eh⟩
  rcases Finset.mem_filter.mp hg with ⟨gg, gs⟩
  rcases Finset.mem_filter.mp hh with ⟨hg, hs⟩
  by_contra hd
  obtain ⟨r,hr⟩ := hTouch
  have hn := distinct_connected_saturated_avoid touch cap gs hs hf
    (hgs g gg).1 (hgs h hg).1 (hgs g gg).2 (hgs h hg).2 hd e eg e eh r hr
  simp [hr] at hn

theorem no_two_lost_sdiff {gadgets : Finset (Finset E)} {s : Finset E} {e : E}
    (hf : feasible touch cap s)
    (hgs : ∀ g ∈ gadgets, saturated touch cap g ∧ connected touch g)
    (hTouch : ∃ r, touch e r = true) :
    ((occurs gadgets s) \ (occurs gadgets (s.erase e))).card ≤ 1 := by
  rw [erase_occurs]
  have h : (occurs gadgets s) \ (occurs gadgets s).filter (fun g => e ∉ g) =
      (occurs gadgets s).filter (fun g => e ∈ g) := by
    ext g
    simp [Finset.mem_sdiff]
    exact Or.inl
  rw [h]
  exact no_two_lost touch cap hf hgs hTouch

theorem occurs_union_single {gadgets : Finset (Finset E)} {g s : Finset E}
    (hg : g ∈ gadgets)
    (hf : feasible touch cap (g ∪ s))
    (hgs : ∀ a ∈ gadgets, saturated touch cap a ∧ connected touch a)
    (hTouch : ∀ e : E, ∃ r, touch e r = true) :
    occurs gadgets (g ∪ s) = insert g (occurs gadgets s) := by
  ext a
  simp only [occurs, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨ha, hs⟩
    by_cases h : a = g
    · exact .inl h
    · refine .inr ⟨ha, fun e he => ?_⟩
      rcases Finset.mem_union.mp (hs he) with eg | es
      · obtain ⟨r,hr⟩ := hTouch e
        have hx := distinct_connected_saturated_avoid touch cap hs
          Finset.subset_union_left hf (hgs a ha).1 (hgs g hg).1
          (hgs a ha).2 (hgs g hg).2 h e he e eg r hr
        simp [hr] at hx
      · exact es
  · rintro (rfl | ⟨ha, hs⟩)
    · exact ⟨hg, Finset.subset_union_left⟩
    · exact ⟨ha, hs.trans Finset.subset_union_right⟩

def occupied (gadgets : Finset (Finset E)) (s : Finset E) : Finset E :=
  (occurs gadgets s).biUnion id

theorem occupied_subset (gadgets : Finset (Finset E)) (s : Finset E) :
    occupied gadgets s ⊆ s := by
  intro e he
  obtain ⟨g, hg, eg⟩ := Finset.mem_biUnion.mp he
  exact (Finset.mem_filter.mp hg).2 eg

theorem remainder_occurs_empty {gadgets : Finset (Finset E)} {s : Finset E}
    (ne : ∀ g ∈ gadgets, g.Nonempty) :
    occurs gadgets (s \ occupied gadgets s) = ∅ := by
  apply Finset.subset_empty.mp
  intro g hg
  have hw := Finset.mem_filter.mp hg
  have hs : g ∈ occurs gadgets s :=
    Finset.mem_filter.mpr ⟨hw.1, hw.2.trans Finset.sdiff_subset⟩
  obtain ⟨e, he⟩ := ne g hw.1
  exact ((Finset.mem_sdiff.mp (hw.2 he)).2 (Finset.mem_biUnion.mpr ⟨g,hs,he⟩)).elim

theorem erase_avoiding_occupied {gadgets : Finset (Finset E)} {s : Finset E}
    {e : E} (he : e ∉ occupied gadgets s) :
    occurs gadgets (s.erase e) = occurs gadgets s := by
  rw [erase_occurs, Finset.filter_eq_self]
  intro g hg eg
  exact he (Finset.mem_biUnion.mpr ⟨g,hg,eg⟩)

theorem erase_loses_single {gadgets : Finset (Finset E)} {s : Finset E} {e : E}
    (hf : feasible touch cap s)
    (hgs : ∀ g ∈ gadgets, saturated touch cap g ∧ connected touch g)
    (hTouch : ∃ r, touch e r = true)
    (he : e ∈ occupied gadgets s) :
    ∃ g ∈ occurs gadgets s, e ∈ g ∧
      occurs gadgets (s.erase e) = (occurs gadgets s).erase g := by
  obtain ⟨g,hg,eg⟩ := Finset.mem_biUnion.mp he
  refine ⟨g,hg,eg,?_⟩
  rw [erase_occurs]
  ext h
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hh,nh⟩
    exact ⟨fun eq => nh (eq.symm ▸ eg), hh⟩
  · rintro ⟨ne,hh⟩
    refine ⟨hh,fun eh => ne ?_⟩
    have hl := Finset.card_le_one.mp (no_two_lost touch cap hf hgs hTouch)
    exact hl h (Finset.mem_filter.mpr ⟨hh,eh⟩) g (Finset.mem_filter.mpr ⟨hg,eg⟩)

end Saturation
#print axioms Saturation.link_iff
#print axioms Saturation.distinct_connected_saturated_avoid
#print axioms Saturation.no_two_lost_sdiff
#print axioms Saturation.occurs_union_single
#print axioms Saturation.erase_loses_single

