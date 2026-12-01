import Saturation

namespace BlockSaturation
variable {E R V : Type*} [DecidableEq E]
variable (touch : E → R → Bool) (bundle : R → V) (cap : R → ℕ)

def hasVertex (e : E) (v : V) : Prop :=
  ∃ r, bundle r = v ∧ touch e r = true

def full (g : Finset E) : Prop :=
  ∀ r, (∃ e ∈ g, hasVertex touch bundle e (bundle r)) →
    Saturation.load touch g r = cap r

def neighbor (g : Finset E) (e f : E) : Prop :=
  e ∈ g ∧ f ∈ g ∧ ∃ v, hasVertex touch bundle e v ∧ hasVertex touch bundle f v

def connected (g : Finset E) : Prop :=
  ∀ e ∈ g, ∀ f ∈ g, Relation.ReflTransGen (neighbor touch bundle g) e f

theorem isClosed {g t : Finset E} (hgt : g ⊆ t) (ht : Saturation.feasible touch cap t)
    (hg : full touch bundle cap g) {e f : E} (he : e ∈ g) (hf : f ∈ t)
    {v : V} (hev : hasVertex touch bundle e v) (hfv : hasVertex touch bundle f v) :
    f ∈ g := by
  by_contra hn
  obtain ⟨r,hvr,hfr⟩ := hfv
  have h₀ : Saturation.load touch g r = cap r := hg r ⟨e,he,hvr ▸ hev⟩
  have hd : Disjoint g (t \ g) := Finset.disjoint_sdiff
  have hu : g ∪ (t \ g) = t := Finset.union_sdiff_of_subset hgt
  have he' : 0 < Saturation.load touch (t \ g) r :=
    Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hf,hn⟩,hfr⟩⟩
  have hc := ht r
  rw [← hu, Saturation.load_union touch hd, h₀] at hc
  omega

theorem reachable {g h t : Finset E} (hgt : g ⊆ t) (hht : h ⊆ t)
    (ht : Saturation.feasible touch cap t) (hg : full touch bundle cap g)
    (hc : connected touch bundle h) {e : E} (eg : e ∈ g) (eh : e ∈ h) : h ⊆ g := by
  intro f hf
  have hp := hc e eh f hf
  induction hp with
  | refl => exact eg
  | tail _ hn ih =>
    obtain ⟨ha,hb,v,hav,hbv⟩ := hn
    exact isClosed touch bundle cap hgt ht hg (ih ha) (hht hb) hav hbv

theorem disjoint_vertices {g h t : Finset E} (hgt : g ⊆ t) (hht : h ⊆ t)
    (ht : Saturation.feasible touch cap t)
    (hg : full touch bundle cap g) (hh : full touch bundle cap h)
    (gc : connected touch bundle g) (hc : connected touch bundle h)
    (hne : g ≠ h) :
    ∀ e ∈ g, ∀ f ∈ h, ∀ v, hasVertex touch bundle e v → ¬ hasVertex touch bundle f v := by
  intro e he f hf v ev fv
  have fg := isClosed touch bundle cap hgt ht hg he (hht hf) ev fv
  exact hne (Finset.Subset.antisymm
    (reachable touch bundle cap hht hgt ht hh gc hf fg)
    (reachable touch bundle cap hgt hht ht hg hc fg hf))

theorem erase_loses_at_most_one {G : Finset (Finset E)} {t : Finset E} {e : E}
    (ht : Saturation.feasible touch cap t)
    (hgs : ∀ g ∈ G, full touch bundle cap g ∧ connected touch bundle g)
    (he : ∃ r, touch e r = true) :
    (((Saturation.occurs G t).filter (fun g => e ∈ g)).card ≤ 1) := by
  rw [Finset.card_le_one]
  intro g hg h hh
  rcases Finset.mem_filter.mp hg with ⟨hg,eg⟩
  rcases Finset.mem_filter.mp hh with ⟨hh,eh⟩
  rcases Finset.mem_filter.mp hg with ⟨mg,hg⟩
  rcases Finset.mem_filter.mp hh with ⟨mh,hh⟩
  by_contra hne
  obtain ⟨r,hr⟩ := he
  exact disjoint_vertices touch bundle cap hg hh ht (hgs g mg).1 (hgs h mh).1
    (hgs g mg).2 (hgs h mh).2 hne e eg e eh (bundle r)
    ⟨r,rfl,hr⟩ ⟨r,rfl,hr⟩

/-- New edges avoid every resource of any bundle occupied by a fully saturating gadget. -/
theorem new_edges_avoid {g t : Finset E} (hgt : g ⊆ t) (ht : Saturation.feasible touch cap t)
    (hg : full touch bundle cap g) {e f : E} (he : e ∈ g) (hf : f ∈ t \ g) {v : V}
    (ev : hasVertex touch bundle e v) : ¬ hasVertex touch bundle f v :=
  fun fv => (Finset.mem_sdiff.mp hf).2 (isClosed touch bundle cap hgt ht hg he
    (Finset.mem_sdiff.mp hf).1 ev fv)

end BlockSaturation
#print axioms BlockSaturation.disjoint_vertices
#print axioms BlockSaturation.new_edges_avoid
