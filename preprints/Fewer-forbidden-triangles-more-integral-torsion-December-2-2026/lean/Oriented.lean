import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Int

open scoped BigOperators
namespace Saturation
variable {E : Type*} [LinearOrder E]

def ltCount (s : Finset E) (e : E) : ℕ := (s.filter (· < e)).card
def gtCount (s : Finset E) (e : E) : ℕ := (s.filter (e < ·)).card
def crossings (u s : Finset E) : ℕ := ∑ e ∈ s, gtCount u e
def parity (n : ℕ) : ℤ := (-1 : ℤ)^n

theorem parity_add (a b : ℕ) : parity (a+b) = parity a * parity b := by
  exact pow_add _ _ _

theorem ltCount_union {u s : Finset E} (hd : Disjoint u s) (e : E) :
    ltCount (u ∪ s) e = ltCount u e + ltCount s e := by
  unfold ltCount
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact hd.mono (Finset.filter_subset ..) (Finset.filter_subset ..)

theorem ltCount_gtCount {u : Finset E} {e : E} (h : e ∉ u) :
    ltCount u e + gtCount u e = u.card := by
  have hu : (u.filter (· < e)) ∪ (u.filter (e < ·)) = u := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hf
      rcases lt_trichotomy f e with hlt | rfl | hgt
      · exact Or.inl ⟨hf,hlt⟩
      · exact (h hf).elim
      · exact Or.inr ⟨hf,hgt⟩
  have hd : Disjoint (u.filter (· < e)) (u.filter (e < ·)) := by
    rw [Finset.disjoint_left]
    intro f hf hg
    exact (lt_asymm (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2)
  unfold ltCount gtCount
  rw [← Finset.card_union_of_disjoint hd,hu]

theorem crossing_pred {u s : Finset E} {e : E} (he : e ∈ s) :
    crossings u (s.erase e) + gtCount u e = crossings u s := by
  unfold crossings
  exact Finset.sum_erase_add s (gtCount u) he

theorem oriented_delete_outside {u s : Finset E} {e : E}
    (hd : Disjoint u s) (he : e ∈ s) :
    parity (crossings u s) * parity (ltCount (u ∪ s) e) =
    parity (crossings u (s.erase e)) * parity (u.card + ltCount s e) := by
  simp_rw [← parity_add]
  have h1 := ltCount_union hd e
  have h2 := ltCount_gtCount (fun h => (Finset.disjoint_left.mp hd) h he)
  have h3 := crossing_pred (u:=u) he
  congr 1
  omega

theorem crossing_left {u s : Finset E} {e : E} (he : e ∈ u) :
    crossings (u.erase e) s + ltCount s e = crossings u s := by
  have hu : (u.erase e) ∪ {e} = u := by
    rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase he]
  have hd : Disjoint (u.erase e) {e} := Finset.disjoint_singleton_right.mpr (Finset.not_mem_erase e u)
  have heach (a : E) :
      gtCount u a = gtCount (u.erase e) a + (if a < e then 1 else 0) := by
    unfold gtCount
    conv_lhs => rw [← hu]
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    · by_cases h : a < e <;> simp [Finset.filter_singleton, h]
    · exact hd.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  unfold crossings ltCount
  simp_rw [heach]
  rw [Finset.sum_add_distrib, Finset.sum_boole]
  rfl

theorem oriented_delete_inside {u s : Finset E} {e : E}
    (hd : Disjoint u s) (he : e ∈ u) :
    parity (crossings u s) * parity (ltCount (u ∪ s) e) =
    parity (crossings (u.erase e) s) * parity (ltCount u e) := by
  simp_rw [← parity_add]
  have h1 := ltCount_union hd e
  have h2 := crossing_left (s:=s) he
  have h : crossings u s + ltCount (u ∪ s) e =
      (crossings (u.erase e) s + ltCount u e) + 2 * ltCount s e := by omega
  rw [h, parity_add]
  unfold parity
  simp [pow_mul]

end Saturation
#print axioms Saturation.oriented_delete_outside
#print axioms Saturation.oriented_delete_inside

