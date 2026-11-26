import Converse

open Finset
open scoped BigOperators
namespace Unshardable
variable {A M V : Type*} [Fintype A] [Fintype M] [Fintype V]
variable [DecidableEq M] [DecidableEq V]

/-- The global property in Definition 1.1: a surviving set either determines
all coordinates, or leaves at least s of them undetermined. -/
def GapAt (C : (M → A) → V → A) (s : ℕ) : Prop :=
  ∀ S : Finset V, (determined C S).card < Fintype.card M →
    s ≤ Fintype.card M - (determined C S).card

theorem locality_two_survival_witness (C : (M → A) → V → A) (hA : 1 < Fintype.card A)
    (hLocal : LocalityTwo C) (t a : ℕ) (ha : 1≤a) (har : a≤Fintype.card V - Fintype.card M)
    (hBound : t ≤ balancedTop (Fintype.card V)
       (Fintype.card V - Fintype.card M) a) :
    ∃ S : Finset V, S.card = t ∧
      t≤(determined C S).card+a := by
  classical
  choose D hsize hdet using hLocal
  have hNE (i : M) : (D i).Nonempty := each_recovery_set_nonempty C hA i _ (hdet i)
  have hSub (S : Finset V) : inside D S ⊆ determined C S := by
    intro i hi
    rw [mem_determined]
    exact determines_mono C ((mem_inside D).mp hi) i (hdet i)
  have hCap (S : Finset V) : (inside D S).card ≤ S.card :=
    (Finset.card_le_card (hSub S)).trans (determined_card_le C S hA)
  letI : Finite (Component D) := Quot.finite _
  letI : Fintype (Component D) := Fintype.ofFinite _
  obtain ⟨S,hs,H⟩ := graph_budget_witness D hsize hNE hCap t a ha har hBound
  exact ⟨S,hs,H.trans (Nat.add_le_add_right (Finset.card_le_card (hSub S)) _)⟩

theorem locality_two_small_failure (C : (M → A) → V → A) (hA : 1 < Fintype.card A)
    (hLocal : LocalityTwo C) (a : ℕ) (ha : 1≤a) (har : a≤Fintype.card V - Fintype.card M)
    (hBound : Fintype.card M - 1 ≤ balancedTop (Fintype.card V)
       (Fintype.card V - Fintype.card M) a) :
    ∃ S : Finset V, S.card = Fintype.card M-1 ∧
      Fintype.card M-1≤(determined C S).card+a := locality_two_survival_witness C hA hLocal _ a ha har hBound

theorem locality_two_converse (C : (M → A) → V → A) (hA : 1 < Fintype.card A)
    (hk : 1 ≤ Fintype.card M) (hLocal : LocalityTwo C) {s : ℕ} (hGap : GapAt C s)
    (a : ℕ) (ha : 1≤a) (har : a≤Fintype.card V - Fintype.card M)
    (hBound : Fintype.card M - 1 ≤ balancedTop (Fintype.card V)
       (Fintype.card V - Fintype.card M) a) : s≤a+1 := by
  obtain ⟨S,hs,H⟩ := locality_two_small_failure C hA hLocal a ha har hBound
  have hd := determined_card_le C S hA
  have h := hGap S (by omega)
  omega

#print axioms locality_two_converse
end Unshardable
