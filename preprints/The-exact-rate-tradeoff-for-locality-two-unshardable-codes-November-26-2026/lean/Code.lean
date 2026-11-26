import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Group.Nat

open Finset
open scoped BigOperators
namespace Unshardable
variable {A M V : Type*} [Fintype A] [Fintype M] [Fintype V]
variable [DecidableEq M] [DecidableEq V]

/-- A surviving set determines i when equal observations imply equal i-th entries. -/
def Determines (C : (M → A) → V → A) (S : Finset V) (i : M) : Prop :=
  ∀ x y, (∀ v ∈ S, C x v = C y v) → x i = y i

def LocalityTwo (C : (M → A) → V → A) : Prop :=
  ∀ i, ∃ D : Finset V, D.card ≤ 2 ∧ Determines C D i

noncomputable def determined (C : (M → A) → V → A) (S : Finset V) : Finset M :=
  @Finset.filter M (Determines C S) (Classical.decPred _) Finset.univ

theorem mem_determined (C : (M → A) → V → A) (S : Finset V) (i : M) :
    i ∈ determined C S ↔ Determines C S i := by
  classical
  simp [determined]

theorem determines_mono (C : (M → A) → V → A) {S T : Finset V} (hST : S ⊆ T)
    (i : M) : Determines C S i → Determines C T i := by
  intro h x y he
  exact h x y (fun v hv => he v (hST hv))

theorem projection_capacity (C : (M → A) → V → A) (S : Finset V) (J : Finset M)
    (hA : 1 < Fintype.card A) (h : ∀ i ∈ J, Determines C S i) : J.card ≤ S.card := by
  classical
  have ha : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  let a : A := Classical.choice ha
  let extend : (J → A) → (M → A) := fun x i => if hi : i ∈ J then x ⟨i,hi⟩ else a
  let f : (J → A) → (S → A) := fun x v => C (extend x) v
  have hf : Function.Injective f := by
    intro x y hxy
    funext i
    have hi := h i i.property (extend x) (extend y) (fun v hv => congrFun hxy ⟨v,hv⟩)
    simpa [extend,i.property] using hi
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fun, Fintype.card_coe] at hc
  by_contra! hlt
  exact (not_lt_of_ge hc) (Nat.pow_lt_pow_right hA hlt)

theorem determined_card_le (C : (M → A) → V → A) (S : Finset V)
    (hA : 1 < Fintype.card A) :
    (determined C S).card ≤ S.card := by
  apply projection_capacity C S _ hA
  intro i hi
  exact (mem_determined C S i).mp hi

lemma each_recovery_set_nonempty (C : (M → A) → V → A) (hA : 1 < Fintype.card A)
    (i : M) (D : Finset V) (h : Determines C D i) : D.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hzero
  have hc := projection_capacity C D {i} hA (by simpa)
  simpa [hzero] using hc

#print axioms projection_capacity
end Unshardable
