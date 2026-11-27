import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Logic.Relation
namespace StanleyGraph
open scoped BigOperators
set_option maxRecDepth 18000
set_option maxHeartbeats 0
def kept (i : Fin 21) : Prop := i.val≠2 ∧ i.val≠6 ∧ i.val≠17 ∧ i.val≠20
instance (i : Fin 21) : Decidable (kept i) := inferInstanceAs
  (Decidable (i.val≠2 ∧ i.val≠6 ∧ i.val≠17 ∧ i.val≠20))
structure Band where
  val : Fin 21
  keep : kept val
deriving DecidableEq
def bandEquiv : {i : Fin 21 // kept i} ≃ Band where
  toFun x := ⟨x.val,x.property⟩
  invFun x := ⟨x.val,x.keep⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype Band := Fintype.ofEquiv _ bandEquiv
def index (x : Band) : Nat := x.val.val % 7
def level (x : Band) : Nat := x.val.val / 7
def strict (x y : Band) : Prop :=
  (level x=0 ∧ level y=1 ∧ (index y=index x ∨ index y=index x+1)) ∨
  (level x=1 ∧ level y=2 ∧ (index x=index y ∨ index x=index y+1)) ∨
  (level x=0 ∧ level y=2 ∧ index x≤index y+1 ∧ index y≤index x+1)
instance (x y : Band) : Decidable (strict x y) := by unfold strict; infer_instance
def bandLE (x y : Band) : Prop := x=y ∨ strict x y
instance (x y : Band) : Decidable (bandLE x y) := by unfold bandLE; infer_instance
private theorem transBand : ∀ x y z : Band, bandLE x y → bandLE y z → bandLE x z := by decide
private theorem antisymmBand : ∀ x y : Band, bandLE x y → bandLE y x → x=y := by decide
private theorem ltBand : ∀ x y : Band, strict x y ↔ bandLE x y ∧ ¬bandLE y x := by decide
instance : PartialOrder Band where
  le := bandLE
  lt := strict
  le_refl _ := Or.inl rfl
  le_trans := transBand
  le_antisymm := antisymmBand
  lt_iff_le_not_le := ltBand
instance : DecidableRel ((·≤·) : Band→Band→Prop) := inferInstanceAs (DecidableRel bandLE)
theorem band_card : Fintype.card Band = 17 := by decide
def middle (j : Fin 7) : Band :=
  ⟨⟨7+j.val,by have := j.isLt; omega⟩,by unfold kept; simp; have := j.isLt; omega⟩
def adj (x y : Band) : Prop := x < y ∨ y < x
instance (x y : Band) : Decidable (adj x y) :=
  inferInstanceAs (Decidable (strict x y ∨ strict y x))
theorem adjSymm : Symmetric adj := fun {_ _} h => h.symm
theorem adjIrrefl (x : Band) : ¬adj x x := fun h => h.elim (lt_irrefl x) (lt_irrefl x)
def allVerts : List Band := (List.finRange 21).filterMap (fun i => if h : kept i then some ⟨i,h⟩ else none)
theorem completeVerts : ∀ x : Band, x∈allVerts := by decide
def ideal (S : Set Band) : Prop := ∀ ⦃x y⦄, x≤y → y∈S → x∈S
def anti (S : Set Band) : Prop := ∀ ⦃x y⦄, x∈S → y∈S → ¬adj x y
def difference (S T : Set Band) : Set Band := (S\T) ∪ (T\S)
def localAdj (D : Set Band) (x y : Band) : Prop := x∈D ∧ y∈D ∧ adj x y
def connected (D : Set Band) : Prop :=
  D.Nonempty ∧ ∀ x∈D, ∀ y∈D, Relation.ReflTransGen (localAdj D) x y
def orderEdge (S T : Set Band) : Prop :=
  ideal S ∧ ideal T ∧ (S ⊆ T ∨ T ⊆ S) ∧ connected (difference S T)
def chainEdge (S T : Set Band) : Prop := anti S ∧ anti T ∧ connected (difference S T)
theorem diff_symm (S T : Set Band) : difference S T = difference T S := Set.union_comm _ _
theorem chainSymm {S T} (h : chainEdge S T) : chainEdge T S :=
  ⟨h.2.1,h.1,(diff_symm S T) ▸ h.2.2⟩
theorem orderSymm {S T} (h : orderEdge S T) : orderEdge T S :=
  ⟨h.2.1,h.1,h.2.2.1.symm,(diff_symm S T) ▸ h.2.2.2⟩
inductive Walk (E : Set Band → Set Band → Prop) : Nat → Set Band → Set Band → Prop where
  | nil (x) : Walk E 0 x x
  | step {n x y z} (edge : E x y) (tail : Walk E n y z) : Walk E (n+1) x z
namespace Walk
theorem append {E} {a b s t u} (p : Walk E a s t) (q : Walk E b t u) :
    Walk E (a+b) s u := by
  induction p with
  | nil _ => simpa using q
  | step e _ ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using (step e (ih q))
theorem reverse {a s t} (p : Walk chainEdge a s t) : Walk chainEdge a t s := by
  induction p with
  | nil s => exact nil s
  | step e _ ih => exact append ih (step (chainSymm e) (nil _))
end Walk
end StanleyGraph
