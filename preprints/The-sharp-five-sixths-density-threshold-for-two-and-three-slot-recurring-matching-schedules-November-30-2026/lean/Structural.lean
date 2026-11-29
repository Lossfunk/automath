import Fractional

namespace PolyDensity23
open PolyPhase SimpleGraph
noncomputable section
open Classical

variable {E V : Type*} [Fintype E] (l r : E → V) (short : E → Prop)

def Feasible : Prop :=
  ∃ X : E → ℕ → Prop, (∀ e, Meets (if short e then 2 else 3) (X e)) ∧
    ∀ a b, touches l r a b → Apart (X a) (X b)

def PeriodThree : Prop :=
  ∃ X : E → ℕ → Prop, (∀ e, Meets (if short e then 2 else 3) (X e)) ∧
    (∀ a b, touches l r a b → Apart (X a) (X b)) ∧ ∀ e t, X e (t+3) ↔ X e t

def NoConflictingClass : Prop := ∀ a b, (neGraph l r short).Adj a b →
  (eqGraph l r short).connectedComponentMk a ≠ (eqGraph l r short).connectedComponentMk b

omit [Fintype E] in
lemma feasible_no_conflicting_class (hX : Feasible l r short) :
    NoConflictingClass l r short := by
  obtain ⟨X,hM,hD⟩ := hX
  intro a b hab hq
  obtain ⟨P⟩ := ConnectedComponent.eq.mp hq
  let label (t : ℕ) (e : E) : Prop := if short e then ¬X e (t+1) else X e (t+1)
  have hw (t : ℕ) {e f : E} (p : (eqGraph l r short).Walk e f) :
      label t e ↔ label t f := by
    induction p with
    | nil => rfl
    | @cons u v w h _ ih =>
      apply Iff.trans _ ih
      rcases h with ⟨hne,hcross⟩
      by_cases he : short u
      · have hf := hcross.mp he
        have ha := hD _ _ hne
        simpa [label,he,hf] using
          (long_iff_missing_short (by simpa [he] using hM u)
            (by simpa [hf] using hM v) ha t).symm
      · have hf : short v := by tauto
        have ha := (hD _ _ hne).symm
        simpa [label,he,hf] using
          (long_iff_missing_short (by simpa [hf] using hM v)
            (by simpa [he] using hM u) ha t)
  rcases hab with ⟨hne,ha,hb⟩
  have hm : Meets 3 (X a) := by simpa [ha] using hM a
  obtain ⟨j,_,hj⟩ := hm 1
  have hsync := hw j P
  simp only [label, ha,hb,if_false] at hsync
  have hv : X a (j+1) := by simpa [Nat.add_comm] using hj
  exact hD a b hne (j+1) ⟨hv,hsync.mp hv⟩

/-- On the local-load-below-one class, the exact test is a connected
component computation on the equality constraints. Any feasible instance
in this class admits a three-period calendar. -/
theorem criterion
    (noTwo : ∀ a b, touches l r a b → short a → short b → False)
    (noThree : ∀ (x : V) (a b c : E), a ≠ b → a ≠ c → b ≠ c →
      inc l r x a → inc l r x b → inc l r x c → False) :
    (Feasible l r short ↔ NoConflictingClass l r short) ∧
    (PeriodThree l r short ↔ NoConflictingClass l r short) := by
  have hc (h : NoConflictingClass l r short) : PeriodThree l r short := by
    obtain ⟨f,he,hn⟩ := signed_two_degree_colors (eqGraph l r short) (neGraph l r short)
      h (max_degree_two_of_no_triple noThree)
    exact calendar_from_colors short (touches l r) f noTwo
      (fun _ _ hp ht => he _ _ ⟨hp,ht⟩) (fun _ _ hp ha hb => hn _ _ ⟨hp,ha,hb⟩)
  have forget : PeriodThree l r short → Feasible l r short := by
    rintro ⟨X,hM,hD,_⟩
    exact ⟨X,hM,hD⟩
  exact ⟨⟨feasible_no_conflicting_class l r short, fun h => forget (hc h)⟩,
    ⟨fun h => feasible_no_conflicting_class l r short (forget h), hc⟩⟩

#print axioms criterion
end
end PolyDensity23
